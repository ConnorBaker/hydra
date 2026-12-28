import HydraJobsetApi.Service
import HydraWebLocal.Http
import HydraWeb.Jobsets.Remote.SubscribersSQLite
import HydraTestSupport.Assertions
import Lean.Data.Json

open Lean Hydra.Jobset Hydra.TestSupport

private def percentEncode (text : String) : String := Id.run do
  let mut out := ""
  for b in text.toUTF8 do
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '~' then
      out := out.push c
    else
      let hi := "0123456789ABCDEF".toList[(b.toNat / 16)]!
      let lo := "0123456789ABCDEF".toList[(b.toNat % 16)]!
      out := s!"{out}%{hi}{lo}"
  return out

private def httpJson (curl : System.FilePath) (method url : String)
    (body : Option Json := none) : IO (Nat × Json) := do
  let mut args : Array String := #[
    "--noproxy", "*", "--silent", "--show-error", "--max-time", "10",
    "-X", method, "-w", "\n%{http_code}"
  ]
  if let some payload := body then
    args := args ++ #["-H", "Content-Type: application/json", "-d", payload.compress]
  args := args.push url
  let raw ← IO.Process.run { cmd := curl.toString, args }
  let lines := raw.splitOn "\n"
  let some codeLine := lines.getLast? | throw (IO.userError "missing HTTP status line")
  let some status := codeLine.trimAscii.toString.toNat?
    | throw (IO.userError s!"invalid HTTP status: {codeLine}")
  let text := String.intercalate "\n" lines.dropLast
  let parsed ← IO.ofExcept (Json.parse text)
  return (status, parsed)

private def makeBaseService (cancelledRef : IO.Ref Nat) : Service :=
  let sel : Selection := ⟨["hello"], "out"⟩
  let run : Run := {
    id := 1, source := "flake:test", status := .pending
    evaluation := { status := .succeeded }
    builds := #[{
      selection := sel, status := .pending
      derivationPath := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-hello.drv"
      outputPath := none }] }
  let detail : RunDetail := {
    project := "demo", name := "main", epoch := "1", selections := #[sel], run }
  {
    list := pure #[]
    read := fun _ _ => pure none
    trigger := fun _ _ _ _ => pure .unknown
    run := fun p n e id =>
      if p == "demo" && n == "main" && e == "1" && id == 1 then pure (some detail)
      else pure none
    parityQuery := fun _ => pure .unsupported
    parityControl := fun
      | .buildControl ⟨p, n, e, id, s⟩ .cancel => do
        if p == "demo" && n == "main" && e == "1" && id == 1 && s == sel then
          cancelledRef.modify (· + 1)
          return .ok "cancelled" 1
        return .notFound
      | _ => pure .unsupported
  }

-- A provider can return another run with the same selected build. A present
-- mismatch is unavailable, not an absent run and not permission to write.
open Hydra.Protocol.JobsetGateway Hydra.Web.Jobsets in
private def checkCorrelation (sqlite db : System.FilePath) (svc : Service) : IO Unit := do
  let key : InputKey := ⟨"demo", "main", "1", 1, ⟨["hello"], "out"⟩⟩
  let query := ParityQuery.readSubscribers key
  let other := BuildSubscribers.mkCanonical {key with epoch := "other"} #[]
  let raw ← defaultParityQuery svc.toReads {subscribers := fun _ => pure other} query
  let .unavailable := checkReply ⟨false, false⟩ (.parityQuery query) raw
    | throw (IO.userError "overlay relabeled a crossed subscriber snapshot")
  let some run ← svc.run key.project key.name key.epoch key.id | throw (IO.userError "missing test run")
  let attempt := fun detail => do
    let wrapped ← Remote.attachSubscribersSQLite sqlite db {svc with run := fun _ _ _ _ => pure detail}
    handle wrapped (fun _ => pure ()) (.parityControl (.registerSubscriber key "crossed" "owner" "occ"))
  let .observed .notFound ← attempt none | throw (IO.userError "missing run was not absent")
  for wrong in [{run with project := "other"}, {run with name := "other"},
      {run with epoch := "other"}, {run with run.id := 2}] do
    let .unavailable ← attempt (some wrong) | throw (IO.userError "crossed run authorized a registration")
  let correct ← Remote.attachSubscribersSQLite sqlite db svc
  let .found result ← correct.parityQuery query | throw (IO.userError "valid run unavailable")
  expect result.subscribers.isEmpty "rejected registration persisted a subscriber"

def main (args : List String) : IO Unit := do
  let [sqliteStr, curlStr, dirStr] := args
    | throw (IO.userError "usage: GatewaySharedSubscribers.lean SQLITE CURL DIR")
  let sqlite : System.FilePath := sqliteStr
  let curl : System.FilePath := curlStr
  let db : System.FilePath := System.FilePath.mk dirStr / "gateway-subscribers.sqlite"
  let sel : Selection := ⟨["hello"], "out"⟩
  let encodedSel := percentEncode (toJson sel).compress
  let cancelledRef ← IO.mkRef 0
  checkCorrelation sqlite db (makeBaseService cancelledRef)

  -- Phase 1: register two subscribers, withdraw Alice while Bob remains active,
  -- verify orthogonality of withdrawal vs. acknowledgement and conflict refusals.
  let svc1 ← Hydra.Web.Jobsets.Remote.attachSubscribersSQLite sqlite db (makeBaseService cancelledRef)
  Hydra.Web.Http.withServer svc1 0 fun server => do
    let some (.v4 addr) := server.localAddr | throw (IO.userError "missing HTTP address")
    let base := s!"http://127.0.0.1:{addr.port}/api/v1/jobsets/demo/main/builds/1/1/{encodedSel}/subscribers"

    let (stRegA, _) ← httpJson curl "POST" s!"{base}/register"
      (some (Json.mkObj [("subscriberId", "sub-a"), ("owner", "Alice"), ("occurrence", "occ-1")]))
    expect (stRegA == 200) s!"register Alice returned {stRegA}"

    let (stRegB, _) ← httpJson curl "POST" s!"{base}/register"
      (some (Json.mkObj [("subscriberId", "sub-b"), ("owner", "Bob"), ("occurrence", "occ-2")]))
    expect (stRegB == 200) s!"register Bob returned {stRegB}"

    -- Idempotent replay succeeds; conflicting owner fails with 409.
    let (stReplay, _) ← httpJson curl "POST" s!"{base}/register"
      (some (Json.mkObj [("subscriberId", "sub-a"), ("owner", "Alice"), ("occurrence", "occ-1")]))
    expect (stReplay == 200) s!"replay register Alice returned {stReplay}"

    let (stBadOwner, _) ← httpJson curl "POST" s!"{base}/withdraw"
      (some (Json.mkObj [("subscriberId", "sub-a"), ("owner", "Eve")]))
    expect (stBadOwner == 409) s!"wrong-owner withdraw returned {stBadOwner}"

    -- Withdrawing Alice while Bob remains active preserves the build.
    let (stWithdrawA, _) ← httpJson curl "POST" s!"{base}/withdraw"
      (some (Json.mkObj [("subscriberId", "sub-a"), ("owner", "Alice")]))
    expect (stWithdrawA == 200) s!"withdraw Alice returned {stWithdrawA}"
    expect ((← cancelledRef.get) == 0) "build was cancelled while Bob remained active"

    let (stGet1, json1) ← httpJson curl "GET" base
    expect (stGet1 == 200) s!"GET subscribers returned {stGet1}"
    let view1 : BuildSubscribers ← IO.ofExcept (json1.getObjVal? "subscribers" >>= fromJson?)
    expect (view1.activeCount == 1) s!"expected activeCount 1, got {view1.activeCount}"
    expect (view1.subscribers.size == 2) "expected 2 subscribers"

    -- Acknowledge Bob's delivery; verify wrong occurrence and conflicting receipt return 409.
    let (stBadOcc, _) ← httpJson curl "POST" s!"{base}/acknowledge"
      (some (Json.mkObj [("subscriberId", "sub-b"), ("occurrence", "wrong"), ("receipt", "rcpt-b")]))
    expect (stBadOcc == 409) s!"wrong-occurrence ack returned {stBadOcc}"

    let (stAckB, _) ← httpJson curl "POST" s!"{base}/acknowledge"
      (some (Json.mkObj [("subscriberId", "sub-b"), ("occurrence", "occ-2"), ("receipt", "rcpt-b")]))
    expect (stAckB == 200) s!"ack Bob returned {stAckB}"

    let (stBadRcpt, _) ← httpJson curl "POST" s!"{base}/acknowledge"
      (some (Json.mkObj [("subscriberId", "sub-b"), ("occurrence", "occ-2"), ("receipt", "rcpt-other")]))
    expect (stBadRcpt == 409) s!"conflicting receipt ack returned {stBadRcpt}"

  -- Phase 2: reopen a fresh gateway over the same SQLite database and verify
  -- exact recovery before withdrawing the final active subscriber (which cancels).
  let svc2 ← Hydra.Web.Jobsets.Remote.attachSubscribersSQLite sqlite db (makeBaseService cancelledRef)
  Hydra.Web.Http.withServer svc2 0 fun server => do
    let some (.v4 addr) := server.localAddr | throw (IO.userError "missing HTTP address")
    let base := s!"http://127.0.0.1:{addr.port}/api/v1/jobsets/demo/main/builds/1/1/{encodedSel}/subscribers"

    let (stGet2, json2) ← httpJson curl "GET" base
    expect (stGet2 == 200) s!"reopened GET subscribers returned {stGet2}"
    let view2 : BuildSubscribers ← IO.ofExcept (json2.getObjVal? "subscribers" >>= fromJson?)
    expect (view2.activeCount == 1) "reopened gateway lost activeCount"
    let some alice := view2.subscribers.find? (·.subscriberId == "sub-a")
      | throw (IO.userError "missing Alice after reopen")
    let some bob := view2.subscribers.find? (·.subscriberId == "sub-b")
      | throw (IO.userError "missing Bob after reopen")
    expect (alice.state == .withdrawn && alice.acknowledgedReceipt.isNone) "Alice state/receipt corrupted"
    expect (bob.state == .active && bob.acknowledgedReceipt == some "rcpt-b") "Bob state/receipt corrupted"

    -- Re-registering withdrawn Alice must conflict (409).
    let (stRevive, _) ← httpJson curl "POST" s!"{base}/register"
      (some (Json.mkObj [("subscriberId", "sub-a"), ("owner", "Alice"), ("occurrence", "occ-1")]))
    expect (stRevive == 409) s!"re-registering withdrawn Alice returned {stRevive}"

    -- Withdrawing the last active subscriber (Bob) cancels the pending build and preserves Bob's receipt.
    let (stWithdrawB, _) ← httpJson curl "POST" s!"{base}/withdraw"
      (some (Json.mkObj [("subscriberId", "sub-b"), ("owner", "Bob")]))
    expect (stWithdrawB == 200) s!"withdraw Bob returned {stWithdrawB}"
    expect ((← cancelledRef.get) == 1) "pending build was not cancelled after last subscriber withdrew"

    let (_, json3) ← httpJson curl "GET" base
    let view3 : BuildSubscribers ← IO.ofExcept (json3.getObjVal? "subscribers" >>= fromJson?)
    expect (view3.activeCount == 0) "expected activeCount 0 after Bob withdrew"
    let some bobFinal := view3.subscribers.find? (·.subscriberId == "sub-b")
      | throw (IO.userError "missing Bob after withdraw")
    expect (bobFinal.state == .withdrawn && bobFinal.acknowledgedReceipt == some "rcpt-b")
      "withdrawing Bob clobbered delivery acknowledgement"
  IO.println "GatewaySharedSubscribers: ok"
