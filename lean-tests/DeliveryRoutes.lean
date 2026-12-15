import HydraDelivery.NamedDelivery.Publication
import HydraDelivery.Store.NamedReceipt.Receiver
import HydraDelivery.NamedDelivery.Issuance
import HydraDelivery.NamedDelivery.Command
import HydraDelivery.NamedDelivery.Grpc
import HydraCompletionApi.ResourceReservation.Json

/-! Hold the authenticated order and receiver fixed across isolated trials.
The fixture provisions the route locally. Only the receiver checks and pins. -/

open Hydra.Store Hydra.Controller.NamedDelivery

private def ident (digit : Char) := String.ofList (List.replicate 64 digit)

-- Run the actual unary payload handler locally. The same receipt and pin
-- cannot authorize a request naming a different receiver.
private def replay (call : Call) : Call := fun q => do
  let .observe _ := q.action | throw (IO.userError "expected pinned observation")
  let limit := 65536
  let wrong := { q with order := { q.order with receiver := "other" } }
  let (body, status) ← Grpc.handle limit call (Grpc.encodeRequest wrong)
  let some ⟨_, .refused⟩ := Grpc.decodeReply limit wrong body
    | throw (IO.userError "expected a correlated wrong-receiver refusal")
  unless status.code == .ok do throw (IO.userError "expected a successful refusal response")
  let (bytes, status) ← Grpc.handle limit call (Grpc.encodeRequest q)
  if status.code == .unavailable && bytes.isEmpty && status.message == "delivery unconfirmed" then
    throw (IO.userError "unconfirmed observation")
  unless status.code == .ok do throw (IO.userError "unexpected observation status")
  let some reply := Grpc.decodeReply limit q bytes | throw (IO.userError "uncorrelated observation")
  return reply

-- The fixture supplies the registered occurrence and successful dispatch
-- independently of the protected publication entry.
private def expectedQuery (directory root : String) : IO Publication.Query := do
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"worker", "/nix/store/fixture.drv", "out", some root,
      some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨launch, #[]⟩)
  let selection : Issuance.Selection := ⟨directory ++ ".db", "p", "j", "t", "1", ["a.b"], "out"⟩
  let citation : Issue.Citation := ⟨ident '0', ident 'f', 1, 0, selection.job, "out",
    "/nix/store/fixture.drv", some root, #[⟨4, 7, descriptor⟩]⟩
  return ⟨selection, 0, citation, .null, ⟨⟨1, 0⟩, 4, 7, 2, descriptor⟩, "receiver", some root⟩

private def checkPublication (directory : String) (file : System.FilePath) (order : Order)
    (claim : NamedReceipt.Claim) (call : Call) (active : Bool) : IO Unit := do
  let q ← expectedQuery directory claim.root.path
  let entry : Publication.Entry ← Command.readExact file
  let pin ← IO.ofExcept (order.checkReport entry.first)
  let sent ← IO.mkRef #[]
  let read := Publication.fromFile file fun request => do
    sent.modify (·.push request)
    call request
  for wrong in #[{q with selection.trigger := "other"}, {q with attempt := 1},
      {q with selection.job := ["a", "b"], citation.job := ["a", "b"]},
      {q with evidence := .str "foreign"}, {q with winner.key.generation := 1},
      {q with winner.dispatch.assignment := 3}, {q with winner.dispatch.operation := 5},
      {q with workerPath := some "/nix/store/other"}, {q with receiver := "foreign"}] do
    unless (← read wrong) == .conflict do throw (IO.userError "accepted a different occurrence or grant")
  unless (← Publication.fromFile (directory ++ ".missing") call q) == .missing do
    throw (IO.userError "missing confirmation was hidden")
  unless (← Publication.fromFile file (fun request => pure ⟨request, .refused⟩) q) == .refused do
    throw (IO.userError "explicit refusal was hidden")
  let answer ← read q
  let #[request] ← sent.get | throw (IO.userError "expected exactly one publication read")
  unless request.order == order && request.action == .observe pin do
    throw (IO.userError "changed order or receiver reference")
  if active then
    unless answer == .observed claim.root do throw (IO.userError "no verified publication")
  else
    unless answer == .unavailable do throw (IO.userError "stale publication was not withheld")

-- The fixture owns both registries and authorizes release of this one issued
-- source. A restart never reissues, republishes or reinstalls the order.
private def recover (nix store target directory worker : String)
    (state : System.FilePath) (mode : String) : IO Unit := do
  let order : Order ← Command.readExact (directory ++ ".order")
  let issued : Issuance.Record ← Command.readExact (directory ++ ".order.issuance")
  unless issued.order == order && order.directory == directory do
    throw (IO.userError "changed issued order")
  let claim ← IO.ofExcept order.check
  let (registry, _) ← Retention.openLocal nix ⟨store, target⟩ directory claim.destination "/nix/store"
  let call ← NamedReceipt.Receiver.openCallWith order registry fun _ _ _ =>
    throw (IO.userError "unexpected restart transfer")
  if mode == "current" || mode == "stale" then
    return ← checkPublication directory state order claim call (mode == "current")
  let route := if mode == "wire" then replay call else call
  let observe := Command.run order state true route fun _ =>
    throw (IO.userError "unexpected restart publication")
  let report ← if mode == "handoff" then do
    let report ← observe
    let (_, authority) ← Retention.openLocal nix ⟨store, worker⟩ claim.source.directory "local" "/nix/store"
    let result ← NamedReceipt.Handoff.recheck claim registry report
    registry.withRetained claim.key result.retained do
      unless ← authority.release claim.source do throw (IO.userError "missing issued source")
    pure report
  else observe
  IO.println report.compress

def main (args : List String) : IO Unit := do
  let nix :: store :: target :: directory :: source :: worker :: mode :: prior := args |
    throw (IO.userError "expected NIX NIX-STORE TARGET DIRECTORY SOURCE WORKER MODE [PRIOR]")
  let state := System.FilePath.mk (directory ++ ".sender")
  if mode == "current" || mode == "stale" then
    return ← recover nix store target directory worker (prior.headD (directory ++ ".entry")) mode
  if mode == "restart" || mode == "handoff" || mode == "wire" then
    return ← recover nix store target directory worker (prior.headD state.toString) mode
  let report ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
  let token ← IO.ofExcept (report.getObjValAs? String "reference")
  let claim ← IO.ofExcept (NamedReceipt.decode report token)
  let (origin, _) ← Retention.openLocal nix ⟨store, worker⟩ claim.source.directory "local" "/nix/store"
  if mode == "sibling" then
    let .retained live ← origin.observe claim.source "sibling" |
      throw (IO.userError "inactive sibling")
    IO.println (← IO.ofExcept (NamedReceipt.encode live)).compress
    return
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"worker", "/nix/store/fixture.drv", "out", some claim.root.path,
      some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨launch, #[]⟩)
  -- Supply the registration and dispatch locally, but read the live worker registry.
  let offer : Issue.Offer := ⟨4, 7, descriptor⟩
  let selection : Issuance.Selection := ⟨directory ++ ".db", "p", "j", "t", "1", ["a.b"], "out"⟩
  let request : Issuance.Request := ⟨"receiver", directory, token, ident '0', ident 'f', selection⟩
  let citation : Issue.Citation := ⟨request.history, request.scope, 1, 0, selection.job, "out",
    "/nix/store/fixture.drv", some claim.root.path, #[offer]⟩
  let assignment := if mode == "reassigned" then 3 else 2
  let active ← IO.mkRef (none : Option Retention.Retained)
  let issuedWinner ← IO.mkRef (none : Option Issue.Winner)
  let readers : Issuance.Request → UInt64 → IO Issuance.Readers := fun _ _ =>
    pure ⟨pure (citation, .null), fun key => do
      let .retained live ← origin.observe claim.source "issue" |
        throw (IO.userError "inactive worker retention")
      active.set (some live)
      let actual : Issue.Winner := ⟨request.history, request.scope, key.request, key.generation, assignment, offer,
        citation.derivation, citation.output, claim.root.path, ← IO.ofExcept (NamedReceipt.encode live)⟩
      issuedWinner.set (some actual)
      return actual⟩
  let file := System.FilePath.mk (directory ++ ".order")
  Issuance.run file (some (request, report)) readers
  let winnerFile := System.FilePath.mk (directory ++ ".winner")
  unless ← Command.regular winnerFile do
    let some actual ← issuedWinner.get | throw (IO.userError "missing issue event")
    Command.save winnerFile actual
  let order : Order ← Command.readExact file
  if mode == "substitute" then
    let job := ["a", "b"]
    let winner ← (← readers request 1).worker ⟨1, 0⟩
    let same ← IO.ofExcept (Issue.assemble job "out" {citation with job} winner
      ⟨request.receiver, directory⟩ token report)
    unless same == order do throw (IO.userError "expected identical orders")
    let changed := {request with selection := {selection with job}}
    return ← Issuance.run file (some (changed, report)) readers
  let client : Nix.Client := ⟨store, target⟩
  let (registry, _) ← Retention.openLocal nix client directory claim.destination "/nix/store"
  let transfers ← IO.mkRef 0
  let call ← NamedReceipt.Receiver.openCallWith order registry fun scope root table => do
    transfers.modify (· + 1)
    unless scope.destination == token && root == claim.root &&
        PublicationEvidence.sameMetadata table claim.table do
      throw (IO.userError "changed transfer request")
    unless mode == "noop" do
      let some live ← active.get | throw (IO.userError "missing issued source")
      -- The receiving registry unlocks before staging. Do not nest the two locks here.
      origin.withRetained claim.source.key live do
        IO.FS.withFile (origin.directory / ".lock") .append fun lock => do
          if ← lock.tryLock then
            lock.unlock
            throw (IO.userError "source unlocked during transfer")
        IO.FS.withFile (registry.directory / ".lock") .append fun lock => do
          unless ← lock.tryLock do throw (IO.userError "receiver locked during transfer")
          lock.unlock
        NamedReceipt.cacheTransfer nix ⟨store, source⟩ client scope root table
  let other ← IO.ofExcept (prepare { order with operation := "5" } none)
  let publish : Publish := fun _ => throw (IO.userError "unexpected publication")
  unless (← other.run call publish).isNone && (← transfers.get) == 0 do
    throw (IO.userError "changed order escaped refusal")
  let session ← IO.ofExcept (prepare order none)
  let .need ← session.send call .probe | throw (IO.userError "expected a cold receiver")
  let published ← IO.mkRef 0
  let result ← (Command.run order state false call (fun _ => published.modify (· + 1))).toBaseIO
  unless (← published.get) == 1 && (← transfers.get) == 1 do
    throw (IO.userError "expected one publication request and one transfer")
  match result with
  | .error e =>
    unless (← registry.lookupReference claim.key).isNone do
      throw (IO.userError "a failed delivery installed a binding")
    let .need ← session.send call .probe | throw (IO.userError "failed delivery claimed success")
    throw e
  | .ok ack =>
    unless mode == "install" do throw (IO.userError "unexpected transfer success")
    let reference ← IO.ofExcept (order.checkReport ack)
    let issued : Issuance.Record ← Command.readExact (directory ++ ".order.issuance")
    let winner : Issue.Winner ← Command.readExact winnerFile
    let entry := System.FilePath.mk (directory ++ ".entry")
    if ← Command.regular entry then throw (IO.userError "replaced a first confirmation")
    Command.save entry (Publication.Entry.mk issued winner ack)
    let observed ← IO.ofExcept (prepare order (some reference))
    let some fresh ← observed.run call publish | throw (IO.userError "pinned observation refused")
    unless fresh.reference == reference && (← transfers.get) == 1 do
      throw (IO.userError "replay switched binding or transferred again")
    let handle ← IO.ofExcept (Retention.Handle.decodeReference fresh.reference.toUTF8)
    let some (live, attachments) ← registry.observeSelectedWithAttachments #[handle] "comparison" |
      throw (IO.userError "failed to verify the final receiving view")
    unless live.scope.destination == claim.destination && live.scope.observation == "comparison" &&
        live.scope.storeDir == registry.storeDir && live.selector == target &&
        live.roots == #[claim.root] && attachments == #[none] &&
        PublicationEvidence.sameObservation live.table claim.table do
      throw (IO.userError "different receiving observation")
    IO.println fresh.json.compress
