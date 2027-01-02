import Batteries.Tactic.OpenPrivate
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerRpc.Grpc.Footprint.Group
import HydraNixExecution.LaunchScope.Footprint
import HydraCompletionApi.ResourceReservation.Json
import HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraQueueNixLaws.Planning.WorkerLocality

/-! A measured zero needs the exact request, even if the operation and
incarnation are unchanged. Exercise scoped observations with a query log and a live worker. -/

open Hydra.Agent.Grpc.Footprint
open Hydra.Agent.LaunchScope.Preparation
open hydra_footprint_v1

private def nonce (n : UInt8) := ByteArray.mk (Array.replicate 32 n)
private def scope := "worker-a/instance-2"

private def sample (origin target : String) (profile := "builder")
    (drv := "/nix/store/00000000000000000000000000000000-test.drv")
    (key : UInt64 := 3) (claimant : UInt64 := 7) : IO Call := do
  let work ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode {
    profile, derivationPath := drv
    outputName := "out", storeDir := some "/nix/store", originStore := some origin
    targetStore := some target })
  let outer ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 2⟩]⟩)
  return ⟨⟨key, 4⟩, 5, ⟨claimant, some (2 ^ 70), outer⟩⟩

-- The script accepts exactly two cache path-info queries followed by one
-- query of the selected receiving store. It records every invocation.
private def registrations (python chmod script : String) (dir : System.FilePath) : IO Unit := do
  let nix := dir / "nix"
  IO.FS.writeFile nix (s!"#!{python}\n" ++ (← IO.FS.readFile script))
  let result ← IO.Process.output { cmd := chmod, args := #["+x", nix.toString] }
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  let cache : Hydra.Store.Nix.Client := ⟨nix, "https://cache.test"⟩
  let daemon := "daemon?real=/host/nix/store"
  for (store, policy) in [(daemon, LaunchCache.direct cache), ("local", .managed cache)] do
    let client : Hydra.Store.Nix.Client := ⟨nix, store⟩
    let route : ProvisionedScope := ⟨⟨"builder", client, client, "/nix/store", #["fixture"]⟩, policy⟩
    let alternate := { route with launch := { route.launch with profile := "alias" } }
    let scopes := (Std.HashMap.emptyWithCapacity.insert "builder" route).insert "alias" alternate
    let check (mode : String) (calls : Array Call) (expected : Option Nat) (queries : Nat)
        (routes := scopes) := do
      let worker := handle 7 scope (footprint nix routes)
      let group := Group.handle 7 scope (footprint nix routes)
      IO.FS.writeFile (dir / "case") (mode ++ "\n" ++ store)
      IO.FS.writeFile (dir / "calls") ""
      let (request, handler) := match calls with
        | #[call] => (encodeRequest (nonce 2) scope call, worker)
        | _ => (Group.encodeRequest (nonce 2) scope calls, group)
      let (bytes, status) ← handler request
      let calls ← IO.FS.lines (dir / "calls")
      unless calls == #[cache.store, cache.store, store].take queries do
        throw (IO.userError s!"unexpected {mode} metadata queries: {calls}")
      if let some n := expected then
        unless status.code == .ok && decodeReply request bytes == some n do
          throw (IO.userError s!"expected {n} missing bytes for {mode} at {store}")
      else unless status.code == .unavailable && bytes.isEmpty do
        throw (IO.userError s!"unexpected estimate for {mode} at {store}")
    let a ← sample store store
    let b ← sample store store (drv := "/nix/store/22222222222222222222222222222222-other.drv") (key := 6)
    let same ← sample store store (key := 7)
    let other ← sample store store "alias" (key := 8)
    for selector in ["http://127.0.0.1:50075", "https://cache.example.org/ci/",
        "https://[::1]:65535", "http://user:pass@cache.test", "file:///cache%20dir"] do
      unless binaryCacheSelector selector do throw (IO.userError s!"rejected cache {selector}")
    for selector in ["file://relative", "file://host/cache", "local", "http:///path",
        "https://host:", "https://host:0", "http://host:65536", "https://host/a b",
        "http://host/\x00", "https://host/%00", "https://host/%FF", "https://host/%zz",
        "https://host/?", "http://host#part", "file:///cache?trusted=1"] do
      let bad := { cache with store := selector }
      let source := if store == daemon then LaunchCache.direct bad else .managed bad
      let routes := scopes.insert "builder" {route with cache := source}
      check "invalid-cache" #[a] none 0 routes
      check "invalid-cache" #[a, b] none 0 routes
    check "wrong-origin" #[← sample "other" store] none 0
    check "wrong-target" #[← sample store "other"] none 0
    check "source-null" #[a] none 2
    for mode in ["orphan", "missing-row", "changed"] do check mode #[a] none 3
    check "empty" #[a] (some 128) 3
    check "partial" #[a] (some 37) 3
    check "complete" #[a] (some 0) 3
    check "empty" #[other] (some 128) 3
    check "mixed" #[a, other, b] none 0
    check "wrong-target" #[a, ← sample store "other" (key := 9)] none 0
    check "invalid-root" #[a, ← sample store store (drv := "/other/test.drv") (key := 9)] none 0
    check "empty" #[a, same] (some 128) 3
    check "group-empty" #[b, a] (some (37 + 41 + 91)) 3
    check "group-partial" #[a, b] (some (37 + 41)) 3
    check "group-complete" #[a, b] (some 0) 3
    check "group-source-null" #[a, b] none 2
    check "group-missing-row" #[a, b] none 3

-- A second gRPC message must not silently disappear at unary dispatch.
private def checkDispatch : IO Unit := do
  let a ← sample "local" "local"
  let b ← sample "local" "local" (key := 4)
  let c ← sample "local" "local" (drv := "/nix/store/22222222222222222222222222222222-other.drv") (key := 5)
  let reads ← IO.mkRef 0
  let observe (calls : Array Call) (jobs : Array Hydra.Agent.LaunchDescriptor.NamedCapacity.Selection) := do
    reads.modify (· + 1)
    unless jobs.map (·.descriptor) == calls.map (·.request.descriptor) do throw (IO.userError "wrong jobs")
    return some 0
  let server := register Grpc.Server.empty 7 scope (observe #[a])
  let check (method : String) (request other : ByteArray) (malformed : List ByteArray)
      (group := #[a, b]) : IO Unit := do
    let server := Group.register server 7 scope (observe group)
    let headers := #[Grpc.Metadata.contentTypeGrpc,
      Grpc.Metadata.path "hydra.footprint.v1.WorkerFootprint" method]
    let send := fun body => server.handlerFor none false 1 headers body true false
    let frame := Grpc.Message.encodeId request
    reads.set 0
    let good ← send frame
    let reply ← Hydra.Transport.Grpc.unaryBody method 132 ⟨good.headers, good.trailers, good.body, none⟩
    unless decodeReply request reply == some 0 && (decodeReply other reply).isNone &&
        (← reads.get) == 1 do
      throw (IO.userError s!"{method} did not answer exactly the submitted request")
    for bad in [frame ++ frame, frame ++ Grpc.Message.encodeId other] ++ malformed.map Grpc.Message.encodeId do
      let result ← send bad
      unless (Grpc.Client.statusFromHeaders result.headers result.trailers).code == .invalidArgument &&
          result.body.isEmpty && (← reads.get) == 1 do
        throw (IO.userError s!"{method} accepted extra messages or malformed input, reads={(← reads.get)}")
  let first := encodeRequest (nonce 1) scope a
  let second := encodeRequest (nonce 2) scope b
  check "Observe" first second [ByteArray.empty]
  let batch := Group.encodeRequest (nonce 1) scope
  let pair := Proto.Wire.encodeBytes (Proto.Wire.encodeBytes .empty 1 first) 1 second
  let mixed := GroupRequest.encode ⟨pair⟩
  let duplicate := GroupRequest.encode ⟨Proto.Wire.encodeBytes pair 1 first⟩
  let extra := Proto.Wire.encodeBytes (batch #[a, b]) 2 first
  check "ObserveGroup" (batch #[a, b]) (batch #[b, a])
    [batch #[a], batch #[a, a], batch #[a, { a with operation := 6 }], mixed, duplicate, extra]
  let next := { a with key.generation := 5 }
  check "ObserveGroup" (batch #[a, next, c]) (batch #[c, next, a]) [] #[a, next, c]
  -- A duplicate member is reported before any envelope or nonce mismatch.
  for (raw, message) in [(mixed, "noncanonical footprint group"), (extra, "noncanonical footprint group"),
      (duplicate, "duplicate footprint group request")] do
    let .error reason := Group.decodeRequest 7 scope raw | throw (IO.userError "accepted malformed group")
    unless reason == message do throw (IO.userError s!"wrong group refusal: {reason}")

-- The first named worker in WorkerLocality.py is serving on loopback.
private def live (port origin target first second : String) : IO Unit := do
  let some port := port.toNat? | throw (IO.userError "invalid test port")
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port.toUInt16, 5000⟩
  let a ← sample origin target (drv := first) (key := 1) (claimant := 19)
  let b ← sample origin target (drv := second) (key := 2) (claimant := 19)
  let one ← client endpoint 19 "first" a (← endpoint.deadline)
  let two ← client endpoint 19 "first" b (← endpoint.deadline)
  let both ← Group.client endpoint 19 "first" #[a, b] (← endpoint.deadline)
  let stale ← Group.client endpoint 19 "replaced" #[a, b] (← endpoint.deadline)
  IO.println (Lean.toJson [one, two, both, stale]).compress

-- Re-read the registered footprint for one worker's exact winning proposals
-- without dispatching them. These fixture grants have no prior assignment.
private def winner (port scope claimant encoded : String) : IO Unit := do
  let some port := port.toNat? | throw (IO.userError "invalid port")
  let some who := claimant.toNat? | throw (IO.userError "invalid claimant")
  unless 0 < port && port < UInt16.size && who < UInt64.size do
    throw (IO.userError "out of range worker port or claimant")
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port.toUInt16, 5000⟩
  let rows : Array (Array String) ← IO.ofExcept (Lean.Json.parse encoded >>= Lean.fromJson?)
  let calls : Array Call ← rows.mapM fun row => do
    let #[r, g, op, work] := row | throw (IO.userError "invalid proposal")
    let some request := r.toNat? | throw (IO.userError "invalid request")
    let some generation := g.toNat? | throw (IO.userError "invalid generation")
    let some operation := op.toNat? | throw (IO.userError "invalid operation")
    unless [request, generation, operation].all (· < UInt64.size) do
      throw (IO.userError "out of range proposal identifier")
    return ⟨⟨request.toUInt64, generation.toUInt64⟩, operation.toUInt64, ⟨who.toUInt64, none, work⟩⟩
  let measure := fun name => do
    if let #[call] := calls then
      client endpoint who.toUInt64 name call (← endpoint.deadline)
    else
      Group.client endpoint who.toUInt64 name calls (← endpoint.deadline)
  let .none ← measure (scope ++ "-replaced") | throw (IO.userError "accepted wrong store scope")
  let some size ← measure scope | throw (IO.userError "unavailable winner footprint")
  IO.println size

-- Repeat the held consumer's Bind against a different live claimant.
-- Keep the exact handle and scope. A transport failure is inconclusive.
private def crossedBind (port pin key generation operation claimant assignment descriptor : String) :
    IO Unit := do
  let some port := port.toNat? | throw (IO.userError "invalid test port")
  let some request := key.toNat? | throw (IO.userError "invalid request")
  let some generation := generation.toNat? | throw (IO.userError "invalid generation")
  let some operation := operation.toNat? | throw (IO.userError "invalid operation")
  let some claimant := claimant.toNat? | throw (IO.userError "invalid claimant")
  let some assignment := assignment.toNat? | throw (IO.userError "invalid assignment")
  unless 0 < port && port < UInt16.size && [request, generation, operation, claimant].all (· < UInt64.size) do
    throw (IO.userError "invalid worker port or dispatch identifier")
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨"127.0.0.1", port.toUInt16, 5000⟩
  let transport := Hydra.Controller.WorkerDispatch.ScopedTransport.viaGrpc fun service method body => do
    endpoint.callBefore (← endpoint.deadline) service method body
  let handle : Hydra.Agent.Control.DispatchHandle :=
    ⟨⟨request.toUInt64, generation.toUInt64⟩, ⟨operation.toUInt64, claimant.toUInt64, assignment, descriptor⟩⟩
  let .error .scopeRejected ← transport.send pin handle .bind
    | throw (IO.userError "expected a worker refusal for the crossed claimant")

-- Exercise both input transfer policies without consuming a launch permission.
private def stage (policy : Hydra.Store.Nix.Client → LaunchCache)
    (nix nixStore system cache target drv output : String) : IO Unit := do
  let localStore : Hydra.Store.Nix.Client := ⟨nixStore, target⟩
  let route : ProvisionedScope :=
    ⟨⟨"builder", localStore, localStore, "/nix/store", #[system]⟩, policy ⟨nixStore, cache⟩⟩
  let work ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"builder", drv, "out", some output, some "/nix/store", some target, some target⟩)
  let charged ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
  let handle : Hydra.Agent.Control.DispatchHandle := ⟨⟨1, 0⟩, ⟨2, 3, 0, charged⟩⟩
  let decode := fun raw => (·.1) <$> Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret raw
  let checked ← preflight nix (Std.HashMap.emptyWithCapacity.insert "builder" route) decode handle
  unless checked do throw (IO.userError "preflight refused")

open private targets in Hydra.Controller.Planning.WorkerLocality.Roster.request?

-- Exercise the reader contract independently of the scalar wire protocol.
-- These rows are synthetic. The pinned resolver still checks real named calls.
open Hydra.Controller.Planning Hydra.Controller.Planning.WorkerLocality in
private def roster : IO Unit := do
  let json ← IO.ofExcept <| Lean.Json.parse r#"{
    "realizationWorkers":[{"claimant":"7","host":"localhost","port":9001},
      {"claimant":"8","host":"localhost","port":9002}],
    "realizationEligibility":{"nix":"/nix","nixStore":"/nix-store","workers":[
      {"claimant":"7","host":"localhost","port":9001,"footprintScope":"worker-a/instance-2",
       "launchScopes":[{"key":"builder","originStore":"local","targetStore":"local",
         "storeDir":"/nix/store","systems":["x86_64-linux"]}]},
      {"claimant":"8","host":"localhost","port":9002,"footprintScope":"worker-b/instance-3",
       "launchScopes":[{"key":"builder","originStore":"local","targetStore":"local",
         "storeDir":"/nix/store","systems":["x86_64-linux"]}]}]}}"#
  let some policy ← IO.ofExcept (Hydra.Controller.DurableQueue.RealizationEligibility.read json)
    | throw (IO.userError "missing worker policy")
  let x := "/nix/store/00000000000000000000000000000000-x.drv"
  let y := "/nix/store/11111111111111111111111111111111-y.drv"
  let z := "/nix/store/22222222222222222222222222222222-z"
  let job (key : UInt64) (root : String) : IO (OfferedRequest UInt64 UInt64 String) := do
    let grant := (← sample "local" "local" "builder" root key).request
    return ⟨⟨key,4⟩, .realization, #[
      ⟨⟨"a", "A", #[2]⟩, ⟨⟨key,4⟩, 5, grant⟩, rfl⟩,
      ⟨⟨"b", "B", #[2]⟩, ⟨⟨key,4⟩, 6, grant⟩, rfl⟩]⟩
  let offers ← IO.ofExcept (Offers.capture "same" #[⟨"cpu",5,0⟩] #[← job 3 x, ← job 4 y])
  let plan ← IO.ofExcept (Hydra.Scheduler.PhaseAdvice.firstFit offers.snapshot)
  let some resolved := targets ⟨100,4⟩ policy offers plan | throw (IO.userError "missing probe targets")
  let some target := resolved[0]? | throw (IO.userError "no target")
  let changed := { target.choice with alternative.charges := #[3] }
  for later in [some 3, none] do
    let calls ← IO.mkRef 0
    let observe : Observe := fun _ _ _ _ => calls.modifyGet fun n =>
      (if n == 0 then some 7 else later, n+1)
    let result ← probe (pure 1) observe 2 0 [target, target]
    unless (← calls.get) == 2 && (match later, result with
      | some _, some (_, read) => read target.choice == some 7 && (read changed).isNone
      | none, none => true
      | _, _ => false) do throw (IO.userError "lost a probe, substituted a charge or ignored failure")
  let before : Hydra.Scheduler.Locality.Grouped.Reading := ⟨[(x,3),(y,5)], 5⟩
  let after : Hydra.Scheduler.Locality.Grouped.Reading := ⟨[(x,3)], 3⟩
  let passes := fun row => Hydra.Scheduler.Locality.Grouped.improves [⟨7,before,row⟩]
  unless passes after && !passes ⟨[(x,1)],1⟩ && !passes ⟨[(x,3),(x,3)],3⟩ do
    throw (IO.userError "inconsistent or repeated locality reading")
  let some q := Roster.request? ⟨100,4⟩ policy offers plan "read" "cut"
    | throw (IO.userError "unresolved roster")
  let rows : Array Roster.Reply := q.items.map fun item =>
    ⟨q.scope, item, if item.root == x then #[(x,3)] else #[(x,3),(y,5)]⟩
  let accepts := fun reply => (Roster.check q reply).isSome
  let some first := rows[0]? | throw (IO.userError "no first row")
  unless rows.size == 4 && accepts (some rows) &&
      accepts (some (rows.map fun row => {row with missing := #[]})) && !accepts none do
    throw (IO.userError "lost shared or empty observation")
  for bad in [rows.reverse, rows.pop, rows.set! 0 {first with scope.invocation := "other"},
      rows.set! 0 {first with scope.cut := "changed"},
      rows.set! 0 {first with scope.snapshot.resources := #[⟨"cpu",5,1⟩]},
      rows.set! 0 {first with item.grant.operation := 6},
      rows.set! 0 {first with item.store := "replaced"},
      rows.set! 0 {first with missing := #[(x,0)]},
      rows.map fun r => if r.item.root == x then {r with missing := #[]} else r,
      rows.map fun r => if r.item.root == x then {r with missing := #[(x,3),(z,7)]} else r] do
    if accepts (some bad) then throw (IO.userError "accepted inconsistent or stale roster")
  for (finish, expected) in [(9,false), (19,true), (20,false)] do
    let clock ← IO.mkRef 10
    let result ← Roster.read clock.get (fun _ _ => do clock.set finish; return some rows) q 10 20
    unless result.isSome == expected do throw (IO.userError "roster missed deadline")

  -- Distinct pins with the same backing store would give a spurious
  -- saving here. Both jobs require the same three-byte path.
  let pair (key : UInt64) (root : String) : IO (OfferedRequest UInt64 UInt64 String) := do
    let ga := (← sample "local" "local" "builder" root key 7).request
    let gb := (← sample "local" "local" "builder" root key 8).request
    let a : OfferedAlternative ⟨key,4⟩ UInt64 UInt64 String :=
      ⟨⟨"a", "A", #[2]⟩, ⟨⟨key,4⟩, 5, ga⟩, rfl⟩
    let b : OfferedAlternative ⟨key,4⟩ UInt64 UInt64 String :=
      ⟨⟨"b", "B", #[2]⟩, ⟨⟨key,4⟩, 6, gb⟩, rfl⟩
    return ⟨⟨key,4⟩, .realization, if key == 3 then #[a,b] else #[b,a]⟩
  let batch ← IO.ofExcept (Offers.capture "both" #[⟨"cpu",5,0⟩] #[← pair 3 x, ← pair 4 x])
  let inc ← IO.ofExcept (Hydra.Scheduler.PhaseAdvice.firstFit batch.snapshot)
  let ids := fun (p : Hydra.Scheduler.Snapshot.Plan) => p.selected.map (·.alternative.id)
  unless ids inc == #["a", "b"] do throw (IO.userError "unexpected initial placement")
  for mode in ["alias", "budget", "stale", "lost", "pin", "restore", "rollback",
      "release", "late", "lineage"] do
    let events ← IO.mkRef (#[] : Array String)
    let note := fun step => events.modify (·.push step)
    let tick ← IO.mkRef 9
    let clock := do
      tick.modify (· + 1)
      let n ← tick.get
      return if mode == "rollback" && n == 14 then 12 else n
    let current := do
      note "pin"
      if mode == "pin" then throw (IO.userError "pin unavailable")
      return mode != "restore"
    let release := do
      note "release"
      if mode == "late" then tick.set 109
      if mode == "release" then throw (IO.userError "release failed")
    let provider : Roster.Provider := fun query _ => do
      note "read"
      if mode == "lost" then throw (IO.userError "lost observation")
      return some <| query.items.map fun item =>
        ⟨if mode == "stale" then {query.scope with cut := "old"} else query.scope, item, #[(x,3)]⟩
    let acquire : Roster.Acquire := fun _ => do
      note "acquire"
      return some ⟨"read", "cut", provider, current, release⟩
    let verify := do
      if mode == "lineage" && (← events.get).contains "release" then
        throw (IO.userError "ledger replaced")
      note "verify"
    let advice ← Roster.refine clock ⟨100,4⟩ policy (if mode == "budget" then 3 else 4)
      acquire (some ⟨"domain","ledger",verify⟩) "pool" (fun _ => throw (IO.userError "extra solve"))
      batch inc
    let expected := if mode == "alias" then #["a","a"] else ids inc
    let log ← events.get
    let trace := if mode == "budget" then #["verify"]
      else if ["stale","lost","rollback"].contains mode then #["verify","acquire","read","release"]
      else if ["pin","restore","release","lineage"].contains mode then
        #["verify","acquire","read","pin","release"]
      else #["verify","acquire","read","pin","release","verify"]
    unless ids advice.result.1 == expected && log == trace do
      throw (IO.userError s!"unexpected {mode} comparison: {ids advice.result.1}, {log}")

  -- Only B has the root cached. Giving B both jobs looks free but cannot
  -- fit: it would use four units of B's three. Keep the incumbent on a tie.
  let split (key : UInt64) := do
    let row ← pair key x
    return {row with alternatives := row.alternatives.map fun a =>
      {a with placement.charges := if a.placement.id == "a" then #[2,0] else #[0,2]}}
  let limited ← IO.ofExcept (Offers.capture "limited" #[⟨"A",3,0⟩, ⟨"B",3,0⟩] #[← split 3, ← split 4])
  let fixed ← IO.ofExcept (Hydra.Scheduler.PhaseAdvice.firstFit limited.snapshot)
  let provider : Roster.Provider := fun q _ => pure (some <| q.items.map fun i =>
    ⟨q.scope, i, if i.grant.request.claimant == 8 then #[] else #[(x,3)]⟩)
  let choice ← Roster.refine (pure 0) ⟨100,4⟩ policy 4
    (fun _ => pure (some ⟨"read", "cut", provider, pure true, pure ()⟩))
    (some ⟨"domain", "ledger", pure ()⟩) "pool" (fun _ => throw (IO.userError "extra solve")) limited fixed
  unless ids fixed == #["a","b"] && choice.result.1 == fixed.val && choice.result.2 == some .preserved do
    throw (IO.userError "ignored the joint worker limit or skipped a valid tie")

  -- X is missing on both receivers. Only A reports X under Y.
  let comparison ← IO.ofExcept (Offers.capture "common" #[⟨"cpu",5,0⟩] #[← pair 4 x, ← pair 3 y])
  let current ← IO.ofExcept (Hydra.Scheduler.PhaseAdvice.firstFit comparison.snapshot)
  unless ids current == #["b","a"] do throw (IO.userError "unexpected common-source incumbent")
  for (guardSource, warm, changes) in [(false,false,true), (true,false,false), (true,true,true)] do
    let events ← IO.mkRef (#[] : Array String)
    let note := fun step => events.modify (·.push step)
    let provider : Roster.Provider := fun query _ => do
      note "read"
      return some <| query.items.map fun item =>
        let onB := item.grant.request.claimant == 8
        let missing := if item.root == x then (if onB && warm then #[] else #[(x,3)])
          else (if onB then #[(y,5)] else #[(x,3),(y,5)])
        ⟨query.scope, item, missing⟩
    let acquire : Roster.Acquire := fun _ => do
      let checked := if guardSource then Roster.commonSource provider else provider
      return some ⟨"read", "cut", checked, (do note "pin"; return true), note "release"⟩
    let advice ← Roster.refine (pure 10) ⟨100,4⟩ policy 4 acquire
      (some ⟨"domain","ledger",note "verify"⟩) "pool" (fun _ => throw (IO.userError "extra solve"))
      comparison current
    let expected := if changes then #["b","b"] else ids current
    let trace := if changes then #["verify","read","pin","release","verify"]
      else #["verify","read","release"]
    let log ← events.get
    unless ids advice.result.1 == expected && log == trace do
      throw (IO.userError s!"common-source comparison changed: {ids advice.result.1}, {log}")

-- Replay the exact path-info observations. The independent final recursive
-- query selects the input closure, excluding subsequent build outputs.
open Hydra.Store Hydra.Store.PublicationEvidence in
private def checkImports (file : String) : IO Unit := do
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let read := fun json : Lean.Json => readMetadata "/nix/store" json.compress
  let source ← IO.ofExcept (data.getObjVal? "source" >>= read)
  let verified ← IO.ofExcept (data.getObjVal? "verified" >>= read)
  let quote ← IO.ofExcept (data.getObjValAs? Nat "quote")
  let cuts ← IO.ofExcept (data.getObjValAs? (List Lean.Json) "cuts" >>= List.mapM read)
  let first :: rest := cuts | throw (IO.userError "missing opening inventory")
  unless !source.isEmpty && sameMetadata source verified && !rest.isEmpty &&
      DerivationFootprint.missing first verified.toList == some quote do
    throw (IO.userError "unmatched opening quote or final closure")
  let some (added, lost) := Hydra.Controller.Planning.WorkerLocality.movements verified first rest
    | throw (IO.userError "incompatible registration cuts")
  IO.println (Lean.toJson #[added, lost]).compress

def main (args : List String) : IO Unit := do
  if let "--imports" :: file :: more := args then return ← (file :: more).forM checkImports
  if let ["--winner", port, name, who, grants] := args then
    return ← winner port name who grants
  if let ["--stage", nix, store, system, cache, target, drv, output] := args then
    return ← stage .managed nix store system cache target drv output
  if let ["--stage-advertised", nix, store, system, cache, target, drv, output] := args then
    return ← stage .direct nix store system cache target drv output
  if let ["--crossed-bind", port, pin, key, generation, op, claimant, assignment, work] := args then
    return ← crossedBind port pin key generation op claimant assignment work
  if let ["--live", port, origin, target, first, second] := args then
    return ← live port origin target first second
  let [python, chmod, script] := args | throw (IO.userError "expected Python, chmod and path-info fixture")
  checkDispatch
  roster
  IO.FS.withTempDir (registrations python chmod script)
  let call ← sample "local" "local"
  let request := encodeRequest (nonce 0) scope call
  let reads ← IO.mkRef 0
  let worker := handle 7 scope fun jobs => do
    reads.modify (· + 1)
    unless jobs.map (·.descriptor) == #[call.request.descriptor] do throw (IO.userError "changed descriptor")
    return some 0
  let (reply, status) ← worker request
  unless status.code == .ok && decodeReply request reply == some 0 do
    throw (IO.userError "lost measured zero")
  let wire ← IO.ofExcept (FootprintRequest.decode request)
  let answer ← IO.ofExcept (FootprintReply.decode reply)
  for changed in [{ wire with invocation := nonce 1 }, { wire with store_scope := "old-store" },
      { wire with claimant := "8" }, { wire with operation := "6" }, { wire with request := "2" },
      { wire with generation := "3" }, { wire with expected := "" }, { wire with descriptor := "other" }] do
    if (decodeReply changed.encode reply).isSome then throw (IO.userError "replayed footprint")
  for bad in [{ wire with invocation := ByteArray.empty }.encode,
      { wire with store_scope := "old-store" }.encode, { wire with claimant := "8" }.encode,
      { wire with expected := "001" }.encode, { wire with descriptor := "profile" }.encode,
      request ++ request] do
    let (_, rejected) ← worker bad
    if rejected.code == .ok || (← reads.get) != 1 then throw (IO.userError "unexpected probe")
  for bad in [reply ++ reply, { answer with missing_nar_bytes := "" }.encode,
      { answer with missing_nar_bytes := "00" }.encode, { answer with request_sha256 := "" }.encode] do
    if (decodeReply request bad).isSome then throw (IO.userError "accepted malformed reply")
  for probe in [pure none, throw (IO.userError "lost probe"), pure (some (10 ^ 64))] do
    let (bytes, result) ← handle 7 scope (fun _ => probe) request
    unless result.code == .unavailable && bytes.isEmpty do throw (IO.userError "failure became a hit")
  let bound := 10 ^ 64 - 1
  let large := encodeReply request bound
  unless large.size == 132 && decodeReply request large == some bound do
    throw (IO.userError "reply boundary changed")
  IO.println "Worker footprint matched the exact observation and distinguished unavailable from zero"
