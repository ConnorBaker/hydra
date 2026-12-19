import HydraDeliveryPostgres.NamedDelivery.Journal
import HydraCompletionApi.ResourceReservation.Json
import HydraDeliveryPostgresLaws.NamedDelivery.Journal

/-! One fresh PostgreSQL database. Exercise overlapping senders on two
connections, a lost reply after COMMIT and recovery without local files.
The synthetic worker and receiver do not establish deployment identity. -/

open Lean Hydra.Store Hydra.Controller.NamedDelivery
open Hydra.Controller.NamedDelivery.Postgres

private def ident (c : Char) := String.ofList (List.replicate 64 c)
private def path (name : String) := "/nix/store/00000000000000000000000000000000-" ++ name
private def key := "named-" ++ ident 'e' ++ "-17-0"

private def reference (name dir dest : String) (id : Char) := (Json.mkObj [
  ("key", toJson name), ("destination", toJson dest),
  ("directory", toJson dir), ("identity", toJson (ident id))]).compress

private def source := reference key "/work" "local" 'a'
private def received := reference ("received-" ++ key) "/dest" ("received:" ++ source)

private def report (ref tag : String) (depSize : Nat := 3) (name := "pkg") : Json :=
  let root := path name
  let dep := path "dep"
  let a : PublicationEvidence.Metadata := ⟨"root-hash", 17, #[dep]⟩
  let b : PublicationEvidence.Metadata := ⟨"dep-hash", depSize, #[]⟩
  let roots := #[Json.mkObj [("path", toJson root), ("narHash", toJson a.narHash),
    ("narSize", toJson a.narSize)]]
  Json.mkObj [("tag", toJson tag), ("reference", toJson ref), ("roots", toJson roots),
    ("closure", Json.mkObj [(root, toJson a), (dep, toJson b)])]

private def order (name : String) (expected : Option String := none) : IO Order := do
  let launch ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"worker", path "pkg.drv", name, expected, some "/nix/store", some "local", some "local"⟩)
  let desc ← IO.ofExcept (Hydra.Completion.ResourceReservation.Binding.encode ⟨launch, #[]⟩)
  return ⟨"receiver", "/dest", ident 'e', ident 'f', "17", "0", "4", "2", "7",
    desc, source, report source "worker"⟩

private def noStage : Publish := fun _ => throw (IO.userError "unexpected publication")

private def rejected (action : IO α) (reason : String) : IO Unit := do
  let .error (.userError actual) ← action.toBaseIO | throw (IO.userError s!"expected {reason}")
  unless actual == reason do throw (IO.userError s!"expected {reason}, got {actual}")

private def issue (o : Order) : Journal.Scope × Issuance.Stored :=
  let offer : Issue.Offer := ⟨4, 7, o.descriptor⟩
  let winner : Issue.Winner := ⟨o.history, o.scope, 17, 0, 2, offer, path "pkg.drv", "out",
    path "pkg", report source "live worker"⟩
  let citation : Issue.Citation := ⟨o.history, o.scope, 17, 0, ["job", "b"], "out",
    path "pkg.drv", none, #[offer]⟩
  let request : Issuance.Request := ⟨o.receiver, o.directory, source, o.history, o.scope,
    ⟨"/managed/example", "demo", "pkg", "first", "1", citation.job, "out"⟩⟩
  let event : Issuance.Stored := ⟨⟨request, citation, toJson "report", o⟩, some winner, some (toJson "launch")⟩
  let q : Publication.Query := ⟨request.selection, 0, citation, event.evidence,
    Publication.handle winner, o.receiver, some winner.path, event.registration?⟩
  (⟨q, o.directory, ⟨path "pkg", "root-hash", 17⟩⟩, event)

private def send (a b : Journal) (scope : Journal.Scope) (event : Issuance.Stored) :
    IO System.FilePath := IO.FS.withTempDir fun dir => do
  let o := event.order
  let cfg := dir / "sender"
  let file := dir / "order"
  let ack := dir / "ack"
  Command.save cfg (⟨"localhost", 7101, 65536, 1000, o.receiver, "/work", some "/push", none⟩ : Command.Sender)
  Command.save file o
  Command.save (file.toString ++ ".issuance") event
  a.reserve scope (← Command.readExact (file.toString ++ ".issuance"))
  b.reserve scope event
  let q := scope.query
  -- A different launch can export precisely the same order and ACK.
  let changed := some (toJson "another launch")
  rejected (b.reserve {scope with query := {q with registration := changed}}
    {event with registration? := changed}) "named publication reservation changed"
  let installed ← IO.mkRef false
  let stages ← IO.mkRef 0
  let peer : Call := fun req => do
    unless req.order == o do throw (IO.userError "wrong order")
    match req.action with
    | .probe =>
      if ← installed.get then return ⟨req, .confirmed (report (received 'b') "first")⟩
      return ⟨req, .need⟩
    | .install =>
      installed.set true
      throw (IO.userError "lost install reply")
    | .observe _ => throw (IO.userError "unexpected Observe")
  rejected (a.retry scope peer fun _ => stages.modify (· + 1)) "lost install reply"
  unless (← stages.get) == 1 && (← b.lookup o.directory scope.artifact q).isNone do
    throw (IO.userError "lost install reply created confirmation")
  -- A real canonical ACK on disk cannot resolve a pending journal entry.
  discard <| Command.runSender cfg file ack false (fun _ => peer) (fun _ => noStage)
  let some localEntry ← Publication.loadAck ack | throw (IO.userError "missing file confirmation")
  unless (← b.lookup o.directory scope.artifact q).isNone do throw (IO.userError "accepted local ACK")
  let sibling := {q with selection := {q.selection with trigger := "other"}}
  rejected (b.reserve {scope with query := sibling}
    ⟨localEntry.issued, some localEntry.winner, localEntry.registration?⟩) "wrong named publication issue"
  let lost : Journal := {b with run := fun sql readOnly => do
    let result ← b.run sql readOnly
    unless readOnly do throw (IO.userError "lost commit reply")
    return result}
  -- Interleave after A read pending and before its later, conflicting insert.
  rejected (a.retry scope (fun req => do
    let .confirmed ← b.retry scope (fun duplicate => do
      rejected (lost.retry scope peer noStage) "lost commit reply"
      return ⟨duplicate, .confirmed (report (received 'b') "second tag")⟩) noStage
      | throw (IO.userError "compatible duplicate did not complete")
    return ⟨req, .confirmed (report (received 'c') "racer")⟩) noStage)
    "named publication reference changed"
  return dir

def main (args : List String) : IO Unit := do
  let [psql] := args | throw (IO.userError "expected psql")
  let connect := fun name => Hydra.Sql.Postgres.transactionOn
    {cmd := psql, env := #[("PGAPPNAME", some name)]}
  let id ← Journal.provision (connect "issuer")
  let a : Journal := ⟨connect "sender", id⟩
  let b : Journal := ⟨connect "replica", id⟩
  let (scope, event) := issue (← order "out")
  let q := scope.query
  let dir ← send a b scope event
  if ← dir.pathExists then throw (IO.userError "sender state survived")
  let c : Journal := ⟨connect "restarted", id⟩
  let .skipped ← c.retry scope (fun _ => throw (IO.userError "retried delivery")) noStage
    | throw (IO.userError "confirmation lost")
  let lookup := c.lookup scope.directory scope.artifact
  let some entry ← lookup q | throw (IO.userError "missing journal confirmation")
  unless entry.first == report (received 'b') "first" do throw (IO.userError "first report replaced")
  rejected ({c with identity := id ++ "!"}.load scope) "wrong named publication history"
  for bad in [{q with registration := none}, {q with evidence := toJson "other"},
      {q with winner := {q.winner with dispatch := {q.winner.dispatch with assignment := 9}}}] do
    rejected (lookup bad) "wrong named publication issue"
  for bad in [{scope with directory := "/other"},
      {scope with artifact := {scope.artifact with narSize := 18}}] do
    rejected (c.retry bad (fun _ => throw (IO.userError "contacted receiver")) noStage)
      "wrong named publication issue"
  for wrong in [{q.selection with trigger := "second"}, {q.selection with invocation := "2"},
      {q.selection with job := ["job.b"]}] do
    unless (← lookup {q with selection := wrong}).isNone do throw (IO.userError "crossed occurrence")
  let visits ← IO.mkRef 0
  let read := Publication.reader lookup fun req => do
    unless req.action == .observe (received 'b') && req.order == event.order do
      throw (IO.userError "wrong receiver observation")
    visits.modify (· + 1)
    match ← visits.get with
    | 1 => return ⟨req, .confirmed (report (received 'b') "fresh")⟩
    | 2 => return ⟨req, .confirmed (report (received 'c') "other reference")⟩
    | _ => return ⟨req, .refused⟩
  unless (← read q) == .observed scope.artifact && (← read q) == .unavailable &&
      (← read q) == .refused && (← visits.get) == 3 do
    throw (IO.userError "historical confirmation substituted for fresh observation")
