import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
import HydraFoundation.Hex
import HydraQueuePostgres.Enrollment
import HydraQueueNix.NamedPlacement.Offer
import HydraEvaluation.IetsJournal.Reader
import HydraQueuePostgresLaws.Enrollment

open Hydra.Controller Hydra.Completion Hydra.Evaluator
open NamedEvaluationMaterialization Checkpoint SuccessorSelection RemoteEvaluationWork

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def work (number : UInt64) (journal : Char) (token : UInt8)
    (source := "release.nix") : IO Descriptor := do
  let profile : Profiles.Profile := {key := "consumer", source}
  IO.ofExcept (Descriptor.create ⟨7, number⟩ (JournalAuthority.marker ++ String.ofList (List.replicate 64 journal))
    profile.key (profile.binding "iets") ⟨Array.replicate 32 token⟩ true)

private def call (w : Descriptor) (op : UInt64) (expected : Option Nat) (units := 1) : IO GrantCall := do
  let body ← IO.ofExcept (ResourceReservation.Binding.encode ⟨w.encode, #[⟨"cpu", units⟩]⟩)
  return ⟨⟨7, 0⟩, op, ⟨4, expected, body⟩⟩

private def line (s : String) := IO.ofExcept (IetsJournal.decodeReport s.toUTF8)

def main : IO Unit := do
  let old ← work 0 'a' 1
  let next ← work 1 'b' 2
  let original : Grant := ⟨← call old 3 none, 0, old.authority⟩
  let replacement ← call next 11 (some 0)
  let rule : Rule := {
    authority := old.authority, profile := old.profile, name := ["a.b"], output := "out"
    originStore := "local", placements := #[{
      id := "one", worker := "builder", operation := 81, claimant := 19, profile := "ci",
      targetStore := "local", demand := #[⟨"cpu", 1⟩] }] }
  let diagnostic ← line r#"{"attrPath":["prior"],"fatal":false,"error":"duplicate"}"#
  let answer ← line r#"{"attrPath":["a.b"],"drvPath":"/nix/store/early.drv","outputs":{"out":null}}"#
  let retained : Page := ⟨old.attempt, old.source, 0, #[⟨0, diagnostic⟩, ⟨1, diagnostic⟩], none⟩
  let compared := {retained with attempt := next.attempt, source := next.source}
  let suffix : Page := ⟨next.attempt, next.source, 2, #[⟨2, answer⟩], none⟩
  let submit := propose IetsJournal.decodeReport (NamedPlacement.encodeOffer #[⟨"cpu", 2⟩]) "scope".toUTF8
  let make := submit rule original replacement
  let result ← IO.ofExcept (make retained compared suffix)
  let item := result.registered
  check (item.origin.attempt == old.attempt && result.producer.origin.attempt == next.attempt &&
    item.origin.name == ["a.b"] && item.origin.selection == "out" && item.ordinal == 2 &&
    item.evidence == result.producer.evidence) "incorrect parent rekey"
  let some text := String.fromUTF8? item.evidence | throw (IO.userError "invalid evidence")
  let evidence ← IO.ofExcept (Lean.Json.parse text)
  let reference ← IO.ofExcept (evidence.getObjVal? "headlessReport")
  for (field, value) in [("authority", next.authority), ("binding", Hydra.Hex.encode next.source),
      ("invocation", "7"), ("attempt", "1"), ("assignment", "1"),
      ("operation", "11"), ("ordinal", "2")] do
    check ((← IO.ofExcept (reference.getObjValAs? String field)) == value) s!"changed citation {field}"
  let raw ← IO.ofExcept (evidence.getObjVal? "firstEvaluation")
  check (raw == Lean.toJson (replacement.request.claimant, replacement.request.descriptor, answer.2))
    "lost raw successor evidence"
  -- Run the admission decoder on the exact successor evidence. The producer
  -- is attempt one even though the retained registration is attempt zero.
  let offered := fun (json : Lean.Json) => do
    let entry := DurableQueue.PostgresEnrollment.Entry.realization
      {item with evidence := json.compress.toUTF8}
    return (← entry.offers #[⟨"cpu", 2⟩]).size
  check ((← offered evidence) == 1) "lost successor offer"
  for (field, value) in [("invocation", "8"), ("invocation", "07"), ("attempt", "0"),
      ("authority", old.authority), ("binding", Hydra.Hex.encode old.source)] do
    let changed := reference.setObjVal! field (Lean.toJson value)
    check ((← offered (evidence.setObjVal! "headlessReport" changed)) == 0)
      s!"accepted crossed producer {field}"
  let prior := Lean.toJson (replacement.request.claimant, original.call.request.descriptor, answer.2)
  check ((← offered (evidence.setObjVal! "firstEvaluation" prior)) == 0) "accepted predecessor work"
  let placements ← IO.ofExcept (evidence.getObjVal? "placements")
  let legacy := Lean.Json.mkObj [("placements", placements)]
  let standalone := legacy.setObjVal! "headlessReport"
    (reference.setObjVal! "invocation" (Lean.toJson "57"))
  check ((← offered legacy) == 1 && (← offered standalone) == 1)
    "forced the parent registration to identify an independent producer"
  check ((← offered (legacy.setObjVal! "firstEvaluation" raw)) == 0 &&
    (← offered (standalone.setObjVal! "managedEvaluation" (← IO.ofExcept
      (evidence.getObjVal? "managedEvaluation")))) == 0)
    "accepted incomplete evaluator evidence"
  let priorGrant ← IO.ofExcept (evidence.getObjVal? "predecessorEvaluation")
  let managed ← IO.ofExcept (evidence.getObjVal? "managedEvaluation")
  check (priorGrant == Lean.toJson (original.call.operation, original.call.request.claimant,
    original.call.request.descriptor) && managed == Lean.toJson (Hydra.Hex.encode "scope".toUTF8,
      original.call.key.request, original.call.key.generation)) "misattributed predecessor or managed scope"
  let reject := fun (attempt : Except String Proposal) => check (!attempt.isOk) "accepted a crossed proposal"
  reject (submit rule {original with call.key.request := 8} replacement retained compared suffix)
  reject (submit rule original {replacement with request.claimant := 9} retained compared suffix)
  reject (submit rule original (← call next 11 (some 0) 2) retained compared suffix)
  let changed ← work 1 'b' 2 "other.nix"
  reject (submit rule original (← call changed 11 (some 0)) retained
    {compared with source := changed.source} {suffix with source := changed.source})
  reject (submit {rule with name := ["a","b"]} original replacement retained compared suffix)
  reject (submit {rule with output := "dev"} original replacement retained compared suffix)
  reject (make retained compared {suffix with attempt := old.attempt})
  reject (make retained compared {suffix with source := old.source})
  reject (make retained compared {suffix with reports := #[⟨3, answer⟩]})
  reject (make retained compared {suffix with reports := #[⟨2, (answer.1, diagnostic.2)⟩]})
  let spaced ← line (" " ++ diagnostic.2)
  reject (make retained {compared with reports := #[⟨0, spaced⟩, ⟨1, diagnostic⟩]} suffix)
  let prior ← line r#"{"attrPath":["a.b"],"fatal":false,"error":"prior"}"#
  let crossed := #[Journal.ReportAt.mk 0 prior, ⟨1, diagnostic⟩]
  reject (make {retained with reports := crossed} {compared with reports := crossed} suffix)
  let failure := some (Journal.Terminal.mk 3 (IetsJournal.TerminalOutcome.commandFailed 1 "failed"))
  reject (make retained {compared with terminal := failure} suffix)
  reject (make retained compared {suffix with terminal := failure})
  let done := {suffix with terminal := some ⟨3, .completed⟩}
  reject (make retained {compared with terminal := some ⟨4, .completed⟩} done)
  let sealed ← IO.ofExcept (make retained {compared with terminal := done.terminal} done)
  check (decide (sealed.registered = item)) "terminal observation rewrote the citation"
  let spacedAnswer ← line (" " ++ answer.2)
  let changedLine ← IO.ofExcept (make retained compared {suffix with reports := #[⟨2, spacedAnswer⟩]})
  let other ← work 2 'c' 3
  let second ← IO.ofExcept (submit rule original (← call other 12 (some 0)) retained
    {compared with attempt := other.attempt, source := other.source}
    {suffix with attempt := other.attempt, source := other.source})
  for different in [changedLine, second] do
    check (decide (different.registered.origin = item.origin) && different.registered.evidence != item.evidence)
      "changed successor or raw line aliased an exact retry"
  IO.println "Successor citations retained producer identity under one parent registration origin"
