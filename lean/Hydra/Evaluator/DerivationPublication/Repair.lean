module

public import Hydra.Evaluator.DerivationPublication
public import Hydra.Evaluator.Profiles
public import Hydra.Evaluator.JournalAuthority
import Hydra.Completion.Sql

/-!
An operator may repeat a missed export from a retained positive report. Authority
comes from opening the protected journal. The citation identifies a record,
without conferring a grant or certifying controller acceptance of that record.
The operator must preserve the mapping from the profile to its evaluation store
and provision the current cache policy. The journal does not record that policy.
-/

namespace Hydra.Evaluator.DerivationPublication.Repair

open Lean Journal Hydra.Completion

/-- Producer fields of a headless report citation. Scheduler operation,
assignment and route are outside the producer's authority. -/
public structure Fields where
  /-- Journal identity carried in the citation. -/
  authority : String
  /-- Invocation and producer attempt. -/
  attempt : Attempt
  /-- Zero-based report position. -/
  ordinal : Nat
  /-- Exact descriptor with source and launch inputs. -/
  profileBinding : ByteArray
  /-- Producer token carried in the source binding. -/
  operation : { token : ByteArray // Profiles.validOperation token }
  /-- Literal attribute components. -/
  name : List String
  /-- Selected output name. -/
  output : String
  /-- Derivation and complete ordered output declaration. -/
  job : Iets.Job

private structure Wire where
  authority : String
  invocation : String
  attempt : String
  ordinal : String
  binding : String
  name : List String
  output : String
  derivation : String
  outputs : Array (String × Option String)
  deriving FromJson, ToJson

private def decimal (text : String) : Except String Nat := do
  let some n := text.toNat? | throw "expected a decimal identifier"
  unless toString n == text do throw "expected a canonical decimal identifier"
  return n

private def identifier (text : String) : Except String UInt64 := do
  let n ← decimal text
  unless n < UInt64.size do throw "producer identifier out of range"
  return n.toUInt64

private def decodeFields (json : Json) : Except String Fields := do
  let wire : Wire ← fromJson? json
  unless toJson wire == json do throw "unexpected publication citation fields"
  let some binding := Sql.decodeBlob wire.binding | throw "invalid publication binding"
  unless Sql.encodeBlob binding == wire.binding do throw "noncanonical publication binding"
  let offset := (Profiles.journalBinding ByteArray.empty (some ByteArray.empty)).size
  let token := binding.extract offset (offset + 32)
  let profileBinding := binding.extract (offset + 32) binding.size
  if h : Profiles.validOperation token then
    let decoded : Fields := {
      authority := wire.authority
      attempt := ⟨← identifier wire.invocation, ← identifier wire.attempt⟩
      ordinal := ← decimal wire.ordinal
      profileBinding, operation := ⟨token, h⟩
      name := wire.name, output := wire.output
      job := ⟨wire.derivation, wire.outputs⟩ }
    unless Profiles.journalBinding profileBinding (some token) == binding do
      throw "expected an attributed publication binding"
    return decoded
  else throw "missing publication operation"

/-- These fields passed ingress validation for this journal. -/
public def Valid (id : JournalAuthority.Id) (data : Fields) : Prop :=
  data.authority = id.val ∧ ∃ json, decodeFields json = .ok data

/-- The same decoded fields cannot supply evidence for distinct authorities.
Two independent journals may still contain identical report bytes. -/
public theorem Valid.authority_unique {left right : JournalAuthority.Id} {data : Fields}
    (first : Valid left data) (second : Valid right data) : left = right :=
  Subtype.ext (first.1.symm.trans second.1)

/-- A headless report citation checked for one journal. -/
public structure Citation (id : JournalAuthority.Id) where
  private mk ::
  /-- The producer fields named by the operator. -/
  data : Fields
  /-- The exact fields passed validation under this journal identity. -/
  valid : Valid id data

/-- Decode exactly the producer fields. Reject route overrides and lossy aliases. -/
public def Citation.decode (id : JournalAuthority.Id) (json : Json) : Except String (Citation id) :=
  match h : decodeFields json with
  | .error message => .error message
  | .ok data =>
    if same : data.authority = id.val then .ok ⟨data, same, json, h⟩
    else .error "publication journal authority mismatch"

/-- Invocation and producer attempt selected by this citation. -/
public def Citation.attempt {id : JournalAuthority.Id} (citation : Citation id) : Attempt :=
  citation.data.attempt

/-- Zero-based report position selected by this citation. -/
public def Citation.ordinal {id : JournalAuthority.Id} (citation : Citation id) : Nat :=
  citation.data.ordinal

/-- The only acceptable source for the cited row. -/
public def Citation.binding {id : JournalAuthority.Id} (citation : Citation id) : ByteArray :=
  Profiles.journalBinding citation.data.profileBinding (some citation.data.operation.val)

/-- Check a decoded page against its citation. A seal is optional, but a
visible seal must include this ordinal. This comparison alone does not
authenticate the page or grant permission to publish. -/
public def Citation.checkPage {id : JournalAuthority.Id} (citation : Citation id)
    (page : Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome) :
    Except String Iets.Report := do
  unless page.attempt == citation.attempt && page.start == citation.ordinal &&
      page.source == citation.binding && page.terminal.all (citation.ordinal < ·.reportCount) do
    throw "publication page disagrees with citation"
  let #[entry] := page.reports | throw "expected exactly one publication report"
  let (report, _) := entry.report
  let .ok job := report.result | throw "cannot publish a diagnostic"
  unless entry.ordinal == citation.ordinal && report.name == citation.data.name && job == citation.data.job do
    throw "publication report disagrees with citation"
  return report

/-- Read only the cited row from its own protected journal. Require the full
attributed binding at the same snapshot as the report. -/
public def read {id : JournalAuthority.Id} (config : Config) (executable : String) (profile : Profiles.Profile)
    (reader : JournalAuthority.Reader id) (citation : Citation id) : IO Iets.Report := do
  unless profile.key == config.profile && Profiles.validKey profile.key do
    throw (IO.userError "expected the configured managed publication profile")
  discard <| IO.ofExcept (profile.managedProvider executable)
  unless config.selections.any (fun s => s.name == citation.data.name && s.output == citation.data.output) do
    throw (IO.userError "citation outside publication selections")
  unless citation.data.profileBinding == profile.binding executable do
    throw (IO.userError "publication profile binding mismatch")
  let .page page ← (IetsJournal.reader reader.reader).readPage citation.attempt citation.ordinal 1
    | throw (IO.userError "cited publication report unavailable")
  IO.ofExcept (citation.checkPage page)

/-- Repeat only the cache effect. Even on a warm cache, verify the current
closure against the operator's origin. No journal writer or start capability
is needed. Failure leaves the cache effect unconfirmed and can be retried. -/
public def run {id : JournalAuthority.Id} (config : Config) (executable : String) (profile : Profiles.Profile)
    (reader : JournalAuthority.Reader id) (citation : Citation id) : IO Unit := do
  let report ← read config executable profile reader citation
  let .verified ← publish config report | throw (IO.userError "publication skipped")

/-- Recover a citation from a committed report at startup. The current
operator authorizes all matching positive reports, including previously
published ones. A fresh read in `run` must still match the complete citation
before repeating the original cache effect. The selected output identifies
the citation. Publication checks every configured output of this name. -/
public def republish {id : JournalAuthority.Id} (config : Config) (executable : String)
    (profile : Profiles.Profile) (reader : JournalAuthority.Reader id)
    (attempt : Attempt) (ordinal : Nat) : IO Result := do
  let .page page ← (IetsJournal.reader reader.reader).readPage attempt ordinal 1
    | throw (IO.userError "publication report unavailable")
  let #[entry] := page.reports | throw (IO.userError "expected one committed publication report")
  unless page.attempt == attempt && page.start == ordinal && entry.ordinal == ordinal do
    throw (IO.userError "unexpected publication coordinates")
  let (report, _) := entry.report
  let .ok job := report.result | return .skipped
  let some selected := config.selections.find? (·.name == report.name) | return .skipped
  let offset := (Profiles.journalBinding ByteArray.empty (some ByteArray.empty)).size
  let token := page.source.extract offset (offset + 32)
  unless Profiles.validOperation token &&
      page.source == Profiles.journalBinding (profile.binding executable) (some token) do
    return .skipped
  let wire : Wire := {
    authority := id.val, invocation := toString attempt.invocation, attempt := toString attempt.number
    ordinal := toString ordinal, binding := Sql.encodeBlob page.source
    name := report.name, output := selected.output, derivation := job.drvPath, outputs := job.outputs }
  let citation ← IO.ofExcept (Citation.decode id (toJson wire))
  run config executable profile reader citation
  return .verified

/-- Local operator command for an already authenticated journal reader. -/
public def runFile {id : JournalAuthority.Id} (config : Config) (executable : String) (profile : Profiles.Profile)
    (reader : JournalAuthority.Reader id) (file : System.FilePath) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let citation ← IO.ofExcept (Citation.decode id json)
  run config executable profile reader citation
  let attempt := citation.attempt
  IO.println s!"verified derivation publication for {attempt.invocation}/{attempt.number} report {citation.ordinal}"

end Hydra.Evaluator.DerivationPublication.Repair
