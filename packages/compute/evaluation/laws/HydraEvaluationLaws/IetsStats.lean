module

public import HydraEvaluation.IetsJournal.Reader
import all HydraEvaluation.IetsJournal.Reader
import all HydraNixApi.Iets.Report
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import Std.Data.TreeMap.Raw.Lemmas
import HydraFoundation.Config

/-!
Process-worker statistics retained in Iets journal reports. Discovery and
coverage are interpreted by the existing journal reader. This projection
reads the optional counters independently for scheduling or diagnostics.
-/

namespace Hydra.Evaluator.IetsStats

open Lean

public structure Counters where
  /-- Elapsed time attributed to this attribute by the producer, in milliseconds. -/
  wallMilliseconds : Option Nat
  /-- Bytes allocated in the evaluator's arena and attributed to this attribute. -/
  allocatedBytes : Option Nat
  deriving DecidableEq, Repr

/-- One sample from an already committed report. Repeat reads of the report
refer to the same sample under its journal's authority. -/
public structure Observation (Source : Type) where
  /-- The producer attempt in its retained journal. -/
  attempt : Journal.Attempt
  /-- The input binding the journal associates with this attempt. -/
  source : Source
  /-- The report's position in this attempt. -/
  ordinal : Nat
  /-- The complete attribute path with its segment boundaries. -/
  name : List String
  /-- The available readings supplied by the producer at this position. -/
  counters : Counters
  deriving DecidableEq

private def unsignedField? (stats : Hydra.Config.JsonObj) (key : String) : Option Nat := do
  let raw ← stats.get? key
  let count ← (fromJson? (α := Nat) raw).toOption
  if count < UInt64.size then some count else none

private def counters? (line : String) : Option Counters := do
  let value ← (Json.parse line).toOption
  let stats ← (Hydra.Config.decodeObj value fun obj =>
    Hydra.Config.fieldWith obj "stats" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)).toOption
  let wallMilliseconds := unsignedField? stats "wallMs"
  let allocatedBytes := unsignedField? stats "allocBytes"
  if wallMilliseconds.isNone && allocatedBytes.isNone then
    none
  else
    some ⟨wallMilliseconds, allocatedBytes⟩

/-- Read optional counters from a page returned by the typed Iets journal
reader. Omit reports with no usable counter and preserve the original ordinal
for the others. The producer may charge shared work to the first attribute
that forces it. Elapsed time includes waiting, and arena allocation differs
from physical memory consumption. -/
public def observations {Source Outcome : Type}
    (page : Journal.Page Source (Iets.Report × String) Outcome) : Array (Observation Source) :=
  page.reports.filterMap fun entry => do
    let (report, line) := entry.report
    let counters ← counters? line
    return ⟨page.attempt, page.source, entry.ordinal, report.name, counters⟩

/-- Two valid report JSON objects that differ only in volatile `stats`
telemetry produce identical canonical retained report bytes. -/
public theorem canonicalizeReportJson_ignores_stats
    (a b : Std.TreeMap.Raw String Json compare)
    (hsame : a.erase "stats" = b.erase "stats")
    (ha : (Iets.decodeReport (.obj a)).isOk = true)
    (hb : (Iets.decodeReport (.obj b)).isOk = true) :
    IetsJournal.canonicalizeReportJson (.obj a) =
      IetsJournal.canonicalizeReportJson (.obj b) := by
  unfold IetsJournal.canonicalizeReportJson
  dsimp only
  cases hda : Iets.decodeReport (.obj a) with
  | error _ => rw [hda] at ha; cases ha
  | ok _ =>
    cases hdb : Iets.decodeReport (.obj b) with
    | error _ => rw [hdb] at hb; cases hb
    | ok _ => exact congrArg (fun m => Except.ok (Json.obj m).compress) hsame

private theorem get?_erase_stats (obj : Std.TreeMap.Raw String Json compare) (hwf : obj.WF)
    {k : String} (hk : k ≠ "stats") :
    (obj.erase "stats").get? k = obj.get? k := by
  have hne : compare "stats" k ≠ .eq := fun hc => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp hc).symm
  rw [Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.get?_eq_getElem?,
    Std.TreeMap.Raw.getElem?_erase hwf]
  simp [hne]

private theorem contains_erase_stats (obj : Std.TreeMap.Raw String Json compare) (hwf : obj.WF)
    {k : String} (hk : k ≠ "stats") :
    (obj.erase "stats").contains k = obj.contains k := by
  have hne : compare "stats" k ≠ .eq := fun hc => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp hc).symm
  rw [Std.TreeMap.Raw.contains_erase hwf]
  simp [hne]

private theorem getObjVal?_erase_stats (obj : Std.TreeMap.Raw String Json compare) (hwf : obj.WF)
    {k : String} (hk : k ≠ "stats") :
    (Json.obj (obj.erase "stats")).getObjVal? k = (Json.obj obj).getObjVal? k := by
  unfold Json.getObjVal?
  dsimp only
  rw [get?_erase_stats obj hwf hk]

private theorem getObjValD_erase_stats (obj : Std.TreeMap.Raw String Json compare) (hwf : obj.WF)
    {k : String} (hk : k ≠ "stats") :
    (Json.obj (obj.erase "stats")).getObjValD k = (Json.obj obj).getObjValD k := by
  unfold Json.getObjValD
  rw [getObjVal?_erase_stats obj hwf hk]

private theorem getObjValAs?_erase_stats {α : Type} [FromJson α]
    (obj : Std.TreeMap.Raw String Json compare) (hwf : obj.WF)
    {k : String} (hk : k ≠ "stats") :
    (Json.obj (obj.erase "stats")).getObjValAs? α k = (Json.obj obj).getObjValAs? α k := by
  unfold Json.getObjValAs?
  rw [getObjValD_erase_stats obj hwf hk]

private theorem decodeReport_erase_stats (obj : Std.TreeMap.Raw String Json compare) (hwf : obj.WF) :
    Iets.decodeReport (.obj (obj.erase "stats")) = Iets.decodeReport (.obj obj) := by
  unfold Iets.decodeReport
  have hkind : (obj.erase "stats").get? "kind" = obj.get? "kind" :=
    get?_erase_stats obj hwf (by decide)
  have hdrv : (obj.erase "stats").contains "drvPath" = obj.contains "drvPath" :=
    contains_erase_stats obj hwf (by decide)
  have herr : (obj.erase "stats").contains "error" = obj.contains "error" :=
    contains_erase_stats obj hwf (by decide)
  have hfat : (obj.erase "stats").contains "fatal" = obj.contains "fatal" :=
    contains_erase_stats obj hwf (by decide)
  have hheader : (fromJson? (α := Iets.ReportHeader) (.obj (obj.erase "stats"))) =
      fromJson? (α := Iets.ReportHeader) (.obj obj) := by
    change Iets.instFromJsonReportHeader.fromJson _ = Iets.instFromJsonReportHeader.fromJson _
    simp only [Iets.instFromJsonReportHeader.fromJson, Json.getObjValAs?,
      getObjValD_erase_stats obj hwf (by decide : "attrPath" ≠ "stats")]
  have hjob : (fromJson? (α := Iets.JobRow) (.obj (obj.erase "stats"))) =
      fromJson? (α := Iets.JobRow) (.obj obj) := by
    change Iets.instFromJsonJobRow.fromJson _ = Iets.instFromJsonJobRow.fromJson _
    simp only [Iets.instFromJsonJobRow.fromJson, Json.getObjValAs?,
      getObjValD_erase_stats obj hwf (by decide : "drvPath" ≠ "stats"),
      getObjValD_erase_stats obj hwf (by decide : "outputs" ≠ "stats")]
  have hdiag : (fromJson? (α := Iets.DiagnosticRow) (.obj (obj.erase "stats"))) =
      fromJson? (α := Iets.DiagnosticRow) (.obj obj) := by
    change Iets.instFromJsonDiagnosticRow.fromJson _ = Iets.instFromJsonDiagnosticRow.fromJson _
    simp only [Iets.instFromJsonDiagnosticRow.fromJson, Json.getObjValAs?,
      getObjValD_erase_stats obj hwf (by decide : "error" ≠ "stats"),
      getObjValD_erase_stats obj hwf (by decide : "fatal" ≠ "stats")]
  simp only [Json.getObj?, Bind.bind, Except.bind, Pure.pure, Except.pure,
    hkind, hdrv, herr, hfat, hheader, hjob, hdiag]

/-- If `canonicalizeReportJson` succeeds on a well-formed JSON object `value`,
decoding the canonical bytes recovers the exact same `Iets.Report` as decoding `value`. -/
public theorem decodeReport_canonicalizeReportJson
    (obj : Std.TreeMap.Raw String Json compare) (hwf : obj.WF) (canonical : String)
    (hcanon : IetsJournal.canonicalizeReportJson (.obj obj) = .ok canonical)
    (hparse : Json.parse canonical = .ok (Json.obj (obj.erase "stats"))) :
    ∃ r, Iets.decodeReport (.obj obj) = .ok r ∧
      (IetsJournal.decodeReport canonical.toUTF8).map Prod.fst = .ok r := by
  unfold IetsJournal.canonicalizeReportJson at hcanon
  dsimp only at hcanon
  cases hdec : Iets.decodeReport (.obj obj) with
  | error _ => simp [hdec] at hcanon
  | ok r =>
    refine ⟨r, rfl, ?_⟩
    have hutf8 : String.fromUTF8? canonical.toUTF8 = some canonical := by
      simp [String.fromUTF8?, canonical.isValidUTF8]
    unfold IetsJournal.decodeReport
    simp only [hutf8, Iets.parseLine, hparse, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Except.map, decodeReport_erase_stats obj hwf, hdec]

end Hydra.Evaluator.IetsStats
