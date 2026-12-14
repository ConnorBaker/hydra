module

public import HydraEvaluationLaws.Grpc.ReportRanges.Refinement
public import HydraAuthority.AuthorityPromotion
import all HydraEvaluationLaws.Grpc.ReportRanges.Refinement

/-! One authority and attempt have a logical prefix consisting of the
source followed by the retained report bytes in ordinal order. This is
a projection of the journal, independent of terminal metadata. Appending
reports extends the prefix and sealing leaves it unchanged.

Each range needs a compatible applied snapshot of this lineage.
The SQL adapter still has to justify this interpretation of its joined
rows, byte offsets and BLOB slicing. Neither an authority echo nor a
successful range check establishes that correspondence. -/

namespace Hydra.Evaluator.Grpc.ReportRanges.History

open Journal (Page ReportChunk Terminal)
open Hydra.AuthorityPromotion (State)

/-- Successful payload projection at one journal snapshot. Framing,
metadata budgets and failures remain with the provider. -/
public def readChunk (r : Request) (source : ByteArray) (rows : List ByteArray)
    (terminal : Option (Terminal ByteArray)) (offset : Nat) :
    Option (ReportChunk ByteArray ByteArray) := do
  let report ← rows[r.ordinal]?
  if offset ≤ report.size then
    some ⟨r.attempt, r.ordinal, offset, report.size, source, terminal,
      report.extract offset (offset + r.limit)⟩
  else none

/-- The chunk has a reference explanation at some applied snapshot of
the requested attempt. Different ranges may have different witnesses,
epochs and terminal observations. This existential evidence does not
identify the actual serving route or authenticate its authority echo. -/
@[expose] public def Served (start : State ByteArray) (r : Request) (f : Fragment) : Prop :=
  ∃ finish epoch source rows terminal offset,
    Relation.ReflTransGen State.Step start finish ∧
    finish.CanServe epoch (source :: rows) ∧
    readChunk r source rows terminal offset = some f.chunk

variable {start : State ByteArray} {r : Request} {source report : ByteArray}
  {rows : List ByteArray}

/-- Protection through this ordinal suffices to discharge the common
source and payload obligation for any later successful range. -/
public theorem served_supplies (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report) {f : Fragment} (served : Served start r f) :
    Supplies r source report f := by
  obtain ⟨finish, epoch, actual, reports, marker, offset, steps, applied, read⟩ := served
  obtain ⟨more, eq⟩ := covered.trans (State.served_prefix_of_steps steps applied)
  rw [List.cons_append] at eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp stored
  unfold readChunk at read
  rw [List.getElem?_append_left inside, stored] at read
  simp at read
  intro _ _ _
  rw [← read.2]
  exact ⟨rfl, rfl, rfl⟩

/-- A completed pull, including one across promotion or a change from
open to sealed, returns the exact protected report. Only the marker's
ordinal bound is claimed here. -/
public theorem protected_page (covered : source :: rows <+: start.protectedLog)
    (stored : rows[r.ordinal]? = some report)
    {fs : List Fragment} {s : Session r} {page : Page ByteArray ByteArray ByteArray}
    (trace : Trace r fs s) (served : ∀ f ∈ fs, Served start r f) (done : s.finish = some page) :
    ∃ terminal, page = ⟨r.attempt, source, r.ordinal, #[⟨r.ordinal, report⟩], terminal⟩ ∧
      ∀ marker, terminal = some marker → r.ordinal < marker.reportCount :=
  trace.exact_page (fun f mem => served_supplies covered stored (served f mem)) done

end Hydra.Evaluator.Grpc.ReportRanges.History
