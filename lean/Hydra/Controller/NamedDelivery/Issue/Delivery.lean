module

public import Hydra.Controller.NamedDelivery.Command
public import Hydra.Controller.NamedDelivery.Issue
public import Hydra.Protocol.NamedDelivery
import all Hydra.Controller.NamedDelivery.Issue
import all Hydra.Controller.NamedDelivery
import all Hydra.Store.NamedReceipt.Report
import all Hydra.Store.NamedReceipt.Handoff
import all Hydra.Store.NamedReceipt
import Std.Data.TreeMap.Lemmas

/-! Follow one issued selection through a successful delivery. The reported
closure can be checked against the worker observation at issue time even
when that observation carries a different tag from the original receipt. -/

namespace Hydra.Controller.NamedDelivery.Issue

open Lean Store.NamedReceipt

private theorem fields {claim : Claim} {directory ref : String} {json : Json}
    (ok : Receiver.checkReport claim directory json = .ok ref) :
    json.getObjValAs? String "reference" = .ok ref ∧
    ∃ tag, json.getObjValAs? String "tag" = .ok tag ∧
      Handoff.matchesReport claim json ref tag = true := by
  simp only [Receiver.checkReport, Handoff.checkBound, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  grind

variable {job : List String} {output source : String} {c : Citation}
  {w : Winner} {target : Target} {receipt : Json} {o : Order}

/-- The actual delivery report carries the resolved selected path and
complete held closure. Its decoded reference is the one accepted for
the issued order, including any prior pin. This statement concerns
checked evidence. The receiver must establish its own live observation. -/
public theorem delivered_report {expected : Option String} {call : Call} {publish : Publish}
    {s t : ST.Internal.Void IO.RealWorld} {json : Json}
    (issued : assemble job output c w target source receipt = .ok o)
    (done : deliver o expected call publish s = .ok json t) :
    ∃ held ref tag, decode w.retained source = .ok held ∧ held.root.path = w.path ∧
      (c.path = none ∨ c.path = some held.root.path) ∧
      o.checkReport json = .ok ref ∧ (∀ r, expected = some r → r = ref) ∧
      json.getObjValAs? String "reference" = .ok ref ∧
      json.getObjValAs? String "tag" = .ok tag ∧
      Handoff.matchesReport held json ref tag = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, _, _, cited, checked,
    observed, _, _, path, root, rows⟩ := attributed issued
  obtain ⟨session, a, prepared, rfl, _⟩ := Protocol.NamedDelivery.delivered done
  obtain ⟨rfl, _, claim, pinned, _⟩ := confirmed prepared a
  rw [claim] at checked
  cases checked
  obtain ⟨reference, tag, label, wire⟩ := fields a.valid
  have entries := (Std.TreeMap.Equiv.of_forall_constGet?_eq rows).toList_eq
  refine ⟨held, a.reference, tag, observed, by rw [root, path], by rw [root, path]; exact cited,
    ?_, pinned, reference, label, ?_⟩
  · simpa only [Order.checkReport, claim, bind, Except.bind] using a.valid
  · simpa only [Handoff.matchesReport, report, root, entries] using wire

/-- A pending retry of an issued order commits a report matching the
retained closure. The same report permits a later local skip. Persistence
of the callback's input is an independent filesystem obligation. -/
public theorem reconciled_report {call : Call} {publish : Publish} {commit : Json → IO Unit}
    {s t : ST.Internal.Void IO.RealWorld}
    (issued : assemble job output c w target source receipt = .ok o)
    (done : Command.retry o none call publish commit s = .ok .confirmed t) :
    ∃ held json ref tag u, decode w.retained source = .ok held ∧ held.root.path = w.path ∧
      Handoff.matchesReport held json ref tag = true ∧ commit json u = .ok () t ∧
      ∀ later stage write, Command.retry o (some json) later stage write = pure .skipped := by
  obtain ⟨_, report, u, returned, committed⟩ := Command.retry_pending done
  obtain ⟨held, ref, tag, read, path, _, checked, _, _, _, agrees⟩ := delivered_report issued returned
  exact ⟨held, report, ref, tag, u, read, path, agrees, committed,
    fun later stage write => Command.retry_saved o later stage write checked⟩

/-- Rechecking the first report supplies the pin used in recovery.
Even with different callbacks, both successful reports describe the
same held closure under one reference. The tags can differ. -/
public theorem pinned_retry {call call' : Call} {publish publish' : Publish}
    {s t u v : ST.Internal.Void IO.RealWorld} {first later : Json}
    (issued : assemble job output c w target source receipt = .ok o)
    (start : deliver o none call publish s = .ok first t)
    (retry : deliver o (o.checkReport first).toOption call' publish' u = .ok later v) :
    ∃ held ref a b, decode w.retained source = .ok held ∧
      first.getObjValAs? String "reference" = .ok ref ∧
      later.getObjValAs? String "reference" = .ok ref ∧
      Handoff.matchesReport held first ref a = true ∧
      Handoff.matchesReport held later ref b = true := by
  obtain ⟨held, ref, a, read, _, _, saved, _, before, _, old⟩ := delivered_report issued start
  rw [saved] at retry
  obtain ⟨other, next, b, check, _, _, _, pin, after, _, new⟩ := delivered_report issued retry
  have same := pin ref rfl
  rw [read] at check
  cases check
  subst next
  exact ⟨held, ref, a, b, read, before, after, old, new⟩

/-- The assembly check compares job names, but a substituted name on
both sides produces the same order. Preserve the trusted citation. -/
public theorem substitute_job (replacement : List String)
    (issued : assemble job output c w target source receipt = .ok o) :
    assemble replacement output {c with job := replacement} w target source receipt = .ok o := by
  have h := (attributed issued).1
  simpa only [assemble, h, true_and, eq_self] using issued

end Hydra.Controller.NamedDelivery.Issue
