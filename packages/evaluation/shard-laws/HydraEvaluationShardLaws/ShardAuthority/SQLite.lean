module

public import HydraEvaluationShardLaws.ShardAuthority.Recovery
public import HydraEvaluationShardSQLite.Delegation
import all HydraEvaluationShardLaws.ShardAuthority.Recovery
import all HydraExecutionLaws.ShardReportIdentity
import Std.Data.HashSet.Lemmas
import all HydraEvaluationShardSQLite.Registry
import all HydraEvaluationShardSQLite.Delegation
import all HydraEvaluationShards.ShardAuthority.Registry
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

/-! Relate the installed dynamic SQLite root and a successful joint
checkpoint read to the typed interpretation. The actual database and
storage history remain provider obligations. -/

namespace Hydra.Controller.ShardAuthority.SQLite

open Delegation.Joint
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {exe db : System.FilePath} {pin : Ledger.Roster} {s t u v : Token}

/-- Even an exact retry through the installed port must name an eligible
worker on this parent and this particular obligation. -/
public theorem roster_claim {verify : CheckSettlement} {report : Option CheckReport}
    {eligible : Option CheckClaim} {port : Registry} {parent operation id worker : String}
    {epoch : Nat} {answer : Result}
    (opened : openRegistry exe db verify report eligible (some pin) s = .ok port t)
    (called : port.submit parent operation (.claim id epoch worker) u = .ok answer v) :
    pin.parent.id = parent ∧ (id, worker) ∈ pin.members := by
  unfold openRegistry at opened
  obtain ⟨path, _, _, built⟩ := EST.bind_ok.mp opened
  cases built
  change apply exe path verify eligible parent operation (.claim id epoch worker) (some pin) u =
    .ok answer v at called
  unfold apply at called
  dsimp only at called
  by_contra invalid
  have denied : ¬ (pin.parent.id == parent && pin.admits (.claim id epoch worker)) = true := by
    simpa [Ledger.Roster.admits] using invalid
  simp only [denied] at called
  cases called

/-- The successful decoder checks even the worker identities hidden by
later reassignment. This much requires no premise about storage order. -/
public theorem read_permitted {view : Checkpoint}
    (heard : readCheckpoint exe db pin s = .ok view t) :
    view.permitted pin = true := by
  unfold readCheckpoint at heard
  obtain ⟨decoded, _, _, ok⟩ := EST.bind_ok.mp heard
  split at ok
  · cases ok
    assumption
  · cases ok

/-- Carry a concrete decoded checkpoint across promotion. The order and
per-entry comparisons are explicit provider premises. In particular the
new writer cannot substitute a roster-matching fork of a protected root. -/
public theorem read_recovery {earlier later : Checkpoint} {policy : String} {c : Delegation.Config}
    {initial final : Hydra.AuthorityPromotion.State Ledger.Committed} {epoch : Nat}
    {otherExe otherDb : System.FilePath}
    (bound : Bound policy pin c)
    (original : readCheckpoint exe db pin s = .ok earlier t)
    (covered : earlier.history.toList <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (returned : readCheckpoint otherExe otherDb pin u = .ok later v)
    (served : final.CanServe epoch later.history.toList)
    (checked : Checked pin c later.history.toList) :
    earlier.permitted pin = true ∧ later.permitted pin = true ∧
    earlier.history.toList <+: later.history.toList ∧
    Delegation.Progress c (restore c earlier.history.toList) (restore c later.history.toList) ∧
    (restore c later.history.toList).1.accounted c.policy.denote = c.policy.denote c.parent.root.scope ∧
    (restore c later.history.toList).2.Valid :=
  ⟨read_permitted original, read_permitted returned, protected_recovery bound covered steps served checked⟩

private theorem distinct_before {seen : Std.HashSet ReceiptKey} {before after : List Ledger.Committed}
    {row : Ledger.Committed} (valid : distinctKeys seen (before ++ row :: after) = true) :
    receiptKey row ∉ seen ∧ ∀ prior ∈ before, receiptKey row ≠ receiptKey prior := by
  induction before generalizing seen with
  | nil =>
    simp only [List.nil_append, distinctKeys] at valid
    split at valid
    · contradiction
    · simp_all
  | cons prior rest ih =>
    simp only [List.cons_append, distinctKeys] at valid
    split at valid
    · contradiction
    obtain ⟨absent, earlier⟩ := ih valid
    simp only [Std.HashSet.mem_insert, beq_iff_eq, not_or] at absent
    exact ⟨absent.2, fun x mem => by
      rcases List.mem_cons.mp mem with rfl | later
      · exact Ne.symm absent.1
      · exact earlier x later⟩

/-- A returned checkpoint supplies operation and physical receipt freshness
at every prefix of its decoded order. The provider still compares effects
and settlement policy at that prefix. A refusal needs no positive check. -/
public theorem read_checked {view : Checkpoint} {c : Delegation.Config}
    (heard : readCheckpoint exe db pin s = .ok view t)
    (commands : ∀ before op cmd reply after,
      view.history.toList = before ++ Ledger.Committed.command op cmd reply :: after →
      reply ≠ .refused → ScopeCheck c cmd ∧
        ((restore c before).1.perform c.policy op (action cmd)).1 = .recorded (result reply))
    (reports : ∀ before submitted first after,
      view.history.toList = before ++ Ledger.Committed.report submitted first :: after →
      (c.perform (restore c before) submitted).1 = .accepted (ReportRefinement.cite first)) :
    Checked pin c view.history.toList := by
  have permitted := read_permitted heard
  simp only [Checkpoint.permitted, Bool.and_eq_true_iff] at permitted
  obtain ⟨⟨_, unique⟩, rows⟩ := permitted
  intro before row after order
  rw [order] at unique
  have fresh := (distinct_before unique).2
  have member : row ∈ view.history := Array.mem_toList_iff.mp (order ▸ by simp)
  have allowed := (Array.all_eq_true_iff_forall_mem.mp rows) row member
  cases row with
  | command op cmd reply =>
    refine ⟨command_unused ?_, allowed, commands _ _ _ _ _ order⟩
    intro prior answer mem
    exact fresh _ mem rfl
  | report submitted first =>
    refine ⟨report_unused ?_, reports _ _ _ _ order⟩
    intro other answer mem same
    apply fresh _ mem
    simpa [receiptKey, ReportRefinement.cite, Hydra.Evaluation.ShardReportIdentity.Report.address, and_assoc] using same

end Hydra.Controller.ShardAuthority.SQLite
