module

public import HydraCompletionSQLite.ManagedRetention
import all HydraCompletionSQLite.ManagedRetention
public import HydraFoundationProof.WP
public import HydraCompletionSqlLaws.Codec

/-! Re-export shim and roster-reopening proof after relocating the runtime
SQLite retention engine to `HydraCompletionSQLite.ManagedRetention`. -/

namespace Hydra.Completion.SQLiteManagedRetention.ReleasePlan

open ManagedRetention Hydra.WP Std.WP

local notation "Member" => Authority UInt64 UInt64 String ByteArray

/-- Exact sequence of successful recovery calls, with no omitted or
extra authorities, before any retirement. -/
public def Reopened (sqlite : System.FilePath) (locate : Identity → Option System.FilePath) :
    List Identity → List Member → World → World → Prop
  | [], [], s, t => s = t
  | id :: ids, member :: rest, s, t => ∃ path mid, locate id = some path ∧
      reopenStore sqlite path id s = .ok member mid ∧ Reopened sqlite locate ids rest mid t
  | _, _, _, _ => False

variable {sqlite : System.FilePath} {locate : Identity → Option System.FilePath} {s t : World}

section
set_option experimental.vcgen true

private theorem reopened {ids : List Identity} {members : List Member}
    (done : reopenMembers sqlite locate ids s = .ok members t) :
    Reopened sqlite locate ids members s t := by
  induction ids generalizing members s with
  | nil => rw [reopenMembers] at done; obtain ⟨rfl, rfl⟩ := EIO.pure_ok done; rfl
  | cons id ids ih =>
    rw [reopenMembers] at done
    cases found : locate id <;> rw [found] at done
    · exact (EIO.throw_ok_absurd done).elim
    · apply Triple.of_ok done; vcgen; subst_vars; exact ⟨_, _, found, ‹_›, ih ‹_›⟩

private theorem Reopened.execute {ids : List Identity} {members : List Member}
    (checked : Reopened sqlite locate ids members s t) :
    reopenMembers sqlite locate ids s = .ok members t := by
  induction ids generalizing members s with
  | nil =>
    rcases members with _ | _
    · cases checked; exact EIO.pure_eq [] _
    · contradiction
  | cons id ids ih =>
    rcases members with _ | ⟨member, rest⟩
    · contradiction
    · obtain ⟨path, mid, found, opened, next⟩ := checked
      simp only [reopenMembers, found, EIO.bind_of_ok _ opened, EIO.bind_of_ok _ (ih next), EIO.pure_eq]

/-- Once every member has reopened, even an error from coordinated
reclamation is returned with its exact final state. -/
public theorem reclaim_after_reopen {plan : ReleasePlan} {first : Member} {others : List Member}
    (checked : Reopened sqlite locate (plan.first :: plan.others) (first :: others) s t)
    (backend : Releaser UInt64 ByteArray) :
    plan.reclaim sqlite locate backend s =
      reclaimTogether first others backend plan.owner plan.reference t := by
  unfold reclaim; rw [EIO.bind_of_ok _ checked.execute]

end

end Hydra.Completion.SQLiteManagedRetention.ReleasePlan
