module

public import HydraQueue.DurableQueue.Cursor
public import HydraQueue.DurableQueue.HeldRound
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.Capacity.Placements
public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.DurableQueue.Capacity.Observation
public import HydraAuthority.GrantProposal
public import HydraCompletionApi.Reserved
public import HydraAdmission.LiveAdmission
public import HydraAdmissionLaws.LiveAdmission
public import HydraPlacementLaws.Planning.Binding
import all HydraAdmission.LiveAdmission
public import HydraFoundationProof.WP
public import Lean.Data.Json
import all HydraQueue.DurableQueue.Cursor
import all HydraQueue.DurableQueue.HeldRound
import all HydraQueue.DurableQueue.RegistrationBinding
import all HydraQueue.DurableQueue.RegistrationPage
import all HydraQueue.DurableQueue.RegistrationAdmission
import all HydraQueue.DurableQueue.EnrollmentPlacements
import all HydraQueue.DurableQueue.RealizationEnrollment

/-! ### Membership of an exact live selection -/

namespace Hydra.Controller.LiveAdmission

open Hydra.WP Std.WP
open scoped Hydra.WP
open Hydra.Completion (ReservedStore)
open Hydra.GrantProposal (Call)
open Hydra.Controller.GrantProposalJournal (Journal)
variable {Op User Job Decision Read : Type}
set_option experimental.vcgen true

-- Attachments survive both the pure route filter and the optional effectful
-- eligibility filter. The same predicate is preserved by each map and push.
private theorem capture {journal : Journal Op User Job}
    {authority : ReservedStore Op User Job Decision Read}
    {inventory : Inventory Op User Job} {capacity available eligible ready offers s t}
    (P : Call Op User Job → Prop)
    (present : ∀ row ∈ inventory.work, ∀ p ∈ row.placements, P (p.firstCall row.key))
    (ok : observeOffersUsing journal authority capacity inventory available eligible ready s = .ok offers t) :
    ∃ resources requests, Planning.Offers.capture inventory.id resources requests = .ok offers ∧
      ∀ row ∈ requests, ∀ offer ∈ row.alternatives, P offer.call := by
  let accepted (rows : Array (Planning.OfferedRequest Op User Job)) :=
    ∀ r ∈ rows, ∀ o ∈ r.alternatives, P o.call
  apply Triple.of_ok ok
  unfold observeOffersUsing
  vcgen invariants
    · fun _ _ rows _ => accepted rows
    · fun _ _ xs _ => ∀ p ∈ xs, P p.call
    · fun _ _ xs _ => ∀ p ∈ xs, P p.call
    · fun _ _ xs _ => ∀ p ∈ xs, P p.call
    · fun _ _ xs _ => ∀ p ∈ xs, P p.call
  case vc2 => subst_vars; exact ⟨_, _, by assumption, ‹accepted _›⟩
  all_goals try solve | exfalso; exact Array.not_mem_empty _ (by assumption)
  case vc1 => intro _ mem; exact (Array.not_mem_empty _ mem).elim
  case vc4 | vc7 | vc10 | vc13 =>
    intro row mem p hp
    rcases Array.mem_push.mp mem with old | rfl
    · exact (by assumption : accepted _) row old p hp
    · exact ‹∀ a ∈ _, P a.call› _ hp
  all_goals
    rename_i offer mem
    rcases Array.mem_push.mp mem with old | rfl
    · exact ‹∀ p ∈ _, P p.call› _ old
    · exact present _ (Subtype.property _) _ (Subtype.property _)

/-- A selected call, including a replacement chosen by a planning comparison,
is the exact first call of some original placement, not just an equal key.
This is not a statement about recovered preparations or current permission. -/
public theorem Inventory.batch_enrolled {frame : Inventory Op User Job}
    {journal : Journal Op User Job} {authority : ReservedStore Op User Job Decision Read}
    {capacity planner watch refine eligible routes batch available s calls t}
    (ran : frame.batch journal authority capacity planner watch refine eligible routes batch available s = .ok calls t)
    {call : Call Op User Job} (mem : call ∈ calls) :
    ∃ row ∈ frame.work, ∃ p ∈ row.placements, p.firstCall row.key = call := by
  apply Triple.of_ok ran
  unfold Inventory.batch
  vcgen
  · subst_vars; exact (Array.not_mem_empty _ mem).elim
  · rename_i after observed _ _ picked _ _ _ _
    subst_vars
    obtain ⟨_, _, captured, inherited⟩ := capture (inventory := { frame with id := id })
      (fun c => ∃ row ∈ frame.work, ∃ p ∈ row.placements, p.firstCall row.key = c)
      (fun row h p hp => ⟨row, h, p, hp, rfl⟩) observed
    obtain ⟨row, h, offer, ho, rfl⟩ := Planning.candidates_mem captured
      (congrArg ST.Out.val picked) mem
    exact inherited row h offer ho

/-- The native adapter captures only registered realizations, even when
its selection callback omits every placement for some work. -/
public theorem realizations_kind {Attempt Name Selection Evidence : Type}
    {registry : RealizationHandoff.Registry Attempt Name Selection Evidence} {placements}
    {rows : Array (Work Op User Job)} {s t}
    (ran : realizations registry placements s = .ok rows t) : ∀ r ∈ rows, r.kind = .realization := by
  apply Triple.of_ok ran
  unfold realizations
  vcgen invariants · fun _ _ xs _ => ∀ x ∈ xs, x.kind = .realization
  all_goals first | exact (Array.not_mem_empty _ (by assumption)).elim | grind only [Array.mem_push]

/-- Masking retired offers can only remove registered placements. No
assumption on which operations the retirement policy has selected. -/
public theorem Inventory.mask_enrolled {frame : Inventory Op User Job}
    {call : Call Op User Job} (keep : Hydra.Completion.Key → Op → Bool)
    (picked : ∃ row ∈ frame.work.map (fun w =>
        { w with placements := w.placements.filter (fun p => keep w.key p.operation) }),
      ∃ p ∈ row.placements, p.firstCall row.key = call) :
    ∃ row ∈ frame.work, ∃ p ∈ row.placements, p.firstCall row.key = call := by
  obtain ⟨row, member, p, hp, same⟩ := picked
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp member
  exact ⟨w, hw, p, (Array.mem_filter.mp hp).1, same⟩

/-- Recovery may skip construction on a noninitial request. No sweep,
route, ledger or eligibility read is eliminated by this identity. -/
public theorem offeredFirst_eq [DecidableEq Op] [DecidableEq User] [DecidableEq Job]
    [Hashable Op] [Hashable User] [Hashable Job] (work : Array (Work Op User Job))
    (accept : Hydra.Scheduler.Snapshot.Kind → Bool) (call : Call Op User Job) :
    offeredFirst (firstCalls work accept) call = (firstCalls work accept).get.contains call := by
  apply Bool.eq_iff_iff.mpr
  simp only [offeredFirst, Bool.and_eq_true, and_iff_right_iff_imp, firstCalls_eq,
    Array.any_eq_true', decide_eq_true_eq]
  rintro ⟨row, _, _, p, _, rfl⟩
  rfl

/-- The old full-capture lookup is necessarily positive on these calls.
The source may contain several alternatives or rows for a single key. -/
public theorem firstCalls_of_enrolled [DecidableEq Op] [DecidableEq User] [DecidableEq Job]
    [Hashable Op] [Hashable User] [Hashable Job] {work : Array (Work Op User Job)}
    {call : Call Op User Job}
    (enrolled : ∃ row ∈ work, ∃ p ∈ row.placements, p.firstCall row.key = call)
    (accept : Hydra.Scheduler.Snapshot.Kind → Bool) (allowed : ∀ r ∈ work, accept r.kind) :
    (firstCalls work accept).get.contains call = true := by
  obtain ⟨row, h, p, hp, rfl⟩ := enrolled
  simp only [firstCalls_eq, Array.any_eq_true', Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨row, h, allowed row h, p, hp, rfl⟩

end Hydra.Controller.LiveAdmission

namespace Hydra.Controller.DurableQueue

/-! ### Held rounds -/

namespace HeldRound

open Hydra.Completion
open Hydra.WP Std.WP

section
variable {role : Role} {pin : LedgerLineage}
set_option experimental.vcgen true

/-- The actual consideration used the page at this cursor observation.
Even a lost cursor comparison requires a successful post-visit check. -/
public theorem run_ok (source : Source role pin) (visit : Grant role pin → IO Unit)
    (verify : IO Unit) (once : Bool) {s t} (ok : run source visit verify once s = .ok () t) :
    ∃ cursor u rows marker v failed w x,
      source.observe s = .ok cursor u ∧ source.read cursor.after u = .ok (rows, marker) v ∧
      consider visit rows v = .ok failed w ∧ verify w = .ok () x ∧ (failed && once) = false ∧
      (match marker with | none => x = t | some token => ∃ won, cursor.advance token x = .ok won t) := by
  apply Triple.of_ok ok; unfold run WindowCursor.withPage; vcgen <;> try (exfalso; grind)
  · subst_vars; exact ⟨_, _, _, some _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by grind, _, by assumption⟩
  · subst_vars; cases Option.eq_none_iff_forall_ne_some.mpr (by assumption)
    exact ⟨_, _, _, none, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by grind, rfl⟩

end

end HeldRound

/-! ### Registration admission -/

section Admission

open Hydra.Scheduler (Snapshot)
open Hydra.Completion
open Lean (FromJson Json ToJson fromJson? toJson)
open Hydra.WP Std.WP

local notation "Work" => LiveAdmission.Work UInt64 UInt64 String

set_option experimental.vcgen true

/-- A nonempty named-realization placement array comes from a valid UTF-8
JSON enrollment with matching decoded placements and citation, without
modifying the world state. -/
public theorem EnrollmentPlacements.placements_nonempty_realization
    {limits : Array ResourceReservation.Limit} {intent : RealizationHandoff.SelectedIntent}
    {offers : Array (LiveAdmission.Placement UInt64 UInt64 String)} {s t : World}
    (nonempty : offers ≠ #[])
    (ok : placements (.named limits) intent.evidence none (some intent) s = .ok offers t) :
    ∃ text json rows citation,
      String.fromUTF8? intent.evidence = some text ∧
      Json.parse text = .ok json ∧
      (Capacity.Mode.named limits).decodePlacements json = .ok rows ∧
      RealizationEnrollment.citation json = .ok citation ∧
      offers = RealizationEnrollment.filter intent citation rows ∧
      s = t := by
  apply Triple.of_ok ok; unfold placements placementsWithLog; vcgen <;> try (exfalso; grind)
  subst_vars; rename_i decoded _ hdec; dsimp only [decoded] at hdec
  cases utf : String.fromUTF8? intent.evidence <;> simp only [utf, Except.bind_ok_iff] at hdec
  · contradiction
  obtain ⟨json, parsed, obj, _, read⟩ := hdec
  split at read
  · exact (nonempty (Except.ok.inj read).symm).elim
  simp only [Capacity.Mode.named, Option.elim_none, Except.bind_ok_iff, pure, Except.pure, Except.ok.injEq] at read
  obtain ⟨_, rfl, rows, decoded, citation, cited, rfl⟩ := read
  exact ⟨_, json, rows, citation, rfl, parsed, decoded, cited, rfl, rfl⟩

namespace RegistrationBinding

/-- The two observations are ordered. They need no shared snapshot under
the deployment's immutability and non-forking premises. -/
public theorem verified {binding : RegistrationBinding} {s t : World}
    (ok : binding.verify s = .ok () t) :
    ∃ source u, binding.observe s = .ok source u ∧ binding.permitted source ∧
      binding.authorize u = .ok binding.expected t := by
  apply Triple.of_ok ok; unfold verify; vcgen; subst_vars; exact ⟨_, _, by assumption, by assumption, by assumption⟩

end RegistrationBinding

/-- An unfinished turn reads the exact saved suffix, with no fresh
high-water observation. An absent suffix cannot silently wrap. -/
public theorem RegistrationSource.retained {source : RegistrationSource} {previous retained cut work u v}
    (keep : freshCut previous retained = false) (ok : source.turn previous retained u = .ok (cut, work) v) :
    cut = retained ∧ source.readPage previous retained u = .ok work v ∧ work.isEmpty = false := by
  have h := keep; simp [freshCut] at h
  apply Triple.of_ok ok; unfold turn registrationInterval; simp only [keep, Bool.false_eq_true, ↓reduceIte, registrationBounds]
  vcgen <;> grind

/-- A new turn reads the source's high-water mark before the page.
Legacy anchors still use the original scheduler bounds. -/
public theorem RegistrationSource.fresh {source : RegistrationSource} {previous retained cut work u v}
    (refresh : freshCut previous retained = true) (ok : source.turn previous retained u = .ok (cut, work) v) :
    ∃ high a, source.latest u = .ok high a ∧ high ≠ some 0 ∧ cut = high.getD 0 ∧
      (if cut == 0 then pure #[] else source.readPage (registrationBounds previous retained cut).1 cut) a = .ok work v := by
  apply Triple.of_ok ok; unfold turn registrationInterval; simp only [refresh, ↓reduceIte, registrationBounds]
  vcgen <;> try (exfalso; grind)
  all_goals subst_vars; refine ⟨_, _, by assumption, by simp_all, by grind, ?_⟩; grind [EIO.pure_eq]

/-- Exactly the provider rows in the retained interval survive, in their
original order. Missing or invented provider rows require separate evidence. -/
public theorem boundedRegistrations_exact {α : Type} {key : α → UInt64} {minimum maximum after through}
    {limit : Nat} {rows kept : Array α}
    (ok : boundedRegistrations key minimum maximum after through limit rows = .ok kept) :
    kept.size ≤ limit ∧ limit ≤ 256 ∧ minimum ≤ through ∧ through ≤ maximum ∧
    rows.toList.IsChain (fun a b => key a < key b) ∧ kept = rows.filter (fun row => key row ≤ through) ∧
    ∀ row, row ∈ kept ↔ row ∈ rows ∧ minimum ≤ key row ∧ after < key row ∧ key row ≤ through := by
  unfold boundedRegistrations at ok; simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  split at ok <;> [skip; contradiction]
  rename_i h; obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, maxLimit⟩, width⟩, _⟩, _⟩, low⟩, high⟩, valid⟩, ordered⟩ := h; cases ok
  refine ⟨Nat.le_trans Array.size_filter_le width, maxLimit, low, high, ordered, rfl, fun row => ?_⟩
  rw [Array.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨member, upper⟩ => ?_, fun ⟨member, _, _, upper⟩ => ⟨member, upper⟩⟩
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  have accepted := Array.all_eq_true.mp valid i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact ⟨member, accepted.1.1, accepted.2, upper⟩

namespace RegistrationAdmission

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Successful authority calls carry a successful recheck at the exact
world state preceding the underlying grant. -/
private theorem guardGrant_checked {check : Call → IO Bool} {store : ReservedStore UInt64 UInt64 String Decision Read}
    {call : Call} {s t result}
    (ok : (guardGrant check store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, check call s = .ok true u ∧ store.grant call.key call.operation call.request u = .ok result t := by
  apply Triple.of_ok ok; unfold guardGrant; vcgen; subst_vars; exact ⟨_, by assumption, by assumption⟩

public theorem Port.grantedUsing {port : Port} {store : ReservedStore UInt64 UInt64 String Decision Read}
    {call : Call} {s t result}
    (ok : (port.guardedUsing store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, port.check call s = .ok true u ∧ store.grant call.key call.operation call.request u = .ok result t :=
  guardGrant_checked (call := call) ok

/-- Successful grants retain the original point check followed by the
fresh eligibility check of that same proposal. -/
public theorem Port.grantedEligible {port : Port} {eligibility : Eligibility}
    {store : ReservedStore UInt64 UInt64 String Decision Read} {call : Call} {s t result}
    (ok : ((port.admission eligibility).guardedUsing store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u v, port.check call s = .ok true u ∧ eligibility.allows call u = .ok true v ∧
      store.grant call.key call.operation call.request v = .ok result t := by
  obtain ⟨v, checked, sent⟩ := Port.grantedUsing (call := call) ok
  apply Triple.of_ok checked; unfold admission; vcgen; subst_vars; exact ⟨_, _, by assumption, by assumption, sent⟩

/-- Specialize the grant recheck to ordinary completion. -/
public theorem Port.granted {port : Port} {store : ReservedStore} {call : Call} {s t result}
    (ok : (port.guarded store).grant call.key call.operation call.request s = .ok result t) :
    ∃ u, port.check call s = .ok true u ∧ store.grant call.key call.operation call.request u = .ok result t :=
  Port.grantedUsing (call := call) ok

/-- Preparation receives its exact result only after the first grant
check. A successful check still permits a later denial. -/
public theorem Port.authorized {port : Port} {call : Call} {submit result a b}
    (ok : port.authorize call submit a = .ok (some result) b) :
    call.request.expected = none ∧ ∃ u, port.check call a = .ok true u ∧ submit u = ⟨result, b⟩ := by
  apply Triple.of_ok ok; unfold authorize authorizeUsing; vcgen <;> try contradiction
  · subst_vars; simp_all
  · subst_vars; obtain ⟨rfl⟩ := (by assumption : some _ = some result); exact ⟨_, by assumption, by assumption⟩

end RegistrationAdmission

end Admission

end Hydra.Controller.DurableQueue
