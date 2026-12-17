module

public import HydraRegistryLaws.StandingEvaluation.Release.Journal
import all HydraRegistryLaws.StandingEvaluation.Release.Journal
import all HydraExecutionLaws.ReleaseValidator
import all HydraExecutionLaws.ReleaseValidator.Joint
import all HydraRegistryLaws.StandingEvaluation.Release
import all HydraRegistry.StandingEvaluation
import all Init.System.IO
import all Init.System.ST

/-! A winning family in the two submitted batches at the actual receiving
table. Inventory, chronological citations and receiver metadata are separate
observations. No table authenticates its own contents. -/

namespace Hydra.Controller.StandingEvaluation.Release

open Hydra.Release.Validator Hydra.Evaluator

private theorem lookup_member {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    {key : α} {value : β} (unique : (xs.map Prod.fst).Nodup) (member : (key, value) ∈ xs) :
    xs.lookup key = some value := by
  induction xs with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | later
    · simp [List.lookup]
    have different : key ≠ head.1 := by
      intro eq
      exact absent (List.mem_map.mpr ⟨_, later, eq⟩)
    simp [List.lookup, beq_eq_false_iff_ne.mpr different, ih distinct later]

namespace Assembly

variable {m : Manifest} {o : Observations} {check : Joint.Check} {cut revision : String × Nat}
    {input : Assembly} {lookup : Read} {entries : List (Attempt × List (Path × Receipt))}
    {a : Attempt} {rows : List (Path × Receipt)}

/-- The receiving table itself supplies the addresses and direct references.
In this direct profile, an address resolves to the path of the same name. -/
public def Usable (d : Destination) (rows : List (Path × Receipt)) : Prop :=
  AddressedClosure.usable (fun x => {y | y ∈ (d.objects.lookup x).getD []}) some
    {x | x ∈ d.objects.map Prod.fst} {artifact | ∃ row ∈ rows, row.2.artifact = artifact}

/-- The checked certificate is closed and has unique addresses. Transporting
its lookups along the checked permutation discharges the receiver premises
of `received` for the submitted table, even if delivery order differs. -/
public theorem at_receiver (ok : validate m o check cut lookup revision input = some entries)
    (selected : (a, rows) ∈ entries) :
    input.receiver.cut = m.destination ∧ (∀ row ∈ rows, row.2 ∈ input.receipts) ∧
    Usable input.receiver rows := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, perm, _, _, coherent, _⟩, _⟩ := observed ok
  simp only [Assembly.coherent, Hydra.Release.Validator.context, closed,
    Bool.and_eq_true, decide_eq_true_eq] at coherent
  have distinct : (o.destination.objects.map Prod.fst).Nodup := coherent.1.1.1.2.1
  have keys := perm.map Prod.fst
  have refs : Set.EqOn (fun x => {y | y ∈ (input.receiver.objects.lookup x).getD []})
      (policy m o).destination.references (policy m o).destination.accepted := by
    intro path inside
    obtain ⟨⟨key, deps⟩, member, rfl⟩ := List.mem_map.mp
      (show path ∈ o.destination.objects.map Prod.fst from inside)
    change {y | y ∈ (input.receiver.objects.lookup key).getD []} =
      {y | y ∈ (o.destination.objects.lookup key).getD []}
    rw [lookup_member distinct member, lookup_member (keys.symm.nodup distinct) (perm.mem_iff.mpr member)]
  obtain ⟨_, _, dest, _, issued, usable⟩ := received ok selected _ some
    {x | x ∈ input.receiver.objects.map Prod.fst} (fun _ h => keys.mem_iff.mpr h)
    refs (fun _ _ => rfl)
  exact ⟨dest, issued, usable⟩

/-- Drop only the metadata columns when assembling the direct policy. -/
public def objects {M : Type} (table : List (String × M × List String)) :=
  table.map fun row => (row.1, row.2.2)

/-- One successful root check compares the *entire* shared table. In
particular this includes dependencies that are not themselves winners. -/
public theorem metadata {M : Type} [DecidableEq M] {origin received : List (String × M × List String)}
    {root : String} (table : input.receiver.objects = objects received)
    (copy : matchesCopy m.destination input.receiver.cut root origin received)
    {path : String} (present : path ∈ input.receiver.objects.map Prod.fst) :
    ∃ value deps, origin.lookup path = some (value, deps) ∧ received.lookup path = some (value, deps) ∧
      input.receiver.objects.lookup path = some deps := by
  simp only [matchesCopy, matchesInventory, Bool.and_eq_true, decide_eq_true_eq] at copy
  obtain ⟨⟨_, distinct, _, perm⟩, _⟩ := copy
  rw [table] at present ⊢
  have keys : (objects received).map Prod.fst = received.map Prod.fst := by
    simp [objects, Function.comp_def]
  rw [keys] at present
  obtain ⟨⟨key, value, deps⟩, member, rfl⟩ := List.mem_map.mp present
  exact ⟨value, deps, lookup_member ((perm.map Prod.fst).nodup distinct) (perm.mem_iff.mp member),
    lookup_member distinct member, lookup_member (keys.symm ▸ distinct)
      (List.mem_map.mpr ⟨_, member, rfl⟩)⟩

end Assembly

namespace Replay

open Remote.PageHistory

private theorem preview_job {J : Type} [DecidableEq J] {m : Manifest} {p : Preview ByteArray J}
    {decode : ByteArray → Option (Path × Option J)} {snap : Remote.PageHistory.Snapshot}
    {name : Path} {job : J} {bytes : ByteArray} {index : Nat} {output : String}
    (agree : matchesInventory p.binding snap.source (names m) (p.jobs.map fun (n, j) => (n, some j))
      (inventory m (fun bs => (decode bs).getD ([], none)) snap.rows))
    (atRow : snap.rows[index]? = some bytes) (decoded : decode bytes = some (name, some job))
    (selected : m.selection.lookup name = some output) :
    p.jobs.lookup name = some job := by
  obtain ⟨_, _, distinct, _, _, same⟩ := (matchesInventory_iff ..).mp agree
  have kept : name ∈ names m := by
    obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp selected
    simp [names, eq]
  have included : (name, some job) ∈ inventory m (fun bs => (decode bs).getD ([], none)) snap.rows := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨bytes, List.mem_of_getElem? atRow, by simp [decoded]⟩, by simpa using kept⟩
  have hit := (same name (some job)).mp included
  apply lookup_member
  · simpa [Function.comp_def] using distinct
  simpa using hit

/-- Recover the exact preview job, ranked receipt and receiving object from
one validated result. The caller provides a protected replay for this
winner and one successful full-table comparison at the same receiver. -/
public theorem delivered {J M Submission : Type} [DecidableEq J] [DecidableEq M]
    {m : Manifest} {p : Preview ByteArray J} {decode : ByteArray → Option (Path × Option J)}
    {direct : J → String → Option (String × String)}
    {success : ByteArray} {encode : Source → ByteArray} {producer : String} {epoch : Nat}
    {id : JournalAuthority.Id} {handle : JournalAuthority.Reader id}
    {run : JobsetRunRegistry.Run Submission ByteArray} {state : AuthorityPromotion.State Entry}
    {limit fuel : Nat} {s t : ST.Internal.Void IO.RealWorld}
    {snap : Remote.PageHistory.Snapshot} {o : Observations} {check : Joint.Check}
    {cut revision : String × Nat} {input : Assembly} {lookup : Read}
    {entries : List (Attempt × List (Path × Receipt))} {a : Attempt} {rows : List (Path × Receipt)}
    {origin received : List (String × M × List String)} {root : String}
    (storage : ∀ offset u v page, handle.reader.readPage run.attempt offset limit u =
      .ok (.page page) v → CoveredPage state page)
    (served : state.CanServe epoch (Remote.PageHistory.log run.attempt snap))
    (read : readSeal m p decode direct success encode run producer epoch handle limit fuel s =
      .ok (lookup a) t)
    (built : Assembly.validate m o check cut lookup revision input = some entries)
    (selected : (a, rows) ∈ entries)
    (table : input.receiver.objects = Assembly.objects received)
    (copy : matchesCopy m.destination input.receiver.cut root origin received) :
    cut = (id.val, state.writer.epoch) ∧
    a = (producer, run.attempt.invocation.toNat, run.attempt.number.toNat) ∧
    (m.candidates.lookup a).map Prod.fst = some (o.scan a).source ∧ p.binding = run.binding ∧
    encode (o.scan a).source = run.binding ∧ snap.source = run.binding ∧ snap.outcome = some success ∧
    rows.map Prod.fst = names m ∧
    (∀ other ∈ Joint.candidates m o (confirmed o check cut lookup),
      ((policy m o).expected other.1).2 ≤ ((policy m o).expected a).2) ∧
    input.receiver.cut = m.destination ∧ Assembly.Usable input.receiver rows ∧
    ∀ row ∈ rows, row.2 ∈ input.receipts ∧ ∃ bytes job value deps,
      snap.rows[row.2.job.ordinal]? = some bytes ∧ decode bytes = some (row.1, some job) ∧
      p.jobs.lookup row.1 = some job ∧ m.selection.lookup row.1 = some row.2.job.output ∧
      direct job row.2.job.output = some (row.2.job.derivation, row.2.artifact) ∧
      origin.lookup row.2.artifact = some (value, deps) ∧
      received.lookup row.2.artifact = some (value, deps) ∧
      input.receiver.objects.lookup row.2.artifact = some deps := by
  obtain ⟨bound, key, candidate, encoded, source, done, cited⟩ := winner m direct storage served read built selected
  obtain ⟨_, _, _, order, ⟨answer, found, _⟩, _⟩ := (Assembly.winners built a rows).mp selected
  rw [found] at read
  obtain ⟨_, _, _, _, _, binding, _, _, _, _, agree, _⟩ := complete m direct storage served read
  obtain ⟨dest, issued, usable⟩ := Assembly.at_receiver built selected
  refine ⟨bound, key, candidate, binding, encoded, source, done, ?_, ?_, dest, usable, ?_⟩
  · rw [← order]
    simp [Joint.rows, Function.comp_def]
  · rw [(Assembly.observed built).2] at selected
    intro other member
    exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp selected).2 other member)
  intro row member
  obtain ⟨bytes, job, pos, parsed, output, decl⟩ := cited row member
  have preview := preview_job agree pos parsed output
  obtain ⟨_, roots, available, _⟩ := (AddressedClosure.usable_iff_exists_closed_subset ..).mp usable
  obtain ⟨value, deps, first, second, refs⟩ := Assembly.metadata table copy
    (available (roots ⟨row, member, rfl⟩))
  exact ⟨issued row member, bytes, job, value, deps, pos, parsed, preview, output, decl, first, second, refs⟩

end Replay

end Hydra.Controller.StandingEvaluation.Release
