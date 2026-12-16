module

public import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import all HydraCompletionApi.GrantRecovery
import all HydraAdmission.RemoteEvaluationWork.Descriptor
import all HydraEvaluationApi.JournalAuthority
import all Batteries.Data.Except

/-! Evaluation placement can change the journal while preserving registered
inputs. Observe the original grants for every enrolled alternative before
choosing a journal. A grant receipt can outlive dispatch authority. -/

namespace Hydra.Controller.EvaluationEnrollment

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork

/-- Journal, grant operation and observed historical reply for one offer. -/
public abbrev GrantRead := String × UInt64 × Option GrantRecovery.Result

/-- The journal, grant operation and assignment selected for observation. -/
public abbrev SelectedGrant := String × UInt64 × Nat

private def conflicting : GrantRead → Bool
  | (_, _, some .conflict) | (_, _, some .claimantMismatch) => true
  | _ => false

private def granted : GrantRead → Option SelectedGrant
  | (authority, operation, some (.recorded (.granted assignment))) =>
    some (authority, operation, assignment)
  | _ => none

/-- Only one positive observation can identify the producer. Treat conflicting
reads and duplicate positives as errors, even if two entries name one route. -/
public def selectGrant (reads : List GrantRead) : Except String (Option SelectedGrant) :=
  if reads.any conflicting then .error "conflicting scheduled evaluator grant"
  else match reads.filterMap granted with
    | [] => .ok none
    | [result] => .ok (some result)
    | _ => .error "multiple original evaluator grants"

/-- No positive or conflicting record appeared in this fragment of the scan. -/
@[expose] public def Unassigned (reads : List GrantRead) : Prop :=
  ∀ row ∈ reads, row.2.2 = none ∨ row.2.2 = some (.recorded .rejected)

private theorem blank (reads : List GrantRead) :
    Unassigned reads ↔ reads.any conflicting = false ∧ reads.filterMap granted = [] := by
  rw [List.any_eq_false, List.filterMap_eq_nil_iff]
  suffices ∀ row : GrantRead, (row.2.2 = none ∨ row.2.2 = some (.recorded .rejected)) ↔
      (¬ conflicting row = true) ∧ granted row = none by
    simp only [Unassigned, this, forall_and]
  rintro ⟨a, op, _ | (_ | _ | _)⟩
  · simp [conflicting, granted]
  · rename_i receipt
    cases receipt <;> simp [conflicting, granted]
  · simp [conflicting, granted]
  · simp [conflicting, granted]

private theorem select_ok {reads : List GrantRead} {result : Option SelectedGrant} :
    selectGrant reads = .ok result ↔
      reads.any conflicting = false ∧ reads.filterMap granted = result.toList := by
  unfold selectGrant
  split
  · simp_all
  · split <;> cases result <;> simp_all

/-- Waiting without a journal is correct exactly for missing and refused reads. -/
public theorem selectGrant_none (reads : List GrantRead) :
    selectGrant reads = .ok none ↔ Unassigned reads :=
  select_ok.trans (blank reads).symm

/-- The selected positive occurs once. Every other lookup was absent or
refused. Even identical positive entries count as two observations. -/
public theorem selectGrant_some (reads : List GrantRead) (a : String) (op : UInt64) (n : Nat) :
    selectGrant reads = .ok (some (a, op, n)) ↔
      ∃ left right, reads = left ++ (a, op, some (.recorded (.granted n))) :: right ∧
        Unassigned left ∧ Unassigned right := by
  rw [select_ok]
  constructor
  · rintro ⟨clean, one⟩
    obtain ⟨left, row, right, rfl, before, hit, after⟩ := List.filterMap_eq_cons_iff.mp one
    have eq : row = (a, op, some (.recorded (.granted n))) := by
      unfold granted at hit
      split at hit
      · cases hit; rfl
      · cases hit
    subst row
    simp only [List.any_append, List.any_cons, Bool.or_eq_false_iff] at clean
    exact ⟨left, right, rfl, (blank _).mpr ⟨clean.1, List.filterMap_eq_nil_iff.mpr before⟩,
      (blank _).mpr ⟨clean.2.2, after⟩⟩
  · rintro ⟨left, right, rfl, before, after⟩
    obtain ⟨l, l'⟩ := (blank _).mp before
    obtain ⟨r, r'⟩ := (blank _).mp after
    simp [l, l', r, r', conflicting, granted]

/-- The default descriptor constructor preserves the registered attempt,
profile bytes and token. Provisioned names require a protected route. -/
public theorem created {attempt : Journal.Attempt} {authority profile : String}
    {binding token : ByteArray} {work : Descriptor}
    (ok : Descriptor.create attempt authority profile binding token = .ok work) :
    work.attempt = attempt ∧ work.authority = authority ∧ work.profile = profile ∧
    work.profileBinding.toUTF8 = binding ∧ work.operation = token ∧
    work.source = Profiles.journalBinding binding (some token) ∧
    work.requiresAuthority = authority.startsWith JournalAuthority.marker := by
  unfold Descriptor.create at ok
  cases parsed : Descriptor.bindingInfo binding with
  | error why => rw [parsed] at ok; cases ok
  | ok info =>
    rw [parsed] at ok
    dsimp only [Bind.bind, Except.bind] at ok
    unfold Descriptor.build at ok
    dsimp only at ok
    split at ok
    case isFalse => cases ok
    split at ok
    case isTrue => cases ok
    split at ok
    case isFalse => cases ok
    split at ok
    case isFalse => cases ok
    cases ok
    have bytes := Descriptor.bindingInfo_bytes parsed
    simp at bytes
    simp [Descriptor.source, bytes]

/-- Every successfully prepared roster entry is protected and equals the
ordinary single constructor at this same authority and immutable binding. -/
public theorem roster_created {attempt : Journal.Attempt} {authority profile : String}
    {binding token : ByteArray} {make : String → Except String Descriptor} {work : Descriptor}
    (ready : Descriptor.forRoster attempt profile binding token = .ok make)
    (ok : make authority = .ok work) :
    JournalAuthority.valid authority ∧
      Descriptor.create attempt authority profile binding token = .ok work := by
  unfold Descriptor.forRoster at ready
  unfold Descriptor.create
  cases parsed : Descriptor.bindingInfo binding with
  | error why => rw [parsed] at ready; cases ready
  | ok info =>
    rw [parsed] at ready
    dsimp only [Bind.bind, Except.bind] at ready ⊢
    split at ready
    case isTrue => cases ready
    cases ready
    have valid : JournalAuthority.valid authority := by
      unfold Descriptor.build at ok
      dsimp only at ok
      split at ok
      case isFalse => cases ok
      split at ok
      case isTrue => cases ok
      rename_i valid
      simpa using valid
    have marker : authority.startsWith JournalAuthority.marker := by
      simp only [JournalAuthority.valid, Bool.and_eq_true] at valid
      exact valid.1.1
    refine ⟨valid, ?_⟩
    unfold Descriptor.build at ok ⊢
    simpa only [marker, Bool.or_true] using ok

/-- One enrolled authority, numeric grant operation and full named request. -/
public abbrev GrantOffer := String × UInt64 × GrantRecovery.Request UInt64 String

/-- Derive the journal label from the exact charged work looked up in the
ledger. Never accept a separately supplied label for the receipt scan. -/
public def grantOffer (operation claimant : UInt64) (encoded : String) : Except String GrantOffer := do
  let work ← NamedCapacity.interpret encoded
  return (work.authority, operation, ⟨claimant, none, encoded⟩)

/-- Each alternative embeds the work constructed for its own journal and
the original registration. Capacity, worker and claimant can vary. -/
@[expose] public def Compatible (attempt : Journal.Attempt) (profile : String)
    (binding token : ByteArray) (offer : GrantOffer) : Prop :=
  JournalAuthority.valid offer.1 ∧ offer.2.2.expected = none ∧
    ∃ work, Descriptor.create attempt offer.1 profile binding token = .ok work ∧
      NamedCapacity.interpret offer.2.2.descriptor = .ok work

/-- Construct a compatible row when the capacity codec returns the very
work built from registration. No comparison between producer outputs is used. -/
public theorem compatible_offer {attempt : Journal.Attempt} {profile authority : String}
    {binding token : ByteArray} {work : Descriptor} {encoded : String}
    {op claimant : UInt64} {offer : GrantOffer}
    (provisioned : JournalAuthority.valid authority)
    (built : Descriptor.create attempt authority profile binding token = .ok work)
    (decoded : NamedCapacity.interpret encoded = .ok work)
    (ok : grantOffer op claimant encoded = .ok offer) :
    Compatible attempt profile binding token offer := by
  unfold grantOffer at ok
  rw [decoded] at ok
  cases ok
  have same := (created built).2.1
  subst authority
  exact ⟨provisioned, rfl, work, built, decoded⟩

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String

/-- A read for each grant operation, allowing different observation cuts. -/
@[expose] public def readAt (state : UInt64 → Ledger) (attempt : Journal.Attempt)
    (offer : GrantOffer) : GrantRead :=
  (offer.1, offer.2.1, (state offer.2.1).lookupGrantReceipt
    ⟨attempt.invocation, attempt.number⟩ offer.2.1 offer.2.2)

private theorem recorded {state : Ledger} {key : Key} {op : UInt64}
    {request : GrantRecovery.Request UInt64 String} {receipt}
    (found : state.lookupGrantReceipt key op request = some (.recorded receipt)) :
    state.records (key, op) = some ⟨request, receipt⟩ := by
  unfold GrantRecovery.State.lookupGrantReceipt at found
  obtain ⟨⟨original, result⟩, stored, check⟩ := Option.map_eq_some_iff.mp found
  unfold GrantRecovery.Record.classify at check
  split at check
  · cases check
  split at check
  · rename_i same
    cases check
    rw [same]
    exact stored
  · cases check

/-- A selected journal identifies a recorded request in the scan. Decoding
that very request yields the registered evaluator inputs and the selected
protected authority. No assertion about current dispatch follows. -/
public theorem selected_work {attempt : Journal.Attempt} {profile : String}
    {binding token : ByteArray} {roster : List GrantOffer} (state : UInt64 → Ledger)
    (compatible : ∀ row ∈ roster, Compatible attempt profile binding token row)
    {authority : String} {op : UInt64} {n : Nat}
    (selected : selectGrant (roster.map (readAt state attempt)) = .ok (some (authority, op, n))) :
    ∃ request work, (authority, op, request) ∈ roster ∧
      (state op).records (⟨attempt.invocation, attempt.number⟩, op) =
        some ⟨request, .granted n⟩ ∧ request.expected = none ∧
      NamedCapacity.interpret request.descriptor = .ok work ∧
      work.authority = authority ∧ work.requiresAuthority = true ∧
      work.attempt = attempt ∧ work.profile = profile ∧ work.profileBinding.toUTF8 = binding ∧
      work.operation = token ∧ work.source = Profiles.journalBinding binding (some token) := by
  obtain ⟨before, after, split, _, _⟩ := (selectGrant_some ..).mp selected
  have member : (authority, op, some (.recorded (.granted n))) ∈
      roster.map (readAt state attempt) := by rw [split]; simp
  obtain ⟨⟨a, operation, request⟩, listed, found⟩ := List.mem_map.mp member
  simp only [readAt, Prod.mk.injEq] at found
  obtain ⟨rfl, rfl, lookup⟩ := found
  obtain ⟨valid, initial, work, built, decoded⟩ := compatible _ listed
  obtain ⟨same, route, name, bytes, original, source, protectedMode⟩ := created built
  have marker : a.startsWith JournalAuthority.marker = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  exact ⟨request, work, listed, recorded lookup, initial, decoded, route,
    protectedMode.trans marker, same, name, bytes, original, source⟩

/-- If a positive lookup is labelled with another route, the selector
accepts the wrong label. The descriptor check in Compatible is essential. -/
public theorem relabelled {state : Ledger} {key : Key} {op : UInt64}
    {request : GrantRecovery.Request UInt64 String} {n : Nat}
    (stored : state.records (key, op) = some ⟨request, .granted n⟩) (label : String) :
    selectGrant [(label, op, state.lookupGrantReceipt key op request)] =
      .ok (some (label, op, n)) := by
  rw [state.lookupGrantReceipt_recorded _ _ _ _ stored]
  rfl

end Hydra.Controller.EvaluationEnrollment
