import HydraPlacementSession.Protocol.PlacementUpload
import Grpc.Status
import Std.Data.HashMap.Lemmas

/-!
The in-memory upload handler serializes edits, but runs the planner outside
its lock. The following operations apply to one entry after the idle sweep.
A later Begin can allocate another handle for the very same snapshot.
-/

namespace Hydra.Scheduler.Grpc.Upload.Lifetime

open Hydra.Protocol.Placement.Upload (Header Page)
open _root_.Grpc (Status)

/-- Exactly the outcome retained by the handler, including solver failures. -/
abbrev Outcome := Except Status (Array ByteArray)

/-- State of one upload. Planning owns the sole right to return a result. -/
inductive Phase where
  | receiving (bytes next : Nat) (pages : Array Page)
  | planning
  | finished (result : Outcome)

/-- The header and time of the most recent successful edit of this handle. -/
structure Entry where
  header : Header
  touched : Nat
  phase : Phase

/-- Finish either hands the pages to one computation or replays its outcome. -/
inductive Close where
  | compute (pages : Array Page)
  | retained (result : Outcome)

private def failedPrecondition (message : String) : Status :=
  ⟨.failedPrecondition, message, none⟩

/-- The filter applied to all entries before every edit, including failed edits. -/
def retain (now idle : Nat) (upload : Entry) : Bool :=
  match upload.phase with
  | .planning => true
  | _ => now - upload.touched < idle

/-- Live handles of one in-memory endpoint. -/
abbrev Entries := Std.HashMap String Entry

/-- The server commits this filter even when the following operation fails. -/
def sweep (entries : Entries) (now idle : Nat) : Entries :=
  entries.filter fun _ row => retain now idle row

/-- A sweep tests each entry independently of every other handle. -/
theorem lookup_sweep (entries : Entries) (key : String) (now idle : Nat) :
    (sweep entries now idle)[key]? = entries[key]?.filter (retain now idle) := by
  simp only [sweep, Std.HashMap.getElem?_filter]
  cases h : entries[key]? <;> simp [Option.pfilter, Option.filter]

/-- Close at the declared extent. Assembly and validation precede any solver call. -/
def finish (now extent : Nat) (upload : Entry) : Except Status (Close × Entry) :=
  if extent = upload.header.requestCount then
    match upload.phase with
    | .planning => .error (.unavailable "placement upload is still planning")
    | .finished result => .ok (.retained result, { upload with touched := now })
    | .receiving _ next pages =>
      if next = upload.header.requestCount then
        .ok (.compute pages, { upload with phase := .planning, touched := now })
      else .error (failedPrecondition "placement upload closed before its exact extent")
  else .error (failedPrecondition "placement upload close changed its declared extent")

/-- A returning computation starts the retention interval at this edit. -/
def complete (now : Nat) (upload : Entry) (result : Outcome) : Except Status Entry :=
  match upload.phase with
  | .planning => .ok { upload with phase := .finished result, touched := now }
  | _ => .error (failedPrecondition "placement upload is not planning")

/-- Gate explicit deletion. The planner may still be active after a lost reply. -/
def release (upload : Entry) : Except Status Unit :=
  match upload.phase with
  | .planning => .error (failedPrecondition "placement upload is still planning")
  | _ => .ok ()

/-- The only computation permit consumes a complete receiving entry. -/
theorem finish_compute_iff {now extent : Nat} {e next : Entry} {pages : Array Page} :
    finish now extent e = .ok (.compute pages, next) ↔
      extent = e.header.requestCount ∧
      (∃ bytes, e.phase = .receiving bytes extent pages) ∧
      next = ⟨e.header, now, .planning⟩ := by
  rcases e with ⟨header, touched, phase⟩
  cases phase with
  | receiving bytes offset accepted =>
    by_cases h : extent = header.requestCount
    · subst extent
      by_cases o : offset = header.requestCount <;> simp [finish, o, eq_comm]
    · simp [finish, h]
  | planning | finished => simp [finish]; split <;> simp

/-- A correct repeated Finish cannot start a second solve during planning. -/
theorem planning_finish (header : Header) (now touched : Nat) :
    finish now header.requestCount ⟨header, touched, .planning⟩ =
      .error (.unavailable "placement upload is still planning") := by simp [finish]

/-- An explicit release during planning fails. -/
theorem planning_release (header : Header) (touched : Nat) :
    release ⟨header, touched, .planning⟩ =
      .error ⟨.failedPrecondition, "placement upload is still planning", none⟩ := rfl

/-- Passage of time alone cannot dislodge the running computation. -/
theorem planning_retain (header : Header) (now idle touched : Nat) :
    retain now idle ⟨header, touched, .planning⟩ = true := rfl

/-- Idle receiving entries expire at the first edit at or beyond the limit. -/
theorem expired_receiving (header : Header) (now idle touched bytes next : Nat)
    (pages : Array Page) :
    retain now idle ⟨header, touched, .receiving bytes next pages⟩ = false ↔
      idle ≤ now - touched := by simp [retain]

/-- Idle finished entries expire even if the caller missed the Finish reply. -/
theorem expired_finished (header : Header) (now idle touched : Nat) (result : Outcome) :
    retain now idle ⟨header, touched, .finished result⟩ = false ↔
      idle ≤ now - touched := by simp [retain]

/-- Completion after an arbitrarily long computation starts a new interval.
An exact retry within it replays the stored success or failure and refreshes
the timestamp before the handler sends its response. -/
theorem finished_retry (header : Header) (started completed retry idle : Nat)
    (result : Outcome) (live : retry - completed < idle) :
    let finished : Entry := ⟨header, completed, .finished result⟩
    complete completed ⟨header, started, .planning⟩ result = .ok finished ∧
    retain retry idle finished = true ∧
    finish retry header.requestCount finished =
      .ok (.retained result, ⟨header, retry, .finished result⟩) := by
  simp [complete, retain, live, finish]

/-- A retry at the next edit sees precisely the stored outcome up to,
but excluding, the expiry boundary. The check uses the completion time. -/
theorem retry_lookup (entries : Entries) (key : String) (header : Header)
    (completed retry idle : Nat) (result : Outcome) :
    let stored := entries.insert key ⟨header, completed, .finished result⟩
    ((sweep stored retry idle)[key]?).map (finish retry header.requestCount) =
      if retry - completed < idle then
        some (.ok (.retained result, ⟨header, retry, .finished result⟩))
      else none := by
  by_cases live : retry - completed < idle <;> simp [lookup_sweep, retain, live, finish]

/-- Possible changes to a single handle across serialized edits. Append
may change any receiving data, which suffices here without assumptions
about page validation. Read refreshes a successful outcome before encoding.
The idle sweep is a separate step, so an edit that fails after that sweep
can still evict an entry. Unchanged observations take zero steps. A new
Begin starts another generation and is outside this relation. -/
inductive Step : Option Entry → Option Entry → Prop where
  | append {h t b n ps t' b' n' ps'} :
      Step (some ⟨h, t, .receiving b n ps⟩) (some ⟨h, t', .receiving b' n' ps'⟩)
  | read {h t t' rows} :
      Step (some ⟨h, t, .finished (.ok rows)⟩) (some ⟨h, t', .finished (.ok rows)⟩)
  | close {t extent e action next} (accepted : finish t extent e = .ok (action, next)) :
      Step (some e) (some next)
  | returned {t e result next} (accepted : complete t e result = .ok next) :
      Step (some e) (some next)
  | released {e} (accepted : release e = .ok ()) : Step (some e) none
  | expired {t idle e} (evicted : retain t idle e = false) : Step (some e) none

/-- The concrete server sweep takes zero or one lifetime steps for any
key, including an unrelated handle on a failed operation. -/
theorem sweep_steps (entries : Entries) (key : String) (now idle : Nat) :
    Relation.ReflTransGen Step entries[key]? (sweep entries now idle)[key]? := by
  rw [lookup_sweep]
  cases entries[key]? with
  | none => exact .refl
  | some e =>
    cases h : retain now idle e with
    | true => simpa [Option.filter, h] using (Relation.ReflTransGen.refl (r := Step) (a := some e))
    | false => simpa [Option.filter, h] using (Relation.ReflTransGen.single (Step.expired h))

/-- During planning only the returning computation can change this handle. -/
theorem planning_step {h : Header} {t : Nat} {next : Option Entry}
    (step : Step (some ⟨h, t, .planning⟩) next) :
    ∃ now result, next = some ⟨h, now, .finished result⟩ := by
  cases step with
  | close accepted => unfold finish at accepted; split at accepted <;> contradiction
  | returned accepted =>
    simp [complete] at accepted
    subst_vars
    exact ⟨_, _, rfl⟩
  | released accepted => contradiction
  | expired evicted => contradiction

-- After sealing, the same header persists until removal. Once we know
-- the actual outcome, subsequent observations must preserve it too.
private def sealedAt (h : Header) (known : Option Outcome) : Option Entry → Prop
  | none => True
  | some e => e.header = h ∧ match e.phase with
    | .receiving .. => False
    | .planning => known = none
    | .finished r => known = none ∨ known = some r

private theorem Step.preserves {h : Header} {known : Option Outcome} {a b : Option Entry}
    (step : Step a b) (prior : sealedAt h known a) : sealedAt h known b := by
  cases step with
  | append => simp [sealedAt] at prior
  | read => exact prior
  | released | expired => trivial
  | @close t extent e action next accepted =>
    rcases e with ⟨_, _, phase⟩
    cases phase with
    | receiving => simp [sealedAt] at prior
    | planning => unfold finish at accepted; split at accepted <;> contradiction
    | finished =>
      unfold finish at accepted
      split at accepted
      · simp at accepted
        rw [← accepted.2]
        exact prior
      · contradiction
  | @returned t e result next accepted =>
    rcases e with ⟨_, _, phase⟩
    cases phase <;> simp [complete] at accepted
    subst next
    exact ⟨prior.1, .inl prior.2⟩

private theorem across {h : Header} {known : Option Outcome} {a b : Option Entry}
    (trace : Relation.ReflTransGen Step a b) (first : sealedAt h known a) :
    sealedAt h known b := by
  induction trace with
  | refl => exact first
  | tail _ step prior => exact step.preserves prior

/-- Within this handle generation, the first computation permit excludes
a second one after any number of edits, including completion and replay. -/
theorem compute_once {t extent t' extent' : Nat} {e started later next : Entry}
    {pages pages' : Array Page}
    (issued : finish t extent e = .ok (.compute pages, started))
    (trace : Relation.ReflTransGen Step (some started) (some later)) :
    finish t' extent' later ≠ .ok (.compute pages', next) := by
  obtain ⟨_, _, rfl⟩ := finish_compute_iff.mp issued
  have stable := across (h := e.header) (known := none) trace ⟨rfl, rfl⟩
  intro again
  obtain ⟨_, ⟨_, received⟩, _⟩ := finish_compute_iff.mp again
  simp [sealedAt, received] at stable

/-- Any later surviving entry in this generation still has the same
header and exact stored outcome, including failures. -/
theorem finished_stable {h : Header} {t : Nat} {result : Outcome} {later : Entry}
    (trace : Relation.ReflTransGen Step (some ⟨h, t, .finished result⟩) (some later)) :
    later.header = h ∧ later.phase = .finished result := by
  have stable := across (h := h) (known := some result) trace ⟨rfl, .inr rfl⟩
  cases phase : later.phase <;> simp [sealedAt, phase] at stable ⊢
  exact ⟨stable.1, stable.2.symm⟩

end Hydra.Scheduler.Grpc.Upload.Lifetime
