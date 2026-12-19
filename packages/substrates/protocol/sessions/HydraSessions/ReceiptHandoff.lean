module

public import HydraSessions.AuthorityCall
public import HydraSessions.RequestReply

/-! Handoff of one selected result to one receiving authority. The caller
retains the full selection throughout a call. The receiver can install an
absent binding or attest a known live one. A tag describes one observation,
so a successful retry can preserve the binding while changing the tag.

The client and receiving registry use the correlated reply choreography
and separate retry traces of AuthorityCall. -/

namespace Hydra.Protocol.ReceiptHandoff

open Cslib
open AuthorityCall

/-- The subject identifies the exact result and receiving scope. A known
reference requests observation only. -/
public structure Request (Subject Reference : Type) where
  /-- Caller-selected evidence and scope. -/
  subject : Subject
  /-- Required receiving reference for observation, absent for an installation request. -/
  expected : Option Reference

/-- A receiver attests one live binding at one observation. -/
public structure Ack (Subject Reference Tag : Type) where
  /-- The subject actually confirmed. -/
  subject : Subject
  /-- The receiving authority's reference. -/
  reference : Reference
  /-- The observation associated with this confirmation. -/
  tag : Tag

/-- One receiver operation. An absent binding models first installation
when the transfer is feasible. A live binding must be preserved on retry.
Pending roots, release and failure to obtain evidence are outside this slice. -/
public structure State (Subject Reference Tag : Type) where
  /-- Subject and receiving reference of the active retention, if present. -/
  active : Option (Subject × Reference)
  /-- Reference available to an initial installation. -/
  fresh : Reference
  /-- Observation supplied by this execution. -/
  tag : Tag

variable {S R T : Type}

/-- An acknowledgement must match the entire subject and any supplied reference. -/
public def Accepts (q : Request S R) (a : Ack S R T) : Prop :=
  a.subject = q.subject ∧ ∀ r, q.expected = some r → a.reference = r

/-- Typed caller turns with the original request fixed. -/
public abbrev Message (q : Request S R) (T : Type) :=
  RequestReply.Message (Accepts (T := T) q)

/-- One logical exchange with the requestor and receiving registry. -/
public abbrev exchange {S R T : Type} (answers : Request S R → Option (Ack S R T) → Prop) :=
  AuthorityCall.exchange answers

/-- The two processes projected from the handoff choreography. -/
public abbrev endpoints {S R T : Type} (answers : Request S R → Option (Ack S R T) → Prop) :=
  AuthorityCall.endpoints answers

/-- Reply only for the installed subject. A check with a known reference
never installs a missing binding. -/
public noncomputable def perform (s : State S R T) (q : Request S R) :
    Option (Ack S R T) × State S R T := by
  classical
  exact match s.active with
    | some (x, r) =>
      let a := Ack.mk x r s.tag
      if Accepts q a then (some a, s) else (none, s)
    | none =>
      if q.expected = none then
        (some ⟨q.subject, s.fresh, s.tag⟩, {s with active := some (q.subject, s.fresh)})
      else (none, s)

variable {q : Request S R} {a : Ack S R T} {s t : State S R T}

/-- Exact binding and tag after either successful operation. -/
public theorem performed (h : perform s q = (some a, t)) :
    Accepts q a ∧ t.active = some (a.subject, a.reference) ∧ a.tag = s.tag := by
  unfold perform at h
  cases live : s.active with
  | none =>
    simp only [live] at h
    split at h
    · rename_i absent
      cases h
      exact ⟨⟨rfl, by simp [absent]⟩, rfl, rfl⟩
    · cases h
  | some pair =>
    obtain ⟨x, r⟩ := pair
    simp only [live] at h
    split at h
    · rename_i fits
      cases h
      exact ⟨fits, live, rfl⟩
    · cases h

/-- A known-reference observation preserves the receiving state even on mismatch. -/
public theorem observe_read_only (s : State S R T) (x : S) (r : R) :
    (perform s ⟨x, some r⟩).2 = s := by
  unfold perform
  cases s.active with
  | none => simp
  | some pair =>
    obtain ⟨_, _⟩ := pair
    simp only
    split <;> rfl

/-- A live matching binding returns its original reference, regardless
of the current choice of fresh reference. -/
public theorem replay (fits : Accepts q a) (live : s.active = some (a.subject, a.reference)) :
    perform s q = (some {a with tag := s.tag}, s) := by
  unfold perform
  simp only [live]
  exact ite_eq_left fits

/-- A successful exchange of the projected endpoints, including the
client's final cell. This is a possible exchange, not a liveness assertion. -/
public def Delivered (q : Request S R) (a : Ack S R T) : Prop :=
  ∃ s : State S R T, ∀ old : Value (Request S R) (Option (Ack S R T)), ∃ final events,
    (endpointLts (Request := Request S R) (Reply := Option (Ack S R T))).MTr
      (initial (fun req reply => (perform s req).1 = reply) q old) events final ∧
    (∀ role, final.net role = .nil) ∧ final.store .client () = .response q (some a)

/-- The projected exchange admits exactly the acknowledgements of the
typed local session. The witness for sufficiency uses an active binding. -/
public theorem delivered_iff : Delivered q a ↔ Accepts q a := by
  constructor
  · rintro ⟨s, run⟩
    obtain ⟨final, _, path, closed, received⟩ := run (.request q)
    have eq := (completed_trace path closed).2.1.symm.trans received
    have first := (Value.response.inj eq).2
    exact (performed (s := s) (q := q) (t := (perform s q).2) (Prod.ext first rfl)).1
  · intro fits
    let s : State S R T := ⟨some (a.subject, a.reference), a.reference, a.tag⟩
    refine ⟨s, fun old => ?_⟩
    obtain ⟨final, path, heard, done⟩ := exchange_trace (perform := perform) s q old
    refine ⟨final, _, path, done, ?_⟩
    rw [heard, replay (s := s) fits rfl]

/-- The caller can reach acceptance exactly on a projected delivery.
Any path to that acceptance has precisely these two events. -/
public theorem caller_iff {events : List (RequestReply.Event (Request S R) (Ack S R T))} :
    (RequestReply.caller q Accepts).MTr .ready events (.accepted a) ↔
      events = [.request q, .response a] ∧ Delivered q a := by
  rw [delivered_iff]
  refine ⟨RequestReply.accepted_trace, ?_⟩
  rintro ⟨rfl, ok⟩
  exact RequestReply.response_trace ok

/-- A cut just before installation and a cut after installation have
identical caller observations, despite different receiving bindings. -/
public theorem install_cut (x : S) (r : R) (tag : T) :
    let before : State S R T := ⟨none, r, tag⟩
    let after := {before with active := some (x, r)}
    let cmd : Request S R := ⟨x, none⟩
    let visible : List (Event (Request S R) (Option (Ack S R T))) := [.call cmd, .cut cmd]
    before.active ≠ after.active ∧
    ∀ target ∈ [before, after], ∃ events, events.filterMap id = visible ∧
      (network perform cmd Eq).MTr (before, .ready) events (target, .uncertain) := by
  intro before after cmd visible
  have h : perform before cmd = (some ⟨x, r, tag⟩, after) := by simp [perform, before, cmd, after]
  obtain ⟨left, right⟩ := cut_hides_application (advance := Eq) before after _ h
  refine ⟨by simp [before, after], ?_⟩
  intro target mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact left
  · exact right

/-- Retry after a lost success and an intervening change preserving the
binding. The repeated observation can have a different tag. -/
public theorem retained_retry (h : perform s q = (some a, t)) (later : State S R T)
    (kept : later.active = t.active) :
    let repeatAck := some {a with tag := later.tag}
    let visible := [Event.call q, .cut q, .call q, .response q repeatAck]
    (∃ events, events.filterMap id = visible ∧
      (network perform q (fun old new => new.active = old.active)).MTr
        (s, .ready) events (later, .answered repeatAck)) ∧
    (caller q (Supports perform q)).MTr .ready visible (.answered repeatAck) := by
  intro repeatAck visible
  obtain ⟨fits, active, _⟩ := performed h
  obtain ⟨events, calls, path⟩ := recovered_reply_trace
    (advance := fun old new => new.active = old.active)
    s t later _ _ h kept (replay fits (kept.trans active))
  have projected := trace_projection path
  rw [calls] at projected
  exact ⟨⟨events, calls, path⟩, projected⟩

/-- The reply shape alone cannot attest current retention. In a fixed
receiver state, an exact check succeeds precisely for its active binding. -/
public theorem observe_iff (s : State S R T) (x : S) (r : R) :
    perform s ⟨x, some r⟩ = (some ⟨x, r, s.tag⟩, s) ↔ s.active = some (x, r) := by
  constructor
  · intro ok
    exact (performed ok).2.1
  · intro live
    exact replay (a := ⟨x, r, s.tag⟩) ⟨rfl, by simp⟩ live

/-- Two successive registries can admit the same installation subject
and attest different references. The second cannot attest the first
reference on observation, even with identical observation tags. -/
public theorem replaced (x : S) (r other : R) (tag : T) (changed : r ≠ other) :
    let new : State S R T := ⟨some (x, other), r, tag⟩
    Delivered ⟨x, none⟩ ⟨x, r, tag⟩ ∧
    perform new ⟨x, none⟩ = (some ⟨x, other, tag⟩, new) ∧
    perform new ⟨x, some r⟩ = (none, new) ∧
    ¬ Delivered ⟨x, some r⟩ ⟨x, other, tag⟩ := by
  intro new
  simp [delivered_iff, perform, new, Accepts, Ne.symm changed]

/-- A prior acknowledgement can satisfy the static session while failing
to describe this invocation's observation of exactly the same binding. -/
public theorem stale (s : State S R T) (x : S) (r : R) (old : T)
    (live : s.active = some (x, r)) (changed : old ≠ s.tag) :
    Delivered ⟨x, some r⟩ ⟨x, r, old⟩ ∧
    perform s ⟨x, some r⟩ = (some ⟨x, r, s.tag⟩, s) ∧
    ∀ later, perform s ⟨x, some r⟩ ≠ (some ⟨x, r, old⟩, later) := by
  refine ⟨delivered_iff.mpr ⟨rfl, by simp⟩, (observe_iff ..).mpr live, ?_⟩
  exact fun _ actual => changed (performed actual).2.2

end Hydra.Protocol.ReceiptHandoff
