module

public import Hydra.Protocol.ReceiptHandoff
import all Hydra.Protocol.ReceiptHandoff
import all Hydra.Protocol.AuthorityCall

/-!
One operation in a single receiving registry. Keep its subject and reference
fixed across retries. Before preparation these describe one prospective
binding. A successful check is external evidence. It does not make a whole
receive atomic or protect the result until delivery.
-/

namespace Hydra.Protocol.ReceiptHandoff.Retention

open AuthorityCall

/-- Durable binding state and registration of its indirect roots. -/
public inductive Phase where
  /-- No durable binding yet. -/
  | absent
  /-- Prepared with at least one missing root. -/
  | pending
  /-- All required roots registered. -/
  | active
  /-- The tombstone takes precedence even during physical cleanup. -/
  | released
  deriving DecidableEq

variable {S R T : Type}

/-- A durable lookup finds a reference even after release. -/
@[expose] public def history (r : R) (p : Phase) : Option R :=
  if p = .absent then none else some r

/-- Given a successful store check, a receive can install or repair.
An observation must find the existing exact binding. -/
@[expose] public noncomputable def attempt (x : S) (r : R) (tag : T) (p : Phase)
    (q : Request S R) : Option (Ack S R T) × Phase := by
  classical
  exact if p ≠ .released ∧ (p = .active ∨ q.expected = none) ∧ Accepts q ⟨x,r,tag⟩
    then (some ⟨x,r,tag⟩, .active) else (none, p)

/-- Observation cannot complete a preparation. -/
public theorem observe_iff (x : S) (r : R) (tag : T) (p : Phase) :
    attempt x r tag p ⟨x,some r⟩ = (some ⟨x,r,tag⟩, .active) ↔ p = .active := by
  cases p <;> simp [attempt, Accepts]

/-- A receive can repair with the original reference. -/
public theorem repair (x : S) (r : R) (tag : T) :
    attempt x r tag .pending ⟨x,none⟩ = (some ⟨x,r,tag⟩, .active) ∧
    attempt x r tag .pending ⟨x,some r⟩ = (none, .pending) := by
  simp [attempt, Accepts]

/-- Every positive decision supplies the exact existing unary exchange. -/
public theorem projected {x : S} {r : R} {tag : T} {p after : Phase}
    {q : Request S R} {a : Ack S R T}
    (ok : attempt x r tag p q = (some a, after)) :
    a = ⟨x,r,tag⟩ ∧ after = .active ∧ Delivered q a := by
  unfold attempt at ok
  split at ok
  · rename_i valid
    cases ok
    exact ⟨rfl, rfl, delivered_iff.mpr valid.2.2⟩
  · cases ok

/-- Independent activity in the same history while disconnected. -/
public inductive Change : Phase → Phase → Prop where
  /-- A new check without a binding change. -/
  | unchanged (p : Phase) : Change p p
  /-- Durable preparation before any root registration. -/
  | reserve : Change .absent .pending
  /-- An authorized installation or repair. -/
  | install : Change .pending .active
  /-- Loss of a physical root with the binding still durable. -/
  | loss : Change .active .pending
  /-- End a prepared operation, including one never made active. -/
  | cancel : Change .pending .released
  /-- End an active operation before cleaning up its roots. -/
  | release : Change .active .released

/-- A tag stands for an independently successful store check at this
attempt. Without one no acknowledgement can be computed. -/
@[expose] public noncomputable def handle (x : S) (r : R) (state : Phase × Option T)
    (q : Request S R) : Option (Ack S R T) × (Phase × Option T) :=
  match state.2 with
  | none => (none, state)
  | some tag =>
    let (answer, next) := attempt x r tag state.1 q
    (answer, next, some tag)

/-- Cuts allow a sequence of changes and a new check. -/
public noncomputable abbrev session (x : S) (r : R) (q : Request S R) (T : Type) :=
  network (handle (T := T) x r) q (fun old new => Change old.1 new.1)

private theorem frozen {x : S} {r : R} {q : Request S R} {state : Phase × Option T}
    (stop : state.1 = .released) : handle x r state q = (none, state) := by
  rcases state with ⟨p, _ | tag⟩
  · rfl
  · change p = .released at stop
    simp [handle, attempt, stop]

private theorem terminal {p q : Phase} (move : Change p q) (stop : p = .released) :
    q = .released := by cases move <;> simp_all

/-- Every positive reply uses the supplied check tag at its decision
point, and its entire visible trace follows the caller session. -/
public theorem answered {x : S} {r : R} {q : Request S R} {s final}
    {start : Connection (handle (T := T) x r) q} {events} {a : Ack S R T}
    (path : (session x r q T).MTr (s, start) events (final, .answered (some a)))
    (fresh : start = .ready ∨ start = .uncertain) :
    a.subject = x ∧ a.reference = r ∧ final = (.active, some a.tag) ∧ Delivered q a ∧
    (caller q (Supports (handle (T := T) x r) q)).MTr start.phase
      (events.filterMap id) (.answered (some a)) := by
  obtain ⟨⟨p, _ | tag⟩, _, done⟩ := delivered_at path fresh
  · cases done
  cases actual : attempt x r tag p q with
  | mk reply stage =>
    simp only [handle, actual, Prod.mk.injEq] at done
    obtain ⟨rfl,rfl⟩ := done
    obtain ⟨rfl,rfl,possible⟩ := projected actual
    exact ⟨rfl,rfl,rfl,possible,trace_projection path⟩

/-- Every prefix from a tombstone preserves it, including hidden steps,
in-flight operations and executions with no reply. -/
public theorem closed {x : S} {r : R} {q : Request S R} {events}
    {s t : World (handle (T := T) x r) q}
    (path : (session x r q T).MTr s events t) (stop : s.1.1 = .released) :
    t.1.1 = .released := by
  induction path with
  | refl => exact stop
  | stepL first _ ih =>
    apply ih
    cases first with
    | apply performed =>
      rw [frozen stop] at performed
      cases performed
      exact stop
    | disconnected moved => exact terminal moved stop
    | _ => exact stop

/-- No new call or disconnected retry can obtain a positive reply after
release, even with fresh evidence and intervening changes. This excludes
responses already computed before release. -/
public theorem after_release {x : S} {r : R} {q : Request S R} {check : Option T}
    {start : Connection (handle (T := T) x r) q} {events final answer}
    (path : (session x r q T).MTr ((.released, check), start) events (final, .answered answer))
    (fresh : start = .ready ∨ start = .uncertain) :
    answer = none ∧ final.1 = .released := by
  have stop : final.1 = .released := closed path rfl
  refine ⟨?_, stop⟩
  cases answer with
  | none => rfl
  | some _ =>
    have live := (answered path fresh).2.2.1
    simp [live] at stop

/-- With successful checks available, history, receive and read-only
observation distinguish exactly the four phases. -/
public theorem distinguish (x : S) (r : R) (tag : T) (p q : Phase) :
    (history r p = history r q ∧
      (attempt x r tag p ⟨x,none⟩).1 = (attempt x r tag q ⟨x,none⟩).1 ∧
      (attempt x r tag p ⟨x,some r⟩).1 = (attempt x r tag q ⟨x,some r⟩).1) ↔ p = q := by
  cases p <;> cases q <;> simp [history, attempt, Accepts]

/-- One lost installation response can precede a checked repair after root
loss or refusal after release. The common prefix includes the computed
response, excluding cuts before installation. -/
public theorem lost_reply (x : S) (r : R) (first next : T) :
    let q : Request S R := ⟨x, none⟩
    let net := session x r q T
    let active := (Phase.active, some first)
    let retry := fun p answer final =>
      net.MTr (active, .uncertain) [none] ((p, some next), .uncertain) ∧
      net.MTr ((p, some next), .uncertain)
        [some (.call q), none, some (.response q answer)] ((final, some next), .answered answer)
    (∃ supported, net.MTr ((.absent, some first), .ready) [some (.call q), none]
        (active, .computed (some ⟨x,r,first⟩) supported) ∧
      net.MTr (active, .computed (some ⟨x,r,first⟩) supported)
        [some (.cut q)] (active, .uncertain)) ∧
    retry .pending (some ⟨x,r,next⟩) .active ∧ retry .released none .released := by
  intro q net active retry
  have install : handle x r (.absent, some first) q =
      (some ⟨x,r,first⟩, active) := by simp [handle, attempt, q, Accepts, active]
  have fixed : handle x r (.pending, some next) q =
      (some ⟨x,r,next⟩, .active, some next) := by simp [handle, q, (repair x r next).1]
  have stopped : handle x r (.released, some next) q = (none, .released, some next) :=
    frozen rfl
  exact ⟨⟨⟨_, _, install⟩, .stepL (.send _) (.stepL (.apply install) .refl),
      .stepL (.cutAfter _ _ _) .refl⟩,
    ⟨.stepL (.disconnected Change.loss) .refl,
      .stepL (.retry _) (.stepL (.apply fixed) (.stepL (.deliver _ _ _) .refl))⟩,
    ⟨.stepL (.disconnected Change.release) .refl,
      .stepL (.retry _) (.stepL (.apply stopped) (.stepL (.deliver _ _ _) .refl))⟩⟩

/-- A previously possible acknowledgement still passes the unary caller's
correlation rule after release. A tombstone prevents producing it again.
Forgetting the tombstone and treating the slot as empty allows the same
installation, even with the original reference and tag. -/
public theorem rollback (x : S) (r : R) (tag : T) :
    let q : Request S R := ⟨x, none⟩
    let a : Ack S R T := ⟨x, r, tag⟩
    history r .released = some r ∧
    Delivered ⟨x, some r⟩ a ∧
    attempt x r tag .released q = (none, .released) ∧
    attempt x r tag .pending q = (some a, .active) ∧
    perform ⟨none, r, tag⟩ q = (some a, ⟨some (x, r), r, tag⟩) := by
  simp [history, delivered_iff, Accepts, attempt, perform]

end Hydra.Protocol.ReceiptHandoff.Retention
