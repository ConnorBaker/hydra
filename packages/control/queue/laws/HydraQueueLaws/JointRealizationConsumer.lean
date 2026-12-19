module

public import HydraQueue.JointRealizationConsumer
public import HydraWorker.Protocol.WorkerControl.Joint
import all HydraWorker.Protocol.WorkerControl.Joint
public import HydraCompletionApi.ReservedEvidence
public import HydraFoundationProof.WP
import all HydraQueue.JointRealizationConsumer

namespace Hydra.Controller.JointRealizationConsumer

open Hydra.Completion Hydra.Protocol.WorkerControl.Joint

open Hydra.Agent.Control (DispatchHandle)

open WorkerDispatch (Grant)

open Hydra.WP Std.WP

variable {R T : Type} [DecidableEq R] [DecidableEq T]

section
set_option experimental.vcgen true

omit [DecidableEq T] in
public theorem Client.correlated {c : Client R T} {g cmd reply s t}
    (ok : c.call g cmd s = .ok (some reply) t) :
    accepts c.valid c.retained ⟨c.route, g.handle, cmd⟩ reply = true := by
  apply Triple.of_ok ok
  unfold call Port.call
  vcgen
  all_goals grind [Except.toOption]

omit [DecidableEq T] in
private theorem Client.call_spec (c : Client R T) (g : Grant) (cmd : Command R)
    (post : Option (Reply R T) → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (c.call g cmd)
      (fun s =>
        (∀ r s', c.call g cmd s = .ok r s' →
          (match r with
           | some reply => accepts c.valid c.retained ⟨c.route, g.handle, cmd⟩ reply = true
           | none => True) →
          post r s') ∧
        (∀ e s', c.call g cmd s = .error e s' → eposts e s'))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_
  rw [EIO.wp_apply_eq]
  cases hxs : c.call g cmd s with
  | ok r s' =>
    refine hok r s' hxs ?_
    cases r with
    | none => trivial
    | some reply => exact Client.correlated hxs
  | error e s' => exact herr e s' hxs

/-- The request only returned a slot after saving the same successor and
observing the same committed reference on both sides of the worker reply. -/
public def Client.Settled (c : Client R T) (g : Grant) (r : R) (successor : T)
    (s t : World) : Prop :=
  ∃ a b d e f released,
    c.save g.handle r successor s = .ok () a ∧
    c.saved g.handle r a = .ok (some successor) b ∧
    c.authority.read g.handle.key b = .ok (.terminal (.succeeded r)) d ∧
    c.call g (.settle r) d = .ok (some (.settlement r (.settled released))) e ∧
    c.authority.read g.handle.key e = .ok (.terminal (.succeeded r)) f ∧
    c.held g f = .ok false t

private theorem Client.settled {c : Client R T} {g r successor s t result}
    (success : Result.Positive result)
    (ok : c.settle g r successor s = .ok result t) :
    result = .settled r successor ∧ c.Settled g r successor s t := by
  apply Triple.of_ok ok
  unfold settle
  vcgen [Client.call_spec]
  all_goals try grind [Result.Positive]
  · subst_vars
    have hacc := ‹accepts _ _ ⟨_, _, .settle _⟩ _ = true›
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨_, hsel, _⟩ := hacc
    subst hsel
    cases ‹Bool›
    · dsimp +zetaDelta at *
      exact ⟨_, _, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
    · contradiction

/-- A live handoff requires an independent check of the terminal ledger
and a correlated historical reply before retention and settlement. -/
public def Client.Handoff (c : Client R T) (g : Grant) (r : R) (successor : T)
    (s t : World) : Prop :=
  ∃ a b d e,
    c.authority.read g.handle.key s = .ok (.terminal (.succeeded r)) a ∧
    c.call g .read a = .ok (some (.historical r)) b ∧
    c.held g b = .ok true d ∧
    c.call g (.retain r) d = .ok (some (.retained r successor)) e ∧
    c.Settled g r successor e t

/-- The saved successor is checked against the same dispatch and reference.
This read does not assert that the successor is still active. -/
public def Client.Historical (c : Client R T) (g : Grant) (r : R) (successor : T)
    (s t : World) : Prop :=
  ∃ a b d,
    c.authority.read g.handle.key s = .ok (.terminal (.succeeded r)) a ∧
    c.call g .read a = .ok (some (.historical r)) b ∧
    c.valid ⟨c.route, g.handle, .read⟩ r = true ∧
    c.held g b = .ok false d ∧
    c.saved g.handle r d = .ok (some successor) t ∧
    c.retained ⟨c.route, g.handle, .retain r⟩ r successor = true

private theorem Client.finished {c : Client R T} {g r s t result}
    (success : Result.Positive result)
    (ok : c.finish g r s = .ok result t) :
    ∃ successor, (result = .settled r successor ∧ c.Handoff g r successor s t) ∨
      (result = .historical r successor ∧ c.Historical g r successor s t) := by
  apply Triple.of_ok ok
  unfold finish
  vcgen [Client.call_spec]
  all_goals try grind [Result.Positive]
  · subst_vars
    have hacc := ‹accepts _ _ ⟨_, _, .read⟩ _ = true›
    simp only [accepts, Bool.and_eq_true] at hacc
    cases ‹Bool›
    · dsimp +zetaDelta at *
      exact ⟨_, .inr ⟨rfl, _, _, _, ‹_›, ‹_›, hacc.2, ‹_›, ‹_›, ‹_›⟩⟩
    · simp at ‹(!true) = true›
  · subst_vars
    have hacc := ‹accepts _ _ ⟨_, _, .retain _⟩ _ = true›
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨_, ⟨hreq, _⟩, _⟩ := hacc
    subst hreq
    cases ‹Bool›
    · simp at ‹¬(!false) = true›
    · dsimp +zetaDelta at *
      obtain ⟨rfl, hsettled⟩ := Client.settled success ‹c.settle g _ _ _ = .ok _ _›
      exact ⟨_, .inl ⟨rfl, _, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, hsettled⟩⟩

/-- The fresh branch checks a held, runnable dispatch and proposes exactly
the reference returned ready. Recovery may instead observe the terminal
record directly, without discarding the original grant. -/
public def Client.Committed (c : Client R T) (g : Grant) (r : R) (s t : World) : Prop :=
  c.authority.read g.handle.key s = .ok (.terminal (.succeeded r)) t ∨
  ∃ a b d e,
    c.authority.read g.handle.key s = .ok .pending a ∧
    c.held g a = .ok true b ∧
    c.authority.dispatch g.handle.key b = .ok (some g.handle.dispatch) d ∧
    c.call g .advance d = .ok (some (.ready r)) e ∧
    c.call g (.commit r) e = .ok (some (.accepted r)) t

-- Both successful outcomes must pass through finish. A fresh worker
-- commit may already have lost its hold when that check runs.

private theorem Client.fresh {c : Client R T} {g s a t} {result : Result R T}
    (success : Result.Positive result)
    (pending : c.authority.read g.handle.key s = .ok .pending a)
    (ok : c.advance g a = .ok result t) :
    ∃ r u, c.Committed g r s u ∧ c.finish g r u = .ok result t := by
  apply Triple.of_ok ok
  unfold advance
  vcgen [Client.call_spec]
  all_goals try grind [Result.Positive]
  · subst_vars
    have hacc := ‹accepts _ _ ⟨_, _, .commit _⟩ _ = true›
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨_, hsel, _⟩ := hacc
    subst hsel
    exact ⟨_, _, .inr ⟨_, _, _, _, pending, ‹_›, ‹_›, ‹_›, ‹_›⟩, ‹_›⟩

private theorem Client.visit_finish {c : Client R T} {call s t} {result : Result R T}
    (success : Result.Positive result)
    (ok : c.visit call s = .ok result t) :
    ∃ g a b d r, c.verify s = .ok () a ∧
      WorkerDispatch.recover c.authority call a = .ok (.granted g) b ∧
      c.Committed g r b d ∧ c.finish g r d = .ok result t := by
  apply Triple.of_ok ok
  unfold visit
  vcgen
  all_goals try grind [Result.Positive]
  · subst_vars
    obtain ⟨r, u, hcomm, hfin⟩ := Client.fresh success ‹c.authority.read _ _ = .ok .pending _› ‹c.advance _ _ = .ok _ _›
    exact ⟨_, _, _, _, r, ‹_›, ‹_›, hcomm, ‹_›⟩
  · subst_vars
    exact ⟨_, _, _, _, _, ‹_›, ‹_›, .inl ‹_›, ‹_›⟩

end

/-- One winning receipt connects both branches of a successful visit to
the same dispatch, exact terminal reference and saved successor. -/
public theorem Client.visit_settled {c : Client R T} {call s t r successor}
    (ok : c.visit call s = .ok (.settled r successor) t) :
    ∃ g a b d, c.verify s = .ok () a ∧
      WorkerDispatch.recover c.authority call a = .ok (.granted g) b ∧
      c.Committed g r b d ∧ c.Handoff g r successor d t := by
  obtain ⟨_, _, _, _, _, v, grant, committed, done⟩ :=
    Client.visit_finish (result := .settled r successor) trivial ok
  obtain ⟨_, ⟨same, handoff⟩ | ⟨same, _⟩⟩ := Client.finished (result := .settled r successor) trivial done
  · cases same
    exact ⟨_, _, _, _, v, grant, committed, handoff⟩
  cases same

/-- Historical recovery can follow a fresh proposal or an already terminal
read. The observations identify neither a settling party nor live roots. -/
public theorem Client.visit_historical {c : Client R T} {call s t r successor}
    (ok : c.visit call s = .ok (.historical r successor) t) :
    ∃ g a b d, c.verify s = .ok () a ∧
      WorkerDispatch.recover c.authority call a = .ok (.granted g) b ∧
      c.Committed g r b d ∧ c.Historical g r successor d t := by
  obtain ⟨_, _, _, _, _, v, grant, committed, done⟩ :=
    Client.visit_finish (result := .historical r successor) trivial ok
  obtain ⟨_, ⟨same, _⟩ | ⟨same, history⟩⟩ := Client.finished (result := .historical r successor) trivial done
  · cases same
  cases same
  exact ⟨_, _, _, _, v, grant, committed, history⟩

end Hydra.Controller.JointRealizationConsumer
