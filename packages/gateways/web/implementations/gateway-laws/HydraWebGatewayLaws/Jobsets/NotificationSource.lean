module

public import HydraWeb.Jobsets.NotificationBinding
public import HydraAuthorityLaws.AuthorityHandoff
import HydraFoundationProof.WP
import all HydraWeb.Jobsets.NotificationSource
import all HydraWeb.Jobsets.NotificationBinding
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

namespace Hydra.Web.Jobsets.BuildNotifications

open Hydra.Controller Hydra.Completion
open Hydra.Controller.Notifications.BuildDecisions

/-- The typed producer preserves every field of the v1 key and payload,
including the exact event kind and all three terminal spellings. -/
public theorem Decision.toV1_eq (d : Decision) :
    d.toV1 =
      (⟨d.history, d.scope.1, d.scope.2, d.origin.attempt.invocation.toNat,
        d.origin.attempt.number.toNat, d.key.request.toNat, d.key.generation.toNat, "build-decision"⟩,
       ⟨d.origin.name, d.origin.selection, match d.outcome with
         | .succeeded => "success"
         | .failed => "failure"
         | .cancelled => "cancelled"⟩) := by
  cases d with
  | mk history scope origin key outcome => cases outcome <;> rfl

namespace Source

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem repeat_selections {α : Type} {result : Except String α} {a : α}
    {s t : Token} (success : IO.ofExcept result s = .ok a t) (u : Token) :
    IO.ofExcept result u = .ok a u := by
  cases result with
  | error => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok success; vcgen; simp_all
  | ok val =>
    have hval : val = a := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      exact (show val = a ∧ s = t from by apply Triple.of_ok success; vcgen <;> simp_all).1
    subst hval
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen <;> simp_all)

/-- Reproject the same retained selection from another source. The two
completion calls use authorized snapshots along one handoff history. Each
invocation lookup independently returns the original registration. These
are successful getter observations, not claims about availability, page
coverage, or which physical store served either call. -/
public theorem project_after_handoff
    {Entry : Type} {view : List Entry → Authorized.State}
    {before after : AuthorityHandoff.State Entry} {e f : Nat} {xs ys : List Entry}
    {left right : Source} {scopes : Array Scope} {intent : RealizationHandoff.SelectedIntent}
    {key : Key} {row : Decision}
    {a b c d u v w : Token} {run : Registration}
    (allowed : before.CanAuthorize e xs)
    (steps : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize e xs allowed) after)
    (served : after.CanAuthorize f ys)
    (valid : ∀ l x, l ++ [x] <+: ys →
      Relation.ReflTransGen Authorized.State.Step (view l) (view (l ++ [x])))
    (named : left.history = right.history)
    (first : left.completion key a = .ok ((view xs).read key) b)
    (second : right.completion key u = .ok ((view ys).read key) v)
    (original : left.byInvocation intent.origin.attempt.invocation b = .ok (some run) c)
    (recovered : right.byInvocation intent.origin.attempt.invocation v = .ok (some run) w)
    (issued : left.project scopes intent key a = .ok (some row) d) :
    right.project scopes intent key u = .ok (some row) w := by
  have earlier := AuthorityHandoff.State.authorized_reply_survives allowed steps served
  have history := AuthorityHandoff.State.steps_of_prefix valid earlier List.prefix_rfl
  have step {α β : Type} {x : IO α} {f : α → IO β} {b' : β} {u0 v0 : Token}
      (hx : (x >>= f) u0 = .ok b' v0) : ∃ x0 w0, x u0 = .ok x0 w0 ∧ f x0 w0 = .ok b' v0 := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  unfold project at issued ⊢
  rw [Hydra.WP.EIO.bind_of_ok _ first] at issued
  rw [Hydra.WP.EIO.bind_of_ok _ second]
  cases known : (view xs).read key with
  | unknown | pending =>
    rw [known] at issued
    exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok issued; vcgen; simp_all
  | terminal outcome =>
    have later : (view ys).read key = .terminal outcome :=
      Authorized.State.decisions_subset_steps history (a := (key, outcome)) known
    rw [known] at issued
    rw [later]
    dsimp only at issued ⊢
    rw [Hydra.WP.EIO.bind_of_ok _ original] at issued
    rw [Hydra.WP.EIO.bind_of_ok _ recovered]
    cases recognized : scopes.contains run.scope
    · exfalso; simp only [recognized, Bool.false_eq_true, ↓reduceIte] at issued
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok issued; vcgen; contradiction
    simp only [recognized, ↓reduceIte] at issued ⊢
    obtain ⟨selections, s, decoded, out⟩ := step issued
    rw [Hydra.WP.EIO.bind_of_ok _ (repeat_selections decoded w)]
    cases accepted : (run.attempt == intent.origin.attempt &&
        selections.any fun s => s.name == intent.origin.name && s.output == intent.origin.selection)
    · exfalso; simp only [accepted, Bool.false_eq_true, ↓reduceIte] at out
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok out; vcgen
    simp only [accepted, ↓reduceIte] at out
    simp only [↓reduceIte, ← named]
    have hok : some (⟨left.history, run.scope, intent.origin, key, outcome⟩ : Decision) = some row ∧ s = d := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      apply Triple.of_ok out
      vcgen <;> simp_all
    rw [hok.1]
    open Hydra.WP Std.WP in set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)

/-- Copies of a pending assignment can decide differently at the same
epoch. Both snapshots authorize locally, but the second cannot follow the
first protected observation in one handoff history. -/
public theorem copied_assignment :
    let key : Key := ⟨0, 0⟩
    let pending := ((Authorized.State.empty.reserve key).assign key none).2
    let fork := fun d : Outcome =>
      (⟨⟨⟨7, [d]⟩, [d], List.prefix_rfl⟩, .serving⟩ : AuthorityHandoff.State Outcome)
    let left := pending.resolve key 0 .failed
    let right := pending.resolve key 0 .succeeded
    left.1 = .committed ∧ left.2.read key = .terminal .failed ∧
    right.1 = .committed ∧ right.2.read key = .terminal .succeeded ∧
    (fork .succeeded).CanAuthorize 7 [.succeeded] ∧
    ∃ allowed : (fork .failed).CanAuthorize 7 [.failed],
      ¬ Relation.ReflTransGen AuthorityHandoff.State.Step
        ((fork .failed).authorize 7 [.failed] allowed) (fork .succeeded) := by
  intro key pending fork left right
  have served (d : Outcome) : (fork d).CanAuthorize 7 [d] :=
    ⟨⟨(by intro h; cases h), rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, served _, served _, fun steps => ?_⟩
  have prefixLog := AuthorityHandoff.State.authorized_reply_survives (served .failed) steps (served .succeeded)
  simp at prefixLog

end Source

end Hydra.Web.Jobsets.BuildNotifications
