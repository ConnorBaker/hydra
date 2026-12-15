module

public import HydraWeb.Jobsets.Notifications
public import HydraAuthority.AuthorityHandoff
import HydraFoundation.EST
import all HydraWeb.Jobsets.Notifications
import all HydraAuthority.AuthorityHandoff
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all Init.System.IO

namespace Hydra.Web.Jobsets.BuildNotifications.Source

open Lean Hydra.Controller Hydra.Completion
open Hydra.Controller.Notifications.BuildDecisions

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem repeat_decode {α : Type} [FromJson α] {bytes : ByteArray} {a : α}
    {s t : Token} (success : decode bytes s = .ok a t) (u : Token) :
    decode bytes u = .ok a u := by
  unfold decode at *
  cases h : String.fromUTF8? bytes with
  | none => rw [h] at success; cases success
  | some text =>
    rw [h] at success
    simp only [IO.ofExcept] at success ⊢
    cases e : (Json.parse text >>= (fromJson? (α := α))) with
    | error => rw [e] at success; cases success
    | ok => rw [e] at success; cases success; rfl

/-- Reproject the same retained selection from another source. The two
completion calls use authorized snapshots along one handoff history. Each
invocation lookup independently returns the original registration. These
are successful getter observations, not claims about availability, page
coverage, or which physical store served either call. -/
public theorem project_after_handoff
    {Entry : Type} {view : List Entry → Authorized.State}
    {before after : AuthorityHandoff.State Entry} {e f : Nat} {xs ys : List Entry}
    {left right : Source} {scopes : Array Scope} {intent : RealizationHandoff.SelectedIntent}
    {key : Key} {row : Event × Payload}
    {a b c d u v w : Token} {scope : ByteArray} {run : JobsetRunRegistry.Run ByteArray ByteArray}
    (allowed : before.CanAuthorize e xs)
    (steps : Relation.ReflTransGen AuthorityHandoff.State.Step (before.authorize e xs allowed) after)
    (served : after.CanAuthorize f ys)
    (valid : ∀ l x, l ++ [x] <+: ys →
      Relation.ReflTransGen Authorized.State.Step (view l) (view (l ++ [x])))
    (named : left.history = right.history)
    (first : left.completion key a = .ok ((view xs).read key) b)
    (second : right.completion key u = .ok ((view ys).read key) v)
    (original : left.byInvocation intent.origin.attempt.invocation b = .ok (some (scope, run)) c)
    (recovered : right.byInvocation intent.origin.attempt.invocation v = .ok (some (scope, run)) w)
    (issued : left.project scopes intent key a = .ok (some row) d) :
    right.project scopes intent key u = .ok (some row) w := by
  have earlier := AuthorityHandoff.State.authorized_reply_survives allowed steps served
  have history := AuthorityHandoff.State.steps_of_prefix valid earlier List.prefix_rfl
  unfold project at issued ⊢
  obtain ⟨_, _, actual, more⟩ := Hydra.EST.bind_ok.mp issued
  rw [first] at actual
  cases actual
  cases known : (view xs).read key with
  | unknown | pending => rw [known] at more; cases more
  | terminal outcome =>
    have later : (view ys).read key = .terminal outcome :=
      Authorized.State.decisions_subset_steps history (a := (key, outcome)) known
    rw [known] at more
    rw [later] at second
    refine Hydra.EST.bind_ok.mpr ⟨_, _, second, ?_⟩
    obtain ⟨_, _, r, rest⟩ := Hydra.EST.bind_ok.mp more
    rw [original] at r
    cases r
    refine Hydra.EST.bind_ok.mpr ⟨_, _, recovered, ?_⟩
    obtain ⟨jobset, t, parsed, next⟩ := Hydra.EST.bind_ok.mp rest
    refine Hydra.EST.bind_ok.mpr ⟨_, _, repeat_decode parsed w, ?_⟩
    split at next <;> try cases next
    rename_i recognized
    simp only [recognized, ↓reduceIte]
    obtain ⟨launch, s, decoded, out⟩ := Hydra.EST.bind_ok.mp next
    refine Hydra.EST.bind_ok.mpr ⟨_, _, repeat_decode decoded w, ?_⟩
    split at out <;> cases out
    rename_i accepted
    simp only [accepted, ↓reduceIte, ← named]
    rfl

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

end Hydra.Web.Jobsets.BuildNotifications.Source
