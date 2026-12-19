module

public import HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraNixExecutionLaws.NixExecutionBoundary.Positive
public import HydraNixExecutionLaws.NixExecutionBoundary.Service
public import HydraWorker.ExecutionAuthority.Completion
import HydraFoundationProof.WP
import all HydraNixExecution.NixExecutionBoundary.NamedExecution
public import HydraWorkerLaws.ExecutionAuthority.Completion

/-! The guarded success checks the protected terminal record, performs an
independent live capture, and reads back exactly the proposed bytes. -/

namespace Hydra.Agent.NixExecutionBoundary.NamedDemand

open Lean Hydra.Completion Hydra.Store Hydra.Agent.ExecutionAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : Token}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem decoded {ε α : Type} [ToString ε] {a : α} {raw : Except ε α} {s t : Token}
    (ok : IO.ofExcept raw s = .ok a t) : raw = .ok a ∧ s = t := by
  have hwp := (Spec.ofExcept_IO raw
    (fun r u => r = a → u = t → raw = .ok a ∧ s = t)
    (fun _ _ => True)).le_wp s ⟨fun _ he hr hu => by subst hr hu; exact ⟨he, rfl⟩, fun _ _ => trivial⟩
  rw [EIO.wp_apply_eq, ok] at hwp
  exact hwp rfl rfl

section
set_option experimental.vcgen true

variable {session : Session} {h : DispatchHandle} {s t : Token} {terminal : Terminal}

/-- A returned call of the local executor's joint build routine. -/
public def Built (target : Local) (owner : Subject) (id : Recovery.ExecutionIdentity)
    (work : Work) (text : String) (s t : Token) : Prop :=
  build target owner id work s = .ok text t

/-- One successful child report and one origin capture supply all terminal
rows. Relating the manager reply to the actual child requires the same
deployment link as the scalar command. -/
public theorem built {target owner id work text} (ok : Built target owner id work text s t) :
    ∃ mode link command a b doc chain paths fresh c d,
      ManagerReply target.config (buildUnitName id) work.installable mode (some link) command a b ∧
      command.exitCode = 0 ∧ work.interpret target.client doc command.report = .ok chain ∧
      PublicationEvidence.capturePaths target.config.nix target.client (scope id "joined") paths c =
        .ok fresh d ∧
      ∃ selected : PublicationRefinement.Selected work.request chain fresh,
        let terminal : Terminal := ⟨owner, doc, command.report, rows work selected.result⟩
        terminal.roots = fresh.roots ∧ text = (toJson terminal).compress := by
  unfold Built build at ok
  cases names : work.names <;> rw [names] at ok
  case nil => exact False.elim (by apply Triple.of_ok ok; vcgen)
  dsimp only at ok
  obtain ⟨_, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨doc, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨mode, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨link, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨command, _, joined, ok⟩ := eio_bind_ok ok
  split at ok
  case isFalse => exact False.elim (by apply Triple.of_ok ok; vcgen)
  rename_i zero
  obtain ⟨chain, _, accepted, ok⟩ := eio_bind_ok ok
  obtain ⟨paths, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨fresh, _, captured, ok⟩ := eio_bind_ok ok
  cases selection : PublicationRefinement.select work.request chain fresh <;> rw [selection] at ok
  case none => exact False.elim (by apply Triple.of_ok ok; vcgen)
  rename_i selected
  dsimp only at ok
  split at ok
  case isFalse => exact False.elim (by apply Triple.of_ok ok; vcgen)
  rename_i roots
  obtain ⟨rfl, rfl⟩ := eio_pure_ok ok
  refine ⟨mode, link, command, _, _, doc.json, chain, paths.toArray, fresh, _, _, manager_reply joined,
    eq_of_beq zero, ?_, captured, selected, roots, rfl⟩
  cases interpreted : work.interpret target.client doc.json command.report <;>
    rw [interpreted] at accepted
  · obtain ⟨bad, _⟩ := decoded accepted
    cases bad
  · obtain ⟨ok, _⟩ := decoded accepted
    cases ok
    rfl

/-- A protected read depends on the original managed claim and the full
admission bytes. The numeric occurrence alone would admit aliases. -/
public def Joined (session : Session) (h : DispatchHandle) (terminal : Terminal) : Prop :=
  ∃ claim a b c d, session.journal.read h.key h.dispatch a = .ok (some claim) b ∧
    claim.identity = session.directory.identity (binding h) ∧
    Recorded session.directory (binding h) (toJson terminal).compress c d ∧
    terminal.owner = subject session.origin session.directory.name h ∧
    readReference (subject session.origin session.directory.name h) terminal.reference = some terminal.rows

private theorem optionT_bind_some {α β : Type} {x : OptionT IO α} {k : α → OptionT IO β}
    {v : β} {s t : Token}
    (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  obtain ⟨res, m, hx, hk⟩ := eio_bind_ok ok
  cases res with
  | none => cases (eio_pure_ok hk).1
  | some a => exact ⟨a, m, hx, hk⟩

private theorem optionT_lift_some {α : Type} {x : IO α} {a : α} {s t : Token}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := by
  obtain ⟨val, m, hx, hp⟩ := eio_bind_ok ok
  obtain ⟨hval, rfl⟩ := eio_pure_ok hp
  cases hval
  exact hx

private theorem optionT_guard_some {p : Prop} [Decidable p] {s t : Token}
    (ok : (guard p : OptionT IO Unit).run s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run] at ok
    exact ⟨hp, (eio_pure_ok ok).2⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run] at ok
    have hnone := (eio_pure_ok ok).1
    cases hnone

private theorem optionT_pure_some {α : Type} {o : Option α} {a : α} {s t : Token}
    (ok : (OptionT.mk (pure o) : OptionT IO α).run s = .ok (some a) t) :
    o = some a ∧ s = t := by
  obtain ⟨h1, rfl⟩ := eio_pure_ok ok
  exact ⟨h1, rfl⟩

public theorem retained_joined (ok : session.retained h s = .ok (some terminal) t) :
    Joined session h terminal := by
  unfold Session.retained at ok
  obtain ⟨_, _, _, ok⟩ := optionT_bind_some ok
  obtain ⟨text, _, read, ok⟩ := optionT_bind_some ok
  obtain ⟨decodedVal, _, hDec, ok⟩ := optionT_bind_some ok
  obtain ⟨decoded, rfl⟩ := optionT_pure_some hDec
  obtain ⟨_, _, g1, ok⟩ := optionT_bind_some ok
  obtain ⟨checks, rfl⟩ := optionT_guard_some g1
  obtain ⟨h1, rfl⟩ := eio_pure_ok ok
  cases h1
  unfold recover at read
  obtain ⟨_, _, g2, read⟩ := optionT_bind_some read
  obtain ⟨_, rfl⟩ := optionT_guard_some g2
  obtain ⟨claim, _, lookup, read⟩ := optionT_bind_some read
  obtain ⟨_, _, g3, read⟩ := optionT_bind_some read
  obtain ⟨same, rfl⟩ := optionT_guard_some g3
  obtain ⟨_, _, _, read⟩ := optionT_bind_some read
  exact ⟨claim, _, _, _, _, lookup, same, by rw [checks.1]; exact recorded read,
    checks.2.1, by rw [← checks.2.1]; exact checks.2.2⟩

/-- The guard and terminal reader use the same supplied reservation ledger. -/
public theorem opened {target ledger journal}
    (ok : openSession target ledger journal s = .ok session t) :
    session.ledger = ledger ∧ session.worker.UsesExecution ledger.execution := by
  unfold openSession at ok
  split at ok
  case isFalse => exact False.elim (by apply Triple.of_ok ok; vcgen)
  split at ok
  case h_2 => exact False.elim (by apply Triple.of_ok ok; vcgen)
  split at ok
  case h_2 => exact False.elim (by apply Triple.of_ok ok; vcgen)
  obtain ⟨_, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨_, _, opened, ok⟩ := eio_bind_ok ok
  obtain ⟨h1, rfl⟩ := eio_pure_ok ok
  cases h1
  exact ⟨rfl, (Worker.managed_uses_execution opened).withLaunchCheck _⟩

/-- Both the guarded decision and the independent read are explicitly
required. A successful proposal with a conflicting decision is insufficient. -/
public theorem completed {expected} (ok : session.complete h expected s = .ok (some terminal) t) :
    expected = terminal.reference ∧ Joined session h terminal ∧
    ∃ original fresh a b c result d e, Joined session h original ∧
      original.rows = terminal.rows ∧ original.reference = terminal.reference ∧
      PublicationEvidence.capture session.target.config.nix session.target.client
        (scope (session.directory.identity (binding h)) "completion") original.roots none a = .ok fresh b ∧
      Nonempty (Confirmed (subject session.origin session.directory.name h) original session.target.client fresh) ∧
      session.worker.Guard h (.succeeded terminal.reference) result b c ∧
      (result = .committed ∨ result = .alreadyCommitted) ∧
      session.ledger.read h.key d = .ok (.terminal (.succeeded terminal.reference)) e := by
  unfold Session.complete at ok
  obtain ⟨answer, _, hProp, ok⟩ := optionT_bind_some ok
  have proposed := optionT_lift_some hProp
  split at ok
  case h_2 => exact False.elim (by cases (eio_pure_ok ok).1)
  obtain ⟨_, _, g1, ok⟩ := optionT_bind_some ok
  obtain ⟨accepted, rfl⟩ := optionT_guard_some g1
  obtain ⟨winner, _, read, ok⟩ := optionT_bind_some ok
  obtain ⟨_, _, g2, ok⟩ := optionT_bind_some ok
  obtain ⟨same, rfl⟩ := optionT_guard_some g2
  obtain ⟨h1, rfl⟩ := eio_pure_ok ok
  cases h1
  unfold Session.committed at read
  obtain ⟨_ | finalRecord, _, retained, read⟩ := eio_bind_ok read
  · exact False.elim (by have h := (eio_pure_ok read).1; cases h)
  dsimp only at read
  obtain ⟨observation, _, historical, read⟩ := eio_bind_ok read
  split at read
  case h_2 => exact False.elim (by have h := (eio_pure_ok read).1; cases h)
  split at read
  case isFalse => exact False.elim (by have h := (eio_pure_ok read).1; cases h)
  rename_i present
  obtain ⟨h2, rfl⟩ := eio_pure_ok read
  cases h2
  rw [eq_of_beq present] at historical
  rw [eq_of_beq same] at proposed
  obtain ⟨_, reply, _, _, _, _, _, policy, guard⟩ := Worker.complete_proposed proposed
  unfold Session.classify at policy
  obtain ⟨text, _, hReply, policy⟩ := optionT_bind_some policy
  obtain ⟨_, rfl⟩ := optionT_pure_some hReply
  obtain ⟨original, _, kept, policy⟩ := optionT_bind_some policy
  obtain ⟨_, _, g3, policy⟩ := optionT_bind_some policy
  obtain ⟨matched, rfl⟩ := optionT_guard_some g3
  obtain ⟨fresh, _, hCap, policy⟩ := optionT_bind_some policy
  have captured := optionT_lift_some hCap
  obtain ⟨confirmed, _, hConf, policy⟩ := optionT_bind_some policy
  obtain ⟨_, rfl⟩ := optionT_pure_some hConf
  obtain ⟨equality, rfl⟩ := eio_pure_ok policy
  have references := Evidenced.Decision.succeeded.inj (Option.some.inj equality)
  have first := retained_joined kept
  have last := retained_joined retained
  have rowEquality : original.rows = terminal.rows := by
    obtain ⟨_, _, _, _, _, _, _, _, _, left⟩ := first
    obtain ⟨_, _, _, _, _, _, _, _, _, right⟩ := last
    rw [references, right] at left
    exact (Option.some.inj left).symm
  exact ⟨matched.2.trans references, last, original, fresh, _, _, _, _, _, _, first, rowEquality, references, captured,
    ⟨confirmed⟩, guard, accepted, historical⟩

end

end Hydra.Agent.NixExecutionBoundary.NamedDemand
