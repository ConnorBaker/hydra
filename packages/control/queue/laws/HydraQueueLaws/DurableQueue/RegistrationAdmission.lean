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
public import HydraFoundationProof.WP
public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Lean.Data.Json
import all HydraQueue.DurableQueue.Cursor
import all HydraQueue.DurableQueue.HeldRound
import all HydraQueue.DurableQueue.RegistrationBinding
import all HydraQueue.DurableQueue.RegistrationPage
import all HydraQueue.DurableQueue.RegistrationAdmission
import all HydraQueue.DurableQueue.EnrollmentPlacements
import all HydraQueue.DurableQueue.RealizationEnrollment

namespace Hydra.Controller.DurableQueue

/-! ### Bounded cursor pagination -/

/-- Translating `observe`, `read`, `visit`, and the cursor's `advance` action
along a monad homomorphism commutes with `WindowCursorM.withPageM`. -/
public theorem WindowCursorM.map_withPageM {m n : Type → Type} [Monad m] [Monad n]
    [LawfulMonad n] {α β : Type} (f : ∀ {γ}, m γ → n γ) (h : Cslib.IsMonadHom m n f)
    (observe : m (WindowCursorM m)) (read : Option String → m (Array α × Option String))
    (visitM : Array α → (m β → m β) → m β) (visitN : Array α → (n β → n β) → n β)
    (hvisit : ∀ rows (kM : m β → m β) (kN : n β → n β),
      (∀ x, f (kM x) = kN (f x)) → f (visitM rows kM) = visitN rows kN) :
    f (WindowCursorM.withPageM observe read visitM) =
      WindowCursorM.withPageM (@WindowCursorM.map m n f <$> f observe)
        (fun after => f (read after)) visitN := by
  simp only [WindowCursorM.withPageM, h.map_bind, map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1; funext cursor; simp only [WindowCursorM.map]; congr 1; funext ⟨_, marker⟩
  apply hvisit; intro _; cases marker <;> simp [h.map_bind, discard, h.map_mapConst]

/-- Characterization of `ReaderT` pagination when `visit` preserves the reader
homomorphism. -/
public theorem WindowCursorM.withPageM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (observe : ReaderT ρ m (WindowCursorM (ReaderT ρ m)))
    (read : Option String → ReaderT ρ m (Array α × Option String))
    (visit : Array α → (ReaderT ρ m β → ReaderT ρ m β) → ReaderT ρ m β)
    (visitM : Array α → (m β → m β) → m β) (r : ρ)
    (hvisit : ∀ rows kM kN, (∀ x, (kM x).run r = kN (x.run r)) → (visit rows kM).run r = visitM rows kN) :
    (WindowCursorM.withPageM observe read visit).run r =
      WindowCursorM.withPageM (@WindowCursorM.map (ReaderT ρ m) m (fun x => x.run r) <$> observe.run r)
        (fun after => (read after).run r) visitM :=
  WindowCursorM.map_withPageM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl))
    observe read visit visitM hvisit

/-- Characterization of `ExceptT` pagination: an `observe` or `read` error
aborts before any visit or cursor advance. -/
public theorem WindowCursorM.withPageM_exceptT {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (observe : ExceptT ε m (WindowCursorM (ExceptT ε m)))
    (read : Option String → ExceptT ε m (Array α × Option String))
    (visit : Array α → (ExceptT ε m β → ExceptT ε m β) → ExceptT ε m β) :
    (WindowCursorM.withPageM observe read visit).run =
      (observe.run >>= fun
        | .ok cursor => (read cursor.after).run >>= fun
          | .ok (rows, marker) =>
            (visit rows fun next => do
              if let some token := marker then discard <| cursor.advance token
              next).run
          | .error e => pure (.error e)
        | .error e => pure (.error e)) := by
  simp only [WindowCursorM.withPageM, ExceptT.run_bind]
  congr 1; funext res; cases res with
  | error => rfl | ok => dsimp only; congr 1; funext res; cases res <;> rfl

/-- Characterization of `StateT` pagination threading state through `observe`,
`read`, and `visit` (including `advance` when a marker is present). -/
public theorem WindowCursorM.withPageM_stateT {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (observe : StateT σ m (WindowCursorM (StateT σ m)))
    (read : Option String → StateT σ m (Array α × Option String))
    (visit : Array α → (StateT σ m β → StateT σ m β) → StateT σ m β) (s : σ) :
    (WindowCursorM.withPageM observe read visit).run s =
      (observe.run s >>= fun (cursor, u) => (read cursor.after).run u >>= fun ((rows, marker), v) =>
        (visit rows fun next => do
          if let some token := marker then discard <| cursor.advance token
          next).run v) := by
  rfl

/-- Pure trace events for bounded cursor pagination. -/
public inductive CursorEvent (α : Type) where
  | observe (after : Option String)
  | read (after : Option String) (rows : Array α) (marker : Option String)
  | visit (rows : Array α)
  | advance (token : String)
  | finish
  deriving DecidableEq, Repr

/-- Pure execution trace for cursor pagination. -/
public abbrev CursorTrace (α : Type) := List (CursorEvent α)

/-- Pagination without a marker never calls `advance`, even in `ExceptT`. -/
public theorem WindowCursorM.trace_no_marker {α : Type}
    (after : Option String) (rows : Array α) (err : String) (tr : CursorTrace α) :
    (WindowCursorM.withPageM (m := StateT (CursorTrace α) (Except String))
      (fun t => .ok (⟨after, fun _ _ => .error err, false⟩, t ++ [.observe after]))
      (fun a t => .ok ((rows, none), t ++ [.read a rows none]))
      (fun rs k t => do let ((), t') ← k (fun t'' => .ok ((), t'' ++ [.finish])) (t ++ [.visit rs]); pure ((), t'))).run tr =
      .ok ((), tr ++ [.observe after, .read after rows none, .visit rows, .finish]) := by
  simp [WindowCursorM.withPageM, StateT.run, StateT.bind, Except.bind, Except.pure, bind, pure, List.append_assoc]

/-- Pagination with a marker runs `observe`, `read`, `visit`, `advance`, and
`finish` in exact order. -/
public theorem WindowCursorM.trace_with_marker {α : Type}
    (after : Option String) (rows : Array α) (token : String) (won : Bool) (tr : CursorTrace α) :
    (WindowCursorM.withPageM (m := StateT (CursorTrace α) Id)
      (fun t => (⟨after, fun tok t' => (won, t' ++ [.advance tok]), false⟩, t ++ [.observe after]))
      (fun a t => ((rows, some token), t ++ [.read a rows (some token)]))
      (fun rs k t => k (fun t'' => ((), t'' ++ [.finish])) (t ++ [.visit rs]))).run tr =
      ((), tr ++ [.observe after, .read after rows (some token), .visit rows, .advance token, .finish]) := by
  simp [WindowCursorM.withPageM, StateT.run, StateT.bind, StateT.map, bind, pure, discard, Functor.mapConst, List.append_assoc]

/-- A failing `read` aborts pagination before `visit` or `advance`. -/
public theorem WindowCursorM.trace_read_error {α : Type}
    (after : Option String) (err : String) (tr : CursorTrace α) :
    (WindowCursorM.withPageM (m := ExceptT String (StateT (CursorTrace α) Id))
      (ExceptT.lift (fun t => (⟨after, fun tok => ExceptT.lift (fun t' => (true, t' ++ [.advance tok])), false⟩,
        t ++ [.observe after])))
      (fun _ => ExceptT.mk (fun t => (.error err, t)))
      (fun rs k => do ExceptT.lift (fun t => ((), t ++ [.visit rs])); k (ExceptT.lift (fun t => ((), t ++ [.finish]))))).run.run tr =
      (.error err, tr ++ [.observe after]) := by
  simp [WindowCursorM.withPageM, ExceptT.run_bind, ExceptT.lift, ExceptT.mk, StateT.run]; rfl

/-! ### Held rounds -/

namespace HeldRound

open Hydra.Completion
open Hydra.WP Std.WP

section
variable {role : Role} {pin : LedgerLineage}
set_option experimental.vcgen true

/-- Once all visits have joined on a page with a marker, verification
precedes the revision comparison. Either error propagates. Both a winning
and a losing reply precede any one-shot error for unavailable visits. -/
public theorem run_joined (source : Source role pin) (visit : Grant role pin → IO Unit)
    (verify : IO Unit) (once : Bool) {s cursor u rows token v failed w}
    (seen : source.observe s = .ok cursor u) (page : source.read cursor.after u = .ok (rows, some token) v)
    (joined : consider visit rows v = .ok failed w) :
    let result := run source visit verify once s
    match verify w with
    | .error cause t => result = .error cause t
    | .ok () x => match cursor.advance token x with
      | .error cause t => result = .error cause t
      | .ok _ t => if failed && once then ∃ cause, result = .error cause t else result = .ok () t := by
  dsimp only; cases hv : verify w with
  | error cause t => dsimp only; apply Triple.error_of; unfold run WindowCursor.withPage; vcgen <;> grind
  | ok u x =>
    cases u; dsimp only; cases ha : cursor.advance token x with
    | error cause t => dsimp only; apply Triple.error_of; unfold run WindowCursor.withPage; vcgen <;> grind
    | ok _ t =>
      dsimp only; by_cases hfail : (failed && once) = true
      · simp only [hfail, ↓reduceIte]; apply Triple.exists_error_of; unfold run WindowCursor.withPage; vcgen <;> grind
      · simp only [hfail, Bool.false_eq_true, ↓reduceIte]; apply Triple.ok_of; unfold run WindowCursor.withPage; vcgen <;> grind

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
  apply Triple.of_ok ok; unfold placements; vcgen <;> try (exfalso; grind)
  subst_vars; rename_i decoded _ hdec; dsimp only [decoded] at hdec
  cases hutf : String.fromUTF8? intent.evidence <;> simp [hutf] at hdec
  case some text =>
    cases hparse : Json.parse text <;> simp [hparse, Bind.bind, Except.bind] at hdec
    case ok json =>
      cases hobj : json.getObj? <;> simp [hobj] at hdec
      case ok fields =>
        cases hjoint : (fields.contains "jointReport" || isJointSelection intent.origin.selection) with
        | true => simp_all; exact (nonempty (Except.ok.inj hdec).symm).elim
        | false => cases hrows : (Capacity.Mode.named limits).decodePlacements json <;> simp_all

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
  apply Triple.of_ok ok; unfold turn; simp only [keep, Bool.false_eq_true, ↓reduceIte, registrationBounds]
  vcgen <;> grind

/-- A new turn reads the source's high-water mark before the page.
Legacy anchors still use the original scheduler bounds. -/
public theorem RegistrationSource.fresh {source : RegistrationSource} {previous retained cut work u v}
    (refresh : freshCut previous retained = true) (ok : source.turn previous retained u = .ok (cut, work) v) :
    ∃ high a, source.latest u = .ok high a ∧ high ≠ some 0 ∧ cut = high.getD 0 ∧
      (if cut == 0 then pure #[] else source.readPage (registrationBounds previous retained cut).1 cut) a = .ok work v := by
  apply Triple.of_ok ok; unfold turn; simp only [refresh, ↓reduceIte, registrationBounds]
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
public theorem guardGrant_checked {check : Call → IO Bool} {store : ReservedStore UInt64 UInt64 String Decision Read}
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
