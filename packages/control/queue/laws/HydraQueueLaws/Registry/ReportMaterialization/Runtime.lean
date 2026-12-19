module

public import HydraQueue.ReportMaterialization.Core
public import HydraQueueLaws.Registry.ReportMaterialization.Ordered
import HydraFoundationProof.WP
import all HydraQueue.ReportMaterialization.Core

/-! Successful and interrupted registration loops in the ordered consumer session. -/

namespace Hydra.Controller.ReportMaterialization.Runtime

open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Completion (Key)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Realization.Registration (Intent)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private abbrev Returns {α : Type} (action : IO α) (value : α) (s t : Token) : Prop :=
  action s = .ok value t

variable {α β γ δ : Type} {s t : Token}

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_apply {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (s : Token) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  cases hx : x s with
  | ok a u => exact EIO.bind_of_ok _ hx
  | error e u => exact EIO.bind_of_error _ hx

private theorem base_pure {α : Type} (x : α) (s : Token) :
    (pure x : BaseIO α) s = ⟨x, s⟩ := by
  apply Triple.BaseIO_of
  vcgen

private theorem base_bind {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (s : Token) :
    (x >>= f) s = f (x s).val (x s).state := by
  cases hx : x s with
  | mk a t =>
    cases hf : f a t with
    | mk b u =>
      apply Triple.BaseIO_of
      vcgen <;> grind

private theorem lift_base_apply {ε α : Type} (x : BaseIO α) (s : Token) :
    (liftM x : EIO ε α) s = .ok (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    apply Triple.ok_of
    vcgen <;> grind

end

private theorem bind_returns {x : IO α} {f : α → IO β} {v : β}
    (h : Returns (x >>= f) v s t) : ∃ a u, Returns x a s u ∧ Returns (f a) v u t := by
  unfold Returns at h ⊢
  cases hx : x s with
  | ok a u =>
    rw [EIO.bind_of_ok _ hx] at h
    exact ⟨a, u, rfl, h⟩
  | error e u =>
    rw [EIO.bind_of_error _ hx] at h
    cases h

private theorem pure_returns {x v : α} (h : Returns (pure x) v s t) : x = v ∧ s = t := by
  unfold Returns at h
  rw [pure_apply] at h
  cases h
  exact ⟨rfl, rfl⟩

private abbrev Out (α : Type) := EST.Out IO.Error IO.RealWorld α

private def ending (out : Out α) (e : Except IO.Error Error) (finish : Error → α) (v : Token) : Prop :=
  match e with
  | .ok reason => out = .ok (finish reason) v
  | .error cause => out = .error cause v

private theorem loop {f : α → Option (Except Error δ) × β →
      IO (ForInStep (Option (Except Error δ) × β))}
    (project : β → γ) (update : γ → α → Option γ)
    {xs : List α} {b : β} {out}
    (h : forIn xs (none, b) f s = out)
    (inv : β → Token → Prop) (start : inv b s)
    (stop : γ → α → Except IO.Error Error → Token → Prop)
    (body : ∀ a b u, inv b u →
      (∃ c v, f a (none, b) u = .ok (.yield (none, c)) v ∧
        update (project b) a = some (project c) ∧ inv c v) ∨
      (∃ e c v, ending (f a (none, b) u) e (fun r => .done (some (.error r), c)) v ∧
        stop (project b) a e v)) :
    (∃ c v, out = .ok (none, c) v ∧ xs.foldlM update (project b) = some (project c) ∧ inv c v) ∨
    (∃ e c v, ending out e (fun r => (some (.error r), c)) v ∧
      ∃ prior a tail z, xs = prior ++ a :: tail ∧ prior.foldlM update (project b) = some z ∧ stop z a e v) := by
  induction xs generalizing b s with
  | nil =>
    rw [List.forIn_nil] at h
    rw [pure_apply] at h
    exact .inl ⟨b, s, h.symm, rfl, start⟩
  | cons a xs ih =>
    rw [List.forIn_cons] at h
    rcases body a b s start with ⟨c, u, ok, step, valid⟩ | ⟨e, c, v, fail, failed⟩
    · erw [EIO.bind_of_ok _ ok] at h
      rcases ih h valid with success | ⟨e, d, w, result, prior, x, tail, z, split, before, lost⟩
      · rw [List.foldlM_cons, step]
        exact .inl success
      · exact .inr ⟨e, d, w, result, a :: prior, x, tail, z, by rw [split]; rfl,
          by rw [List.foldlM_cons, step]; exact before, lost⟩
    · refine .inr ⟨e, c, v, ?_, [], a, xs, project b, rfl, rfl, failed⟩
      subst out
      cases e <;> simp only [ending] at fail ⊢ <;> erw [bind_apply, fail]
      exact pure_apply _ v

variable {Id Input Provenance Event Job Diagnostic Terminal Observation Selection Evidence : Type}
local notation "Table" => Ingestion.ReportTable Id Input Provenance Job Diagnostic Terminal
local notation "Citation" => Core.AcceptedReport Id Input Provenance Job
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Pairs" => Array (Item × Key)

variable [DecidableEq Job] [DecidableEq Diagnostic] [DecidableEq Observation]
    (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation)
    (registry : Registry Attempt (List String) Selection Evidence)
    (attempt : Attempt)
    (select : Core.AcceptedReport Id Input Provenance Job → Array Selection)
    (evidence : Core.AcceptedReport Id Input Provenance Job → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Key → IO Unit)

/-- The selections of one row in their original order. -/
public def requests (report : Option Citation) : List Item :=
  match report with
  | none => []
  | some c => (select c).toList.map (c.intent evidence)

/-- Reproduce the successful classifier and selector, ignoring keys and IO. -/
public def appendRow (prior : Table × List Item) (row : ReportAt Event) :
    Option (Table × List Item) := do
  let (next, report) ← (Core.selectRow observe attempt prior.1
    ⟨row.ordinal, interpret row.report⟩).toOption
  return (next, prior.2 ++ requests select evidence report)

private theorem appends (l : List α) (f : α → β) (acc : List β) :
    l.foldlM (m := Option) (fun xs a => some (xs ++ [f a])) acc = some (acc ++ l.map f) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldlM_cons]
    simpa using ih (acc ++ [f a])

/-- The sequence of positive replies and normally returning callbacks in
the Lean IO semantics. This does not establish durable registry effects. -/
public inductive Rounds (s : Token) : List (Item × Key) → Token → Prop where
  /-- No calls before the first selected intent. -/
  | nil : Rounds s [] s
  /-- A positive reply followed by the corresponding receipt callback. -/
  | push {ps u v w item key}
      (earlier : Rounds s ps u)
      (registered : registry.ensure item u = .ok (.registered key) v)
      (returned : onReceipt item key v = .ok () w) :
      Rounds s (ps ++ [(item, key)]) w

private theorem positive {act : IO α} {a : α}
    (ok : Returns (liftM act.toBaseIO) (.ok a) s t) : act s = .ok a t := by
  unfold Returns at ok
  cases hx : act s with
  | ok b u =>
    have h : (liftM act.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok b) u := by
      erw [lift_base_apply, EIO.toBaseIO_eq_ok.mpr hx]
    rw [h] at ok
    cases ok
    rfl
  | error e u =>
    have h : (liftM act.toBaseIO : IO (Except IO.Error α)) s = .ok (.error e) u := by
      erw [lift_base_apply, EIO.toBaseIO_eq_error.mpr hx]
    rw [h] at ok
    cases ok

private theorem negative {act : IO α} {cause : IO.Error}
    (ok : Returns (liftM act.toBaseIO) (.error cause) s t) : act s = .error cause t := by
  unfold Returns at ok
  cases hx : act s with
  | ok b u =>
    have h : (liftM act.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok b) u := by
      erw [lift_base_apply, EIO.toBaseIO_eq_ok.mpr hx]
    rw [h] at ok
    cases ok
  | error e u =>
    have h : (liftM act.toBaseIO : IO (Except IO.Error α)) s = .ok (.error e) u := by
      erw [lift_base_apply, EIO.toBaseIO_eq_error.mpr hx]
    rw [h] at ok
    cases ok
    rfl

private theorem selected_citation (prior next : Table) (row : ReportAt Event) (c : Citation)
    (ok : Core.selectRow observe attempt prior ⟨row.ordinal, interpret row.report⟩ =
      .ok (next, some c)) :
    c.ordinal = row.ordinal ∧ c.attempt = attempt := by
  unfold Core.selectRow at ok
  repeat' split at ok
  all_goals try contradiction
  all_goals
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.map_eq_some_iff] at ok
    obtain ⟨_, _, _, rfl⟩ := ok
  exact ⟨rfl, rfl⟩

/-- The classifier through the interrupted row, the exact earlier exchanges
and the unanswered call. No information is needed about later rows or
about whether the last call committed. -/
public def Unanswered (prior : Table) (rows : Array (ReportAt Event)) (s t : Token)
    (ordinal : Nat) (cause : IO.Error) (pairs : List (Item × Key)) (item : Item)
    (remaining : List Item) : Prop :=
  ∃ earlier row later z next u, rows.toList = earlier ++ row :: later ∧
    row.ordinal = ordinal ∧ item.ordinal = ordinal ∧ item.origin.attempt = attempt ∧
    earlier.foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some z ∧
    z.2 <+: pairs.map Prod.fst ∧
    appendRow interpret observe attempt select evidence z row =
      some (next, pairs.map Prod.fst ++ item :: remaining) ∧
    Rounds registry onReceipt s pairs u ∧ registry.ensure item u = .error cause t

/-- A returned rejection or IO error ends registration at this request.
Only a throwing callback has a positive key for this last occurrence. -/
public inductive FinalCall (item : Item) (u t : Token) : Except IO.Error Error → Prop where
  /-- The registry reported a conflicting binding for this origin. -/
  | conflict (reply : registry.ensure item u = .ok .conflict t) :
      FinalCall item u t (.ok (.registrationConflict item.ordinal))
  /-- The registry reported that no fresh request identifier was available. -/
  | exhausted (reply : registry.ensure item u = .ok .exhausted t) :
      FinalCall item u t (.ok (.registrationExhausted item.ordinal))
  /-- The registration action raised an IO error. Its durable effect remains unknown. -/
  | unanswered (cause : IO.Error) (reply : registry.ensure item u = .error cause t) :
      FinalCall item u t (.ok (.registrationIO item.ordinal cause))
  /-- The registry returned this key before the receipt callback raised an IO error. -/
  | callback (key : Key) (v : Token) (cause : IO.Error)
      (reply : registry.ensure item u = .ok (.registered key) v)
      (failed : onReceipt item key v = .error cause t) :
      FinalCall item u t (.error cause)

/-- The row either fails classification before any request or supplies the
next request after the normally returned callbacks. Remaining selections
belong to this row only. Later rows need not even classify. -/
public def Stopped (prior : Table) (rows : Array (ReportAt Event)) (s t : Token)
    (reason : Except IO.Error Error) (pairs : List (Item × Key)) : Prop :=
  ∃ first row later z, rows.toList = first ++ row :: later ∧
    first.foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some z ∧
    ((∃ e, reason = .ok e ∧
        Core.selectRow observe attempt z.1 ⟨row.ordinal, interpret row.report⟩ = .error e ∧
        z.2 = pairs.map Prod.fst ∧ Rounds registry onReceipt s pairs t) ∨
      ∃ item rest next u, item.ordinal = row.ordinal ∧ item.origin.attempt = attempt ∧
        z.2 <+: pairs.map Prod.fst ∧
        appendRow interpret observe attempt select evidence z row =
          some (next, pairs.map Prod.fst ++ item :: rest) ∧
        Rounds registry onReceipt s pairs u ∧ FinalCall registry onReceipt item u t reason)

private theorem registerRows_result (prior : Table) (rows : Array (ReportAt Event)) {out}
    (ok : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s = out) :
    (∃ next pairs t, out = .ok (.ok (next, pairs)) t ∧
      rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
        some (next, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList t) ∨
    (∃ e t pairs, ending out e Except.error t ∧
      Stopped interpret observe registry attempt select evidence onReceipt prior rows s t e pairs) := by
  unfold Core.registerRows at ok
  erw [bind_apply] at ok
  generalize h : (forIn rows _ _ : IO _) s = outer at ok
  rw [← Array.forIn_toList] at h
  have result := loop (fun (x : Table × Pairs) => (x.1, x.2.toList.map Prod.fst))
    (appendRow interpret observe attempt select evidence) h
    (fun x v => Rounds registry onReceipt s x.2.toList v) .nil
    (fun z row e w => ∃ ps, (∃ r, e = .ok r ∧
        Core.selectRow observe attempt z.1 ⟨row.ordinal, interpret row.report⟩ = .error r ∧
        z.2 = List.map Prod.fst ps ∧ Rounds registry onReceipt s ps w) ∨
      ∃ item rest next u, item.ordinal = row.ordinal ∧ item.origin.attempt = attempt ∧
        z.2 <+: List.map Prod.fst ps ∧
        appendRow interpret observe attempt select evidence z row =
          some (next, List.map Prod.fst ps ++ item :: rest) ∧
        Rounds registry onReceipt s ps u ∧ FinalCall registry onReceipt item u w e) (by
      intro row b v previous
      obtain ⟨before, earlier⟩ := b
      dsimp only
      cases classified : Core.selectRow observe attempt before ⟨row.ordinal, interpret row.report⟩ with
      | ok result =>
        obtain ⟨after, _ | c⟩ := result
        · dsimp only
          erw [EIO.bind_of_ok _ (pure_apply _ v)]
          exact .inl ⟨(after, earlier), v, by dsimp only; exact pure_apply _ v,
            by simp [appendRow, classified, Except.toOption, requests], previous⟩
        · obtain ⟨atRow, atAttempt⟩ := selected_citation interpret observe attempt before after row c classified
          dsimp only
          erw [bind_apply]
          erw [pure_apply]
          dsimp only
          erw [bind_apply]
          generalize inner : (forIn (select c) _ _ : IO _) v = innerOut
          rw [← Array.forIn_toList] at inner
          have rowResult := loop (fun (ps : Pairs) => ps.toList.map Prod.fst)
            (fun xs a => some (xs ++ [c.intent evidence a])) inner
            (fun ps v => Rounds registry onReceipt s ps.toList v) previous
            (fun xs a e w => ∃ ps u, xs = List.map Prod.fst ps ∧
              Rounds registry onReceipt s ps u ∧ FinalCall registry onReceipt (c.intent evidence a) u w e) (by
              intro a ps u earlier'
              dsimp only
              erw [bind_apply]
              generalize call : (liftM (registry.ensure (c.intent evidence a)).toBaseIO : IO _) u = reply
              cases reply with
              | error =>
                erw [lift_base_apply] at call
                cases call
              | ok reply w =>
                cases reply with
                | error cause =>
                  exact .inr ⟨.ok (.registrationIO row.ordinal cause), ps, w,
                    by dsimp only [ending]; exact pure_apply _ w, _, u, rfl,
                    earlier', by rw [← atRow]; exact .unanswered cause (negative call)⟩
                | ok answer =>
                  cases answer with
                  | conflict =>
                    exact .inr ⟨.ok (.registrationConflict row.ordinal), ps, w,
                      by dsimp only [ending]; exact pure_apply _ w, _, u, rfl,
                      earlier', by rw [← atRow]; exact .conflict (positive call)⟩
                  | exhausted =>
                    exact .inr ⟨.ok (.registrationExhausted row.ordinal), ps, w,
                      by dsimp only [ending]; exact pure_apply _ w, _, u, rfl,
                      earlier', by rw [← atRow]; exact .exhausted (positive call)⟩
                  | registered key =>
                    dsimp only
                    erw [bind_apply]
                    cases callback : onReceipt (c.intent evidence a) key w with
                    | ok x y =>
                      cases x
                      exact .inl ⟨ps.push (_, key), y, by dsimp only; exact pure_apply _ y, by simp, by
                        rw [Array.toList_push]; exact .push earlier' (positive call) callback⟩
                    | error cause y =>
                      exact .inr ⟨.error cause, ps, y, by dsimp only [ending], _, u, rfl, earlier',
                        .callback key w cause (positive call) callback⟩)
          rcases rowResult with ⟨ps, w, rfl, order, valid⟩ | ⟨e, ps, w, finish, pre, a, pending, z, parts, fold, stop⟩
          · rw [appends] at order
            exact .inl ⟨(after, ps), w, by dsimp only; exact pure_apply _ w, by
              simp [appendRow, classified, Except.toOption, requests, Option.some.inj order], valid⟩
          · obtain ⟨pairs, u, order, history, missed⟩ := stop
            rw [appends] at fold
            refine .inr ⟨e, (after, ps), w, ?_, pairs, .inr ⟨c.intent evidence a,
              pending.map (c.intent evidence), after, u, atRow, atAttempt,
              ⟨_, (Option.some.inj fold).trans order⟩, ?_, history, missed⟩⟩
            · cases e with
              | ok r =>
                simp only [ending] at finish ⊢
                rw [finish]
                exact pure_apply _ w
              | error cause =>
                simp only [ending] at finish ⊢
                rw [finish]
            · simp [appendRow, classified, Except.toOption, requests, parts, ← order, ← Option.some.inj fold]
      | error failure =>
        exact .inr ⟨.ok failure, (before, earlier), v,
          by dsimp only [ending]; exact pure_apply _ v, _, .inl ⟨_, rfl, rfl, rfl, previous⟩⟩)
  rcases result with ⟨⟨table, pairs⟩, t, rfl, fold, valid⟩ | ⟨e, c, t, finish, pre, row, tail, z, parts, fold, pairs, stop⟩
  · dsimp only at ok
    rw [pure_apply] at ok
    exact .inl ⟨table, pairs, t, ok.symm, fold, valid⟩
  · refine .inr ⟨e, t, pairs, ?_, pre, row, tail, z, parts, fold, stop⟩
    cases e <;> simp only [ending] at finish ⊢ <;> rw [finish] at ok <;>
      dsimp only at ok <;> (try rw [pure_apply] at ok) <;> exact ok.symm

/-- The successful IO loop returns exactly the classifier's table and the
ordered requests, including every repeated selection. -/
public theorem registerRows_returns (prior : Table) (rows : Array (ReportAt Event))
    (next : Table) (pairs : Pairs)
    (ok : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      .ok (.ok (next, pairs)) t) :
    rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
      some (next, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList t := by
  rcases registerRows_result interpret observe registry attempt select evidence onReceipt
      prior rows ok with ⟨_, _, _, eq, fold, valid⟩ | ⟨e, _, _, eq, _⟩
  · cases eq
    exact ⟨fold, valid⟩
  · cases e <;> cases eq

/-- This loop has no uncaught IO failure except a receipt callback after
a positive reply. Returned page errors and exceptions stay distinct. -/
public theorem registerRows_stopped (prior : Table) (rows : Array (ReportAt Event))
    (reason : Except IO.Error Error)
    (failed : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      match reason with
      | .ok e => .ok (.error e) t
      | .error cause => .error cause t) :
    ∃ pairs, Stopped interpret observe registry attempt select evidence onReceipt prior rows s t reason pairs := by
  rcases registerRows_result interpret observe registry attempt select evidence onReceipt
      prior rows failed with ⟨_, _, _, eq, _⟩ | ⟨e, _, pairs, eq, stop⟩
  · cases reason <;> cases eq
  · cases reason <;> cases e <;> cases eq <;> exact ⟨pairs, stop⟩

/-- A registration IO error locates the invocation in the exact ordered
selection prefix, regardless of whether later rows would be accepted. -/
public theorem registerRows_lost (prior : Table) (rows : Array (ReportAt Event))
    (n : Nat) (cause : IO.Error)
    (failed : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      .ok (.error (.registrationIO n cause)) t) :
    ∃ pairs item rest, Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t n cause pairs item rest := by
  obtain ⟨pairs, first, row, later, z, split, fold, stop⟩ := registerRows_stopped
    interpret observe registry attempt select evidence onReceipt prior rows (.ok (.registrationIO n cause)) failed
  rcases stop with ⟨_, eq, classified, _⟩ | ⟨item, rest, next, u, ord, producer, starts, step, history, last⟩
  · cases eq
    unfold Core.selectRow at classified
    repeat' split at classified
    all_goals cases classified
  · cases last with
    | unanswered _ lost =>
      exact ⟨pairs, item, rest, first, row, later, z, next, u, split, ord.symm,
        rfl, producer, fold, starts, step, history, lost⟩
variable {Source : Type}
local notation "Checkpoint" => Core.State Source Id Input Provenance Event Job Diagnostic Terminal
local notation "Page" => Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence

/-- The actual step polls once, selects from just those fresh rows, and
returns the corresponding receipts. Finishing the table is a separate
consequence of observing the terminal marker. -/
public theorem step_returns [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (prior : Checkpoint) (limit : Nat) (page : Page)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s =
      .ok (.ok page) t) :
    ∃ progress u table, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      progress.reports.toList.foldlM
        (appendRow interpret observe prior.cursor.attempt select evidence) (prior.table, []) =
        some (table, page.registrations.toList.map Prod.fst) ∧
      Rounds registry onReceipt u page.registrations.toList t ∧
      page.state.cursor = progress.cursor ∧
      page.state.table = (match progress.cursor.outcome with
        | none => table
        | some outcome => table.finish outcome) := by
  unfold Core.step at ok
  obtain ⟨reply, u, poll, rest⟩ := bind_returns ok
  cases reply with
  | error => cases (pure_returns rest).1
  | ok progress =>
    obtain ⟨_, _, h, rest'⟩ := bind_returns rest
    obtain ⟨rfl, rfl⟩ := pure_returns h
    obtain ⟨result, _, reg, last⟩ := bind_returns rest'
    cases result with
    | error => cases (pure_returns last).1
    | ok pair =>
      obtain ⟨table, pairs⟩ := pair
      obtain ⟨_, _, h, finish⟩ := bind_returns last
      obtain ⟨rfl, rfl⟩ := pure_returns h
      obtain ⟨order, rounds⟩ := registerRows_returns interpret observe registry prior.cursor.attempt
        select evidence onReceipt prior.table progress.reports table pairs reg
      refine ⟨progress, _, table, poll, ?_⟩
      dsimp only at finish
      cases e : progress.cursor.outcome <;> rw [e] at finish <;>
        obtain ⟨eq, rfl⟩ := pure_returns finish <;>
        cases eq <;> exact ⟨order, rounds, rfl, rfl⟩

open Hydra.Protocol.ReportMaterialization.Ordered (Prefix session round success prefix_trace checkpoint_iff)

/-- A throwing per-receipt callback follows an observed positive reply.
The ordered session stops with this key secured under the supplied receipt
interpretation, even on the last selection. No callback delivery or durable
external effect follows from this IO observation. -/
public theorem registerRows_callback (prior : Table) (rows : Array (ReportAt Event))
    (cause : IO.Error)
    (failed : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      .error cause t) :
    ∃ first row later next items item rest key u v,
      rows.toList = first ++ row :: later ∧
      (first ++ [row]).foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
        some (next, items) ∧
      item.ordinal = row.ordinal ∧ item.origin.attempt = attempt ∧
      ∃ p : Prefix items (item :: rest),
        Rounds registry onReceipt s p.returned u ∧
        registry.ensure item u = .ok (.registered key) v ∧ onReceipt item key v = .error cause t ∧
        p.returned.length < items.length ∧
        ∀ (recorded : Item → Key → Prop) (guard : Prop),
          (∀ pair ∈ p.returned ++ [(item, key)], recorded pair.1 pair.2) →
          (session items recorded guard).MTr .ready
            ((.page :: p.returned.flatMap round) ++ [.request item, .receipt item key, .callbackFailed])
            (.stopped (insert item p.seen) (insert item p.seen)) := by
  obtain ⟨pairs, first, row, later, z, split, fold, stop⟩ := registerRows_stopped
    interpret observe registry attempt select evidence onReceipt prior rows (.error cause) failed
  rcases stop with ⟨_, eq, _⟩ | ⟨item, rest, next, u, ord, producer, _, step, history, last⟩
  · contradiction
  cases last with
  | callback key v _ reply thrown =>
    let p : Prefix (pairs.map Prod.fst ++ item :: rest) (item :: rest) := ⟨pairs, rfl⟩
    refine ⟨first, row, later, next, _, item, rest, key, u, v, split, ?_, ord, producer,
      p, history, reply, thrown, by simp [p], ?_⟩
    · simp only [List.foldlM_append, fold, List.foldlM_cons, List.foldlM_nil,
        Option.bind_eq_bind, Option.bind_some, step]
      rfl
    · intro recorded guard kept
      have priorKeys : ∀ pair ∈ p.returned, recorded pair.1 pair.2 :=
        fun pair h => kept pair (List.mem_append_left _ h)
      have lastKey : recorded item key := kept (item, key) (by simp)
      exact (Cslib.LTS.MTr.append_iff _).mpr ⟨_, prefix_trace p priorKeys,
        .stepL (.request p) (.stepL (.receipt p lastKey) (.stepL (.callbackFailed p key) .refl))⟩

private theorem run_base {act : IO α} {f : Except IO.Error α → BaseIO β} (u : Token) :
    (act.toBaseIO >>= f) u = match act u with
      | .ok x v => f (.ok x) v
      | .error e v => f (.error e) v := by
  rw [base_bind]
  cases hx : act u with
  | ok x v => rw [EIO.toBaseIO_eq_ok.mpr hx]
  | error e v => rw [EIO.toBaseIO_eq_error.mpr hx]

omit [DecidableEq Job] [DecidableEq Diagnostic] in
/-- The page gate used by `consume` skips only empty batches. If notification
throws, the observed exception and old checkpoint survive together. -/
public theorem notify_result (prior : Checkpoint) (page : Page) (notify : Page → IO Unit) (u : Token) :
    let result := Core.notify prior page notify u
    (result.val = (page.state, .ok ()) ∧
      ((page.registrations.toList = [] ∧ result.state = u) ∨
        (page.registrations.toList ≠ [] ∧ notify page u = .ok () result.state))) ∨
    (∃ e, page.registrations.toList ≠ [] ∧ notify page u = .error e result.state ∧
      result.val = (prior, .error (.io e))) := by
  unfold Core.notify
  dsimp only
  split
  · rename_i h
    rw [base_pure]
    exact .inl ⟨rfl, .inl ⟨by simpa using h, rfl⟩⟩
  · rename_i h
    have nonempty : page.registrations.toList ≠ [] := by simpa using h
    simp only [run_base]
    cases call : notify page u with
    | ok a w => cases a; dsimp only; rw [base_pure]; exact .inl ⟨rfl, .inr ⟨nonempty, rfl⟩⟩
    | error e w => dsimp only; rw [base_pure]; exact .inr ⟨e, nonempty, rfl, rfl⟩

/-- A successful materialization step followed by the consumer's actual
notification gate has an ordered session trace over the classifier's
selection list. The fold fixes the items and the guard checks the polled cursor.
The external interpretation of the positive replies remains a premise.
The failure alternative retains the exact old checkpoint despite all
receipts and individual callbacks having returned. -/
public theorem ordered_checkpoint [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (prior : Checkpoint) (limit : Nat) (page : Page)
    (notify : Page → IO Unit) (recorded : Item → Key → Prop)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s =
      .ok (.ok page) t)
    (kept : ∀ pair ∈ page.registrations.toList, recorded pair.1 pair.2) :
    ∃ progress u table items, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      Rounds registry onReceipt u page.registrations.toList t ∧
      progress.reports.toList.foldlM
        (appendRow interpret observe prior.cursor.attempt select evidence) (prior.table, []) =
        some (table, items) ∧
      ∃ p : Prefix items [], p.returned = page.registrations.toList ∧
        let result := Core.notify prior page notify t
        let consumer := session items recorded (page.state.cursor = progress.cursor)
        (result.val = (page.state, .ok ()) ∧
          (page.registrations.toList = [] ∨ notify page t = .ok () result.state) ∧
          consumer.MTr .ready (success p.returned) (.checkpointed p)) ∨
        (∃ e, notify page t = .error e result.state ∧ result.val = (prior, .error (.io e)) ∧
          consumer.MTr .ready ((.page :: p.returned.flatMap round) ++ [.pageFailed])
            (.stopped p.seen p.seen)) := by
  obtain ⟨progress, u, table, poll, order, rounds, cursor, _⟩ :=
    step_returns interpret observe registry select evidence onReceipt reader prior limit page ok
  let p : Prefix (page.registrations.toList.map Prod.fst) [] := ⟨page.registrations.toList, by simp⟩
  refine ⟨progress, u, table, _, poll, rounds, order, p, rfl, ?_⟩
  rcases notify_result prior page notify t with ⟨accepted, empty | returned⟩ | ⟨e, present, failed, retained⟩
  · exact .inl ⟨accepted, .inl empty.1, (checkpoint_iff _ _).mpr ⟨rfl, cursor, kept⟩⟩
  · exact .inl ⟨accepted, .inr returned.2, (checkpoint_iff _ _).mpr ⟨rfl, cursor, kept⟩⟩
  · exact .inr ⟨e, failed, retained, (Cslib.LTS.MTr.append_iff _).mpr
      ⟨_, prefix_trace p kept, .stepL (.pageFailed p present) .refl⟩⟩

end Hydra.Controller.ReportMaterialization.Runtime
