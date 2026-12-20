module

public import HydraFoundationProof.WP
public import HydraQueue.ReportMaterialization.Core
public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
import all HydraQueue.ReportMaterialization.Core
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! Successful, interrupted, and resumed registration loops in the ordered consumer session. -/

namespace Hydra.Controller.ReportMaterialization.Runtime

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Protocol.ReportMaterialization.Ordered (Prefix session round success prefix_trace checkpoint_iff)
open Hydra.Realization.Registration (Intent Origin)
open Hydra.WP Std.WP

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

/-- The sequence of positive replies and normally returning callbacks in
the Lean IO semantics. This does not establish durable registry effects. -/
public inductive Rounds (s : World) : List (Item × Key) → World → Prop where
  /-- No calls before the first selected intent. -/
  | nil : Rounds s [] s
  /-- A positive reply followed by the corresponding receipt callback. -/
  | push {ps u v w item key}
      (earlier : Rounds s ps u)
      (registered : registry.ensure item u = .ok (.registered key) v)
      (returned : onReceipt item key v = .ok () w) :
      Rounds s (ps ++ [(item, key)]) w

private theorem selected_citation (prior next : Table) (row : ReportAt Event) (c : Citation)
    (ok : Core.selectRow observe attempt prior ⟨row.ordinal, interpret row.report⟩ =
      .ok (next, some c)) :
    c.ordinal = row.ordinal ∧ c.attempt = attempt := by
  unfold Core.selectRow at ok
  repeat' split at ok
  all_goals simp at ok
  obtain ⟨_, _, _, rfl⟩ := ok
  exact ⟨rfl, rfl⟩

/-- The classifier through the interrupted row, the exact earlier exchanges
and the unanswered call. No information is needed about later rows or
about whether the last call committed. -/
public def Unanswered (prior : Table) (rows : Array (ReportAt Event)) (s t : World)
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
public inductive FinalCall (item : Item) (u t : World) : Except IO.Error Error → Prop where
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
  | callback (key : Key) (v : World) (cause : IO.Error)
      (reply : registry.ensure item u = .ok (.registered key) v)
      (failed : onReceipt item key v = .error cause t) :
      FinalCall item u t (.error cause)

/-- The row either fails classification before any request or supplies the
next request after the normally returned callbacks. Remaining selections
belong to this row only. Later rows need not even classify. -/
public def Stopped (prior : Table) (rows : Array (ReportAt Event)) (s t : World)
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

private theorem stopped_of_call {prior : Table} {rows : Array (ReportAt Event)}
    {first : List (ReportAt Event)} {row : ReportAt Event} {later : List (ReportAt Event)}
    {table accepted : Table} {obs : Citation} {pairs innerPairs : List (Item × Key)}
    {selPref selSuff : List Selection} {sel : Selection} {s u t : World} {reason : Except IO.Error Error}
    (hsplit : rows.toList = first ++ row :: later)
    (hfold : first.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
      some (table, pairs.map Prod.fst))
    (hsel : Core.selectRow observe attempt table ⟨row.ordinal, interpret row.report⟩ =
      .ok (accepted, some obs))
    (hselSplit : (select obs).toList = selPref ++ sel :: selSuff)
    (hitems : pairs.map Prod.fst ++ selPref.map (obs.intent evidence) = innerPairs.map Prod.fst)
    (hrounds : Rounds registry onReceipt s innerPairs u)
    (hcall : obs.ordinal = row.ordinal → FinalCall registry onReceipt (obs.intent evidence sel) u t reason) :
    Stopped interpret observe registry attempt select evidence onReceipt prior rows s t reason innerPairs := by
  obtain ⟨atRow, atAttempt⟩ := selected_citation interpret observe attempt table accepted row obs hsel
  refine ⟨first, row, later, (table, pairs.map Prod.fst), hsplit, hfold,
    .inr ⟨obs.intent evidence sel, selSuff.map (obs.intent evidence), accepted, u,
      atRow, atAttempt, ⟨_, hitems⟩, ?_, hrounds, hcall atRow⟩⟩
  simp [appendRow, hsel, Except.toOption, requests, hselSplit, ← hitems, List.append_assoc]

private theorem registerRows_triple (prior : Table) (rows : Array (ReportAt Event)) (s : World) :
    Triple (Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt)
      (fun u => u = s)
      (fun res t => match res with
        | .ok (next, pairs) =>
          rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
            some (next, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList t
        | .error e =>
          ∃ pairs, Stopped interpret observe registry attempt select evidence onReceipt prior rows s t (.ok e) pairs)
      (fun cause t =>
        ∃ pairs, Stopped interpret observe registry attempt select evidence onReceipt prior rows s t (.error cause) pairs) := by
  unfold Core.registerRows
  set_option experimental.vcgen true in vcgen
  case inv1 =>
    exact fun pref suff ⟨ret, table, pairs⟩ w =>
      (ret = none ∧
        pref.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
          some (table, pairs.toList.map Prod.fst) ∧
        Rounds registry onReceipt s pairs.toList w) ∨
      (∃ e, ret = some (.error e) ∧ suff = [] ∧
        ∃ ps, Stopped interpret observe registry attempt select evidence onReceipt prior rows s w (.ok e) ps)
  case inv2 =>
    rename_i pref cur suff hsplit ret table pairs w0 hinv hsel obs hobs
    exact fun selPref selSuff ⟨ret2, innerPairs⟩ w =>
      (ret2 = none ∧
        pairs.toList.map Prod.fst ++ selPref.map (obs.intent evidence) = innerPairs.toList.map Prod.fst ∧
        Rounds registry onReceipt s innerPairs.toList w) ∨
      (∃ e, ret2 = some (.error e) ∧ selSuff = [] ∧
        ∃ ps, Stopped interpret observe registry attempt select evidence onReceipt prior rows s w (.ok e) ps)
  case vc1 => exact .inl ⟨rfl, rfl, .nil⟩
  case vc8 =>
    dsimp only at *
    rcases ‹_ ∧ List.foldlM _ _ _ = some _ ∧ _ ∨ _› with ⟨h1, hfold, _⟩ | ⟨_, h1, _, _⟩
    · rcases ‹_ ∧ _ ++ _ = _ ∧ _ ∨ _› with ⟨h2, hitems, hrounds⟩ | ⟨_, h2, _, _⟩
      · refine .inl ⟨rfl, ?_, ?_⟩
        · dsimp only [registrations]
          rw [Array.toList_push, List.map_append, List.map_append, List.map_singleton,
            ← List.append_assoc, hitems]; rfl
        · dsimp only [registrations]
          rw [Array.toList_push]
          cases ‹Except.ok _ = Except.ok _›
          exact .push hrounds ‹_› ‹_›
      · simp_all
    · simp_all
  case vc12 => cases ‹Except.ok _ = Except.error _›
  case vc7 =>
    dsimp only at *
    rcases ‹_ ∧ List.foldlM _ _ _ = some _ ∧ _ ∨ _› with ⟨h1, hfold, _⟩ | ⟨_, h, _, _⟩
    · rcases ‹_ ∧ _ ++ _ = _ ∧ _ ∨ _› with ⟨h2, hitems, hrounds⟩ | ⟨_, h, _, _⟩
      · refine .inl ⟨rfl, ?_, hrounds⟩
        simp_all [appendRow, Except.toOption, requests]
      · simp_all
    · simp_all
  case vc14 =>
    dsimp only at *
    rcases ‹_ ∨ _› with ⟨h, hfold, hrounds⟩ | ⟨_, h, _, _⟩
    · refine .inl ⟨rfl, ?_, hrounds⟩
      have hnone : ‹Option Citation› = none := by cases h' : ‹Option Citation› <;> simp_all
      simp_all [appendRow, Except.toOption, requests]
    · simp_all
  case vc15 =>
    dsimp only at *
    rcases ‹_ ∨ _› with ⟨h, hfold, hrounds⟩ | ⟨_, h, _, _⟩
    · exact .inr ⟨_, rfl, rfl, _, _, _, _, _, by simpa using ‹ForIn.toList rows = _›,
        hfold, .inl ⟨_, rfl, ‹_›, rfl, hrounds⟩⟩
    · simp_all
  all_goals
    dsimp only at *
    first
    | (rcases ‹_ ∧ List.foldlM _ _ _ = some _ ∧ _ ∨ _› with ⟨h1, hfold, _⟩ | ⟨_, h1, _, _⟩
       · rcases ‹_ ∧ _ ++ _ = _ ∧ _ ∨ _› with ⟨h2, hitems, hrounds⟩ | ⟨_, h2, _, _⟩
         · subst selected
           try cases ‹Except.ok _ = Except.ok _›
           first
           | exact ⟨_, stopped_of_call interpret observe registry attempt select evidence onReceipt
               (by simpa using ‹ForIn.toList rows = _›) hfold ‹_›
               (by simpa using ‹ForIn.toList (select _) = _›) hitems hrounds (fun _ => .callback _ _ _ ‹_› ‹_›)⟩
           | exact .inr ⟨_, rfl, rfl, _, stopped_of_call interpret observe registry attempt select evidence onReceipt
               (by simpa using ‹ForIn.toList rows = _›) hfold ‹_›
               (by simpa using ‹ForIn.toList (select _) = _›) hitems hrounds
               (fun atRow => by
                 first
                 | exact atRow ▸ FinalCall.conflict ‹_›
                 | exact atRow ▸ FinalCall.exhausted ‹_›
                 | exact atRow ▸ FinalCall.unanswered _ ‹_›)⟩
         · simp_all
       · simp_all)
    | (cases ‹Except Error (Table × Pairs)› <;>
        rcases ‹_ ∨ _› with ⟨h, _, _⟩ | ⟨e, h, _, ps, hstop⟩ <;> simp_all)
    | (rcases ‹_ ∨ _› with ⟨h, _, _⟩ | ⟨e, h, _, ps, hstop⟩ <;> simp_all)

variable {s t : World}

/-- The successful IO loop returns exactly the classifier's table and the
ordered requests, including every repeated selection. -/
public theorem registerRows_returns (prior : Table) (rows : Array (ReportAt Event))
    (next : Table) (pairs : Pairs)
    (ok : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      .ok (.ok (next, pairs)) t) :
    rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
      some (next, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList t := by
  have hwp := (registerRows_triple interpret observe registry attempt select evidence onReceipt prior rows s).le_wp s rfl
  rwa [EIO.wp_apply_eq, ok] at hwp

/-- This loop has no uncaught IO failure except a receipt callback after
a positive reply. Returned page errors and exceptions stay distinct. -/
public theorem registerRows_stopped (prior : Table) (rows : Array (ReportAt Event))
    (reason : Except IO.Error Error)
    (failed : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      match reason with
      | .ok e => .ok (.error e) t
      | .error cause => .error cause t) :
    ∃ pairs, Stopped interpret observe registry attempt select evidence onReceipt prior rows s t reason pairs := by
  have hwp := (registerRows_triple interpret observe registry attempt select evidence onReceipt prior rows s).le_wp s rfl
  cases reason <;> rwa [EIO.wp_apply_eq, failed] at hwp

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
  · cases last with | unanswered _ lost =>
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
  apply Triple.of_ok ok
  unfold Core.step
  set_option experimental.vcgen true in
  vcgen <;> subst_vars <;>
    first
    | cases ‹Except.error _ = Except.ok page›
    | (cases ‹Except.ok _ = Except.ok page›
       obtain ⟨order, rounds⟩ := registerRows_returns interpret observe registry _
         select evidence onReceipt prior.table _ _ _ ‹_›
       refine ⟨_, _, _, ‹_›, order, rounds, rfl, ?_⟩
       dsimp only; split
       · first | rfl | (rename_i hOut _ _ _ heq; cases hOut.symm.trans heq)
       · first | exact (‹∀ o : Terminal, _ = some o → False› _ ‹_›).elim |
           (rename_i hOut _ _ _ _ heq; cases hOut.symm.trans heq; rfl))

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
  cases last with | callback key v _ reply thrown =>
    let p : Prefix (pairs.map Prod.fst ++ item :: rest) (item :: rest) := ⟨pairs, rfl⟩
    refine ⟨first, row, later, next, _, item, rest, key, u, v, split, by simp [List.foldlM_append, fold, step],
      ord, producer, p, history, reply, thrown, by simp [p], fun recorded guard kept =>
      (Cslib.LTS.MTr.append_iff _).mpr ⟨_, prefix_trace p fun pair h => kept pair (List.mem_append_left _ h),
        .stepL (.request p) (.stepL (.receipt p (kept (item, key) (by simp)))
          (.stepL (.callbackFailed p key) .refl))⟩⟩

omit [DecidableEq Job] [DecidableEq Diagnostic] in
/-- The page gate used by `consume` skips only empty batches. If notification
throws, the observed exception and old checkpoint survive together. -/
public theorem notify_result (prior : Checkpoint) (page : Page) (notify : Page → IO Unit) (u : World) :
    let result := Core.notify prior page notify u
    (result.val = (page.state, .ok ()) ∧
      ((page.registrations.toList = [] ∧ result.state = u) ∨
        (page.registrations.toList ≠ [] ∧ notify page u = .ok () result.state))) ∨
    (∃ e, page.registrations.toList ≠ [] ∧ notify page u = .error e result.state ∧
      result.val = (prior, .error (.io e))) := by
  unfold Core.notify; dsimp only
  split
  · rename_i h; rw [BaseIO.pure_eq]; exact .inl ⟨rfl, .inl ⟨by simpa using h, rfl⟩⟩
  · rename_i h
    have nonempty : page.registrations.toList ≠ [] := by simpa using h
    rw [BaseIO.bind_eq]
    cases call : notify page u with
    | ok a w => cases a; rw [EIO.toBaseIO_eq_ok.mpr call]; dsimp only; rw [BaseIO.pure_eq]; exact .inl ⟨rfl, .inr ⟨nonempty, rfl⟩⟩
    | error e w => rw [EIO.toBaseIO_eq_error.mpr call]; dsimp only; rw [BaseIO.pure_eq]; exact .inr ⟨e, nonempty, rfl, rfl⟩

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

section Interrupted

variable {interpret : Event → List String × Except Diagnostic Job} {observe : Job → Observation}
    {registry : Registry Attempt (List String) Selection Evidence}
    {select : Core.AcceptedReport Id Input Provenance Job → Array Selection}
    {evidence : Core.AcceptedReport Id Input Provenance Job → Selection → Evidence}
    {onReceipt : Intent Attempt (List String) Selection Evidence → Key → IO Unit}

local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Provider" => Registry Attempt (List String) Selection Evidence
local notation "Reader" => Journal.Reader Source Event Terminal

/-- Accumulate the local obligations in actual invocation order. -/
public theorem Rounds.retained {rep : World → Model → Prop}
    {pairs : List (Item × Key)} {start : Model}
    (rounds : Rounds registry onReceipt s pairs t) (initial : rep s start)
    (sound : Reflects rep registry onReceipt) :
    ∃ final, rep t final ∧ Keeps start final ∧
      ∀ pair ∈ pairs, recorded final pair.1 pair.2 := by
  induction rounds with
  | nil => exact ⟨start, initial, fun _ _ h => h, by simp⟩
  | push earlier registered returned ih =>
    obtain ⟨middle, represented, kept, all⟩ := ih
    obtain ⟨final, valid, more, last⟩ := sound _ _ _ _ _ _ represented registered returned
    refine ⟨final, valid, fun i k h => more i k (kept i k h), fun p hp => ?_⟩
    rcases List.mem_append.mp hp with h | h
    · exact more _ _ (all p h)
    · obtain rfl := List.mem_singleton.mp h
      exact last

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

/-- Even without a second successful delivery, the failed gate retains
the old checkpoint. In any extension of the represented pre-notification
registry, the reference model can replay the complete batch at any limit.
A restart must preserve these bindings to apply this result. -/
public theorem model_retry [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    {rep : World → Model → Prop}
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (prior : Checkpoint) (reader : Reader) (limit : Nat) (page : Page) (notify : Page → IO Unit)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s =
      .ok (.ok page) t)
    (sound : Reflects rep registry onReceipt)
    (initial : ∀ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u →
      ∃ state, rep u state)
    (failure : ∃ cause, (Core.notify prior page notify t).val.2 = .error cause) :
    (Core.notify prior page notify t).val.1 = prior ∧
    page.registrations.toList ≠ [] ∧
    ∃ final, rep t final ∧ ∀ saved, Keeps final saved →
      ∀ upper, Recovery.Calls upper saved saved page.registrations.toList := by
  obtain ⟨cause, failure⟩ := failure
  rcases notify_result prior page notify t with ⟨good, _⟩ | ⟨e, present, _, failed⟩
  · rw [good] at failure; contradiction
  obtain ⟨progress, u, _, poll, _, rounds, _, _⟩ :=
    step_returns interpret observe registry select evidence onReceipt reader prior limit page ok
  obtain ⟨start, startRep⟩ := initial progress u poll
  obtain ⟨final, finalRep, _, kept⟩ := rounds.retained startRep sound
  exact ⟨by rw [failed], present, final, finalRep, fun saved preserved upper =>
    Recovery.retry_of_recorded saved upper (fun p h => preserved _ _ (kept p h))⟩

/-- Retry after actual notification failure. Equal fresh rows under the
same choices yield exactly the same ordered registrations. The modeled
registry at retry supports replay with no allocation even at limit zero.
There is no guarantee that either step or any later callback succeeds. -/
public theorem interrupted [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    {rep : World → Model → Prop}
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (prior : Checkpoint) (reader : Reader) (limit : Nat) (page : Page) (notify : Page → IO Unit)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s =
      .ok (.ok page) t)
    (sound : Reflects rep registry onReceipt)
    (initial : ∀ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u →
      ∃ state, rep u state)
    (failure : ∃ cause, (Core.notify prior page notify t).val.2 = .error cause)
    (other : Provider) (callback : Item → Key → IO Unit)
    (read : Reader) (bound : Nat) (again : Page) (x y : World) (view : World → Model → Prop)
    (next : Core.step read interpret observe other prior bound select evidence callback x =
      .ok (.ok again) y)
    (correct : Reflects view other callback)
    (sameRows : ∀ p q u v,
      Remote.poll reader prior.cursor limit s = .ok (.ok p) u →
      Remote.poll read prior.cursor bound x = .ok (.ok q) v → p.reports = q.reports)
    (resume : ∀ final q v, rep t final → Remote.poll read prior.cursor bound x = .ok (.ok q) v →
      ∃ retained, view v retained ∧ Keeps final retained) :
    (Core.notify prior page notify t).val.1 = prior ∧
    page.registrations.toList ≠ [] ∧
    again.registrations = page.registrations ∧
    ∃ q v saved, Remote.poll read prior.cursor bound x = .ok (.ok q) v ∧ view v saved ∧
      ∀ upper, Recovery.Calls upper saved saved page.registrations.toList := by
  obtain ⟨old, present, final, finalRep, replay⟩ :=
    model_retry interpret observe select evidence prior reader limit page notify ok sound initial failure
  obtain ⟨progress, u, table, poll, order, _, _, _⟩ :=
    step_returns interpret observe registry select evidence onReceipt reader prior limit page ok
  obtain ⟨new, v, _, poll', order', rounds', _, _⟩ :=
    step_returns interpret observe other select evidence callback read prior bound again next
  obtain ⟨saved, savedRep, preserved⟩ := resume final new v finalRep poll'
  have calls := replay saved preserved
  obtain ⟨last, _, extended, retained⟩ := rounds'.retained savedRep correct
  rw [sameRows _ _ _ _ poll poll', order'] at order
  exact ⟨old, present, Array.toList_inj.mp (same_pairs last _ _ (congrArg Prod.snd (Option.some.inj order))
    retained (fun p h => extended _ _ ((calls 0).recorded_all p h))), new, v, saved, poll', savedRep, calls⟩

end Interrupted

section LostReplyAndResumed

/-- A registration IO error at the actual step boundary follows a successful
poll. Just the rows through the interrupted row are classified. The successful
registration prefix includes every returned callback in execution order. -/
public theorem step_lost [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal)
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (registry : Registry Attempt (List String) Selection Evidence)
    (prior : Checkpoint) (limit : Nat)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (onReceipt : Item → Key → IO Unit) (ordinal : Nat) (cause : IO.Error)
    (failed : Core.step reader interpret observe registry prior limit select evidence onReceipt s =
      .ok (.error (.registrationIO ordinal cause)) t) :
    ∃ progress u pairs item rest, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      Unanswered interpret observe registry prior.cursor.attempt select evidence onReceipt
        prior.table progress.reports u t ordinal cause pairs item rest := by
  apply Triple.of_ok failed
  unfold Core.step
  set_option experimental.vcgen true in
  vcgen <;> subst_vars <;> try cases ‹Except.ok _ = Except.error _›
  all_goals cases ‹Except.error _ = Except.error _›
  rename_i hpoll hreg
  obtain ⟨pairs, item, rest, lost⟩ := registerRows_lost interpret observe registry _
    select evidence onReceipt prior.table _ ordinal cause hreg
  exact ⟨_, _, pairs, item, rest, hpoll, lost⟩

variable {interpret : Event → List String × Except Diagnostic Job} {observe : Job → Observation}
    {registry : Registry Attempt (List String) Selection Evidence} {attempt : Attempt}
    {select : Core.AcceptedReport Id Input Provenance Job → Array Selection}
    {evidence : Core.AcceptedReport Id Input Provenance Job → Selection → Evidence}
    {onReceipt : Intent Attempt (List String) Selection Evidence → Key → IO Unit}
    {prior : Ingestion.ReportTable Id Input Provenance Job Diagnostic Terminal}
    {rows : Array (ReportAt Event)} {ordinal : Nat} {cause : IO.Error}
    {pairs : List (Intent Attempt (List String) Selection Evidence × Key)}
    {item : Intent Attempt (List String) Selection Evidence}
    {rest : List (Intent Attempt (List String) Selection Evidence)}
    {rep : World → Hydra.Realization.Registration.State Attempt (List String) Selection Evidence → Prop}
    {start : Hydra.Realization.Registration.State Attempt (List String) Selection Evidence}

/-- Stop after the last request, with no checkpoint in any extension of
this pass. The trace admits any further selection suffix and any guard.
Only the positive exchanges preceding the interruption need registry
evidence. The failed invocation itself could have committed or not. -/
public theorem Unanswered.ordered
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt)
    (suffix : List Item) (guard : Prop) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧
      registry.ensure item u = .error cause t ∧
      let items := pairs.map Prod.fst ++ item :: (rest ++ suffix)
      let p : Prefix items (item :: (rest ++ suffix)) := ⟨pairs, rfl⟩
      let consumer := session items (recorded final) guard
      let events := (.page :: pairs.flatMap round) ++ [.request item, .lost item]
      consumer.MTr .ready events (.stopped (insert item p.seen) p.seen) ∧
        ∀ more q, ¬ consumer.MTr .ready (events ++ more) (.checkpointed q) := by
  obtain ⟨_, _, _, _, _, u, _, _, _, _, _, _, _, rounds, missed⟩ := lost
  obtain ⟨final, represented, _, kept⟩ := rounds.retained initial sound
  refine ⟨u, final, rounds, represented, missed, ?_⟩
  intro items p consumer events
  refine ⟨(Cslib.LTS.MTr.append_iff _).mpr
      ⟨_, prefix_trace p kept, .stepL (.request p) (.stepL (.lost p) .refl)⟩, fun more q trace => ?_⟩
  have present : Hydra.Protocol.ReportMaterialization.Ordered.Event.lost item ∈ events ++ more :=
    List.mem_append_left _ (by simp [events])
  rw [((checkpoint_iff q _).mp trace).1] at present
  simp [success, List.mem_flatMap, round] at present

/-- Any registry extending the pre-call bindings supports exact model
replay of the confirmed prefix. Extending this replay by one specific
key for the unanswered request is equivalent to retaining that binding.
An IO error alone cannot supply the missing key. -/
public theorem Unanswered.retry [DecidableEq (Origin Attempt (List String) Selection)]
    [DecidableEq Evidence]
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧
      registry.ensure item u = .error cause t ∧
      ∀ saved, Keeps final saved → ∀ upper,
        Recovery.Calls upper saved saved pairs ∧
        ∀ key, Recovery.Calls upper saved saved (pairs ++ [(item, key)]) ↔ recorded saved item key := by
  obtain ⟨_, _, _, _, _, u, _, _, _, _, _, _, _, rounds, missed⟩ := lost
  obtain ⟨final, represented, _, kept⟩ := rounds.retained initial sound
  refine ⟨u, final, rounds, represented, missed, fun saved preserves upper =>
    ⟨Recovery.retry_of_recorded saved upper (fun p h => preserves _ _ (kept p h)),
      fun key => ⟨fun calls => calls.recorded_all (item, key) (by simp), fun binding =>
        Recovery.retry_of_recorded saved upper (by
          intro p h
          rcases List.mem_append.mp h with earlier | last
          · exact preserves _ _ (kept p earlier)
          · obtain rfl := List.mem_singleton.mp last; exact binding)⟩⟩⟩

local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence

private theorem append_prefix {tail : List (ReportAt Event)} {z w : Table × List Item}
    (fold : tail.foldlM (appendRow interpret observe attempt select evidence) z = some w) :
    z.2 <+: w.2 := by
  induction tail generalizing z with
  | nil => cases fold; exact List.prefix_refl _
  | cons row tail ih =>
    rw [List.foldlM_cons] at fold
    cases h : appendRow interpret observe attempt select evidence z row with
    | none => rw [h] at fold; contradiction
    | some next =>
      rw [h] at fold
      refine List.IsPrefix.trans ?_ (ih (z := next) fold)
      unfold appendRow at h
      cases e : Core.selectRow observe attempt z.1 ⟨row.ordinal, interpret row.report⟩ with
      | error => rw [e] at h; contradiction
      | ok => rw [e] at h; cases h; exact List.prefix_append _ _

/-- The retried classifier starts with exactly the earlier requests,
the unanswered occurrence and the remaining selections of its row.
No successful fold on the old page suffix is needed. -/
public theorem Unanswered.request_prefix
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t ordinal cause pairs item rest)
    {fresh : Array (ReportAt Event)} {next : Table} {items : List Item}
    (through : ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal →
      pre ++ [row] <+: fresh.toList)
    (fold : fresh.toList.foldlM (appendRow interpret observe attempt select evidence)
      (prior, []) = some (next, items)) :
    pairs.map Prod.fst ++ item :: rest <+: items := by
  obtain ⟨pre, row, tail, z, accepted, _, split, atRow, _, _, first, _, last, _⟩ := lost
  obtain ⟨suffix, same⟩ := through pre row tail split atRow
  rw [← same, List.append_assoc, List.foldlM_append, first] at fold
  simp only [List.singleton_append, List.foldlM_cons, Option.bind_eq_bind, Option.bind_some, last] at fold
  exact append_prefix (z := (accepted, pairs.map Prod.fst ++ item :: rest)) fold

/-- A successful registration under a continuing history either finds
its exact binding or starts with this origin unbound. A conflict at
the start would still be a conflict at the end. -/
public theorem Keeps.binding_at_entry {before after : Model} {key : Key}
    (kept : Keeps before after) (seen : recorded after item key) :
    before.bindings item.origin = none ∨ recorded before item key := by
  cases h : before.bindings item.origin with
  | none => exact .inl rfl
  | some b =>
    have present : recorded before ⟨item.origin, b.ordinal, b.evidence⟩ b.key := h
    have later := kept _ _ present
    change after.bindings item.origin = some b at later
    right; unfold recorded at seen ⊢; rw [h, ← later, seen]

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

private theorem recovered_prefix {state : Model} {all : List (Item × Key)}
    (order : pairs.map Prod.fst ++ item :: rest <+: all.map Prod.fst)
    (earlier : ∀ p ∈ pairs, recorded state p.1 p.2)
    (later : ∀ p ∈ all, recorded state p.1 p.2) :
    ∃ key tail, all = pairs ++ (item, key) :: tail ∧
      rest <+: tail.map Prod.fst ∧ recorded state item key := by
  obtain ⟨suffix, split⟩ := order
  rw [List.append_assoc, List.cons_append] at split
  obtain ⟨left, right, parts, head, remaining⟩ := List.map_eq_append_iff.mp split.symm
  have same := same_pairs state left pairs head
    (fun p h => later p (parts ▸ List.mem_append_left right h)) earlier
  subst left
  obtain ⟨⟨i, k⟩, tail, rfl, eq, tailOrder⟩ := List.map_eq_cons_iff.mp remaining
  change i = item at eq; subst i
  exact ⟨k, tail, parts, ⟨suffix, tailOrder.symm⟩, later (item, k) (by simp [parts])⟩

/-- Retry a failed registration pass from its prior checkpoint. Use
`step_lost` for the first invocation. After its unanswered call, assume
the earlier bindings survive up to the next successful poll. Both
providers must reflect their own positive exchanges. On an actual
successful retry, all earlier callbacks return for the same occurrences
and keys, followed by the interrupted request and the rest of its row.

The binding of that request is either already exact at the new poll or
absent there and present at the end. Neither case identifies the writer.
The two page suffixes and terminal observations need not be equal. -/
public theorem Unanswered.resumed [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    {checkpoint : Checkpoint}
    (lost : Unanswered interpret observe registry checkpoint.cursor.attempt select evidence onReceipt
      checkpoint.table rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt)
    (reader : Journal.Reader Source Event Terminal)
    (other : Registry Attempt (List String) Selection Evidence)
    (callback : Item → Key → IO Unit) (limit : Nat) (x y : World)
    (page : Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence)
    (view : World → Model → Prop) (correct : Reflects view other callback)
    (ok : Core.step reader interpret observe other checkpoint limit select evidence callback x =
      .ok (.ok page) y)
    (through : ∀ progress v, Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal →
        pre ++ [row] <+: progress.reports.toList)
    (resume : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t →
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ saved, view v saved ∧ Keeps before saved) :
    ∃ u before progress v saved final key tail,
      Rounds registry onReceipt s pairs u ∧ rep u before ∧ registry.ensure item u = .error cause t ∧
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v ∧
      view v saved ∧ Keeps before saved ∧ view y final ∧ Keeps saved final ∧
      page.registrations.toList = pairs ++ (item, key) :: tail ∧ rest <+: tail.map Prod.fst ∧
      Rounds other callback v (pairs ++ (item, key) :: tail) y ∧ recorded final item key ∧
      (saved.bindings item.origin = none ∨ recorded saved item key) ∧
      ∀ upper, Recovery.Calls upper saved saved pairs ∧
        (Recovery.Calls upper saved saved (pairs ++ [(item, key)]) ↔ saved.bindings item.origin ≠ none) := by
  obtain ⟨u, before, rounds, represented, failed, replay⟩ := lost.retry initial sound
  obtain ⟨progress, v, _, poll, fold, rounds', _, _⟩ :=
    step_returns interpret observe other select evidence callback reader checkpoint limit page ok
  have order := lost.request_prefix (through progress v poll) fold
  obtain ⟨saved, savedRep, preserved⟩ := resume u before progress v rounds represented failed poll
  obtain ⟨final, finalRep, kept, recordedAll⟩ := rounds'.retained savedRep correct
  have earlier := (replay saved preserved 0).1.recorded_all
  obtain ⟨key, tail, parts, suffix, seen⟩ :=
    recovered_prefix order (fun p h => kept _ _ (earlier p h)) recordedAll
  have entry := kept.binding_at_entry seen
  refine ⟨u, before, progress, v, saved, final, key, tail, rounds, represented, failed, poll,
    savedRep, preserved, finalRep, kept, parts, suffix, parts ▸ rounds', seen, entry, fun upper => ?_⟩
  obtain ⟨old, extra⟩ := replay saved preserved upper
  refine ⟨old, (extra key).trans ⟨fun present => by unfold recorded at present; simp [present],
    fun bound => entry.resolve_left bound⟩⟩

/-- Across a lost positive reference transition, preserve the hidden
key through intervening calls and the actual successful retry. -/
public theorem replay_hidden [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    {checkpoint : Checkpoint}
    (lost : Unanswered interpret observe registry checkpoint.cursor.attempt select evidence onReceipt
      checkpoint.table rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt)
    (reader : Journal.Reader Source Event Terminal)
    (other : Registry Attempt (List String) Selection Evidence)
    (callback : Item → Key → IO Unit) (limit : Nat) (x y : World)
    (page : Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence)
    (view : World → Model → Prop) (correct : Reflects view other callback)
    (ok : Core.step reader interpret observe other checkpoint limit select evidence callback x =
      .ok (.ok page) y)
    (through : ∀ progress v, Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal →
        pre ++ [row] <+: progress.reports.toList)
    (known : Key)
    (linear : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t →
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ prior upper next later, (history before prior).ensure upper item = (.registered known, next) ∧
        view v (history next later)) :
    pairs ++ [(item, known)] <+: page.registrations.toList := by
  let linked := fun (token : World) (state : Model) => view token state ∧ recorded state item known
  have valid : Reflects linked other callback := by
    intro u v w state request key start success done
    obtain ⟨next, represented, kept, seen⟩ := correct u v w state request key start.1 success done
    exact ⟨next, ⟨represented, kept _ _ start.2⟩, kept, seen⟩
  have resume : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t →
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ saved, linked v saved ∧ Keeps before saved := by
    intro u before progress v calls represented miss poll
    obtain ⟨prior, upper, next, later, positive, finish⟩ := linear u before progress v calls represented miss poll
    obtain ⟨kept, hidden⟩ := hidden_receipt prior positive later
    exact ⟨_, ⟨finish, hidden⟩, kept⟩
  obtain ⟨_, _, progress, v, saved, _, key, tail, _, _, _, poll, atPoll, _, _, _, receipts,
    _, _, _, empty | bound, _⟩ := lost.resumed initial sound reader other callback limit x y
      page linked valid ok through resume
  · have h := atPoll.2; unfold recorded at h; rw [empty] at h; contradiction
  · have h := atPoll.2; unfold recorded at h bound
    cases h.symm.trans bound
    exact ⟨tail, by rw [receipts, List.append_assoc]; rfl⟩

end LostReplyAndResumed

end Hydra.Controller.ReportMaterialization.Runtime
