module

public import Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix
public import Hydra.Controller.ReportMaterialization.Ordered
import all Init.System.ST
import all Init.System.IO
import all Hydra.Controller.ReportMaterialization.Core
import all Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix

/-! Successful and interrupted registration loops in the ordered consumer session. -/

namespace Hydra.Controller.ReportMaterialization.Runtime

open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Completion (Key)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Realization.Registration (Intent)

local notation "Token" => ST.Internal.Void IO.RealWorld

private abbrev Returns {α : Type} (action : IO α) (value : α) (s t : Token) : Prop :=
  action s = .ok value t

variable {α β γ δ : Type} {s t : Token}

private theorem bind_returns {x : IO α} {f : α → IO β} {v : β}
    (h : Returns (x >>= f) v s t) : ∃ a u, Returns x a s u ∧ Returns (f a) v u t := by
  have eq := h
  change EST.bind x f s = _ at eq
  unfold EST.bind at eq
  cases hx : x s with
  | ok a u => exact ⟨a, u, hx, by simpa [hx] using eq⟩
  | error e u => simp [hx] at eq

private theorem pure_returns {x v : α} (h : Returns (pure x) v s t) : x = v ∧ s = t := by
  have eq := h
  change EST.Out.ok x s = EST.Out.ok v t at eq
  exact EST.Out.ok.inj eq

private theorem loop {f : α → Option (Except Error δ) × β →
      IO (ForInStep (Option (Except Error δ) × β))}
    (project : β → γ) (update : γ → α → Option γ)
    {xs : List α} {b : β} {out}
    (h : Returns (forIn xs (none, b) f) out s t)
    (inv : β → Token → Prop) (start : inv b s)
    (stop : γ → α → Error → Token → Prop)
    (body : ∀ a b r u v, Returns (f a (none, b)) r u v → inv b u →
      (∃ c, r = .yield (none, c) ∧ update (project b) a = some (project c) ∧ inv c v) ∨
      (∃ e c, r = .done (some (.error e), c) ∧ stop (project b) a e v)) :
    (∃ c, out = (none, c) ∧ xs.foldlM update (project b) = some (project c) ∧ inv c t) ∨
    (∃ e c, out = (some (.error e), c) ∧
      ∃ prior a tail z, xs = prior ++ a :: tail ∧ prior.foldlM update (project b) = some z ∧ stop z a e t) := by
  induction xs generalizing b s with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_returns h
    exact .inl ⟨b, rfl, rfl, start⟩
  | cons a xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, u, hr, rest⟩ := bind_returns h
    rcases body a b r s u hr start with ⟨c, rfl, step, valid⟩ | ⟨e, c, rfl, failed⟩
    · rcases ih rest valid with success | ⟨e, d, result, prior, x, tail, z, split, before, lost⟩
      · rw [List.foldlM_cons, step]
        exact .inl success
      · exact .inr ⟨e, d, result, a :: prior, x, tail, z, by rw [split]; rfl,
          by rw [List.foldlM_cons, step]; exact before, lost⟩
    · obtain ⟨rfl, rfl⟩ := pure_returns rest
      exact .inr ⟨e, c, rfl, [], a, xs, project b, rfl, rfl, failed⟩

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
  change BaseIO.toEIO (ε := IO.Error) act.toBaseIO s = _ at ok
  unfold BaseIO.toEIO EIO.toBaseIO at ok
  cases h : act s <;> simp [h] at ok
  simp [ok]

private theorem negative {act : IO α} {cause : IO.Error}
    (ok : Returns (liftM act.toBaseIO) (.error cause) s t) : act s = .error cause t := by
  change BaseIO.toEIO (ε := IO.Error) act.toBaseIO s = _ at ok
  unfold BaseIO.toEIO EIO.toBaseIO at ok
  cases h : act s <;> simp [h] at ok
  simp [ok]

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

private theorem registerRows_result (prior : Table) (rows : Array (ReportAt Event))
    (result : Except Error (Table × Pairs))
    (ok : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      .ok result t) :
    (∀ next pairs, result = .ok (next, pairs) →
      rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
        some (next, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList t) ∧
    (∀ n cause, result = .error (.registrationIO n cause) →
      ∃ pairs item rest, Unanswered interpret observe registry attempt select evidence onReceipt
        prior rows s t n cause pairs item rest) := by
  unfold Core.registerRows at ok
  obtain ⟨out, u, h, done⟩ := bind_returns ok
  rw [← Array.forIn_toList] at h
  have result := loop (fun (x : Table × Pairs) => (x.1, x.2.toList.map Prod.fst))
    (appendRow interpret observe attempt select evidence) h
    (fun x v => Rounds registry onReceipt s x.2.toList v) .nil
    (fun z row e w => ∀ n cause, e = .registrationIO n cause →
      ∃ ps item rest next u, row.ordinal = n ∧ item.ordinal = n ∧ item.origin.attempt = attempt ∧
        z.2 <+: List.map Prod.fst ps ∧
        appendRow interpret observe attempt select evidence z row =
          some (next, List.map Prod.fst ps ++ item :: rest) ∧
        Rounds registry onReceipt s ps u ∧ registry.ensure item u = .error cause w) (by
      intro row b r v w hr previous
      obtain ⟨before, earlier⟩ := b
      dsimp only at hr
      split at hr
      · obtain ⟨x, _, hx, tail⟩ := bind_returns hr
        obtain ⟨rfl, rfl⟩ := pure_returns hx
        rename_i result classified
        obtain ⟨after, _ | c⟩ := result
        · obtain ⟨rfl, rfl⟩ := pure_returns tail
          exact .inl ⟨(after, earlier), rfl, by simp [appendRow, classified, Except.toOption, requests], previous⟩
        · obtain ⟨out', _, inner, finish⟩ := bind_returns tail
          rw [← Array.forIn_toList] at inner
          have rowResult := loop (fun (ps : Pairs) => ps.toList.map Prod.fst)
            (fun xs a => some (xs ++ [c.intent evidence a])) inner
            (fun ps v => Rounds registry onReceipt s ps.toList v) previous
            (fun xs a e w => ∀ n cause, e = .registrationIO n cause →
              ∃ ps u, row.ordinal = n ∧ xs = List.map Prod.fst ps ∧
                Rounds registry onReceipt s ps u ∧ registry.ensure (c.intent evidence a) u = .error cause w) (by
              intro a ps z _ _ hz earlier'
              obtain ⟨reply, _, call, returned⟩ := bind_returns hz
              rcases reply with (err | (_ | _ | _))
              · obtain ⟨rfl, rfl⟩ := pure_returns returned
                refine .inr ⟨_, _, rfl, ?_⟩
                rintro n cause eq
                cases eq
                exact ⟨_, _, rfl, rfl, earlier', negative call⟩
              all_goals try exact .inr ⟨_, _, (pure_returns returned).1.symm, by intros; contradiction⟩
              obtain ⟨⟨⟩, _, callback, pushed⟩ := bind_returns returned
              obtain ⟨rfl, rfl⟩ := pure_returns pushed
              exact .inl ⟨_, rfl, by simp, by rw [Array.toList_push]; exact .push earlier' (positive call) callback⟩)
          rcases rowResult with ⟨ps, rfl, order, valid⟩ | ⟨e, ps, rfl, pre, a, pending, z, parts, fold, stop⟩
          · rw [appends] at order
            obtain ⟨rfl, rfl⟩ := pure_returns finish
            exact .inl ⟨(after, ps), rfl, by
              simp [appendRow, classified, Except.toOption, requests, Option.some.inj order], valid⟩
          · obtain ⟨rfl, rfl⟩ := pure_returns finish
            refine .inr ⟨_, _, rfl, ?_⟩
            intro n cause eq
            obtain ⟨pairs, u, ord, order, history, missed⟩ := stop n cause eq
            rw [appends] at fold
            obtain ⟨atRow, atAttempt⟩ := selected_citation interpret observe attempt before after row c classified
            refine ⟨pairs, c.intent evidence a, pending.map (c.intent evidence), after, u, ord,
              atRow.trans ord, atAttempt, ⟨_, (Option.some.inj fold).trans order⟩, ?_, history, missed⟩
            simp [appendRow, classified, Except.toOption, requests, parts,
              ← order, ← Option.some.inj fold]
      · rename_i failure classified
        refine .inr ⟨_, _, (pure_returns hr).1.symm, ?_⟩
        intro n cause eq
        subst failure
        unfold Core.selectRow at classified
        repeat' split at classified
        all_goals cases classified)
  rcases result with ⟨c, rfl, folded, valid⟩ | ⟨e, c, rfl, pre, row, tail, z, parts, fold, stop⟩
  · obtain ⟨eq', rfl⟩ := pure_returns done
    subst result
    constructor
    · rintro next pairs eq
      cases eq
      exact ⟨folded, valid⟩
    · intros; contradiction
  · obtain ⟨eq, rfl⟩ := pure_returns done
    subst result
    constructor
    · intros; contradiction
    · intro n cause error
      obtain ⟨pairs, item, rest, next, u, ord, atRow, atAttempt, starts, step, history, missed⟩ :=
        stop n cause (Except.error.inj error)
      exact ⟨pairs, item, rest, pre, row, tail, z, next, u, parts, ord,
        atRow, atAttempt, fold, starts, step, history, missed⟩

/-- The successful IO loop returns exactly the classifier's table and the
ordered requests, including every repeated selection. -/
public theorem registerRows_returns (prior : Table) (rows : Array (ReportAt Event))
    (next : Table) (pairs : Pairs)
    (ok : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      .ok (.ok (next, pairs)) t) :
    rows.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) =
      some (next, pairs.toList.map Prod.fst) ∧ Rounds registry onReceipt s pairs.toList t := by
  exact (registerRows_result interpret observe registry attempt select evidence onReceipt
    prior rows _ ok).1 next pairs rfl

/-- A registration IO error locates the invocation in the exact ordered
selection prefix, regardless of whether later rows would be accepted. -/
public theorem registerRows_lost (prior : Table) (rows : Array (ReportAt Event))
    (n : Nat) (cause : IO.Error)
    (failed : Core.registerRows interpret observe registry attempt prior rows select evidence onReceipt s =
      .ok (.error (.registrationIO n cause)) t) :
    ∃ pairs item rest, Unanswered interpret observe registry attempt select evidence onReceipt
      prior rows s t n cause pairs item rest :=
  (registerRows_result interpret observe registry attempt select evidence onReceipt
    prior rows _ failed).2 n cause rfl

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

private theorem run_base {act : IO α} {f : Except IO.Error α → BaseIO β} (u : Token) :
    (act.toBaseIO >>= f) u = match act u with
      | .ok x v => f (.ok x) v
      | .error e v => f (.error e) v := by
  change ST.bind act.toBaseIO f u = _
  unfold ST.bind EIO.toBaseIO
  cases act u <;> rfl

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
    exact .inl ⟨rfl, .inl ⟨by simpa using h, rfl⟩⟩
  · rename_i h
    have nonempty : page.registrations.toList ≠ [] := by simpa using h
    simp only [run_base]
    cases call : notify page u with
    | ok a w => cases a; exact .inl ⟨rfl, .inr ⟨nonempty, rfl⟩⟩
    | error e w => exact .inr ⟨e, nonempty, rfl, rfl⟩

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

section Named

open Hydra.Controller.NamedEvaluationMaterialization (Rule selectedOutputs Answer First)
open Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix (Offers offers_after_prefix_iff)

variable {JId JInput JProvenance Outcome : Type}
local notation "IetsTable" => Ingestion.ReportTable JId JInput JProvenance Iets.Job Iets.Diagnostic Outcome

/-- Specialize the exact request list used by `appendRow` to named Iets
selections. At this frontier no later step, seal or output path resolution
is required. The caller supplies the rules for this producer. -/
public theorem requests_iff (rules : Array Rule)
    (make : Core.AcceptedReport JId JInput JProvenance Iets.Job → String → Evidence)
    (rows : Array (ReportAt Answer)) (tables : Nat → IetsTable)
    (initial : (tables 0).phase = .open) (i : Fin rows.size)
    (steps : ∀ j : Fin rows.size, j < i → ∃ selected,
      Core.selectRow observeJob attempt (tables j.val) rows[j] = .ok (tables (j.val + 1), selected))
    (report : Option (Core.AcceptedReport JId JInput JProvenance Iets.Job))
    (here : Core.selectRow observeJob attempt (tables i.val) rows[i] =
      .ok (tables (i.val + 1), report))
    (item : Intent Attempt (List String) String Evidence) :
    item ∈ requests (fun r => selectedOutputs rules r.name r.job) make report ↔
      First (tables 0).interpret rows i ∧
      ∃ (job : Iets.Job) (rule : Rule) (path : Option String), rows[i].report.2 = .ok job ∧
        rule ∈ rules ∧ rule.name = rows[i].report.1 ∧ (rule.output, path) ∈ job.outputs ∧
        item = ⟨⟨attempt, rows[i].report.1, rule.output⟩, rows[i].ordinal,
          make ⟨attempt, (tables 0).source, rows[i].ordinal, rows[i].report.1, job⟩ rule.output⟩ := by
  rw [← offers_after_prefix_iff rules make attempt rows tables initial i steps item]
  simp only [Offers, here]
  cases report <;> simp [requests, eq_comm]

end Named

end Hydra.Controller.ReportMaterialization.Runtime
