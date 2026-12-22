module

public import HydraFoundationProof.WP
public import HydraQueue.ReportMaterialization.Core
public import HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraQueue.ReportMaterialization.Core
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime.Core
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime.Core

namespace Hydra.Controller.ReportMaterialization.Runtime

section Loops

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

variable {s t : World}
variable {Source : Type}
local notation "Checkpoint" => Core.State Source Id Input Provenance Event Job Diagnostic Terminal
local notation "Page" => Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence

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
  | push _ registered returned ih =>
    obtain ⟨middle, represented, kept, all⟩ := ih
    obtain ⟨final, valid, more, last⟩ := sound _ _ _ _ _ _ represented registered returned
    refine ⟨final, valid, fun i k h => more i k (kept i k h), fun p hp => ?_⟩
    rcases List.mem_append.mp hp with h | h
    · exact more _ _ (all p h)
    · obtain rfl := List.mem_singleton.mp h; exact last

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

/-- Even without a second successful delivery, the failed gate retains
the old checkpoint. In any extension of the represented pre-notification
registry, the reference model can replay the complete batch at any limit.
A restart must preserve these bindings to apply this result. -/
public theorem model_retry [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal] {rep : World → Model → Prop}
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (prior : Checkpoint) (reader : Reader) (limit : Nat) (page : Page) (notify : Page → IO Unit)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s = .ok (.ok page) t)
    (sound : Reflects rep registry onReceipt)
    (initial : ∀ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u → ∃ state, rep u state)
    (failure : ∃ cause, (Core.notify prior page notify t).val.2 = .error cause) :
    (Core.notify prior page notify t).val.1 = prior ∧ page.registrations.toList ≠ [] ∧
    ∃ final, rep t final ∧ ∀ saved, Keeps final saved →
      ∀ upper, Recovery.Calls upper saved saved page.registrations.toList := by
  obtain ⟨cause, failure⟩ := failure
  rcases notify_result prior page notify t with ⟨good, _⟩ | ⟨e, present, _, failed⟩
  · rw [good] at failure; contradiction
  obtain ⟨progress, u, _, poll, _, rounds, _, _⟩ :=
    step_returns interpret observe registry select evidence onReceipt reader prior limit page ok
  obtain ⟨final, finalRep, _, kept⟩ := rounds.retained (initial progress u poll).choose_spec sound
  exact ⟨by rw [failed], present, final, finalRep, fun saved preserved upper =>
    Recovery.retry_of_recorded saved upper (fun p h => preserved _ _ (kept p h))⟩

/-- Retry after actual notification failure. Equal fresh rows under the
same choices yield exactly the same ordered registrations. The modeled
registry at retry supports replay with no allocation even at limit zero.
There is no guarantee that either step or any later callback succeeds. -/
public theorem interrupted [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal] {rep : World → Model → Prop}
    (interpret : Event → List String × Except Diagnostic Job) (observe : Job → Observation)
    (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (prior : Checkpoint) (reader : Reader) (limit : Nat) (page : Page) (notify : Page → IO Unit)
    (ok : Core.step reader interpret observe registry prior limit select evidence onReceipt s = .ok (.ok page) t)
    (sound : Reflects rep registry onReceipt)
    (initial : ∀ progress u, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u → ∃ state, rep u state)
    (failure : ∃ cause, (Core.notify prior page notify t).val.2 = .error cause)
    (other : Provider) (callback : Item → Key → IO Unit) (read : Reader) (bound : Nat) (again : Page)
    (x y : World) (view : World → Model → Prop)
    (next : Core.step read interpret observe other prior bound select evidence callback x = .ok (.ok again) y)
    (correct : Reflects view other callback)
    (sameRows : ∀ p q u v, Remote.poll reader prior.cursor limit s = .ok (.ok p) u →
      Remote.poll read prior.cursor bound x = .ok (.ok q) v → p.reports = q.reports)
    (resume : ∀ final q v, rep t final → Remote.poll read prior.cursor bound x = .ok (.ok q) v →
      ∃ retained, view v retained ∧ Keeps final retained) :
    (Core.notify prior page notify t).val.1 = prior ∧ page.registrations.toList ≠ [] ∧
    again.registrations = page.registrations ∧
    ∃ q v saved, Remote.poll read prior.cursor bound x = .ok (.ok q) v ∧ view v saved ∧
      ∀ upper, Recovery.Calls upper saved saved page.registrations.toList := by
  obtain ⟨old, present, final, finalRep, replay⟩ := model_retry interpret observe select evidence prior reader limit page notify ok sound initial failure
  obtain ⟨_, _, _, poll, order, _, _, _⟩ := step_returns interpret observe registry select evidence onReceipt reader prior limit page ok
  obtain ⟨new, v, _, poll', order', rounds', _, _⟩ := step_returns interpret observe other select evidence callback read prior bound again next
  obtain ⟨saved, savedRep, preserved⟩ := resume final new v finalRep poll'; have calls := replay saved preserved
  obtain ⟨last, _, extended, retained⟩ := rounds'.retained savedRep correct; rw [sameRows _ _ _ _ poll poll', order'] at order
  exact ⟨old, present, Array.toList_inj.mp (same_pairs last _ _ (congrArg Prod.snd (Option.some.inj order))
    retained (fun p h => extended _ _ ((calls 0).recorded_all p h))), new, v, saved, poll', savedRep, calls⟩

end Interrupted

section LostReplyAndResumed

/-- A registration IO error at the actual step boundary follows a successful
poll. Just the rows through the interrupted row are classified. The successful
registration prefix includes every returned callback in execution order. -/
public theorem step_lost [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal]
    (reader : Journal.Reader Source Event Terminal) (interpret : Event → List String × Except Diagnostic Job)
    (observe : Job → Observation) (registry : Registry Attempt (List String) Selection Evidence)
    (prior : Checkpoint) (limit : Nat) (select : Citation → Array Selection) (evidence : Citation → Selection → Evidence)
    (onReceipt : Item → Key → IO Unit) (ordinal : Nat) (cause : IO.Error)
    (failed : Core.step reader interpret observe registry prior limit select evidence onReceipt s =
      .ok (.error (.registrationIO ordinal cause)) t) :
    ∃ progress u pairs item rest, Remote.poll reader prior.cursor limit s = .ok (.ok progress) u ∧
      Unanswered interpret observe registry prior.cursor.attempt select evidence onReceipt
        prior.table progress.reports u t ordinal cause pairs item rest := by
  obtain ⟨progress, u, hpoll, hreg⟩ :=
    step_spec interpret observe registry select evidence onReceipt reader prior limit failed (by simp)
  obtain ⟨pairs, item, rest, lost⟩ := registerRows_lost interpret observe registry _ select evidence onReceipt prior.table _ ordinal cause hreg
  exact ⟨progress, u, pairs, item, rest, hpoll, lost⟩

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

private theorem unanswered_retained {s t : World}
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧
      registry.ensure item u = .error cause t ∧ ∀ pair ∈ pairs, recorded final pair.1 pair.2 := by
  obtain ⟨_, _, _, _, _, u, _, _, _, _, _, _, _, rounds, missed⟩ := lost
  obtain ⟨final, represented, _, kept⟩ := rounds.retained initial sound; exact ⟨u, final, rounds, represented, missed, kept⟩

/-- Stop after the last request, with no checkpoint in any extension of
this pass. The trace admits any further selection suffix and any guard.
Only the positive exchanges preceding the interruption need registry
evidence. The failed invocation itself could have committed or not. -/
public theorem Unanswered.ordered
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) (suffix : List Item) (guard : Prop) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧ registry.ensure item u = .error cause t ∧
      let items := pairs.map Prod.fst ++ item :: (rest ++ suffix)
      let p : Prefix items (item :: (rest ++ suffix)) := ⟨pairs, rfl⟩
      let consumer := session items (recorded final) guard
      let events := (.page :: pairs.flatMap round) ++ [.request item, .lost item]
      consumer.MTr .ready events (.stopped (insert item p.seen) p.seen) ∧
        ∀ more q, ¬ consumer.MTr .ready (events ++ more) (.checkpointed q) := by
  obtain ⟨u, final, rounds, represented, missed, kept⟩ := unanswered_retained lost initial sound
  refine ⟨u, final, rounds, represented, missed, ?_⟩
  intro items p consumer events
  refine ⟨Recovery.mtr_of_prefix p kept (.stepL (.request p) (.stepL (.lost p) .refl)), fun more q trace => ?_⟩
  have present : Hydra.Protocol.ReportMaterialization.Ordered.Event.lost item ∈ events ++ more :=
    List.mem_append_left _ (by simp [events])
  rw [((checkpoint_iff q _).mp trace).1] at present; simp [success, List.mem_flatMap, round] at present

/-- Any registry extending the pre-call bindings supports exact model
replay of the confirmed prefix. Extending this replay by one specific
key for the unanswered request is equivalent to retaining that binding.
An IO error alone cannot supply the missing key. -/
public theorem Unanswered.retry [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt prior rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) :
    ∃ u final, Rounds registry onReceipt s pairs u ∧ rep u final ∧ registry.ensure item u = .error cause t ∧
      ∀ saved, Keeps final saved → ∀ upper, Recovery.Calls upper saved saved pairs ∧
        ∀ key, Recovery.Calls upper saved saved (pairs ++ [(item, key)]) ↔ recorded saved item key := by
  obtain ⟨u, final, rounds, represented, missed, kept⟩ := unanswered_retained lost initial sound
  refine ⟨u, final, rounds, represented, missed, fun saved preserves upper =>
    ⟨Recovery.retry_of_recorded saved upper (fun p h => preserves _ _ (kept p h)),
      fun key => ⟨fun calls => calls.recorded_all (item, key) (by simp), fun binding =>
        Recovery.retry_of_recorded saved upper fun p h => by
          rcases List.mem_append.mp h with earlier | last
          · exact preserves _ _ (kept p earlier)
          · obtain rfl := List.mem_singleton.mp last; exact binding⟩⟩⟩

local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence

private theorem append_prefix {tail : List (ReportAt Event)} {z w : Table × List Item}
    (fold : tail.foldlM (appendRow interpret observe attempt select evidence) z = some w) : z.2 <+: w.2 := by
  induction tail generalizing z with
  | nil => cases fold; exact List.prefix_refl _
  | cons row tail ih =>
    rw [List.foldlM_cons] at fold
    cases h : appendRow interpret observe attempt select evidence z row <;> rw [h] at fold
    · contradiction
    · refine List.IsPrefix.trans ?_ (ih fold)
      unfold appendRow at h
      cases e : Core.selectRow observe attempt z.1 ⟨row.ordinal, interpret row.report⟩ <;> rw [e] at h
      · contradiction
      · cases h; exact List.prefix_append _ _

/-- The retried classifier starts with exactly the earlier requests,
the unanswered occurrence and the remaining selections of its row.
No successful fold on the old page suffix is needed. -/
private theorem Unanswered.request_prefix
    (lost : Unanswered interpret observe registry attempt select evidence onReceipt prior rows s t ordinal cause pairs item rest)
    {fresh : Array (ReportAt Event)} {next : Table} {items : List Item}
    (through : ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal → pre ++ [row] <+: fresh.toList)
    (fold : fresh.toList.foldlM (appendRow interpret observe attempt select evidence) (prior, []) = some (next, items)) :
    pairs.map Prod.fst ++ item :: rest <+: items := by
  obtain ⟨pre, row, tail, _, accepted, _, split, atRow, _, _, first, _, last, _⟩ := lost
  obtain ⟨_, same⟩ := through pre row tail split atRow
  rw [← same, List.append_assoc, List.foldlM_append, first] at fold
  simp only [List.singleton_append, List.foldlM_cons, Option.bind_eq_bind, Option.bind_some, last] at fold
  exact append_prefix (z := (accepted, pairs.map Prod.fst ++ item :: rest)) fold

/-- A successful registration under a continuing history either finds
its exact binding or starts with this origin unbound. A conflict at
the start would still be a conflict at the end. -/
private theorem Keeps.binding_at_entry {before after : Model} {key : Key}
    (kept : Keeps before after) (seen : recorded after item key) :
    before.bindings item.origin = none ∨ recorded before item key := by
  cases h : before.bindings item.origin with
  | none => exact .inl rfl
  | some b =>
    have later := kept _ _ (show recorded before ⟨item.origin, b.ordinal, b.evidence⟩ b.key from h)
    change after.bindings item.origin = some b at later; right; unfold recorded at seen ⊢; rw [h, ← later, seen]

variable [DecidableEq (Origin Attempt (List String) Selection)] [DecidableEq Evidence]

private theorem recovered_prefix {state : Model} {all : List (Item × Key)}
    (order : pairs.map Prod.fst ++ item :: rest <+: all.map Prod.fst)
    (earlier : ∀ p ∈ pairs, recorded state p.1 p.2) (later : ∀ p ∈ all, recorded state p.1 p.2) :
    ∃ key tail, all = pairs ++ (item, key) :: tail ∧ rest <+: tail.map Prod.fst ∧ recorded state item key := by
  obtain ⟨suffix, split⟩ := order; rw [List.append_assoc, List.cons_append] at split
  obtain ⟨left, right, parts, head, remaining⟩ := List.map_eq_append_iff.mp split.symm
  have same := same_pairs state left pairs head (fun p h => later p (parts ▸ List.mem_append_left right h)) earlier
  subst left; obtain ⟨⟨i, k⟩, tail, rfl, eq, tailOrder⟩ := List.map_eq_cons_iff.mp remaining
  change i = item at eq; subst i; exact ⟨k, tail, parts, ⟨suffix, tailOrder.symm⟩, later (item, k) (by simp [parts])⟩

/-- Retry a failed registration pass from its prior checkpoint. Use
`step_lost` for the first invocation. After its unanswered call, assume
the earlier bindings survive up to the next successful poll. Both
providers must reflect their own positive exchanges. On an actual
successful retry, all earlier callbacks return for the same occurrences
and keys, followed by the interrupted request and the rest of its row.

The binding of that request is either already exact at the new poll or
absent there and present at the end. Neither case identifies the writer.
The two page suffixes and terminal observations need not be equal. -/
public theorem Unanswered.resumed [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal] {checkpoint : Checkpoint}
    (lost : Unanswered interpret observe registry checkpoint.cursor.attempt select evidence onReceipt
      checkpoint.table rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) (reader : Journal.Reader Source Event Terminal)
    (other : Registry Attempt (List String) Selection Evidence) (callback : Item → Key → IO Unit) (limit : Nat)
    (x y : World) (page : Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence)
    (view : World → Model → Prop) (correct : Reflects view other callback)
    (ok : Core.step reader interpret observe other checkpoint limit select evidence callback x = .ok (.ok page) y)
    (through : ∀ progress v, Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal → pre ++ [row] <+: progress.reports.toList)
    (resume : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t → Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ saved, view v saved ∧ Keeps before saved) :
    ∃ u before progress v saved final key tail,
      Rounds registry onReceipt s pairs u ∧ rep u before ∧ registry.ensure item u = .error cause t ∧
      Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v ∧ view v saved ∧ Keeps before saved ∧
      view y final ∧ Keeps saved final ∧ page.registrations.toList = pairs ++ (item, key) :: tail ∧
      rest <+: tail.map Prod.fst ∧ Rounds other callback v (pairs ++ (item, key) :: tail) y ∧ recorded final item key ∧
      (saved.bindings item.origin = none ∨ recorded saved item key) ∧
      ∀ upper, Recovery.Calls upper saved saved pairs ∧
        (Recovery.Calls upper saved saved (pairs ++ [(item, key)]) ↔ saved.bindings item.origin ≠ none) := by
  obtain ⟨u, before, rounds, represented, failed, replay⟩ := lost.retry initial sound
  obtain ⟨progress, v, _, poll, fold, rounds', _, _⟩ := step_returns interpret observe other select evidence callback reader checkpoint limit page ok
  have order := lost.request_prefix (through progress v poll) fold
  obtain ⟨saved, savedRep, preserved⟩ := resume u before progress v rounds represented failed poll
  obtain ⟨final, finalRep, kept, recordedAll⟩ := rounds'.retained savedRep correct
  obtain ⟨key, tail, parts, suffix, seen⟩ := recovered_prefix order (fun p h => kept _ _ ((replay saved preserved 0).1.recorded_all p h)) recordedAll
  have entry := kept.binding_at_entry seen
  refine ⟨u, before, progress, v, saved, final, key, tail, rounds, represented, failed, poll,
    savedRep, preserved, finalRep, kept, parts, suffix, parts ▸ rounds', seen, entry, fun upper => ?_⟩
  obtain ⟨old, extra⟩ := replay saved preserved upper
  exact ⟨old, (extra key).trans ⟨fun present => by unfold recorded at present; simp [present], fun bound => entry.resolve_left bound⟩⟩

/-- Across a lost positive reference transition, preserve the hidden
key through intervening calls and the actual successful retry. -/
public theorem replay_hidden [DecidableEq Source] [DecidableEq Event] [DecidableEq Terminal] {checkpoint : Checkpoint}
    (lost : Unanswered interpret observe registry checkpoint.cursor.attempt select evidence onReceipt
      checkpoint.table rows s t ordinal cause pairs item rest)
    (initial : rep s start) (sound : Reflects rep registry onReceipt) (reader : Journal.Reader Source Event Terminal)
    (other : Registry Attempt (List String) Selection Evidence) (callback : Item → Key → IO Unit) (limit : Nat)
    (x y : World) (page : Core.Progress Source Id Input Provenance Event Job Diagnostic Terminal Selection Evidence)
    (view : World → Model → Prop) (correct : Reflects view other callback)
    (ok : Core.step reader interpret observe other checkpoint limit select evidence callback x = .ok (.ok page) y)
    (through : ∀ progress v, Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∀ pre row tail, rows.toList = pre ++ row :: tail → row.ordinal = ordinal → pre ++ [row] <+: progress.reports.toList)
    (known : Key) (linear : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t → Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ prior upper next later, (history before prior).ensure upper item = (.registered known, next) ∧ view v (history next later)) :
    pairs ++ [(item, known)] <+: page.registrations.toList := by
  let linked := fun (token : World) (state : Model) => view token state ∧ recorded state item known
  have valid : Reflects linked other callback := fun u v w state request key start success done => by
    obtain ⟨next, represented, kept, seen⟩ := correct u v w state request key start.1 success done
    exact ⟨next, ⟨represented, kept _ _ start.2⟩, kept, seen⟩
  have resume : ∀ u before progress v, Rounds registry onReceipt s pairs u → rep u before →
      registry.ensure item u = .error cause t → Remote.poll reader checkpoint.cursor limit x = .ok (.ok progress) v →
      ∃ saved, linked v saved ∧ Keeps before saved := fun u before progress v calls represented miss poll => by
    obtain ⟨prior, upper, next, later, positive, finish⟩ := linear u before progress v calls represented miss poll
    obtain ⟨kept, hidden⟩ := hidden_receipt prior positive later; exact ⟨_, ⟨finish, hidden⟩, kept⟩
  obtain ⟨_, _, _, _, saved, _, _, _, _, _, _, _, atPoll, _, _, _, receipts, _, _, _, empty | bound, _⟩ :=
    lost.resumed initial sound reader other callback limit x y page linked valid ok through resume
  · have h := atPoll.2; unfold recorded at h; rw [empty] at h; contradiction
  · have h := atPoll.2; unfold recorded at h bound; cases h.symm.trans bound; exact ⟨_, by rw [receipts, List.append_assoc]; rfl⟩

end LostReplyAndResumed

end Loops

end Hydra.Controller.ReportMaterialization.Runtime

namespace Hydra.Controller.ReportMaterialization.Inventory

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Realization.Registration (Intent State)
open Hydra.Controller.ReportMaterialization.Runtime
open Hydra.WP

section
variable {Selection Evidence : Type} [DecidableEq Selection] [DecidableEq Evidence]
local notation "Item" => Intent Attempt (List String) Selection Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) Selection Evidence
local notation "Row" => (Item × Key)

private def insertRow (upper : Nat) (state : Model) (row : Row) : Option Model :=
  if (state.bindings row.1.origin).isSome then none
  else let (answer, next) := state.ensure upper row.1; if answer = .registered row.2 then some next else none

/-- Reconstruct a registry from a complete inventory. Both bounds are
inclusive. Widen before incrementing the last request identifier. Reject
even identical repetitions of an origin, since inventory rows represent
bindings rather than individual calls. -/
public def check (first last : UInt64) (rows : Array Row) : Option Model :=
  if first ≤ last then rows.toList.foldlM (insertRow (last.toNat + 1)) (.empty first.toNat) else none

/-- Both snapshots reconstruct under the same bounds and every earlier
row remains exactly at its old position. -/
public def continues (first last : UInt64) (before after : Array Row) : Bool :=
  (check first last before).isSome && (check first last after).isSome && decide (before.toList <+: after.toList)

private theorem insertRow_spec {upper : Nat} {state next : Model} {row : Row} (ok : insertRow upper state row = some next) :
    state.ensure upper row.1 = (.registered row.2, next) ∧ next.next = state.next + 1 ∧ next.next ≤ upper ∧
    state.bindings row.1.origin = none ∧ ∀ item key, recorded next item key ↔ recorded state item key ∨ (item, key) = row := by
  obtain ⟨chosen, assigned⟩ := row; cases h : state.bindings chosen.origin with
  | some => simp [insertRow, h] at ok
  | none =>
    by_cases room : state.next < upper ∧ state.next < UInt64.size
    · have alloc := state.ensure_fresh upper chosen h room; simp [insertRow, h, alloc] at ok; obtain ⟨rfl, rfl⟩ := ok
      refine ⟨alloc, rfl, room.1, rfl, fun item key => ?_⟩
      obtain ⟨origin, _, _⟩ := item; obtain ⟨selected, _, _⟩ := chosen
      by_cases e : origin = selected <;> simp [recorded, h, e, and_assoc, eq_comm]
    · simp [insertRow, h, state.ensure_exhausted upper chosen h room] at ok

private theorem reconstruction (upper first : Nat) (rows : List Row) (final : Model) (range : first ≤ upper)
    (ok : rows.foldlM (insertRow upper) (.empty first) = some final) :
    final.Valid ∧ final.next = first + rows.length ∧ final.next ≤ upper ∧
      rows.Pairwise (fun a b => a.1.origin ≠ b.1.origin) ∧ ∀ item key, recorded final item key ↔ (item, key) ∈ rows := by
  induction rows using List.reverseRecOn generalizing final with
  | nil => cases ok; exact ⟨State.valid_empty _, rfl, range, .nil, by simp [recorded, State.empty]⟩
  | append_singleton prior last ih =>
    rw [List.foldlM_append] at ok; obtain ⟨state, h, step⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨commit, count, bound, fresh, exactRow⟩ := insertRow_spec (by simpa using step)
    obtain ⟨valid, size, _, unique, earlier⟩ := ih state h
    have valid' := state.ensure_preserves_valid upper last.1 valid; rw [commit] at valid'
    refine ⟨valid', by simp [count, size, Nat.add_assoc], bound,
      List.pairwise_append.mpr ⟨unique, by simp, fun ⟨i, k⟩ hi b hb eq => ?_⟩, fun item key => by simp [exactRow, earlier]⟩
    obtain rfl := List.mem_singleton.mp hb; have known := (earlier i k).mpr hi; unfold recorded at known
    rw [show i.origin = b.1.origin from eq, fresh] at known; contradiction

variable {first last : UInt64} {rows before after : Array (Intent Attempt (List String) Selection Evidence × Key)}
    {state final : Hydra.Realization.Registration.State Attempt (List String) Selection Evidence}

private theorem check_spec (ok : check first last rows = some state) :
    first ≤ last ∧ state.Valid ∧ state.next = first.toNat + rows.size ∧ state.next ≤ last.toNat + 1 ∧
      rows.toList.Pairwise (fun a b => a.1.origin ≠ b.1.origin) ∧ ∀ item key, recorded state item key ↔ (item, key) ∈ rows := by
  unfold check at ok; split at ok <;> [skip; contradiction]; rename_i h
  obtain ⟨valid, count, bound, unique, exactRows⟩ := reconstruction _ _ _ _ (Nat.le_succ_of_le (UInt64.le_iff_toNat_le.mp h)) ok
  exact ⟨h, valid, by simpa using count, bound, unique, fun item key => by simpa using exactRows item key⟩

/-- The reconstructed model has unique keys, no repeated origin in the
input and a bounded allocation cursor equal to the first ID plus the row count. -/
public theorem check_valid (ok : check first last rows = some state) :
    first ≤ last ∧ state.Valid ∧ state.next = first.toNat + rows.size ∧
      state.next ≤ last.toNat + 1 ∧ rows.toList.Pairwise (fun a b => a.1.origin ≠ b.1.origin) :=
  let s := check_spec ok; ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1⟩

/-- The keys and immutable citations in the model are exactly the rows
of this inventory, including ordinal and evidence. -/
public theorem check_exact (ok : check first last rows = some state) (item : Item) (key : Key) :
    recorded state item key ↔ (item, key) ∈ rows := (check_spec ok).2.2.2.2.2 item key

private theorem extension {upper : Nat} (tail : List Row) (ok : tail.foldlM (insertRow upper) state = some final) :
    history state (tail.map fun r => (upper, r.1)) = final := by
  induction tail generalizing state with
  | nil => cases ok; rfl
  | cons row tail ih =>
    rw [List.foldlM_cons] at ok; obtain ⟨next, h, rest⟩ := Option.bind_eq_some_iff.mp ok
    change history (state.ensure upper row.1).2 (tail.map fun r => (upper, r.1)) = _; rw [(insertRow_spec h).1]; exact ih rest

/-- A successful comparison explains the later observation by replaying
just its new rows from the earlier model at the configured bound. -/
public theorem continues_history (ok : continues first last before after = true) :
    ∃ initial next tail, check first last before = some initial ∧ check first last after = some next ∧
      before.toList ++ tail = after.toList ∧ history initial (tail.map fun r => (last.toNat + 1, r.1)) = next := by
  simp only [continues, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨initial, old⟩, ⟨next, new⟩⟩, tail, split⟩ := ok; refine ⟨initial, next, tail, old, new, split, ?_⟩
  have hle := (check_valid old).1; rw [check, ite_eq_left hle] at old new; rw [← split, List.foldlM_append, old] at new; exact extension tail new

/-- A reference explanation of the observed update can include the exact
item and key as a final replay. Its physical writer is unknown. -/
public theorem explains_receipt (ok : continues first last before after = true) (item : Item) (key : Key) (present : (item, key) ∈ after) :
    ∃ initial next prior, check first last before = some initial ∧ check first last after = some next ∧
      (history initial prior).ensure (last.toNat + 1) item = (.registered key, next) := by
  obtain ⟨initial, next, tail, old, new, _, h⟩ := continues_history ok
  exact ⟨initial, next, tail.map (fun r => (last.toNat + 1, r.1)), old, new,
    h ▸ next.ensure_replay _ _ _ ((check_exact new item key).mpr present)⟩

local notation "Provider" => Registry Attempt (List String) Selection Evidence

/-- Read a new inventory and check its prefix and receipt against the
supplied observations. IO exceptions propagate. This diagnostic read does
not reserve a key or guarantee that a later read sees the same rows. -/
public def confirm (registry : Provider) (first last : UInt64) (before : Array Row) (item : Item) (key : Key) : IO (Option (Array Row)) := do
  let after ← registry.observe
  if continues first last before after && after.any (fun row => decide (row = (item, key))) then return some after
  return none

/-- A normal confirmation used this exact provider observation, and the
two inventories admit a history ending with the indicated receipt. -/
public theorem confirm_result {registry : Provider} {item : Item} {key : Key} {s t : World}
    (ok : confirm registry first last before item key s = .ok (some after) t) :
    registry.observe s = .ok after t ∧ continues first last before after = true ∧ (item, key) ∈ after ∧
      ∃ initial next prior, check first last before = some initial ∧ check first last after = some next ∧
        (history initial prior).ensure (last.toNat + 1) item = (.registered key, next) := by
  apply Triple.of_ok ok; unfold confirm
  set_option experimental.vcgen true in vcgen <;> simp_all [Bool.and_eq_true, Array.any_eq_true]
  · obtain ⟨_, _, _, heq⟩ := ‹continues _ _ _ _ = true ∧ _›; exact heq ▸ Array.getElem_mem ‹_›
  · obtain ⟨ext, _, _, heq⟩ := ‹continues _ _ _ _ = true ∧ _›
    obtain ⟨i, n, p, h1, h2, h3⟩ := explains_receipt ext _ _ (heq ▸ Array.getElem_mem ‹_›); exact ⟨i, h1, n, h2, p, h3⟩

/-- A view reconstructed from a supplied observation at an IO boundary.
The relation `samples` associates boundary tokens with inventory rows.
Its justification belongs to the observer, which must supply complete
ordered snapshots at the relevant boundaries. -/
@[expose] public def Observed (first last : UInt64) (samples : World → Array Row → Prop) (u : World) (state : Model) : Prop :=
  ∃ rows, samples u rows ∧ check first last rows = some state

end
end Hydra.Controller.ReportMaterialization.Inventory
