module

public import HydraPlacementRpc.Grpc.Upload.Table
public import HydraPlacementRpcLaws.Grpc
public import HydraPlacementRpcLaws.Grpc.Upload.Lifetime
public import HydraFoundationProof.WP
import Std.Data.HashMap.Lemmas
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Server
import all HydraPlacementRpc.Grpc.Upload.Table

/-! Project one serialized table history onto an upload generation.
Only a committed reallocation of the observed key is excluded. -/

namespace Hydra.Scheduler.Grpc.Upload

open Lifetime (Entries Entry Step)
open Hydra.Protocol.Placement.Upload (Page position_push)
open Server (entry position lookup)
open Relation (ReflTransGen)
open Hydra.WP Std.WP Lean.Order
open scoped Hydra.WP

variable {policy : Policy} {token : String} {now : Nat} {table next : Entries}

/-- A successful operation starts a generation exactly at Begin's key. -/
public def Edit.allocates (token : String) : Edit α → Prop
  | .begin key .. => token = key
  | _ => False

/-- A serialized table change within the tracked generation. The
idle sweep commits on failure, including a failed Begin on this key.
Success here concerns the table operation only, before sending a reply. -/
public inductive Edit.Change (policy : Policy) (token : String) : Entries → Entries → Prop where
  /-- Keep only the sweep when the operation fails. -/
  | failed {α} (op : Edit α) {table now cause}
      (error : op.run policy now (Lifetime.sweep table now policy.idleMs) = .error cause) :
      Change policy token table (Lifetime.sweep table now policy.idleMs)
  /-- Commit a successful edit other than allocation at the watched key. -/
  | accepted {α} (op : Edit α) {table now result next}
      (ok : op.run policy now (Lifetime.sweep table now policy.idleMs) = .ok (result, next))
      (same : ¬ op.allocates token) : Change policy token table next


/-- When the later entry is still receiving, the header survives and
every previously stored page is still present. -/
public def Edit.Keeps (prior later : Option Entry) : Prop :=
  ∀ h t b n ps, later = some ⟨h, t, .receiving b n ps⟩ →
    ∃ t₀ b₀ n₀ ps₀, prior = some ⟨h, t₀, .receiving b₀ n₀ ps₀⟩ ∧
      ∀ page ∈ ps₀, page ∈ ps

/-- The stored pages have consecutive positions, account for the cursor
and contain no empty request batches. -/
public def Edit.Aligned (limit n : Nat) (ps : Array Page) : Prop :=
  n ≤ limit ∧ ∃ parts, ps.toList = Hydra.Protocol.Placement.Upload.position parts ∧
    n = parts.flatten.length ∧ ∀ rows ∈ parts, 0 < rows.length

private theorem extend {limit n : Nat} {ps : Array Page} {rows : Array Snapshot.Request}
    (positive : ¬ rows.isEmpty = true) (bound : n + rows.size ≤ limit) (aligned : Edit.Aligned limit n ps) :
    Edit.Aligned limit (n + rows.size) (ps.push ⟨n, rows.toList⟩) := by
  obtain ⟨_, parts, ordered, rfl, nonempty⟩ := aligned
  refine ⟨bound, parts ++ [rows.toList], by rw [Array.toList_push, ordered, position_push], by simp, ?_⟩
  rintro part mem; rcases List.mem_append.mp mem with old | last
  · exact nonempty part old
  · obtain rfl := List.mem_singleton.mp last
    exact List.length_pos_iff.mpr (by simpa [Array.isEmpty_iff] using positive)

private def Edit.Extends (prior later : Option Entry) : Prop :=
  ∀ h t b n ps, later = some ⟨h, t, .receiving b n ps⟩ →
    ∃ t₀ b₀ n₀ ps₀, prior = some ⟨h, t₀, .receiving b₀ n₀ ps₀⟩ ∧
      (∀ page ∈ ps₀, page ∈ ps) ∧
      (Edit.Aligned h.requestCount n₀ ps₀ → Edit.Aligned h.requestCount n ps)

private theorem same_entry {e : Option Entry} : Edit.Extends e e :=
  fun _ _ _ _ _ eq => ⟨_, _, _, _, eq, fun _ hp => hp, id⟩

private theorem kept_sweep (table : Entries) (token : String) (now idle : Nat) :
    Edit.Extends table[token]? (Lifetime.sweep table now idle)[token]? := by
  rw [Lifetime.lookup_sweep]; intro h t b n ps found
  cases e : table[token]? <;> simp only [e, Option.filter] at found
  · cases found
  · split at found <;> [exact same_entry _ _ _ _ _ found; cases found]

private theorem Edit.Extends.trans {a b c : Option Entry}
    (left : Edit.Extends a b) (right : Edit.Extends b c) : Edit.Extends a c := by
  intro h t cost n ps found
  obtain ⟨_, _, _, _, prior, later, grow⟩ := right h t cost n ps found
  obtain ⟨_, _, _, _, first, earlier, along⟩ := left _ _ _ _ _ prior
  exact ⟨_, _, _, _, first, fun p hp => later p (earlier p hp), grow ∘ along⟩

private theorem close_keeps {now extent : Nat} {old updated : Entry} {action}
    (ok : Lifetime.finish now extent old = .ok (action, updated)) :
    Edit.Extends (some old) (some updated) := by
  intro h t b n ps found; cases found; rcases old with ⟨header, touched, phase⟩
  cases phase <;> simp [Lifetime.finish] at ok <;> split_ifs at ok <;> simp_all

private theorem return_keeps {now : Nat} {old updated : Entry} {outcome}
    (ok : Lifetime.complete now old outcome = .ok updated) :
    Edit.Extends (some old) (some updated) := by
  intro h t b n ps found; cases found; rcases old with ⟨header, touched, phase⟩
  cases phase <;> simp [Lifetime.complete] at ok

private theorem inserted {key : String} {old updated : Entry}
    (found : table[key]? = some old) (step : Step (some old) (some updated))
    (keeps : Edit.Extends (some old) (some updated)) :
    ReflTransGen Step table[token]? (table.insert key updated)[token]? ∧
      Edit.Extends table[token]? (table.insert key updated)[token]? := by
  by_cases equal : token = key
  · subst token; rw [Std.HashMap.getElem?_insert_self, found]; exact ⟨.single step, keeps⟩
  · simp [Std.HashMap.getElem?_insert, Ne.symm equal]; exact ⟨.refl, same_entry⟩

@[local spec low]
private theorem call_Except {ε α : Type} (x : Except ε α) (post : α → Prop) (eposts : ε → Prop) :
    Triple x ((∀ a, x = .ok a → post a) ∧ (∀ e, x = .error e → eposts e)) post eposts := by
  refine Triple.intro fun ⟨hok, herr⟩ => ?_
  simp only [WP.wp, WP.trans, PredTrans.apply_mk, pushExcept]
  cases hx : x with | ok a => exact hok a hx | error e => exact herr e hx

private theorem of_except_ok {ε α : Type} {x : Except ε α} {a : α} {P : Prop}
    (h : x = .ok a) (ht : Triple x True (fun r => r = a → P) (fun _ => True)) : P := by
  have hwp := ht.le_wp trivial; rw [h] at hwp
  simp only [WP.wp, WP.trans, PredTrans.apply_mk, pushExcept] at hwp; exact hwp trivial

section
set_option experimental.vcgen true

private theorem begin_run_ok {key : String} {header : Hydra.Protocol.Placement.Upload.Header}
    {bytes : Nat} {reply : hydra_scheduler_v1.UploadAck}
    (ok : (Edit.begin key header bytes).run policy now table = .ok (reply, next)) :
    reply = Server.ack key header 0 header.requestCount ∧
      next = table.insert key ⟨header, now, .receiving bytes 0 #[]⟩ := by
  apply of_except_ok ok; unfold Edit.run; vcgen; simp_all; grind

private theorem close_run_ok {wire : hydra_scheduler_v1.UploadPosition} {header : Hydra.Protocol.Placement.Upload.Header}
    {action : Lifetime.Close} (ok : (Edit.close wire).run policy now table = .ok ((header, action), next)) :
    ∃ old updated pos, table[wire.upload_id]? = some old ∧ position wire.position = .ok pos ∧
      Lifetime.finish now pos old = .ok (action, updated) ∧
      header = old.header ∧ next = table.insert wire.upload_id updated := by
  apply of_except_ok ok; unfold Edit.run entry; vcgen; simp_all

private theorem publish_run_ok {result stored : Lifetime.Outcome}
    (ok : (Edit.publish token result).run policy now table = .ok (stored, next)) :
    ∃ old finished, table[token]? = some old ∧ Lifetime.complete now old result = .ok finished ∧
      stored = result ∧ next = table.insert token finished := by
  apply of_except_ok ok; unfold Edit.run entry; vcgen; simp_all

private theorem release_run_ok {reply : hydra_scheduler_v1.UploadAck}
    (ok : (Edit.release token).run policy now table = .ok (reply, next)) :
    ∃ old, table[token]? = some old ∧ Lifetime.release old = .ok () ∧
      reply = Server.ack token old.header 0 0 ∧ next = table.erase token := by
  apply of_except_ok ok; unfold Edit.run entry; vcgen; simp_all

private theorem read_run_ok {wire : hydra_scheduler_v1.UploadPosition} {view : Server.View}
    (ok : (Edit.read wire).run policy now table = .ok (view, next)) :
    ∃ header touched rows pos, table[wire.upload_id]? = some ⟨header, touched, .finished (.ok rows)⟩ ∧
      position wire.position = .ok pos ∧ pos ≤ rows.size ∧
      view = (header, rows, pos) ∧ next = table.insert wire.upload_id ⟨header, now, .finished (.ok rows)⟩ := by
  apply of_except_ok ok; unfold Edit.run lookup entry; vcgen
  cases ‹Entry› with | mk h t ph => cases ph <;> simp_all

private theorem append_run_ok {wire : hydra_scheduler_v1.UploadInputPage} {bytes : Nat}
    {reply : hydra_scheduler_v1.UploadAck}
    (ok : (Edit.append wire bytes).run policy now table = .ok (reply, next)) :
    ∃ header touched charged cur pages pos requests,
      table[wire.upload_id]? = some ⟨header, touched, .receiving charged cur pages⟩ ∧
      position wire.offset = .ok pos ∧ Grpc.decodeRequestBatch header.resources wire.requests = .ok requests ∧
      ¬ requests.isEmpty = true ∧
      ((pos < cur ∧ next = table.insert wire.upload_id ⟨header, now, .receiving charged cur pages⟩ ∧
          (pages.find? (·.offset == pos)).any (fun prior => decide (prior = ⟨pos, requests.toList⟩)) = true) ∨
       (pos = cur ∧ pos + requests.size ≤ header.requestCount ∧
          next = table.insert wire.upload_id ⟨header, now, .receiving (charged + bytes)
            (pos + requests.size) (pages.push ⟨pos, requests.toList⟩)⟩)) := by
  apply of_except_ok ok; unfold Edit.run entry; vcgen <;> simp_all [Except.mapError]
  all_goals cases ‹Entry› with | mk h t ph =>
    cases ph <;> simp_all
    cases hdec : Grpc.decodeRequestBatch h.resources wire.requests <;> simp_all
    first | exact .inl ‹_› | exact ⟨by omega, by grind⟩

end

private theorem accepted_step {op : Edit α} {result : α}
    (ok : op.run policy now table = .ok (result, next)) (same : ¬ op.allocates token) :
    ReflTransGen Step table[token]? next[token]? ∧ Edit.Extends table[token]? next[token]? := by
  cases op with
  | begin key header bytes =>
    change token ≠ key at same
    obtain ⟨_, rfl⟩ := begin_run_ok ok
    simp [Std.HashMap.getElem?_insert, Ne.symm same]; exact ⟨.refl, same_entry⟩
  | close wire =>
    obtain ⟨_, _, _, found, _, close, _, rfl⟩ := close_run_ok ok
    exact inserted found (.close close) (close_keeps close)
  | publish key outcome =>
    obtain ⟨_, _, found, complete, _, rfl⟩ := publish_run_ok ok
    exact inserted found (.returned complete) (return_keeps complete)
  | release key =>
    obtain ⟨_, found, released, _, rfl⟩ := release_run_ok ok
    by_cases eq : token = key
    · subst token; rw [found, Std.HashMap.getElem?_erase_self]; exact ⟨.single (.released released), by simp [Edit.Extends]⟩
    · simp [Std.HashMap.getElem?_erase, Ne.symm eq]; exact ⟨.refl, same_entry⟩
  | read wire =>
    obtain ⟨_, _, _, _, found, _, _, _, rfl⟩ := read_run_ok ok
    exact inserted found .read (by simp [Edit.Extends])
  | append wire bytes =>
    obtain ⟨_, _, _, _, _, _, _, found, _, _, nonempty, hbr⟩ := append_run_ok ok
    rcases hbr with ⟨_, rfl, _⟩ | ⟨rfl, bound, rfl⟩
    · exact inserted found .append fun _ _ _ _ _ hf => by cases hf; exact ⟨_, _, _, _, rfl, fun _ h => h, id⟩
    · exact inserted found .append fun _ _ _ _ _ hf => by
        cases hf; exact ⟨_, _, _, _, rfl, fun _ h => by simp [h], extend nonempty bound⟩

/-- Every intervening edit projects to the lifetime relation. In particular
a lost reply does not erase either the sweep or the successful edit. -/
public theorem Edit.history_steps (history : ReflTransGen (Change policy token) table next) :
    ReflTransGen Step table[token]? next[token]? := by
  induction history with
  | refl => exact .refl
  | tail _ change ih =>
    cases change with
    | failed => exact ih.trans (Lifetime.sweep_steps ..)
    | accepted _ ok same => exact (ih.trans (Lifetime.sweep_steps ..)).trans (accepted_step ok same).1

/-- Interleaved edits cannot alter a page previously accepted for a
still-receiving generation. This includes replays and failed operations. -/
private theorem Edit.history_extends (history : ReflTransGen (Change policy token) table next) :
    Edit.Extends table[token]? next[token]? := by
  induction history with
  | refl => exact same_entry
  | tail _ change ih =>
    cases change with
    | failed => exact ih.trans (kept_sweep _ _ _ _)
    | accepted _ ok same =>
      exact (ih.trans (kept_sweep _ _ _ _)).trans (accepted_step ok same).2

/-- Matched pages survive so long as the generation is still receiving. -/
public theorem Edit.history_keeps (history : ReflTransGen (Change policy token) table next) :
    Edit.Keeps table[token]? next[token]? := by
  intro h t b n ps found
  obtain ⟨_, _, _, _, old, kept, _⟩ := Edit.history_extends history _ _ _ _ _ found
  exact ⟨_, _, _, _, old, kept⟩

/-- The receiver cursor accounts for exactly the stored rows across all
intervening commits in one generation, including replay and idle sweeps. -/
public theorem Edit.history_aligned {header h : Hydra.Protocol.Placement.Upload.Header}
    {start bytes t b n : Nat} {ps : Array Page}
    (initial : table[token]? = some ⟨header, start, .receiving bytes 0 #[]⟩)
    (history : ReflTransGen (Change policy token) table next)
    (found : next[token]? = some ⟨h, t, .receiving b n ps⟩) :
    h = header ∧ Edit.Aligned h.requestCount n ps := by
  obtain ⟨_, _, _, _, old, _, grow⟩ := Edit.history_extends history _ _ _ _ _ found
  rw [initial] at old
  cases old
  exact ⟨rfl, grow ⟨Nat.zero_le _, [], rfl, rfl, by simp⟩⟩

end Hydra.Scheduler.Grpc.Upload
