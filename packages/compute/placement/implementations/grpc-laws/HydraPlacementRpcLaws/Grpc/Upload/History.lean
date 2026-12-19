module

public import HydraPlacementRpc.Grpc.Upload.Table
public import HydraPlacementRpcLaws.Grpc
public import HydraPlacementRpcLaws.Grpc.Upload.Lifetime
import Std.Data.HashMap.Lemmas
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Table

/-! Project one serialized table history onto an upload generation.
Only a committed reallocation of the observed key is excluded. -/

namespace Hydra.Scheduler.Grpc.Upload

open Lifetime (Entries Entry Step)
open Hydra.Protocol.Placement.Upload (Page position_push)
open Server (entry position lookup)
open Relation (ReflTransGen)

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
    (positive : ¬ rows.isEmpty = true) (bound : n + rows.size ≤ limit)
    (aligned : Edit.Aligned limit n ps) :
    Edit.Aligned limit (n + rows.size) (ps.push ⟨n, rows.toList⟩) := by
  obtain ⟨_, parts, ordered, rfl, nonempty⟩ := aligned
  refine ⟨bound, parts ++ [rows.toList], by rw [Array.toList_push, ordered, position_push],
    by simp, ?_⟩
  intro part mem
  rcases List.mem_append.mp mem with old | last
  · exact nonempty part old
  obtain rfl := List.mem_singleton.mp last
  apply List.length_pos_iff.mpr
  simpa [Array.isEmpty_iff] using positive

private def Edit.Extends (prior later : Option Entry) : Prop :=
  ∀ h t b n ps, later = some ⟨h, t, .receiving b n ps⟩ →
    ∃ t₀ b₀ n₀ ps₀, prior = some ⟨h, t₀, .receiving b₀ n₀ ps₀⟩ ∧
      (∀ page ∈ ps₀, page ∈ ps) ∧
      (Edit.Aligned h.requestCount n₀ ps₀ → Edit.Aligned h.requestCount n ps)

private theorem same_entry {e : Option Entry} : Edit.Extends e e :=
  fun _ _ _ _ _ eq => ⟨_, _, _, _, eq, fun _ hp => hp, id⟩

private theorem kept_sweep (table : Entries) (token : String) (now idle : Nat) :
    Edit.Extends table[token]? (Lifetime.sweep table now idle)[token]? := by
  rw [Lifetime.lookup_sweep]
  intro h t b n ps found
  cases e : table[token]? with
  | none => simp [e] at found
  | some row =>
    simp only [e, Option.filter] at found
    split at found
    · exact same_entry _ _ _ _ _ found
    · contradiction

private theorem Edit.Extends.trans {a b c : Option Entry}
    (left : Edit.Extends a b) (right : Edit.Extends b c) : Edit.Extends a c := by
  intro h t cost n ps found
  obtain ⟨_, _, _, _, prior, later, grow⟩ := right h t cost n ps found
  obtain ⟨_, _, _, _, first, earlier, along⟩ := left _ _ _ _ _ prior
  exact ⟨_, _, _, _, first, fun p hp => later p (earlier p hp), grow ∘ along⟩

private theorem close_keeps {now extent : Nat} {old updated : Entry} {action}
    (ok : Lifetime.finish now extent old = .ok (action, updated)) :
    Edit.Extends (some old) (some updated) := by
  intro h t b n ps found
  cases found
  rcases old with ⟨header, touched, phase⟩
  cases phase <;> simp [Lifetime.finish] at ok <;> split_ifs at ok <;> simp_all

private theorem return_keeps {now : Nat} {old updated : Entry} {outcome}
    (ok : Lifetime.complete now old outcome = .ok updated) :
    Edit.Extends (some old) (some updated) := by
  intro h t b n ps found
  cases found
  rcases old with ⟨header, touched, phase⟩
  cases phase <;> simp [Lifetime.complete] at ok

private theorem inserted {key : String} {old updated : Entry}
    (found : table[key]? = some old) (step : Step (some old) (some updated))
    (keeps : Edit.Extends (some old) (some updated)) :
    ReflTransGen Step table[token]? (table.insert key updated)[token]? ∧
      Edit.Extends table[token]? (table.insert key updated)[token]? := by
  by_cases equal : token = key
  · subst token
    rw [Std.HashMap.getElem?_insert_self, found]
    exact ⟨.single step, keeps⟩
  · simp [Std.HashMap.getElem?_insert, Ne.symm equal]; exact ⟨.refl, same_entry⟩

private theorem get_ok {key : String} {old : Entry}
    (ok : entry table key = .ok old) : table[key]? = some old := by
  unfold entry at ok
  split at ok
  · cases ok; assumption
  · contradiction

private theorem accepted_step {op : Edit α} {result : α}
    (ok : op.run policy now table = .ok (result, next)) (same : ¬ op.allocates token) :
    ReflTransGen Step table[token]? next[token]? ∧ Edit.Extends table[token]? next[token]? := by
  cases op with
  | begin key header bytes =>
    change token ≠ key at same
    simp only [Edit.run, bind, Except.bind] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    simp [Std.HashMap.getElem?_insert, Ne.symm same]; exact ⟨.refl, same_entry⟩
  | close wire =>
    cases get : entry table wire.upload_id with
    | error => simp only [Edit.run, get, bind, Except.bind] at ok; contradiction
    | ok e =>
      cases pos : position wire.position with
      | error => simp only [Edit.run, get, pos, bind, Except.bind] at ok; contradiction
      | ok n =>
        cases close : Lifetime.finish now n e with
        | error => simp only [Edit.run, get, pos, close, bind, Except.bind] at ok; contradiction
        | ok pair =>
          rcases pair with ⟨action, updated⟩
          simp only [Edit.run, get, pos, close, bind, Except.bind] at ok
          cases ok
          exact inserted (get_ok get) (.close close) (close_keeps close)
  | publish key outcome =>
    cases get : entry table key with
    | error => simp only [Edit.run, get, bind, Except.bind] at ok; contradiction
    | ok e =>
      cases complete : Lifetime.complete now e outcome with
      | error => simp only [Edit.run, get, complete, bind, Except.bind] at ok; contradiction
      | ok finished =>
        simp only [Edit.run, get, complete, bind, Except.bind] at ok
        cases ok
        exact inserted (get_ok get) (.returned complete) (return_keeps complete)
  | release key =>
    cases get : entry table key with
    | error => simp only [Edit.run, get, bind, Except.bind] at ok; contradiction
    | ok e =>
      cases released : Lifetime.release e with
      | error => simp only [Edit.run, get, released, bind, Except.bind] at ok; contradiction
      | ok =>
        simp only [Edit.run, get, released, bind, Except.bind] at ok
        cases ok
        by_cases eq : token = key
        · subst token
          rw [get_ok get, Std.HashMap.getElem?_erase_self]
          exact ⟨.single (.released released), by simp [Edit.Extends]⟩
        · simp [Std.HashMap.getElem?_erase, Ne.symm eq]; exact ⟨.refl, same_entry⟩
  | read wire =>
    cases get : entry table wire.upload_id with
    | error => simp only [Edit.run, lookup, get, bind, Except.bind] at ok; contradiction
    | ok e =>
      cases pos : position wire.position with
      | error => simp only [Edit.run, lookup, get, pos, bind, Except.bind] at ok; contradiction
      | ok n =>
        rcases e with ⟨header,touched,phase⟩
        cases phase with
        | receiving | planning =>
          simp only [Edit.run, lookup, get, pos, bind, Except.bind] at ok; contradiction
        | finished out =>
          cases out with
          | error =>
            simp only [Edit.run, lookup, get, pos, bind, Except.bind] at ok; contradiction
          | ok rows =>
            simp only [Edit.run, lookup, get, pos, bind, Except.bind] at ok
            split at ok
            · cases ok
              exact inserted (get_ok get) .read (by simp [Edit.Extends])
            · contradiction
  | append wire bytes =>
    cases get : entry table wire.upload_id with
    | error => simp only [Edit.run, get, bind, Except.bind] at ok; contradiction
    | ok e =>
      cases pos : position wire.offset with
      | error => simp only [Edit.run, get, pos, bind, Except.bind] at ok; contradiction
      | ok n =>
        rcases e with ⟨header,touched,phase⟩
        cases phase with
        | planning | finished => simp only [Edit.run, get, pos, bind, Except.bind] at ok; contradiction
        | receiving =>
          simp only [Edit.run, get, pos, bind, Except.bind] at ok
          repeat' first | contradiction | split at ok
          all_goals
            cases ok
            refine inserted (get_ok get) .append ?_
            intro h t b n ps found
            cases found
            refine ⟨_, _, _, _, rfl, fun p hp => by simp [hp], ?_⟩
          · exact id
          · rename_i positive _ contiguous _
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at contiguous
            obtain ⟨rfl, bound⟩ := contiguous
            exact extend positive bound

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
