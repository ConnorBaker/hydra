import Hydra.Scheduler.Grpc.Upload.Table

/-! Project one serialized table history onto an upload generation.
Only a committed reallocation of the observed key is excluded. -/

namespace Hydra.Scheduler.Grpc.Upload

open Lifetime (Entries Entry Step)
open Server (entry position lookup)
open Relation (ReflTransGen)

variable {policy : Policy} {token : String} {now : Nat} {table next : Entries}

/-- A successful operation starts a generation exactly at Begin's key. -/
def Edit.allocates (token : String) : Edit α → Prop
  | .begin key .. => token = key
  | _ => False

/-- A serialized table change within the tracked generation. The
idle sweep commits on failure, including a failed Begin on this key.
Success here concerns the table operation only, before sending a reply. -/
inductive Edit.Change (policy : Policy) (token : String) : Entries → Entries → Prop where
  /-- Keep only the sweep when the operation fails. -/
  | failed {α} (op : Edit α) {table now cause}
      (error : op.run policy now (Lifetime.sweep table now policy.idleMs) = .error cause) :
      Change policy token table (Lifetime.sweep table now policy.idleMs)
  /-- Commit a successful edit other than allocation at the watched key. -/
  | accepted {α} (op : Edit α) {table now result next}
      (ok : op.run policy now (Lifetime.sweep table now policy.idleMs) = .ok (result, next))
      (same : ¬ op.allocates token) : Change policy token table next

private theorem inserted {key : String} {old updated : Entry}
    (found : table[key]? = some old) (step : Step (some old) (some updated)) :
    ReflTransGen Step table[token]? (table.insert key updated)[token]? := by
  by_cases equal : token = key
  · subst token
    rw [Std.HashMap.getElem?_insert_self, found]
    exact .single step
  · simp [Std.HashMap.getElem?_insert, Ne.symm equal]; exact .refl

private theorem get_ok {key : String} {old : Entry}
    (ok : entry table key = .ok old) : table[key]? = some old := by
  unfold entry at ok
  split at ok
  · cases ok; assumption
  · contradiction

private theorem accepted_step {op : Edit α} {result : α}
    (ok : op.run policy now table = .ok (result, next)) (same : ¬ op.allocates token) :
    ReflTransGen Step table[token]? next[token]? := by
  cases op with
  | begin key header bytes =>
    change token ≠ key at same
    simp only [Edit.run, bind, Except.bind] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases ok
    simp [Std.HashMap.getElem?_insert, Ne.symm same]; exact .refl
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
          exact inserted (get_ok get) (.close close)
  | publish key outcome =>
    cases get : entry table key with
    | error => simp only [Edit.run, get, bind, Except.bind] at ok; contradiction
    | ok e =>
      cases complete : Lifetime.complete now e outcome with
      | error => simp only [Edit.run, get, complete, bind, Except.bind] at ok; contradiction
      | ok finished =>
        simp only [Edit.run, get, complete, bind, Except.bind] at ok
        cases ok
        exact inserted (get_ok get) (.returned complete)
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
          exact .single (.released released)
        · simp [Std.HashMap.getElem?_erase, Ne.symm eq]; exact .refl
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
              exact inserted (get_ok get) .read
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
          all_goals cases ok; exact inserted (get_ok get) .append

/-- Every intervening edit projects to the lifetime relation. In particular
a lost reply does not erase either the sweep or the successful edit. -/
theorem Edit.history_steps (history : ReflTransGen (Change policy token) table next) :
    ReflTransGen Step table[token]? next[token]? := by
  induction history with
  | refl => exact .refl
  | tail _ change ih =>
    cases change with
    | failed => exact ih.trans (Lifetime.sweep_steps ..)
    | accepted _ ok same => exact (ih.trans (Lifetime.sweep_steps ..)).trans (accepted_step ok same)

end Hydra.Scheduler.Grpc.Upload
