module

public import HydraPlacementRpcLaws.Grpc.Upload.Correspondence
public import HydraPlacementRpcLaws.Grpc.Upload.History
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpcLaws.Grpc.Upload.History
import all HydraPlacementRpcLaws.Grpc.Upload.Provenance

/-! A common table execution for the Read loop, including unrelated
traffic and possible expiry between linked observations. -/

namespace Hydra.Scheduler.Grpc.Upload.Server

open Lifetime (Entries Entry Step)
open Relation (ReflTransGen)
open hydra_scheduler_v1 (UploadPosition UploadAck)
open Read (World)

/-- Requested offset, rendered range and packed selection bytes. -/
public abbrev Observation := Nat × UploadAck × ByteArray

/-- A single interleaving of edits. Only the caller's correlated Reads
contribute observations. Packing uses a copy and need not finish before
the next edit. No successful reallocation of this token is allowed. -/
public inductive History (policy : Policy) (token : String) :
    Entries → List Observation → Entries → Prop where
  /-- Stop at the current table, with no further observations. -/
  | done {entries} : History policy token entries [] entries
  /-- An unobserved change, including other callers and lost replies. -/
  | edit {first next last observations}
      (change : Edit.Change policy token first next)
      (rest : History policy token next observations last) :
      History policy token first observations last
  /-- Copy under the lock and match the successful rendering of the copy. -/
  | read {first next last now offset view limit range encoded bytes tail}
      (copy : lookup ⟨token, toString (offset : Nat)⟩ now
        (Lifetime.sweep first now policy.idleMs) = .ok (view, next))
      (rendered : render token limit view = .ok (range, ⟨encoded, bytes⟩))
      (rest : History policy token next tail last) :
      History policy token first ((offset, range, bytes) :: tail) last

variable {policy : Policy} {token : String} {start first next last : Entries}
    {events : List Observation} {offset : Nat} {range : UploadAck} {bytes : ByteArray}

private theorem change_read {now : Nat} {view : View}
    (copy : lookup ⟨token, toString offset⟩ now
      (Lifetime.sweep first now policy.idleMs) = .ok (view, next)) :
    Edit.Change policy token first next :=
  .accepted (.read ⟨token, toString offset⟩) copy (fun h => h)

/-- A history containing observed Reads projects to the same lifetime
relation as an unobserved interleaving of edits. -/
public theorem History.changes (h : History policy token first events last) :
    ReflTransGen (Edit.Change policy token) first last := by
  induction h with
  | done => exact .refl
  | edit change _ ih => exact ih.head change
  | read copy _ _ ih => exact ih.head (change_read copy)

/-- The table used for an observed reply is reached by a prefix of
this execution. All earlier reads refresh their entries. -/
public theorem History.observed (h : History policy token first events last)
    (seen : (offset, range, bytes) ∈ events) :
    ∃ table now view updated limit encoded,
      ReflTransGen (Edit.Change policy token) first table ∧
      lookup ⟨token, toString offset⟩ now (Lifetime.sweep table now policy.idleMs) =
        .ok (view, updated) ∧
      render token limit view = .ok (range, ⟨encoded, bytes⟩) ∧
      ReflTransGen (Edit.Change policy token) updated last := by
  induction h with
  | done => cases seen
  | edit change _ ih =>
    obtain ⟨_, _, _, _, _, _, earlier, copied, rendered, later⟩ := ih seen
    exact ⟨_, _, _, _, _, _, earlier.head change, copied, rendered, later⟩
  | read copy rendered rest ih =>
    rcases List.mem_cons.mp seen with eq | seen
    · cases eq
      exact ⟨_, _, _, _, _, _, .refl, copy, rendered, rest.changes⟩
    · obtain ⟨_, _, _, _, _, _, earlier, copied, enc, later⟩ := ih seen
      exact ⟨_, _, _, _, _, _, earlier.head (change_read copy), copied, enc, later⟩

/-- Explicit transport correlation. Every successful decoded invocation
before the announced extent matches its position in one list. -/
public def Paired (call : Read.Call) (token : String) (snapshot : Snapshot) (before : World)
    (extent : Nat) (events : List Observation) : Prop :=
  ∀ prior world, Read.Trace call token snapshot 0 before prior world →
  ∀ offset : Nat, offset < extent → offset = (prior.flatMap (·.rows.toList)).length →
  ∀ payload next range bytes,
    call "Read" (UploadPosition.encode ⟨token, toString offset⟩) world = .ok (.ok payload) next →
    Read.decode payload = .ok (range, bytes) →
    events[prior.length]? = some (offset, range, bytes)

/-- One history supplies all per-call witnesses. The initial state
identifies the result committed at Finish. No final liveness is needed. -/
public theorem History.served {call : Read.Call} {snapshot : Snapshot} {before : World}
    {extent : Nat} {initial : Entry}
    (h : History policy token first events last)
    (found : first[token]? = some initial)
    (paired : Paired call token snapshot before extent events) :
    Served call token snapshot before extent initial := by
  intro prior world trace index bound cursor body final ack bytes reply decoded
  have pos := paired prior world trace index bound cursor body final ack bytes reply decoded
  obtain ⟨_, _, _, _, _, _, earlier, copied, rendered, _⟩ :=
    h.observed (List.mem_of_getElem? pos)
  have steps := Edit.history_steps earlier
  rw [found] at steps
  exact ⟨_, _, _, _, _, _, _, steps, copied, rendered⟩

private theorem absent {a : Option Entry}
    (history : ReflTransGen Step none a) : a = none := by
  induction history with
  | refl => rfl
  | tail _ step ih => rw [ih] at step; cases step

/-- Once a sweep or release removes the key, it stays absent through
the remainder of this generation. No subsequent Read can be copied. -/
public theorem History.absent (h : History policy token first events last)
    (gone : first[token]? = none) :
    last[token]? = none ∧ events = [] := by
  have final := Edit.history_steps h.changes
  rw [gone] at final
  refine ⟨Server.absent final, ?_⟩
  cases events with
  | nil => rfl
  | cons event tail =>
    rcases event with ⟨offset,range,bytes⟩
    obtain ⟨table, now, _, _, _, _, edits, copied, _, _⟩ :=
      h.observed (offset := offset) (range := range) (bytes := bytes) (by simp)
    obtain ⟨_, _, _, found, _⟩ := lookup_ok copied
    have steps := (Edit.history_steps edits).trans (Lifetime.sweep_steps table token now policy.idleMs)
    rw [gone, found] at steps
    cases Server.absent steps

/-- Once the release edit has succeeded, even a lost acknowledgment
leaves no further copies in this generation. Earlier copies may render. -/
public theorem History.after_release {now : Nat} {reply : UploadAck}
    (deleted : (Edit.release token).run policy now (Lifetime.sweep start now policy.idleMs) =
      .ok (reply, first))
    (h : History policy token first events last) :
    last[token]? = none ∧ events = [] := by
  apply h.absent
  generalize Lifetime.sweep start now policy.idleMs = table at deleted
  cases get : entry table token with
  | error => simp only [Edit.run, get, bind, Except.bind] at deleted; contradiction
  | ok e =>
    cases released : Lifetime.release e with
    | error => simp only [Edit.run, get, released, bind, Except.bind] at deleted; contradiction
    | ok =>
      simp only [Edit.run, get, released, bind, Except.bind] at deleted
      cases deleted
      exact Std.HashMap.getElem?_erase_self

open Hydra.Protocol.Placement.Upload (Header Page assemble)

/-- From a computation permit through reinsertion of its answer.
Other edits can intervene freely without a successful Begin at this
key. The second success implies no intervening completion used it. -/
public theorem published {header : Header} {pages : Array Page} {started completed : Nat}
    {held : Entries} {positionText : String} {outcome : Lifetime.Outcome}
    (permit : (Edit.close ⟨token, positionText⟩).run policy started
      (Lifetime.sweep start started policy.idleMs) = .ok ((header, .compute pages), held))
    (edits : ReflTransGen (Edit.Change policy token) held next)
    (committed : (Edit.publish token outcome).run policy completed
      (Lifetime.sweep next completed policy.idleMs) = .ok (outcome, first)) :
    first[token]? = some ⟨header, completed, .finished outcome⟩ := by
  have reserved : held[token]? = some ⟨header, started, .planning⟩ := by
    generalize Lifetime.sweep start started policy.idleMs = table at permit
    cases get : entry table token with
    | error => simp only [Edit.run, get, bind, Except.bind] at permit; contradiction
    | ok e =>
      cases pos : position positionText with
      | error => simp only [Edit.run, get, pos, bind, Except.bind] at permit; contradiction
      | ok n =>
        cases close : Lifetime.finish started n e with
        | error => simp only [Edit.run, get, pos, close, bind, Except.bind] at permit; contradiction
        | ok pair =>
          rcases pair with ⟨action, updated⟩
          simp only [Edit.run, get, pos, close, bind, Except.bind] at permit
          cases permit
          obtain ⟨_, _, rfl⟩ := Lifetime.finish_compute_iff.mp close
          exact Std.HashMap.getElem?_insert_self
  have steps := (Edit.history_steps edits).trans
    (Lifetime.sweep_steps next token completed policy.idleMs)
  rw [reserved] at steps
  generalize Lifetime.sweep next completed policy.idleMs = table at steps committed
  cases get : table[token]? with
  | none => simp [Edit.run, entry, get, bind, Except.bind] at committed
  | some e =>
    rw [get] at steps
    rcases e with ⟨h, t, phase⟩
    have found : entry table token = .ok ⟨h, t, phase⟩ := by simp [entry, get]; rfl
    cases phase with
    | receiving | finished =>
      simp only [Edit.run, found, Lifetime.complete, bind, Except.bind] at committed
      contradiction
    | planning =>
      rcases steps.cases_head with eq | ⟨_, firstStep, rest⟩
      · cases eq
        simp only [Edit.run, found, Lifetime.complete, bind, Except.bind] at committed
        cases committed
        exact Std.HashMap.getElem?_insert_self
      · obtain ⟨_, _, rfl⟩ := Lifetime.planning_step firstStep
        cases (Lifetime.finished_stable rest).2

/-- A computation permit, a successful solver call on the sealed pages
and a commit of its result, followed by all matched Read observations.
No promise that the final state still holds the key is needed. -/
public theorem History.recovery_iff {planner : Planner} {snapshot : Snapshot}
    {header : Header} {pages : Array Page} {positionText : String} {held : Entries}
    {rows : Array ByteArray} {completed started extent : Nat}
    {firstWorld lastWorld before after : World} {plan : Snapshot.Plan} {call : Read.Call}
    (permit : (Edit.close ⟨token, positionText⟩).run policy started
      (Lifetime.sweep start started policy.idleMs) = .ok ((header, .compute pages), held))
    (assembled : assemble header pages.toList = some snapshot)
    (solved : solve planner policy.retainedBytes header pages firstWorld = .ok (.ok rows) lastWorld)
    (edits : ReflTransGen (Edit.Change policy token) held next)
    (committed : (Edit.publish token (.ok rows)).run policy completed
      (Lifetime.sweep next completed policy.idleMs) = .ok (.ok rows, first))
    (h : History policy token first events last)
    (paired : Paired call token snapshot before extent events)
    (read : Read.readPlan call token snapshot extent before = .ok (.ok plan) after)
    (codec : ∀ candidate, planner snapshot firstWorld = .ok (.ok candidate) lastWorld →
      snapshot.Valid candidate → Delivery.Codec snapshot candidate) :
    planner snapshot firstWorld = .ok (.ok plan) lastWorld ↔ (extent = 0 → rows.size = 0) :=
  Server.recovery_iff assembled solved read (h.served (published permit edits committed) paired) codec

end Hydra.Scheduler.Grpc.Upload.Server
