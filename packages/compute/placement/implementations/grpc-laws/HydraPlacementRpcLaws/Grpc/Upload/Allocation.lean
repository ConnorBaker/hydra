module

import HydraFoundationProof.WP
public import HydraFoundationProof.Mutex
import HydraFoundation.Hex
import HydraFoundationProof.Hex
public import HydraPlacementRpc.Grpc.Upload.Transaction
public import HydraPlacementRpcLaws.Grpc.Upload.Ordered
import all HydraPlacementRpc.Grpc.Upload.Lifetime
import all HydraPlacementRpc.Grpc.Upload.Transaction
import all HydraPlacementRpcLaws.Grpc.Upload.History

/-! Track draws of successful Begin edits, including those whose reply
is lost. The log is proof evidence, never retained by the runtime. -/

namespace Hydra.Scheduler.Grpc.Upload.Server

open Lifetime (Entries)
open Read (World)
open hydra_scheduler_v1 (UploadAck)

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals assumption

end

variable {token : String} {before after : World}

/-- Handle bytes belong to a successful issue at some registration.
World tokens alone do not order concurrent reservations. -/
public def Drawn (token : String) (raw : ByteArray) : Prop :=
  token = Hydra.Hex.encode raw ∧
  ∃ table first final, issue table first = .ok (.ok raw) final

/-- The handle encoder uses exactly the issued bytes. -/
public theorem draw_ok {owner : Registration} (ok : draw owner before = .ok (.ok token) after) :
    ∃ bytes, issue owner before = .ok (.ok bytes) after ∧ Drawn token bytes := by
  obtain ⟨result, mid, heard, step⟩ := io_bind_ok.mp ok
  rcases result with _ | bytes
  · cases (eio_pure_ok step).1
  obtain ⟨hs, rfl⟩ := eio_pure_ok step
  cases hs
  exact ⟨bytes, heard, rfl, _, _, _, heard⟩


public noncomputable def mutexRef {α : Type} (m : Std.Mutex α) : IO.Ref α := Hydra.WP.Mutex.ref m
public noncomputable def mutexLock {α : Type} (m : Std.Mutex α) : BaseIO Unit := m.mutex.lock
public noncomputable def mutexUnlock {α : Type} (m : Std.Mutex α) : BaseIO Unit := m.mutex.unlock

section
set_option experimental.vcgen true
open scoped Hydra.WP

/-- Exact cursor read and write under the registration's generation
mutex. Instantiating the previous value with none writes none again. -/
public theorem reserve_effect (owner : Registration) (a : World) :
    let lock := owner.generations
    let ref := mutexRef lock
    let previous := (ref.get : BaseIO _) (mutexLock lock a).state
    (liftM (m := BaseIO) owner.reserve : IO (Option UInt64)) a =
      .ok previous.val
        (mutexUnlock lock ((ref.set (previous.val.bind successor) : BaseIO Unit)
          previous.state).state).state := by
  unfold mutexRef mutexLock mutexUnlock Registration.reserve
  apply Hydra.WP.Triple.ok_of
  vcgen
  all_goals simp_all

end

/-- Attribute one successful issue to its actual registration, generation
reservation and independently returned random bytes, in that order. -/
public theorem issue_ok {owner : Registration} {bytes : ByteArray}
    (ok : issue owner before = .ok (.ok bytes) after) :
    ∃ n middle suffix,
      (liftM (m := BaseIO) owner.reserve : IO (Option UInt64)) before = .ok (some n) middle ∧
      IO.getRandomBytes 24 middle = .ok suffix after ∧ suffix.size = 24 ∧
      bytes = handleBytes n suffix := by
  obtain ⟨cursor, middle, reserved, rest⟩ := io_bind_ok.mp ok
  obtain _ | n := cursor
  · cases (eio_pure_ok rest).1
  obtain ⟨suffix, final, heard, complete⟩ := io_bind_ok.mp rest
  by_cases size : suffix.size = 24
  · simp [size] at complete
    obtain ⟨hc, rfl⟩ := eio_pure_ok complete
    cases hc
    exact ⟨n, middle, suffix, reserved, heard, size, rfl⟩
  · simp [size] at complete
    cases (eio_pure_ok complete).1

/-- A live successor is strictly greater, including at the last usable
transition. At the maximum the counter becomes permanently empty. -/
public theorem advances {n m : UInt64} (next : successor n = some m) :
    m.toNat = n.toNat + 1 := by
  unfold successor at next
  split at next
  · rename_i bound
    cases next
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · exact bound
  · contradiction

private theorem width (k n : Nat) : (prefixBytes k n).length = k := by
  induction k generalizing n <;> simp_all [prefixBytes]

private theorem recover_prefix (k n m : Nat) (a : n < 256 ^ k) (b : m < 256 ^ k)
    (equal : prefixBytes k n = prefixBytes k m) : n = m := by
  induction k generalizing n m with
  | zero => simp only [Nat.pow_zero] at a b; omega
  | succ k ih =>
    rw [Nat.pow_succ] at a b
    simp only [prefixBytes, List.cons.injEq] at equal
    have hi := ih (n / 256) (m / 256) (by omega) (by omega) equal.2
    have lo : n % 256 = m % 256 := congrArg UInt8.toNat equal.1
    omega

/-- The fixed prefix distinguishes different reservations even when
the suffix is identical or adversarially correlated with the prefix. -/
public theorem same_generation {n m : UInt64} {x y : ByteArray}
    (same : handleBytes n x = handleBytes m y) : n = m := by
  have part := congrArg (fun bytes : ByteArray => bytes.data.toList.take 8) same
  have first (a : UInt64) (b : ByteArray) :
      (handleBytes a b).data.toList.take 8 = prefixBytes 8 a.toNat := by
    simpa only [handleBytes, List.toList_toArray, width] using
      (List.take_left (l₁ := prefixBytes 8 a.toNat) (l₂ := b.data.toList))
  rw [first, first] at part
  exact UInt64.toNat_inj.mp (recover_prefix 8 _ _ n.toNat_lt m.toNat_lt part)

/-- A serial account of one private generation mutex. A reservation
can be omitted when no handle from it is needed. This list is proof
evidence only. The runtime retains just the next generation. -/
public inductive Reservations : Option UInt64 → List ByteArray → Prop where
  /-- Stop at any cut, including exhaustion. -/
  | done (cursor) : Reservations cursor []
  /-- The generation was consumed, for example by a refused Begin. -/
  | skip {n bytes} (later : Reservations (successor n) bytes) : Reservations (some n) bytes
  /-- Keep this issue in reservation order, regardless of reply delivery. -/
  | keep {n bytes} (suffix : ByteArray) (later : Reservations (successor n) bytes) :
      Reservations (some n) (handleBytes n suffix :: bytes)

private theorem Reservations.lower {cursor bytes n suffix}
    (order : Reservations cursor bytes) (hit : handleBytes n suffix ∈ bytes) :
    ∃ first, cursor = some first ∧ first.toNat ≤ n.toNat := by
  induction order with
  | done => cases hit
  | skip later ih =>
    obtain ⟨_, next, bound⟩ := ih hit
    exact ⟨_, rfl, by have := advances next; omega⟩
  | keep _ later ih =>
    rcases List.mem_cons.mp hit with here | rest
    · cases same_generation here
      exact ⟨_, rfl, Nat.le_refl _⟩
    obtain ⟨_, next, bound⟩ := ih rest
    exact ⟨_, rfl, by have := advances next; omega⟩

/-- No two issues in one serial reservation history have equal bytes. -/
public theorem Reservations.nodup {cursor bytes} (order : Reservations cursor bytes) :
    bytes.Nodup := by
  induction order with
  | done => exact .nil
  | skip _ ih => exact ih
  | keep _ later ih =>
    refine List.nodup_cons.mpr ⟨fun hit => ?_, ih⟩
    obtain ⟨_, next, bound⟩ := later.lower hit
    have := advances next
    omega

/-- Handler edits in mutex order. Record the draws of committed Begins
even when the reply is lost. A refused allocation leaves the
list unchanged even if the generator ran. Only the Reads matched to the
caller mark observations. -/
public inductive Log (policy : Policy) (token : String) :
    Entries → List ByteArray → List Observation → Entries → Prop where
  /-- No more table edits. -/
  | done {table} : Log policy token table [] [] table
  /-- Retain the idle sweep on refusal. -/
  | failed {α} (op : Edit α) {now table next cause draws events last}
      (commit : op.commit policy now table = (.error cause, next))
      (rest : Log policy token next draws events last) :
      Log policy token table draws events last
  /-- A successful Begin contributes its draw in commit order. -/
  | allocated {key raw header bytes now table next reply draws events last}
      (drawn : Drawn key raw)
      (commit : (Edit.begin key header bytes).commit policy now table = (.ok reply, next))
      (rest : Log policy token next draws events last) :
      Log policy token table (raw :: draws) events last
  /-- An unobserved success of any operation except Begin. -/
  | other {α} (op : Edit α) {now table next value draws events last}
      (ordinary : ∀ key, ¬ op.allocates key)
      (commit : op.commit policy now table = (.ok value, next))
      (rest : Log policy token next draws events last) :
      Log policy token table draws events last
  /-- Correlate a copied and rendered Read by offset and contents. -/
  | observed {now table next view limit range encoded bytes draws tail last} {offset : Nat}
      (commit : (Edit.read ⟨token, toString offset⟩).commit policy now table = (.ok view, next))
      (rendered : render token limit view = .ok (range, ⟨encoded, bytes⟩))
      (rest : Log policy token next draws tail last) :
      Log policy token table draws ((offset, range, bytes) :: tail) last

variable {raw : ByteArray} {now : Nat}
  {policy : Policy} {table next last : Entries} {events : List Observation}
  {draws : List ByteArray}

private theorem successful {op : Edit α} {value : α}
    (ok : op.commit policy now table = (.ok value, next)) :
    op.run policy now (Lifetime.sweep table now policy.idleMs) = .ok (value, next) := by
  simp only [Edit.commit] at ok
  split at ok
  · cases ok
  · cases ok
    assumption

/-- A generation survives as a single history if the original bytes
do not occur in a later committed Begin. Other draws may repeat. -/
public theorem Log.history (log : Log policy token table draws events last)
    (original : Drawn token raw) (fresh : raw ∉ draws) :
    History policy token table events last := by
  induction log with
  | done => exact .done
  | failed op commit _ ih =>
    simp only [Edit.commit] at commit
    split at commit
    · cases commit
      exact .edit (.failed op (by assumption)) (ih fresh)
    · cases commit
  | allocated drawn commit _ ih =>
    simp only [List.mem_cons, not_or] at fresh
    refine .edit (.accepted _ (successful commit) ?_) (ih fresh.2)
    intro equal
    apply fresh.1
    exact Hydra.Hex.encode_injective (original.1.symm.trans (Eq.trans equal drawn.1))
  | other op ordinary commit _ ih =>
    exact .edit (.accepted op (successful commit) (ordinary token)) (ih fresh)
  | observed commit rendered _ ih => exact .read (successful commit) rendered (ih fresh)

/-- After removal a successful observed Read or a live entry at this
key implies repetition of the original issued bytes by a committed Begin. -/
public theorem Log.reuse (log : Log policy token table draws events last)
    (original : Drawn token raw) (gone : table[token]? = none)
    (again : last[token]? ≠ none ∨ events ≠ []) : raw ∈ draws := by
  by_contra fresh
  have h := (log.history original fresh).absent gone
  exact again.elim (· h.1) (· h.2)

/-- A successful Begin edit attributes the acknowledged key and the
new receiving entry to the same draw. The reply need not arrive. -/
public theorem begin_ok {header : Hydra.Protocol.Placement.Upload.Header}
    {bytes : Nat} {reply : UploadAck}
    {owner : Registration} (issued : draw owner before = .ok (.ok token) after)
    (commit : (Edit.begin token header bytes).commit policy now table = (.ok reply, next)) :
    ∃ raw, issue owner before = .ok (.ok raw) after ∧ Drawn reply.upload_id raw ∧
      next[reply.upload_id]? = some ⟨header, now, .receiving bytes 0 #[]⟩ := by
  obtain ⟨raw, source, link⟩ := draw_ok issued
  have ok := successful commit
  simp only [Edit.run, bind, Except.bind] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  exact ⟨raw, source, link, Std.HashMap.getElem?_insert_self⟩

/-- On delivery, cleanup removes a receiving or finished entry. A
planning entry survives, and a missing or expired key stays missing.
Other keys are affected only by the mandatory idle sweep. -/
public theorem release_effect {reply : Except _root_.Grpc.Status UploadAck}
    (commit : (Edit.release token).commit policy now table = (reply, next)) :
    next[token]? = table[token]?.filter (fun e => match e.phase with
      | .planning => true | _ => false) ∧
    ∀ other : String, other ≠ token →
      next[other]? = (Lifetime.sweep table now policy.idleMs)[other]? := by
  have key := Lifetime.lookup_sweep table token now policy.idleMs
  simp only [Edit.commit] at commit
  generalize Lifetime.sweep table now policy.idleMs = seen at key commit ⊢
  cases get : table[token]? with
  | none =>
    rw [get] at key
    have missing : seen[token]? = none := key
    simp [Edit.run, entry, missing, bind, Except.bind] at commit
    obtain ⟨_, rfl⟩ := commit
    exact ⟨missing, fun _ _ => rfl⟩
  | some e =>
    rw [get] at key
    rcases e with ⟨header, touched, phase⟩
    cases phase with
    | planning =>
      simp [Option.filter, Lifetime.retain] at key
      simp [Edit.run, entry, key, Lifetime.release, bind, Except.bind, pure, Except.pure] at commit
      obtain ⟨_, rfl⟩ := commit
      exact ⟨key, fun _ _ => rfl⟩
    | receiving | finished =>
      by_cases live : now - touched < policy.idleMs <;>
        simp [Option.filter, Lifetime.retain, live] at key <;>
        simp [Edit.run, entry, key, Lifetime.release, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at commit <;>
        obtain ⟨_, rfl⟩ := commit
      all_goals
        constructor
        · simp [Option.filter, *]
        · intro other diff
          first | rfl | simp [Std.HashMap.getElem?_erase, Ne.symm diff]

/-- A successful Release of a previously missing handle requires
a subsequent committed allocation using the same bytes. The newly
erased entry need not survive in the final state. -/
public theorem Log.stale_release {reply : UploadAck}
    (log : Log policy token table draws events last)
    (original : Drawn token raw) (gone : table[token]? = none)
    (deleted : (Edit.release token).commit policy now last = (.ok reply, next)) :
    raw ∈ draws := by
  apply log.reuse original gone
  left
  intro absent
  have ok := successful deleted
  have missing : (Lifetime.sweep last now policy.idleMs)[token]? = none := by
    simp [Lifetime.lookup_sweep, absent]
  simp [Edit.run, entry, missing, bind, Except.bind] at ok

/-- After solver completion the cleanup edit leaves this token absent,
including when expiry or an earlier cleanup got there first. Delivery
to this table is required. The client need not receive its reply. -/
public theorem Log.cleanup {reply : Except _root_.Grpc.Status UploadAck}
    {header : Hydra.Protocol.Placement.Upload.Header} {t : Nat} {outcome : Lifetime.Outcome}
    (log : Log policy token table draws events last)
    (original : Drawn token raw) (fresh : raw ∉ draws)
    (finished : table[token]? = some ⟨header, t, .finished outcome⟩)
    (delivered : (Edit.release token).commit policy now last = (reply, next)) :
    next[token]? = none := by
  rw [(release_effect delivered).1]
  have steps := Edit.history_steps (log.history original fresh).changes
  rw [finished] at steps
  cases found : last[token]? with
  | none => rfl
  | some e =>
    rw [found] at steps
    simp [Option.filter, (Lifetime.finished_stable steps).2]

/-- A Begin commit and its subsequent edits form one generation under
the acknowledged key if no later committed Begin in this registration
repeats the draw. Draw order itself need not follow mutex order. -/
public theorem Log.after_begin {header : Hydra.Protocol.Placement.Upload.Header}
    {bytes : Nat} {reply : UploadAck}
    {owner : Registration} (issued : draw owner before = .ok (.ok token) after)
    (commit : (Edit.begin token header bytes).commit policy now table = (.ok reply, next))
    (log : Log policy reply.upload_id next draws events last)
    (fresh : ∀ raw, issue owner before = .ok (.ok raw) after → raw ∉ draws) :
    next[reply.upload_id]? = some ⟨header, now, .receiving bytes 0 #[]⟩ ∧
      History policy reply.upload_id next events last := by
  obtain ⟨_, source, drawn, entry⟩ := begin_ok issued commit
  exact ⟨entry, log.history drawn (fresh _ source)⟩

/-- The committed Begins can be any permutation of a subset of the
distinct reservations of this registration. In particular a delayed
Begin can commit after a later reservation without reviving this key. -/
public theorem Log.reserved {cursor issued} {kept : List ByteArray}
    (log : Log policy token table draws events last) (original : Drawn token raw)
    (serial : Reservations cursor issued)
    (subset : kept.Sublist issued) (commits : kept.Perm (raw :: draws)) :
    History policy token table events last := by
  have distinct := commits.nodup_iff.mp (serial.nodup.sublist subset)
  exact log.history original (List.nodup_cons.mp distinct).1

end Hydra.Scheduler.Grpc.Upload.Server
