module

public import HydraMeteringLaws.PhaseAccounting
public import HydraMeteringLaws.PhaseCharges
public import HydraFoundationProof.WP
import all HydraMetering.PhaseSampler
import all HydraMetering.PhaseProfile
import all HydraMetering.PhaseRecording
import all HydraMetering.PhaseAccounting

/-! Recover the actual reads that produced one retained sampler prefix
and launch-relative recording. -/

namespace Hydra.Usage.PhaseAccounting

open PhaseProfile PhaseSampler Hydra.WP Std.WP

/-- A missing read, provider failure or different incarnation ends the prefix. -/
@[expose] public def Lost (src : Source) (s t : World) : Prop :=
  src.read s = .ok none t ∨ (∃ e, src.read s = .error e t) ∨
    ∃ r, src.read s = .ok (some r) t ∧ r.incarnation ≠ src.incarnation

/-- The actual waits and subsequent reads after a successful initial read.
The remaining sample budget counts intervals, excluding the initial reading.
Only successful intervals consume the retained list. -/
public inductive Polls (src : Source) (wait : IO Unit) :
    Nat → Reading → World → List Reading → Stop → World → Prop where
  /-- An exhausted budget performs no further reads. -/
  | limit {r s} : Polls src wait 0 r s [] .sampleLimit s
  /-- A failed, missing or replaced source contributes no endpoint. -/
  | lost {n r s u t} (delay : wait s = .ok () u) (absent : Lost src u t) :
      Polls src wait (n+1) r s [] .sourceUnavailable t
  /-- A matching reading with a stalled or reversed clock is discarded. -/
  | stalled {n r s u t next} (delay : wait s = .ok () u)
      (read : src.read u = .ok (some next) t) (same : next.incarnation = src.incarnation)
      (stale : next.clockUsec ≤ r.clockUsec) :
      Polls src wait (n+1) r s [] .clockStalled t
  /-- One complete interval, followed by the remaining polls. -/
  | step {n r s u v next tail stop t} (delay : wait s = .ok () u)
      (read : src.read u = .ok (some next) v) (same : next.incarnation = src.incarnation)
      (later : r.clockUsec < next.clockUsec)
      (rest : Polls src wait n next v tail stop t) :
      Polls src wait (n+1) r s (next :: tail) stop t

set_option experimental.vcgen true in
private theorem reading (src : Source) (s : World) :
    ∃ out t, src.tryRead s = .ok out t ∧
      match out with
      | none => Lost src s t
      | some r => src.read s = .ok (some r) t := by
  cases run : src.tryRead s with
  | error => exfalso; apply Triple.of_error run; unfold Source.tryRead; vcgen
  | ok out t =>
    refine ⟨out, t, rfl, ?_⟩
    apply Triple.of_ok run; unfold Source.tryRead
    vcgen <;> cases out <;> grind [Lost]

private theorem polled {src : Source} {wait : IO Unit} {limit : Nat} {r : Reading}
    {ps out : Array Point} {s t : World} {stop : Stop} (bound : r.incarnation = src.incarnation)
    (run : poll src.tryRead wait limit r ps s = .ok (out, stop) t) :
    ∃ tail last more, Polls src wait (limit - ps.size) r s tail stop t ∧ Chain r tail more last ∧
      out.toList = ps.toList ++ more := by
  generalize budget : limit - ps.size = n
  induction n generalizing r ps s with
  | zero =>
    rw [poll, ite_eq_right (by omega)] at run
    obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok run
    exact ⟨[], r, [], .limit, .nil _, by simp⟩
  | succ n ih =>
    rw [poll, ite_eq_left (by omega)] at run
    obtain ⟨_, u, delay, run⟩ := EIO.bind_ok run
    obtain ⟨_ | next, v, got, read⟩ := reading src u <;> rw [EIO.bind_of_ok _ got] at run
    · obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok run
      exact ⟨[], r, [], .lost delay read, .nil _, by simp⟩
    dsimp only [inline] at run
    dsimp only at read
    split at run
    · rename_i same
      have eq := (beq_iff_eq.mp same).symm.trans bound
      cases step : interval r next with
      | none =>
        rw [step] at run; obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok run
        have stale : next.clockUsec ≤ r.clockUsec := by
          by_contra! later
          simp [interval, same, later, guard] at step
        exact ⟨[], r, [], .stalled delay read eq stale, .nil _, by simp⟩
      | some point =>
        rw [step] at run
        obtain ⟨tail, last, more, polls, chain, result⟩ := ih eq run (by rw [Array.size_push]; omega)
        exact ⟨next :: tail, last, point :: more, .step delay read eq (checked step).2.1 polls,
          .cons step chain, by rw [result, Array.toList_push, List.append_assoc]; rfl⟩
    · rename_i replaced
      obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok run
      have absent : Lost src u v := .inr (.inr ⟨next, read,
        fun h => replaced (beq_iff_eq.mpr (bound.trans h.symm))⟩)
      exact ⟨[], r, [], .lost delay absent, .nil _, by simp⟩

/-- A retained collection at the supplied source. Its clock and meter
labels are unchanged and its points cover the consecutive reads only.
The final wall-clock query stamps the citation after the last poll. -/
@[expose] public def Collected (src : Source) (limit : Nat) (wait : IO Unit)
    (s t : World) (p : RetainedProfile) (stop : Stop)
    (first : Reading) (tail : List Reading) (last : Reading) : Prop :=
  p.validate = .ok () ∧ p.points.toList ≠ [] ∧
  Chain first tail p.points.toList last ∧ first.incarnation = src.incarnation ∧
  ∃ u v atTime, src.read s = .ok (some first) u ∧
    Polls src wait limit first u tail stop v ∧
    (liftM Std.Time.Timestamp.now : IO _) v = .ok atTime t ∧
    p = ⟨⟨src.incarnation, src.worker, src.workKey, atTime.toMillisecondsSinceUnixEpoch.val.toNat⟩,
      src.execution, p.points, some src.clock, some src.scope, src.kind⟩

/-- The initial clock belongs to the very same read that starts the chain. -/
public theorem acquired {src : Source} {limit : Nat} {wait : IO Unit} {s t : World}
    {start : Nat} {p : RetainedProfile} {stop : Stop}
    (run : acquire src limit wait s = .ok (some (start, p), stop) t) :
    ∃ first tail last, first.clockUsec = start ∧ Collected src limit wait s t p stop first tail last := by
  unfold acquire collectM at run
  split at run; · cases (EIO.pure_ok run).1
  dsimp only at run
  cases valid : validateAttribution src.execution src.incarnation src.worker src.workKey (some src.scope) with
  | error => rw [valid] at run; cases (EIO.pure_ok run).1
  | ok _ =>
    rw [valid] at run; dsimp only at run
    obtain ⟨_ | first, u, got, initial⟩ := reading src s <;> rw [EIO.bind_of_ok _ got] at run
    · cases (EIO.pure_ok run).1
    dsimp only at run; split at run; case isFalse => cases (EIO.pure_ok run).1
    rename_i same
    obtain ⟨⟨points, stopped⟩, v, sampled, run⟩ := EIO.bind_ok run
    dsimp only at run; split at run; · cases (EIO.pure_ok run).1
    rename_i nonempty
    obtain ⟨_, _, completion, run⟩ := EIO.bind_ok run
    obtain ⟨stamp, _, clock, completion⟩ := EIO.bind_ok completion
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok completion
    obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok run
    have eq := beq_iff_eq.mp same
    obtain ⟨tail, last, more, polls, chain, result⟩ := polled eq sampled
    exact ⟨first, tail, last, rfl, valid, by simpa using nonempty, by simpa [result] using chain,
      eq, u, v, stamp, initial, polls, clock, rfl⟩

/-- Invert a successful nonempty collection from the native sampler.
Neither the ordered chain nor an assumption of gap-free CPU is required. -/
public theorem collected {src : Source} {limit : Nat} {wait : IO Unit} {s t : World}
    {p : RetainedProfile} {stop : Stop}
    (run : collect src limit wait s = .ok ⟨some p, stop⟩ t) :
    ∃ first tail last, Collected src limit wait s t p stop first tail last := by
  unfold collect at run
  obtain ⟨⟨_ | ⟨_, _⟩, _⟩, _, got, run⟩ := EIO.bind_ok run; · cases (EIO.pure_ok run).1
  obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok run
  obtain ⟨first, tail, last, _, result⟩ := acquired got
  exact ⟨first, tail, last, result⟩

variable {src : Source} {limit : Nat} {wait : IO Unit} {s t : World}
  {p : RetainedProfile} {stop : Stop} {first last : Reading} {tail : List Reading}

private theorem Polls.endpoint {n r a rs why b} (polls : Polls src wait n r a rs why b)
    {index : Nat} {endpoint : Reading} (member : rs[index]? = some endpoint) :
    ∃ u v, src.read u = .ok (some endpoint) v ∧ endpoint.incarnation = src.incarnation := by
  induction polls generalizing index with
  | limit | lost | stalled => simp at member
  | step _ read same _ _ ih =>
    cases index with | zero => cases member; exact ⟨_, _, read, same⟩ | succ i => exact ih member

private theorem Chain.gauges {points : List Point} (chain : Chain first tail points last)
    {index : Nat} {point : Point} (member : points[index]? = some point) :
    ∃ endpoint, tail[index]? = some endpoint ∧ point.runnableMilli = endpoint.runnableMilli ∧
      point.memoryBytes = endpoint.memoryBytes := by
  induction chain generalizing index with
  | nil => simp at member
  | @cons _ next _ _ _ _ step _ ih =>
    cases index with
    | zero =>
      cases member; simp [interval, guard] at step
      split at step; · simp only [Option.bind_some, Option.some.injEq] at step; cases step; exact ⟨next, rfl, rfl, rfl⟩
      · contradiction
    | succ i => exact ih member

/-- Both gauges on a retained point come from one accepted right endpoint.
Neither an earlier value nor a discarded final poll can fill a missing gauge. -/
public theorem Collected.gauges (run : Collected src limit wait s t p stop first tail last)
    {index : Nat} {point : Point} (member : p.points[index]? = some point) :
    ∃ endpoint, tail[index]? = some endpoint ∧ ∃ u v, src.read u = .ok (some endpoint) v ∧
      endpoint.incarnation = src.incarnation ∧
      point.runnableMilli = endpoint.runnableMilli ∧ point.memoryBytes = endpoint.memoryBytes := by
  obtain ⟨_, _, chain, _, _, _, _, _, polls, _⟩ := run
  obtain ⟨endpoint, found, gauges⟩ := chain.gauges (index := index) (point := point) (by simpa using member)
  obtain ⟨u, v, read, same⟩ := polls.endpoint found
  exact ⟨endpoint, found, u, v, read, same, gauges⟩

/-- For this source the native charge is exactly the endpoint increase
when every adjacent pair has known nondecreasing counters. Source and
scope labels still require a faithful provider and a common meter epoch. -/
public theorem Collected.charge (run : Collected src limit wait s t p stop first tail last)
    (used : Nat) :
    p.cpuFor src.scope src.clock src.execution src.kind src.worker src.workKey = some used ↔
      (first :: tail).IsChain Advances ∧
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) := by
  obtain ⟨valid, nonempty, chain, _, _, _, _, _, _, _, shape⟩ := run
  rw [p.cpuFor_eq_some_iff _ _ _ _ _ _ chain, and_iff_right nonempty, and_iff_right valid, shape]
  simp

section Recording

open PhaseRecording

/-- All accepted readings come from the supplied source at or after the event. -/
public def Recorded (source : Source) (event limit : Nat) (wait : IO Unit)
    (recording : Recording) (first : Reading) (tail : List Reading) (last : Reading) : Prop :=
  ∃ read s t,
    Collected { source with read } limit wait s t recording.profile recording.stopped first tail last ∧
    ∀ u r v, read u = .ok (some r) v →
      event ≤ r.clockUsec ∧ ∃ w, source.read u = .ok (some r) w

/-- The offset locates the actual first reading, even for a partial prefix
or a series without CPU readings. -/
public theorem recorded {source : Source} {ref : Reference} {event limit : Nat}
    {wait : IO Unit} {recording : Recording} {s t : World}
    (ok : collectFrom source ref event limit wait s = .ok (some recording) t) :
    ∃ first tail last, (∃ u, source.read s = .ok (some first) u) ∧
      first.clockUsec = event + recording.offsetUsec ∧
      Recorded source event limit wait recording first tail last := by
  unfold collectFrom at ok
  split at ok; case isFalse => cases (EIO.pure_ok ok).1
  extract_lets read at ok
  obtain ⟨⟨_ | ⟨_, _⟩, _⟩, _, sampled, ok⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok ok).1
  cases (EIO.pure_ok ok).1
  obtain ⟨first, tail, last, rfl, run⟩ := acquired sampled
  have raw : ∀ u r v, read u = .ok (some r) v →
      event ≤ r.clockUsec ∧ ∃ w, source.read u = .ok (some r) w := by
    intro u r v got
    obtain ⟨_, actual, result⟩ := EIO.map_ok_iff.mp got
    obtain ⟨rfl, later⟩ := Option.filter_eq_some_iff.mp result
    exact ⟨of_decide_eq_true later, v, actual⟩
  have ⟨_, _, _, _, _, _, _, initial, _⟩ := run
  obtain ⟨later, got⟩ := raw _ _ _ initial
  exact ⟨first, tail, last, got, (Nat.add_sub_of_le later).symm, read, _, _, run, raw⟩

private theorem known {ps : Array Point} (nonempty : ps.toList ≠ [])
    (present : ps.all (·.cpuUsec.isSome) = true) :
    ∃ used, cpuTotal ps.toList = some used := by
  obtain ⟨ns, eq⟩ := List.exists_mapM_eq_some_iff.mpr
    (show ∀ p ∈ ps.toList, ∃ n, p.cpuUsec = some n from fun p mem => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
      simpa [Option.isSome_iff_exists] using Array.all_eq_true.mp present i (by simpa using hi))
  cases h : ps.toList with
  | nil => contradiction
  | cons _ _ => rw [h] at eq; exact ⟨ns.sum, by simp [cpuTotal, charges, eq]⟩

private theorem Chain.last_mem {first tail points last}
    (chain : Chain first tail points last) : last ∈ first :: tail := by
  induction chain with | nil => simp | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The retained charge for this source is the difference between two
actual counter reads. No readings outside this bounded window are charged. -/
public theorem Recorded.cpu {source : Source} {event limit : Nat} {wait : IO Unit}
    {recording : Recording} {first tail last}
    (run : Recorded source event limit wait recording first tail last)
    (present : recording.profile.points.all (·.cpuUsec.isSome) = true) :
    Chain first tail recording.profile.points.toList last ∧
    (∀ r ∈ first :: tail, event ≤ r.clockUsec ∧ ∃ u v, source.read u = .ok (some r) v) ∧
    (∃ u v, source.read u = .ok (some last) v) ∧
    ∃ start used, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) ∧
      (first :: tail).IsChain Advances ∧
      recording.profile.cpuFor source.scope source.clock source.execution source.kind
        source.worker source.workKey = some used ∧
      cpuTotal recording.profile.points.toList = some used := by
  obtain ⟨read, s, t, collected, raw⟩ := run
  have ⟨_, nonempty, chain, _, _, _, _, initial, polls, _⟩ := collected
  have reads : ∀ r ∈ first :: tail, event ≤ r.clockUsec ∧ ∃ u v, source.read u = .ok (some r) v := by
    intro r member
    rcases List.mem_cons.mp member with rfl | later
    · exact (raw _ r _ initial).imp_right fun ⟨w, hit⟩ => ⟨_, w, hit⟩
    · obtain ⟨_, found⟩ := List.mem_iff_getElem?.mp later
      obtain ⟨u, v, result, _⟩ := polls.endpoint found
      exact (raw u r v result).imp_right fun ⟨w, hit⟩ => ⟨u, w, hit⟩
  obtain ⟨used, total⟩ := known nonempty present
  obtain ⟨_, advances, start, low, high⟩ := (chain.cpu_exact used).mp total
  exact ⟨chain, reads, (reads last chain.last_mem).2, start, used, low, high, advances,
    (collected.charge used).mpr ⟨advances, start, low, high⟩, total⟩

end Recording

end Hydra.Usage.PhaseAccounting
