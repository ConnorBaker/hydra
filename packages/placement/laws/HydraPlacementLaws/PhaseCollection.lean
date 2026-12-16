module

public import HydraMetering.ProfileCharge
public import HydraMetering.PhaseCharges
import all HydraMetering.PhaseSampler
import all HydraMetering.PhaseProfile
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Recover the actual reads that produced one retained sampler prefix. -/

namespace Hydra.Usage.PhaseAccounting

open PhaseProfile PhaseSampler
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A missing read, provider failure or different incarnation ends the prefix. -/
@[expose] public def Lost (src : Source) (s t : Token) : Prop :=
  src.read s = .ok none t ∨ (∃ e, src.read s = .error e t) ∨
    ∃ r, src.read s = .ok (some r) t ∧ r.incarnation ≠ src.incarnation

/-- The actual waits and subsequent reads after a successful initial read.
The remaining sample budget counts intervals, excluding the initial reading.
Only successful intervals consume the retained list. -/
public inductive Polls (src : Source) (wait : IO Unit) :
    Nat → Reading → Token → List Reading → Stop → Token → Prop where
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

private theorem reading {src : Source} {s t : Token} {out}
    (run : src.readBound s = .ok out t) :
    match out with
    | none => Lost src s t
    | some r => src.read s = .ok (some r) t ∧ r.incarnation = src.incarnation := by
  unfold Source.readBound at run
  have applyRead (k : Except IO.Error (Option Reading) → IO (Option Reading)) :
      ((liftM src.read.toBaseIO : IO _) >>= k) s =
        k (src.read.toBaseIO s).val (src.read.toBaseIO s).state := rfl
  rw [applyRead] at run
  unfold EIO.toBaseIO at run
  cases h : src.read s <;> rw [h] at run
  · rename_i result u
    cases result with
    | none => cases run; exact .inl h
    | some r =>
      simp only [Option.filter, beq_iff_eq] at run
      split at run
      · rename_i same
        cases run
        exact ⟨rfl, same⟩
      · rename_i ne
        cases run
        exact .inr (.inr ⟨r, h, ne⟩)
  · cases run
    exact .inr (.inl ⟨_, h⟩)

private abbrev Acc := Option Capture × Reading × Array Point

private def poll (src : Source) (wait : IO Unit) (_ : Nat) (acc : Acc) : IO (ForInStep Acc) := do
  let previous := acc.2.1
  let points := acc.2.2
  wait
  let some current ← src.readBound | return .done (some (← finish src points .sourceUnavailable), previous, points)
  let some observed := interval previous current | return .done (some (← finish src points .clockStalled), previous, points)
  return .yield (none, current, points.push observed)

private def scan (src : Source) (wait : IO Unit) (ticks : List Nat) (r : Reading)
    (ps : Array Point) : IO Capture := do
  let acc ← forIn ticks (none, r, ps) (poll src wait)
  match acc.1 with
  | some result => return result
  | none => finish src acc.2.2 .sampleLimit

private theorem finished {src : Source} {ps : Array Point} {reason out} {s t : Token}
    (run : finish src ps reason s = .ok out t) : out.stopped = reason := by
  unfold finish at run
  split at run
  · cases run; rfl
  obtain ⟨_, _, _, result⟩ := EST.bind_ok.mp run
  cases result
  rfl

private theorem scanned {src : Source} {wait : IO Unit} {ticks : List Nat} {r : Reading}
    {ps : Array Point} {s t : Token} {out : Capture} (bound : r.incarnation = src.incarnation)
    (run : scan src wait ticks r ps s = .ok out t) :
    ∃ tail last more v,
      Polls src wait ticks.length r s tail out.stopped v ∧ Chain r tail more last ∧
      finish src (ps ++ more.toArray) out.stopped v = .ok out t := by
  induction ticks generalizing r ps s with
  | nil =>
    change finish src ps .sampleLimit s = .ok out t at run
    rw [finished run]
    exact ⟨[], r, [], s, .limit, .nil _, by simpa using run⟩
  | cons tick ticks ih =>
    unfold scan at run
    rw [List.forIn_cons] at run
    obtain ⟨acc, x, loop, close⟩ := EST.bind_ok.mp run
    obtain ⟨step, y, call, rest⟩ := EST.bind_ok.mp loop
    unfold poll at call
    obtain ⟨⟨⟩, u, delay, body⟩ := EST.bind_ok.mp call
    obtain ⟨current, v, read, emit⟩ := EST.bind_ok.mp body
    cases current with
    | none =>
      obtain ⟨answer, w, result, done⟩ := EST.bind_ok.mp emit
      cases done; cases rest; cases close
      rw [finished result]
      exact ⟨[], r, [], v, .lost delay (reading read), .nil _, by simpa using result⟩
    | some next =>
      obtain ⟨got, same⟩ := reading read
      simp only at emit
      cases h : interval r next <;> rw [h] at emit
      · obtain ⟨answer, w, result, done⟩ := EST.bind_ok.mp emit
        cases done; cases rest; cases close
        rw [finished result]
        have stale : next.clockUsec ≤ r.clockUsec := by
          simpa [interval, guard, bound, same] using h
        exact ⟨[], r, [], v, .stalled delay got same stale, .nil _, by simpa using result⟩
      · rename_i point
        cases emit
        have subrun : scan src wait ticks next (ps.push point) y = .ok out t :=
          EST.bind_ok.mpr ⟨_, _, rest, close⟩
        obtain ⟨tail, last, more, z, polls, chain, result⟩ := ih same subrun
        have later := (List.isChain_cons_cons.mp (Chain.cons h chain).comparable).1.2
        exact ⟨next :: tail, last, point :: more, z, .step delay got same later polls,
          .cons h chain, by rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append]; exact result⟩

/-- A retained collection at the supplied source. Its clock and meter
labels are unchanged and its points cover the consecutive reads only.
The final wall-clock query stamps the citation after the last poll. -/
@[expose] public def Collected (src : Source) (limit : Nat) (wait : IO Unit)
    (s t : Token) (p : RetainedProfile) (stop : Stop)
    (first : Reading) (tail : List Reading) (last : Reading) : Prop :=
  p.validate = .ok () ∧ p.points.toList ≠ [] ∧
  Chain first tail p.points.toList last ∧ first.incarnation = src.incarnation ∧
  ∃ u v atTime, src.read s = .ok (some first) u ∧
    Polls src wait limit first u tail stop v ∧
    (liftM Std.Time.Timestamp.now : IO _) v = .ok atTime t ∧
    p = ⟨⟨src.incarnation, src.worker, src.workKey, atTime.toMillisecondsSinceUnixEpoch.val.toNat⟩,
      src.execution, p.points, some src.clock, some src.scope, src.kind⟩

/-- Invert a successful nonempty collection from the native sampler.
Neither the ordered chain nor an assumption of gap-free CPU is required. -/
public theorem collected {src : Source} {limit : Nat} {wait : IO Unit} {s t : Token}
    {p : RetainedProfile} {stop : Stop}
    (run : collect src limit wait s = .ok ⟨some p, stop⟩ t) :
    ∃ first tail last, Collected src limit wait s t p stop first tail last := by
  unfold collect at run
  split at run
  · cases run
  cases valid : validateAttribution src.execution src.incarnation src.worker src.workKey
      (some src.scope) <;> rw [valid] at run
  · cases run
  rename_i checked
  cases checked
  obtain ⟨initial, u, initialRead, sample⟩ := EST.bind_ok.mp run
  cases initial with
  | none => cases sample
  | some first =>
    obtain ⟨got, same⟩ := reading initialRead
    simp only at sample
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at sample
    have actual : scan src wait (List.range' [:limit].start [:limit].size [:limit].step) first #[] u =
        .ok ⟨some p, stop⟩ t := by
      convert sample using 1
      unfold scan
      apply congrArg (fun k : IO Capture => k u)
      congr 1
      funext ⟨result, _⟩
      cases result <;> rfl
    obtain ⟨tail, last, more, v, polls, chain, result⟩ := scanned same actual
    simp only [List.length_range', Std.Legacy.Range.size] at polls
    simp at polls
    simp only [Array.empty_append] at result
    unfold finish at result
    split at result
    · cases result
    rename_i nonempty
    obtain ⟨stamp, w, clock, returned⟩ := EST.bind_ok.mp result
    cases returned
    refine ⟨first, tail, last, valid, ?_, ?_, same, u, v, stamp, got, polls, clock, rfl⟩
    · simpa using nonempty
    · simpa using chain

variable {src : Source} {limit : Nat} {wait : IO Unit} {s t : Token}
  {p : RetainedProfile} {stop : Stop} {first last : Reading} {tail : List Reading}

private theorem length_eq {r tail points endPoint} (h : Chain r tail points endPoint) :
    tail.length = points.length := by induction h <;> simp_all

private theorem card {n r a rs why b} (h : Polls src wait n r a rs why b) :
    rs.length ≤ n ∧ (why = .sampleLimit ↔ rs.length = n) := by
  induction h <;> simp_all

private theorem Polls.endpoint {n r a rs why b} (polls : Polls src wait n r a rs why b)
    {index : Nat} {endpoint : Reading} (member : rs[index]? = some endpoint) :
    ∃ u v, src.read u = .ok (some endpoint) v ∧ endpoint.incarnation = src.incarnation := by
  induction polls generalizing index with
  | limit | lost | stalled => simp at member
  | step _ read same _ _ ih =>
    cases index with
    | zero => cases member; exact ⟨_, _, read, same⟩
    | succ i => exact ih (index := i) member

private theorem Chain.gauges {points : List Point} (chain : Chain first tail points last)
    {index : Nat} {point : Point} (member : points[index]? = some point) :
    ∃ endpoint, tail[index]? = some endpoint ∧ point.runnableMilli = endpoint.runnableMilli ∧
      point.memoryBytes = endpoint.memoryBytes := by
  induction chain generalizing index with
  | nil => simp at member
  | @cons first next last tail point points step _ ih =>
    cases index with
    | zero =>
      cases member
      refine ⟨next, rfl, ?_⟩
      simp [interval, guard] at step
      split at step
      · simp only [Option.bind_some, Option.some.injEq] at step
        cases step
        exact ⟨rfl, rfl⟩
      · contradiction
    | succ i => exact ih (index := i) member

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

/-- Each retained point consumes one interval of budget. Only exhausting
the budget permits stopping without one final unsuccessful poll. -/
public theorem Collected.span (run : Collected src limit wait s t p stop first tail last) :
    p.points.size ≤ limit ∧ (stop = .sampleLimit ↔ p.points.size = limit) ∧
    first.clockUsec + (p.points.toList.map Point.runningUsec).sum = last.clockUsec := by
  obtain ⟨_, _, chain, _, _, _, _, _, polls, _⟩ := run
  have size : tail.length = p.points.size := by simpa using length_eq chain
  have bound := card polls
  rw [size] at bound
  exact ⟨bound.1, bound.2, chain.elapsed⟩

/-- For this source the native charge is exactly the endpoint increase
when every adjacent pair has known nondecreasing counters. Source and
scope labels still require a faithful provider and a common meter epoch. -/
public theorem Collected.charge (run : Collected src limit wait s t p stop first tail last)
    (used : Nat) :
    p.cpuFor src.scope src.clock src.execution src.kind src.worker src.workKey = some used ↔
      (first :: tail).IsChain Advances ∧
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) := by
  obtain ⟨valid, nonempty, chain, _, _, _, _, _, _, _, shape⟩ := run
  rw [p.cpuFor_eq_some_iff _ _ _ _ _ _ chain]
  rw [and_iff_right nonempty, and_iff_right valid]
  rw [shape]
  simp

/-- Successive collections compose when they share the entire boundary
reading. CPU increases then add across the two consecutive chains.
Matching only a meter name or a time does not supply that reading. -/
public theorem Collected.append_charge
    {v u : Token} {m a b : Nat} {nextWait : IO Unit} {q : RetainedProfile} {why : Stop}
    {more : List Reading} {final : Reading}
    (left : Collected src limit wait s t p stop first tail last)
    (right : Collected src m nextWait v u q why last more final)
    (x : p.cpuFor src.scope src.clock src.execution src.kind src.worker src.workKey = some a)
    (y : q.cpuFor src.scope src.clock src.execution src.kind src.worker src.workKey = some b) :
    Chain first (tail ++ more) (p.points.toList ++ q.points.toList) final ∧
    cpuTotal (p.points.toList ++ q.points.toList) = some (a + b) ∧
    ∃ start, first.cpuUsec = some start ∧ final.cpuUsec = some (start + (a + b)) := by
  have h := (left.charge a).mp x
  have j := (right.charge b).mp y
  obtain ⟨_, l, lc, _⟩ := left
  obtain ⟨_, r, rc, _⟩ := right
  have combined := lc.append rc
  have total : cpuTotal (p.points.toList ++ q.points.toList) = some (a + b) := by
    rw [cpuTotal_append l r, (lc.cpu_exact a).mpr ⟨l, h⟩, (rc.cpu_exact b).mpr ⟨r, j⟩]
    rfl
  exact ⟨combined, total, ((combined.cpu_exact _).mp total).2.2⟩

open PhaseRecording

/-- For two recordings of this source with the same boundary reading,
acceptance of a new offset makes the replayed owner total exactly the
endpoint CPU increase. The caller supplies the actual collection witnesses
and ties both offsets to the same elapsed event. -/
public theorem Collected.resumed_cpu
    {Owner : Type} {owners : Finset Owner} {ref : Reference}
    {prior next r : Allocation Owner} {delivery : UsageWindow.Batch Nat Nat}
    {v u : Token} {m : Nat} {nextWait : IO Unit}
    {more : List Reading} {final : Reading} {event : Nat}
    (left : Collected src limit wait s t prior.recording.profile prior.recording.stopped
      first tail last)
    (right : Collected src m nextWait v u next.recording.profile next.recording.stopped
      last more final)
    (begins : event + prior.recording.offsetUsec = first.clockUsec)
    (continues : event + next.recording.offsetUsec = last.clockUsec)
    (accepted : Allocation.resume src ref owners prior next = some (r, delivery)) :
    let charge := Allocation.charges prior next
    let base := prior.initial
    let post := UsageWindow.ingest id charge base delivery
    let retried := UsageWindow.ingest id charge post delivery
    r = next ∧ Allocation.resume src ref owners r next = some (r, delivery) ∧
    retried = post ∧ event + next.finish = final.clockUsec ∧
    ∃ start, first.cpuUsec = some start ∧
      final.cpuUsec = some (start + ∑ o ∈ owners, retried.totals o) := by
  obtain ⟨good, valid, _⟩ := Allocation.resume_iff.mp accepted
  have fresh : prior.recording.offsetUsec ≠ next.recording.offsetUsec := by
    have lt := good.2.2.2.2.1
    unfold Allocation.finish at lt
    have span := left.span.2.2
    omega
  obtain ⟨same, replay, idem, totals⟩ := Allocation.resume_totals accepted fresh
  obtain ⟨_, _, start, initial, lastCpu⟩ :=
    left.append_charge right good.2.2.2.2.2 valid.2.2.2.2.2
  refine ⟨same, replay, idem, ?_, start, initial, ?_⟩
  · unfold Allocation.finish
    rw [← Nat.add_assoc, continues, right.span.2.2]
  · rw [idem, Finset.sum_congr rfl totals, Finset.sum_add_distrib]
    exact lastCpu

end Hydra.Usage.PhaseAccounting
