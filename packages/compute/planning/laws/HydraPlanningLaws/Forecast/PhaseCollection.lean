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

section
set_option experimental.vcgen true

private theorem reading {src : Source} {s t : World} {out}
    (run : src.readBound s = .ok out t) :
    match out with
    | none => Lost src s t
    | some r => src.read s = .ok (some r) t ∧ r.incarnation = src.incarnation := by
  apply Triple.of_ok run; unfold Source.readBound
  vcgen <;> simp_all [Lost, Option.filter] <;> cases out <;> grind

@[local spec]
private theorem Spec.readBound (src : Source)
    (post : Option Reading → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple src.readBound
      (fun s => (∀ t, Lost src s t → post none t) ∧
        (∀ r t, src.read s = .ok (some r) t → r.incarnation = src.incarnation → post (some r) t))
      post eposts := by
  refine Triple.intro fun s ⟨hnone, hsome⟩ => ?_
  rw [EIO.wp_apply_eq]
  cases h : src.readBound s with
  | error e t => exfalso; apply Triple.of_error h; unfold Source.readBound; vcgen
  | ok out t =>
    have hr := reading h
    cases out with | none => exact hnone t hr | some r => exact hsome r t hr.1 hr.2

private abbrev Acc := Option Capture × Reading × Array Point

private def poll (src : Source) (wait : IO Unit) (_ : Nat) (acc : Acc) : IO (ForInStep Acc) := do
  let previous := acc.2.1; let points := acc.2.2
  wait
  let some current ← src.readBound | return .done (some (← finish src points .sourceUnavailable), previous, points)
  let some observed := interval previous current | return .done (some (← finish src points .clockStalled), previous, points)
  return .yield (none, current, points.push observed)

private def scan (src : Source) (wait : IO Unit) (ticks : List Nat) (r : Reading)
    (ps : Array Point) : IO Capture := do
  let acc ← forIn ticks (none, r, ps) (poll src wait)
  match acc.1 with | some result => return result | none => finish src acc.2.2 .sampleLimit

private theorem finished {src : Source} {ps : Array Point} {reason out} {s t : World}
    (run : finish src ps reason s = .ok out t) : out.stopped = reason := by
  apply Triple.of_ok run; unfold finish; vcgen; all_goals grind

private theorem scanned {src : Source} {wait : IO Unit} {ticks : List Nat} {r : Reading}
    {ps : Array Point} {s t : World} {out : Capture} (bound : r.incarnation = src.incarnation)
    (run : scan src wait ticks r ps s = .ok out t) :
    ∃ tail last more v,
      Polls src wait ticks.length r s tail out.stopped v ∧ Chain r tail more last ∧
      finish src (ps ++ more.toArray) out.stopped v = .ok out t := by
  induction ticks generalizing r ps s with
  | nil =>
    unfold scan at run; rw [List.forIn_nil, pure_bind] at run; dsimp only at run
    rw [finished run]; exact ⟨[], r, [], s, .limit, .nil _, by simpa using run⟩
  | cons tick ticks ih =>
    have hstep : (∃ u v, wait s = .ok () u ∧ Lost src u v ∧
          finish src ps .sourceUnavailable v = .ok out t) ∨
        (∃ u v next, wait s = .ok () u ∧ src.read u = .ok (some next) v ∧
          next.incarnation = src.incarnation ∧ next.clockUsec ≤ r.clockUsec ∧
          finish src ps .clockStalled v = .ok out t) ∨
        (∃ u v next point, wait s = .ok () u ∧ src.read u = .ok (some next) v ∧
          next.incarnation = src.incarnation ∧ interval r next = some point ∧
          scan src wait ticks next (ps.push point) v = .ok out t) := by
      unfold scan at run; rw [List.forIn_cons, bind_assoc] at run
      obtain ⟨step, _, hpoll, hrest⟩ := EIO.bind_ok run
      apply Triple.of_ok hpoll; unfold poll; vcgen
      all_goals
        rename_i hstep hv; rw [← hstep] at hrest; cases hv
        simp_all [scan, pure_bind, EIO.pure_ok_iff]; try grind
      · cases ‹Option Point› <;> simp_all [interval, guard]
    rcases hstep with ⟨u, v, delay, absent, result⟩ |
        ⟨u, v, next, delay, got, same, stale, result⟩ |
        ⟨u, v, next, point, delay, got, same, h, subrun⟩
    · rw [finished result]; exact ⟨[], r, [], v, .lost delay absent, .nil _, by simpa using result⟩
    · rw [finished result]; exact ⟨[], r, [], v, .stalled delay got same stale, .nil _, by simpa using result⟩
    · obtain ⟨tail, last, more, z, polls, chain, result⟩ := ih same subrun
      have later := (List.isChain_cons_cons.mp (Chain.cons h chain).comparable).1.2
      exact ⟨next :: tail, last, point :: more, z, .step delay got same later polls,
        .cons h chain, by rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append]; exact result⟩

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

/-- Invert a successful nonempty collection from the native sampler.
Neither the ordered chain nor an assumption of gap-free CPU is required. -/
public theorem collected {src : Source} {limit : Nat} {wait : IO Unit} {s t : World}
    {p : RetainedProfile} {stop : Stop}
    (run : collect src limit wait s = .ok ⟨some p, stop⟩ t) :
    ∃ first tail last, Collected src limit wait s t p stop first tail last := by
  have hcol : ∃ first u,
      validateAttribution src.execution src.incarnation src.worker src.workKey (some src.scope) = .ok () ∧
      src.read s = .ok (some first) u ∧ first.incarnation = src.incarnation ∧
      scan src wait (List.range' [:limit].start [:limit].size [:limit].step) first #[] u =
        .ok ⟨some p, stop⟩ t := by
    unfold collect at run
    split at run; · cases (EIO.pure_ok run).1
    cases hval : validateAttribution src.execution src.incarnation src.worker src.workKey (some src.scope) with
    | error => rw [hval] at run; dsimp only at run; cases (EIO.pure_ok run).1
    | ok u0 =>
      cases u0; rw [hval] at run; dsimp only at run
      obtain ⟨initial, u, hread, hloop⟩ := EIO.bind_ok run
      cases initial with
      | none => dsimp only at hloop; cases (EIO.pure_ok hloop).1
      | some first =>
        dsimp only at hloop; obtain ⟨got, same⟩ := reading hread
        refine ⟨first, u, rfl, got, same, ?_⟩
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop; unfold scan
        convert hloop using 3
        · funext _ acc; rfl
        · rename_i acc; cases acc.1 <;> rfl
  obtain ⟨first, u, valid, got, same, actual⟩ := hcol
  obtain ⟨tail, last, more, v, polls, chain, result⟩ := scanned same actual
  simp only [List.length_range', Std.Legacy.Range.size] at polls; simp at polls
  simp only [Array.empty_append] at result
  have hfin : more.toArray ≠ #[] ∧ ∃ stamp,
      (liftM Std.Time.Timestamp.now : IO _) v = .ok stamp t ∧
      (⟨some p, stop⟩ : Capture) =
        ⟨some ⟨⟨src.incarnation, src.worker, src.workKey, stamp.toMillisecondsSinceUnixEpoch.val.toNat⟩,
          src.execution, more.toArray, some src.clock, some src.scope, src.kind⟩, stop⟩ := by
    apply Triple.of_ok result; unfold finish; vcgen
    all_goals simp_all
    grind
  obtain ⟨nonempty, stamp, clock, hcap⟩ := hfin; cases hcap
  exact ⟨first, tail, last, valid, by simpa using nonempty, by simpa using chain,
    same, u, v, stamp, got, polls, clock, rfl⟩

end

variable {src : Source} {limit : Nat} {wait : IO Unit} {s t : World}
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

/-- Each retained point consumes one interval of budget. Only exhausting
the budget permits stopping without one final unsuccessful poll. -/
public theorem Collected.span (run : Collected src limit wait s t p stop first tail last) :
    p.points.size ≤ limit ∧ (stop = .sampleLimit ↔ p.points.size = limit) ∧
    first.clockUsec + (p.points.toList.map Point.runningUsec).sum = last.clockUsec := by
  obtain ⟨_, _, chain, _, _, _, _, _, polls, _⟩ := run
  have bound := card polls
  rw [show tail.length = p.points.size by simpa using length_eq chain] at bound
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
  rw [p.cpuFor_eq_some_iff _ _ _ _ _ _ chain, and_iff_right nonempty, and_iff_right valid, shape]
  simp

/-- Successive collections compose when they share the entire boundary
reading. CPU increases then add across the two consecutive chains.
Matching only a meter name or a time does not supply that reading. -/
public theorem Collected.append_charge
    {v u : World} {m a b : Nat} {nextWait : IO Unit} {q : RetainedProfile} {why : Stop}
    {more : List Reading} {final : Reading}
    (left : Collected src limit wait s t p stop first tail last)
    (right : Collected src m nextWait v u q why last more final)
    (x : p.cpuFor src.scope src.clock src.execution src.kind src.worker src.workKey = some a)
    (y : q.cpuFor src.scope src.clock src.execution src.kind src.worker src.workKey = some b) :
    Chain first (tail ++ more) (p.points.toList ++ q.points.toList) final ∧
    cpuTotal (p.points.toList ++ q.points.toList) = some (a + b) ∧
    ∃ start, first.cpuUsec = some start ∧ final.cpuUsec = some (start + (a + b)) := by
  have h := (left.charge a).mp x; have j := (right.charge b).mp y
  obtain ⟨_, l, lc, _⟩ := left; obtain ⟨_, r, rc, _⟩ := right
  have combined := lc.append rc
  have total : cpuTotal (p.points.toList ++ q.points.toList) = some (a + b) := by
    rw [cpuTotal_append l r, (lc.cpu_exact a).mpr ⟨l, h⟩, (rc.cpu_exact b).mpr ⟨r, j⟩]; rfl
  exact ⟨combined, total, ((combined.cpu_exact _).mp total).2.2⟩

section Recording

open PhaseRecording

/-- For two recordings of this source with the same boundary reading,
acceptance of a new offset makes the replayed owner total exactly the
endpoint CPU increase. The caller supplies the actual collection witnesses
and ties both offsets to the same elapsed event. -/
public theorem Collected.resumed_cpu
    {Owner : Type} {owners : Finset Owner} {ref : Reference}
    {prior next r : Allocation Owner} {delivery : UsageWindow.Batch Nat Nat}
    {v u : World} {m : Nat} {nextWait : IO Unit}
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
    have lt := good.2.2.2.2.1; unfold Allocation.finish at lt; have span := left.span.2.2; omega
  obtain ⟨same, replay, idem, totals⟩ := Allocation.resume_totals accepted fresh
  obtain ⟨_, _, start, initial, lastCpu⟩ :=
    left.append_charge right good.2.2.2.2.2 valid.2.2.2.2.2
  refine ⟨same, replay, idem, ?_, start, initial, ?_⟩
  · unfold Allocation.finish; rw [← Nat.add_assoc, continues, right.span.2.2]
  · rw [idem, Finset.sum_congr rfl totals, Finset.sum_add_distrib]; exact lastCpu

/-- The recording wrapper tracks the first offset after reading the meter.
Its bookkeeping may change the world token but cannot invent a reading. -/
public def Recorded (source : Source) (event limit : Nat) (wait : IO Unit)
    (recording : Recording) (first : Reading) (tail : List Reading) (last : Reading) : Prop :=
  ∃ read s t,
    Collected { source with read } limit wait s t recording.profile recording.stopped first tail last ∧
    ∀ u r v, read u = .ok (some r) v →
      event ≤ r.clockUsec ∧ ∃ w, source.read u = .ok (some r) w

/-- A successful recording contains exactly the accepted sampler intervals.
Every accepted reading came from the original source at or after the event. -/
public theorem recorded {source : Source} {ref : Reference} {event limit : Nat}
    {wait : IO Unit} {recording : Recording} {s t : World}
    (ok : collectFrom source ref event limit wait s = .ok (some recording) t) :
    ∃ first tail last, Recorded source event limit wait recording first tail last := by
  unfold collectFrom at ok
  split at ok; case isFalse => cases (EIO.pure_ok ok).1
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨_ | p, stop⟩, _, sampled, ok⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok ok).1
  obtain ⟨_ | delay, _, _, ok⟩ := EIO.bind_ok ok; · cases (EIO.pure_ok ok).1
  obtain ⟨⟨⟩, rfl⟩ := EIO.pure_ok ok
  obtain ⟨first, tail, last, run⟩ := collected sampled
  refine ⟨first, tail, last, _, _, _, run, fun u r v got => ?_⟩
  obtain ⟨_ | x, w, actual, rest⟩ := EIO.bind_ok got; · cases (EIO.pure_ok rest).1
  dsimp only at rest; split at rest; · cases (EIO.pure_ok rest).1
  rename_i later
  have same : x = r := by
    obtain ⟨_, _, _, done⟩ := EIO.bind_ok rest
    split at done
    · obtain ⟨_, _, _, final⟩ := EIO.bind_ok done; exact Option.some.inj (EIO.pure_ok final).1
    · exact Option.some.inj (EIO.pure_ok done).1
  exact ⟨same ▸ Nat.le_of_not_gt later, w, same ▸ actual⟩

/-- Splitting the points anywhere between two observed intervals gives
two known charges whose sum is the same measured increase. -/
public theorem split_total {points : List Point} {used : Nat}
    (total : cpuTotal points = some used) {left right : List Point}
    (split : points = left ++ right) (l : left ≠ []) (r : right ≠ []) :
    ∃ a b, cpuTotal left = some a ∧ cpuTotal right = some b ∧ used = a + b := by
  rw [split, cpuTotal_append l r] at total
  cases x : cpuTotal left <;> cases y : cpuTotal right <;> simp_all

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
