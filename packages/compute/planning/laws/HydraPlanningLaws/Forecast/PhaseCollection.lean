module

public import HydraMeteringLaws.ProfileCharge
public import HydraMeteringLaws.PhaseCharges
import all HydraMetering.PhaseSampler
import all HydraMetering.PhaseProfile
public import HydraFoundationProof.WP

/-! Recover the actual reads that produced one retained sampler prefix. -/

namespace Hydra.Usage.PhaseAccounting

open PhaseProfile PhaseSampler Hydra.WP Std.WP
local notation "Token" => World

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

section
set_option experimental.vcgen true

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Token} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u => rw [EIO.bind_of_ok _ hx] at h; exact ⟨a, u, rfl, h⟩
    | error e u => rw [EIO.bind_of_error _ hx] at h; cases h
  · rintro ⟨a, u, hx, hk⟩; exact (EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  all_goals assumption

private theorem liftM_BaseIO_ok {α : Type} {x : BaseIO α} {s t : Token} {a : α}
    (h : (liftM (m := BaseIO) x : IO α) s = .ok a t) : x s = .mk a t := by
  have hx : x s = .mk (x s).val (x s).state := by cases hxs : x s; rfl
  have hlift : (liftM (m := BaseIO) x : IO α) s = .ok (x s).val (x s).state := by
    apply Triple.ok_of
    vcgen
    all_goals simp_all
  rw [h] at hlift
  cases hlift
  exact hx

private theorem reading {src : Source} {s t : Token} {out}
    (run : src.readBound s = .ok out t) :
    match out with
    | none => Lost src s t
    | some r => src.read s = .ok (some r) t ∧ r.incarnation = src.incarnation := by
  unfold Source.readBound at run
  obtain ⟨res, u, h1, h2⟩ := io_bind_ok.mp run
  have h1' : src.read.toBaseIO s = .mk res u := liftM_BaseIO_ok h1
  cases hres : res with
  | error e =>
    rw [hres] at h1' h2
    dsimp only at h2
    obtain ⟨hc, rfl⟩ := eio_pure_ok h2
    cases hc
    exact .inr (.inl ⟨e, EIO.toBaseIO_eq_error.mp h1'⟩)
  | ok raw =>
    rw [hres] at h1' h2
    dsimp only at h2
    obtain ⟨hc, rfl⟩ := eio_pure_ok h2
    have hread := EIO.toBaseIO_eq_ok.mp h1'
    cases raw with
    | none =>
      subst hc
      exact .inl hread
    | some r =>
      by_cases hinc : r.incarnation = src.incarnation
      · simp only [Option.filter, beq_iff_eq, hinc, ↓reduceIte] at hc
        subst hc
        exact ⟨hread, hinc⟩
      · simp only [Option.filter, beq_iff_eq, hinc, ↓reduceIte] at hc
        subst hc
        exact .inr (.inr ⟨r, hread, hinc⟩)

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
  apply Triple.of_ok run
  unfold finish
  vcgen
  all_goals grind

private theorem scanned {src : Source} {wait : IO Unit} {ticks : List Nat} {r : Reading}
    {ps : Array Point} {s t : Token} {out : Capture} (bound : r.incarnation = src.incarnation)
    (run : scan src wait ticks r ps s = .ok out t) :
    ∃ tail last more v,
      Polls src wait ticks.length r s tail out.stopped v ∧ Chain r tail more last ∧
      finish src (ps ++ more.toArray) out.stopped v = .ok out t := by
  induction ticks generalizing r ps s with
  | nil =>
    unfold scan at run
    rw [List.forIn_nil, pure_bind] at run
    dsimp only at run
    rw [finished run]
    exact ⟨[], r, [], s, .limit, .nil _, by simpa using run⟩
  | cons tick ticks ih =>
    have hstep : (∃ u v, wait s = .ok () u ∧ Lost src u v ∧
          finish src ps .sourceUnavailable v = .ok out t) ∨
        (∃ u v next, wait s = .ok () u ∧ src.read u = .ok (some next) v ∧
          next.incarnation = src.incarnation ∧ next.clockUsec ≤ r.clockUsec ∧
          finish src ps .clockStalled v = .ok out t) ∨
        (∃ u v next point, wait s = .ok () u ∧ src.read u = .ok (some next) v ∧
          next.incarnation = src.incarnation ∧ interval r next = some point ∧
          scan src wait ticks next (ps.push point) v = .ok out t) := by
      unfold scan at run
      rw [List.forIn_cons, bind_assoc] at run
      obtain ⟨step, _, hpoll, hrest⟩ := io_bind_ok.mp run
      unfold poll at hpoll
      dsimp only at hpoll
      obtain ⟨_, u0, hdelay, hpoll⟩ := io_bind_ok.mp hpoll
      obtain ⟨current, v0, hread, hpoll⟩ := io_bind_ok.mp hpoll
      cases current with
      | none =>
        dsimp only at hpoll
        obtain ⟨cap, v1, hfin, hpoll⟩ := io_bind_ok.mp hpoll
        obtain ⟨hdone, rfl⟩ := eio_pure_ok hpoll
        subst hdone
        rw [pure_bind] at hrest
        dsimp only at hrest
        obtain ⟨hcap, rfl⟩ := eio_pure_ok hrest
        subst hcap
        exact .inl ⟨u0, v0, hdelay, reading hread, hfin⟩
      | some next =>
        obtain ⟨got, same⟩ := reading hread
        dsimp only at hpoll
        cases hobs : interval r next with
        | none =>
          rw [hobs] at hpoll
          dsimp only at hpoll
          obtain ⟨cap, v1, hfin, hpoll⟩ := io_bind_ok.mp hpoll
          obtain ⟨hdone, rfl⟩ := eio_pure_ok hpoll
          subst hdone
          rw [pure_bind] at hrest
          dsimp only at hrest
          obtain ⟨hcap, rfl⟩ := eio_pure_ok hrest
          subst hcap
          have stale : next.clockUsec ≤ r.clockUsec := by
            simpa [interval, guard, bound, same] using hobs
          exact .inr (.inl ⟨u0, v0, next, hdelay, got, same, stale, hfin⟩)
        | some point =>
          rw [hobs] at hpoll
          dsimp only at hpoll
          obtain ⟨hyield, rfl⟩ := eio_pure_ok hpoll
          subst hyield
          exact .inr (.inr ⟨u0, v0, next, point, hdelay, got, same, hobs, hrest⟩)
    rcases hstep with ⟨u, v, delay, absent, result⟩ |
        ⟨u, v, next, delay, got, same, stale, result⟩ |
        ⟨u, v, next, point, delay, got, same, h, subrun⟩
    · rw [finished result]
      exact ⟨[], r, [], v, .lost delay absent, .nil _, by simpa using result⟩
    · rw [finished result]
      exact ⟨[], r, [], v, .stalled delay got same stale, .nil _, by simpa using result⟩
    · obtain ⟨tail, last, more, z, polls, chain, result⟩ := ih same subrun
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
  have hcol : ∃ first u,
      validateAttribution src.execution src.incarnation src.worker src.workKey (some src.scope) = .ok () ∧
      src.read s = .ok (some first) u ∧ first.incarnation = src.incarnation ∧
      scan src wait (List.range' [:limit].start [:limit].size [:limit].step) first #[] u =
        .ok ⟨some p, stop⟩ t := by
    unfold collect at run
    split at run
    · cases (eio_pure_ok run).1
    cases hval : validateAttribution src.execution src.incarnation src.worker src.workKey (some src.scope) with
    | error =>
      rw [hval] at run
      dsimp only at run
      cases (eio_pure_ok run).1
    | ok u0 =>
      cases u0
      rw [hval] at run
      dsimp only at run
      obtain ⟨initial, u, hread, hloop⟩ := io_bind_ok.mp run
      cases initial with
      | none =>
        dsimp only at hloop
        cases (eio_pure_ok hloop).1
      | some first =>
        dsimp only at hloop
        obtain ⟨got, same⟩ := reading hread
        refine ⟨first, u, rfl, got, same, ?_⟩
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hloop
        unfold scan
        convert hloop using 3
        · funext _ acc
          unfold poll
          rfl
        · rename_i acc
          cases acc.1 <;> rfl
  obtain ⟨first, u, valid, got, same, actual⟩ := hcol
  obtain ⟨tail, last, more, v, polls, chain, result⟩ := scanned same actual
  simp only [List.length_range', Std.Legacy.Range.size] at polls
  simp at polls
  simp only [Array.empty_append] at result
  have hfin : more.toArray ≠ #[] ∧ ∃ stamp,
      (liftM Std.Time.Timestamp.now : IO _) v = .ok stamp t ∧
      (⟨some p, stop⟩ : Capture) =
        ⟨some ⟨⟨src.incarnation, src.worker, src.workKey, stamp.toMillisecondsSinceUnixEpoch.val.toNat⟩,
          src.execution, more.toArray, some src.clock, some src.scope, src.kind⟩, stop⟩ := by
    unfold finish at result
    split at result
    · cases (eio_pure_ok result).1
    rename_i hne
    obtain ⟨stamp, _, hclock, hret⟩ := io_bind_ok.mp result
    obtain ⟨hcap, rfl⟩ := eio_pure_ok hret
    exact ⟨by simpa using hne, stamp, hclock, hcap.symm⟩
  obtain ⟨nonempty, stamp, clock, hcap⟩ := hfin
  cases hcap
  refine ⟨first, tail, last, valid, ?_, ?_, same, u, v, stamp, got, polls, clock, rfl⟩
  · simpa using nonempty
  · simpa using chain

end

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
