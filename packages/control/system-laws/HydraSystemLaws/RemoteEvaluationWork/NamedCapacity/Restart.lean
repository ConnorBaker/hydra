module

public import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
public import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
public import HydraSystemLaws.EvaluationRpc.Start.Observation
public import HydraEvaluationRpcLaws.Page.Observation
public import HydraEvaluationRpcLaws.ReportRanges.Fallback
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
public import HydraCompletionApi.Capacity
public import HydraCompletionLaws.Capacity
public import HydraFoundationProof.WP
import all HydraEvaluationNixCache.Profiles
import all HydraAdmission.RemoteEvaluationWork.Descriptor
import all HydraEvaluationApi.Profiles.Binding
import all HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import all HydraSystemLaws.EvaluationRpc.Start.Observation
import all HydraSystemLaws.Profiles.ManagedObservation
import all HydraEvaluationRpcLaws.ReportRanges.Fallback

/-! Discharge the service application in the managed restart exchange
from the native StartAtAuthority payloads, and settle superseded capacity
holds after replacement. Transport delivery must match the particular call
after the two ledger observations. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc

open Hydra.Evaluator
open Hydra.Evaluator.Grpc.Start
open Hydra.Completion.ResourceReservation (Store Binding)
open Hydra.Capacity
open Hydra.WP Std.WP

open Hydra.Protocol.EvaluationRecovery (Plan validReplacement_at)
open Hydra.Protocol.EvaluationPrelaunch (History Preserves)
open Hydra.Evaluation.Prelaunch (Extends)

/-- The Start input retained by the named evaluation descriptor. -/
public def submission (w : Descriptor) : Legacy.Submission :=
  ⟨⟨w.attempt, w.profile⟩, w.profileBinding.toUTF8, w.operation⟩

/-- The managed invocation before interpreting its journal decision. -/
public def invoked (i : Invocation) : Legacy.Invocation := ⟨i.service, i.initial, i.final⟩

/-- The raw response belongs to the handler for this dispatch. The grant
receipt and dispatch can be separate reads. No service result is assumed. -/
public def Delivered (store : Store) (call : GrantCall) (work : Descriptor) (endpoint : Hydra.Evaluator.Grpc.Endpoint)
    (server id : JournalAuthority.Id) (i : Invocation) (s t : World) : Prop :=
  ∀ n u v, store.authority.lookupGrantReceipt call.key call.operation call.request s = .ok (some (.recorded (.granted n))) u →
    store.authority.dispatch call.key u = .ok (some ⟨call.operation, call.request.claimant, n, call.request.descriptor⟩) v →
    Authority.Delivered (invoked i) server id (submission work) endpoint v t

/-- Trace the configured Begin through its two grant reads to the
qualified client. Attribution to a candidate invocation still requires
delivery evidence for this call. -/
public theorem configured_response {store call endpoint} {id : JournalAuthority.Id} {work : Descriptor} {s t : World}
    {claimant : UInt64} {budget : Nat} {result : Except Hydra.Evaluator.Grpc.Start.Error Profiles.Admission}
    (candidate : Legacy.Invocation) (server : JournalAuthority.Id)
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin store (.bound (Protected.grpc id claimant endpoint budget)) call s = .ok (result.mapError Error.start) t) :
    work.authority = id.val ∧ call.request.claimant = claimant ∧ (Authority.identity (submission work)).source = work.source ∧
    ∃ n answer u v,
      store.authority.lookupGrantReceipt call.key call.operation call.request s = .ok (some (.recorded (.granted n))) u ∧
      store.authority.dispatch call.key u = .ok (some ⟨call.operation, call.request.claimant, n, call.request.descriptor⟩) v ∧
      answer.map JournalAuthority.Receipt.value = result ∧
      Legacy.Received endpoint (fun deadline =>
        Authority.receive endpoint deadline (Authority.encode id (Authority.identity (submission work))))
        maxAuthorityReplyBytes (Authority.decodeReply id (Authority.identity (submission work))) v t answer ∧
      Authority.Result candidate server id (submission work) endpoint v t answer := by
  obtain ⟨n, answer, ⟨auth, valid, u, v, lookup, dispatch, start⟩, eq⟩ := begin_sent (result := result) decoded ran
  exact ⟨auth, valid, rfl, n, answer, u, v, lookup, dispatch, eq,
    Authority.observed (q := submission work) (server := server) (id := id) (i := candidate) (endpoint := endpoint) start⟩

/-- Supply the paired-handler premise of Restart.accepted or Restart.recovered
for the protected gRPC route. The owner law concerns just the selected
profile, token and invocation. -/
public theorem paired {store call endpoint s t} {id server : JournalAuthority.Id} {work : Descriptor} {i : Invocation}
    (claimant : UInt64) (delivered : Delivered store call work endpoint server id i s t)
    (managed : i.service.managedAt work.profile)
    (owner : ∀ start, i.service.Managed work.profile start → ∀ (profile : Profiles.Profile) (exe : String) result,
      profile.binding exe = work.profileBinding.toUTF8 →
      start work.attempt profile exe work.operation i.initial = .ok result i.final →
      (Hydra.Evaluation.Prelaunch.begin i.prior
        (Profiles.journalBinding (profile.binding exe) (some work.operation))).1 = result) :
    ∀ n receipt, Sent store (Protected.grpc id claimant endpoint) call work n (.ok receipt) s t →
      i.Handled work receipt.value := by
  rintro n receipt ⟨_, _, u, v, grant, dispatch, run⟩
  exact ⟨managed, ((Authority.attributed (q := submission work) (i := invoked i) (server := server)
    (endpoint := endpoint) (id := id) run) (delivered n u v grant dispatch)).2, owner⟩

/-- External evidence that this failed receive lost a successful handler
response. The client alone cannot distinguish it from a cut before delivery.
The handler may run on a different IO thread, after the caller has returned. -/
public def LostReply (store : Store) (call : GrantCall) (work : Descriptor) (endpoint : Hydra.Evaluator.Grpc.Endpoint)
    (server id : JournalAuthority.Id) (i : Invocation) (cause : IO.Error) (s t : World) : Prop :=
  let request := Authority.encode id (Authority.identity (submission work))
  ∀ n u v deadline w, store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted n))) u →
    store.authority.dispatch call.key u = .ok (some ⟨call.operation, call.request.claimant, n, call.request.descriptor⟩) v →
    (liftM endpoint.deadline : IO Nat) v = .ok deadline w → Authority.receive endpoint deadline request w = .error cause t →
    ∃ bytes, Authority.handle i.service server #[request] i.initial = .ok (bytes, .ok) i.final

/-- Invert the named Begin that returned a transport error. Pair the
failed native receive with its handler to recover the original managed
call used by a replayed visit. The particular admission result is derived. -/
public theorem lost {store call endpoint s t cause} {id server : JournalAuthority.Id} {work : Descriptor} {i : Invocation}
    {claimant : UInt64} {budget assignment : Nat} (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin store (.bound (Protected.grpc id claimant endpoint budget)) call s = .ok (.error (.start (.transport cause))) t)
    (stable : ∀ n u, store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted n))) u → n = assignment)
    (paired : LostReply store call work endpoint server id i cause s t) (managed : i.service.managedAt work.profile)
    (owner : ∀ start, i.service.Managed work.profile start → ∀ (profile : Profiles.Profile) (exe : String) result,
      profile.binding exe = work.profileBinding.toUTF8 →
      start work.attempt profile exe work.operation i.initial = .ok result i.final →
      (Hydra.Evaluation.Prelaunch.begin i.prior
        (Profiles.journalBinding (profile.binding exe) (some work.operation))).1 = result) :
    server = id ∧ ∃ hidden,
      Sent store (Protected.grpc id claimant endpoint budget) call work assignment (.error (.transport cause)) s t ∧
      i.Handled work hidden := by
  obtain ⟨n, result, sent, answer⟩ := begin_sent (result := .error (Hydra.Evaluator.Grpc.Start.Error.transport cause)) decoded ran
  cases result with
  | ok => cases answer
  | error failure =>
    cases Except.error.inj answer; obtain ⟨u, v, grant, dispatch, run⟩ := sent.2.2
    obtain ⟨deadline, w, clock, cut⟩ := Authority.attributed (i := invoked i) (q := submission work)
      (server := server) (endpoint := endpoint) (id := id) (answer := .error (.transport cause)) run
    obtain ⟨bytes, handled⟩ := paired n u v deadline w grant dispatch clock cut
    have codec := (Authority.submission_codec (q := submission work) (id := id) (endpoint := endpoint)
      (result := .error (.transport cause)) run).resolve_right (by rintro ⟨_, h⟩; cases h)
    obtain ⟨matched, hidden, applied, _⟩ := Authority.issued (i := invoked i) (server := server) codec handled
    exact ⟨matched, hidden, stable n u grant ▸ sent, managed, applied, owner⟩

/-- Retrying the native submission can observe the same attributed source
and replay decision on a copied authority that stopped before launch.
Those observations do not establish the retention needed by a later visit. -/
public theorem replay_without_continuity (work : Descriptor) (marker : ByteArray) :
    let expected := (Authority.identity (submission work)).source
    let original : Entry := some (.producer expected)
    let copy : Entry := some (.stopped expected marker)
    source original = source copy ∧
      (Hydra.Evaluation.Prelaunch.begin original expected).1 = .replayed ∧
      (Hydra.Evaluation.Prelaunch.begin copy expected).1 = .replayed ∧
      ¬ Hydra.Evaluation.Prelaunch.Extends original copy := by
  intro expected original copy
  refine ⟨rfl, by simp [original, Hydra.Evaluation.Prelaunch.begin],
    by simp [copy, Hydra.Evaluation.Prelaunch.begin], fun retained => ?_⟩
  have impossible := retained (.producer expected) rfl
  dsimp [copy] at impossible; cases impossible

/-- Provider evidence for one selected managed invocation. A successful
callback has the decision of its particular journal begin. -/
public def Owner (i : Invocation) (work : Descriptor) : Prop :=
  i.service.managedAt work.profile ∧
  ∀ start, i.service.Managed work.profile start →
    ∀ (profile : Profiles.Profile) (exe : String) result,
      profile.binding exe = work.profileBinding.toUTF8 →
      start work.attempt profile exe work.operation i.initial = .ok result i.final →
      (Hydra.Evaluation.Prelaunch.begin i.prior
        (Profiles.journalBinding (profile.binding exe) (some work.operation))).1 = result

/-- Discharge the provider premise on a known binding. The selected
callback compares the stored source with the full attributed request.
Both a producer and a prelaunch refusal can supply the same source. -/
public theorem Owner.retained {i : Invocation} {work : Descriptor} {start : Profiles.ManagedStart} {stored : ByteArray} {t : World}
    (configured : i.service.Managed work.profile start) (prior : source i.prior = some stored)
    (checked : ∀ (profile : Profiles.Profile) (exe : String),
      start work.attempt profile exe work.operation i.initial =
        .ok (if stored == Profiles.journalBinding (profile.binding exe) (some work.operation) then .replayed else .conflict) t) :
    Owner i work := by
  refine ⟨(Profiles.Service.managedAt_iff _ _).mpr ⟨start, configured⟩, ?_⟩
  intro selected chosen profile exe result _ returned
  unfold Profiles.Service.Managed at configured chosen
  cases Option.some.inj (chosen.symm.trans configured)
  rw [checked] at returned; cases returned
  rcases before : i.prior with _ | ⟨_ | _⟩ <;> simp only [before, source, reduceCtorEq, Option.some.injEq] at prior <;>
    subst stored <;> simp only [Hydra.Evaluation.Prelaunch.begin, beq_iff_eq] <;> simp only [eq_comm]

private theorem admitted_of_fresh {i : Invocation} {work : Descriptor} {answer : Profiles.Admission}
    (fresh : i.prior = none) (handled : i.Handled work answer) : answer = .admitted := by
  have decision := handled.decision.2.2; rw [fresh] at decision; cases answer <;> [rfl; cases decision]

open Hydra.Evaluator.Grpc.Fallback (Ranged acknowledged)

/-- Recover the managed creation and its acknowledged writes after a
lost reply. A successful range fallback for a stored JSONL record on
the reopened route yields one fresh decoded report at that position
when the byte-zero marker is absent or valid and no prior seal is supplied.
The caller must supply physical ordering, callback and journal attribution,
delivery, and the common protection cut. -/
public theorem resumed_producer {old current : Store} {call : GrantCall} {work : Descriptor}
    {id original server : JournalAuthority.Id} {claimant : UInt64} {before after : Hydra.Evaluator.Grpc.Endpoint}
    {first last : Invocation} {s t u v : World} {cause : IO.Error} {answer : Profiles.Admission}
    {state : Hydra.AuthorityPromotion.State Remote.PageHistory.Entry}
    {journal : Journal.Store ByteArray ByteArray ByteArray} {origin : World} {written : List ByteArray}
    (decoded : interpret call.request.descriptor = .ok work)
    (cut : begin old (.bound (Protected.grpc id claimant before)) call s = .ok (.error (.start (.transport cause))) t)
    (retry : begin current (.bound (Protected.grpc id claimant after)) call u = .ok (.ok answer) v)
    (stable : ∀ n a m b, old.authority.lookupGrantReceipt call.key call.operation call.request s =
        .ok (some (.recorded (.granted n))) a →
      current.authority.lookupGrantReceipt call.key call.operation call.request u =
        .ok (some (.recorded (.granted m))) b → n = m)
    (hidden : LostReply old call work before original id first cause s t)
    (heard : Delivered current call work after server id last u v) (initial : Owner first work) (fresh : first.prior = none)
    (again : Owner last work) (kept : Hydra.Evaluation.Prelaunch.Extends (first.after work) last.prior)
    (produced : ∀ start, first.service.Managed work.profile start →
      ∀ (profile : Profiles.Profile) (exe : String), profile.binding exe = work.profileBinding.toUTF8 →
        start work.attempt profile exe work.operation first.initial = .ok .created first.final →
        ∃ outcome b, Remote.PageHistory.Writes state journal work.attempt work.source origin written outcome b) :
    work.authority = id.val ∧
      (∃ n receipt, Sent old (Protected.grpc id claimant before) call work n (.error (.transport cause)) s t ∧
        Sent current (Protected.grpc id claimant after) call work n (.ok receipt) u v ∧ receipt.value = answer) ∧
      first.Handled work .admitted ∧
      (∃ outcome b, Remote.PageHistory.Writes state journal work.attempt work.source origin written outcome b) ∧
      answer = .existing ∧ Exchange id last work answer ∧
      ∀ handler ordinal limit budget x y (line : String) (report : Iets.Report),
        written[ordinal]? = some line.toUTF8 → Iets.parseLine line = .ok report →
        Ranged state handler Hydra.Evaluator.Grpc.PageWire.maxMetadataBytes after id work.attempt ordinal limit budget x y →
        ∃ snap, Remote.PageHistory.Served state work.attempt snap ∧ snap.rows[ordinal]? = some line.toUTF8 ∧
          (Protected.grpc id claimant after budget).reader.reader.readPage work.attempt ordinal limit x =
            .ok (.page ⟨work.attempt, work.source, ordinal, #[⟨ordinal, line.toUTF8⟩], snap.terminal⟩) y ∧
          ((∀ bytes, snap.outcome = some bytes → ∃ observed,
            IetsJournal.decodeObservedTerminal work.attempt work.source bytes = .ok observed ∧
            observed.outcome.validReportCount snap.rows.length = true) →
          Remote.pollFresh (IetsJournal.reader (Protected.grpc id claimant after budget).reader.reader)
            work.attempt work.source ordinal none limit x =
              .ok (.ok ⟨work.attempt, work.source, ordinal, #[⟨ordinal, (report, line)⟩],
                snap.outcome.bind fun bytes =>
                  (IetsJournal.decodeObservedTerminal work.attempt work.source bytes).toOption.map
                    fun observed => ⟨snap.rows.length, observed.outcome⟩⟩) y) := by
  obtain ⟨n, receipt, sent, visible, confirmed, _, exchange⟩ := accepted
    (client := ⟨current, Protected.grpc id claimant after, u, v⟩) decoded retry (paired claimant heard again.1 again.2)
  obtain ⟨a, _, grant, _⟩ := sent.2.2
  obtain ⟨_, reply, sentBefore, applied⟩ := lost (claimant := claimant) (assignment := n) decoded cut
    (fun m b grant' => stable m b n a grant' grant) hidden initial.1 initial.2
  cases admitted_of_fresh fresh applied
  obtain ⟨start, managed⟩ := (Profiles.Service.managedAt_iff ..).mp applied.1
  obtain ⟨_, _, profile, exe, binding, ran⟩ :=
    Profiles.Service.managed_admission (request := ⟨work.attempt, work.profile⟩) managed applied.2.1
  obtain ⟨outcome, b, writes⟩ := produced start managed profile exe binding ran
  refine ⟨sent.1, ⟨n, receipt, sentBefore, sent, visible⟩, applied, ⟨outcome, b, writes⟩,
    applied.existing confirmed kept, exchange, fun _ _ _ _ _ _ _ _ stored parsed ranged => ?_⟩
  obtain ⟨snap, served, row, read⟩ := acknowledged writes stored ranged
  exact ⟨snap, served, row, read, IetsJournal.poll_line read ranged.1.1 (List.getElem?_eq_some_iff.mp row).choose parsed⟩

/-- Resume a named dispatch after a lost Start reply. The original
managed creation must account for the protected producer writes. The
retried Start and single-row read can use a reopened listener. The caller supplies
physical ordering, the owner’s journal and begin point, pairings for all
three exchanges and the common protected cut. -/
public theorem resumed_report {old current : Store} {call : GrantCall} {work : Descriptor}
    {id original server : JournalAuthority.Id} {claimant : UInt64} {before after : Hydra.Evaluator.Grpc.Endpoint}
    {first last : Invocation} {s t u v x y : World} {cause : IO.Error} {answer : Profiles.Admission}
    {state : Hydra.AuthorityPromotion.State Remote.PageHistory.Entry}
    {journal : Journal.Store ByteArray ByteArray ByteArray} {origin : World}
    {written : List ByteArray} {ordinal : Nat} {value : ByteArray} {page : Journal.Page ByteArray ByteArray ByteArray}
    (decoded : interpret call.request.descriptor = .ok work)
    (cut : begin old (.bound (Protected.grpc id claimant before)) call s = .ok (.error (.start (.transport cause))) t)
    (retry : begin current (.bound (Protected.grpc id claimant after)) call u = .ok (.ok answer) v)
    (stable : ∀ n a m b, old.authority.lookupGrantReceipt call.key call.operation call.request s =
        .ok (some (.recorded (.granted n))) a →
      current.authority.lookupGrantReceipt call.key call.operation call.request u =
        .ok (some (.recorded (.granted m))) b → n = m)
    (hidden : LostReply old call work before original id first cause s t)
    (heard : Delivered current call work after server id last u v) (initial : Owner first work) (fresh : first.prior = none)
    (again : Owner last work) (kept : Hydra.Evaluation.Prelaunch.Extends (first.after work) last.prior)
    (produced : ∀ start, first.service.Managed work.profile start →
      ∀ (profile : Profiles.Profile) (exe : String), profile.binding exe = work.profileBinding.toUTF8 →
        start work.attempt profile exe work.operation first.initial = .ok .created first.final →
        ∃ outcome b, Remote.PageHistory.Writes state journal work.attempt work.source origin written outcome b)
    (stored : written[ordinal]? = some value)
    (selected : Hydra.Evaluator.Grpc.Page.Selected state after id work.attempt ordinal x y)
    (read : (Protected.grpc id claimant after).reader.reader.readPage work.attempt ordinal 1 x = .ok (.page page) y) :
    work.authority = id.val ∧
      (∃ n receipt, Sent old (Protected.grpc id claimant before) call work n (.error (.transport cause)) s t ∧
        Sent current (Protected.grpc id claimant after) call work n (.ok receipt) u v ∧ receipt.value = answer) ∧
      first.Handled work .admitted ∧
      (∃ outcome b, Remote.PageHistory.Writes state journal work.attempt work.source origin written outcome b) ∧
      answer = .existing ∧ Exchange id last work answer ∧ page.attempt = work.attempt ∧ page.source = work.source ∧
      page.start = ordinal ∧ page.reports = #[⟨ordinal, value⟩] ∧
      ∃ snap, Remote.PageHistory.Served state work.attempt snap ∧ snap.rows[ordinal]? = some value ∧
        page.terminal = snap.terminal := by
  obtain ⟨authority, both, admitted, ⟨outcome, b, writes⟩, existing, exchange, _⟩ :=
    resumed_producer decoded cut retry stable hidden heard initial fresh again kept produced
  exact ⟨authority, both, admitted, ⟨outcome, b, writes⟩, existing, exchange,
    Hydra.Evaluator.Grpc.Page.acknowledged writes stored selected read⟩

section Settlement

open Hydra.Protocol.EvaluationRecovery (Plan validReplacement_at)

/-- The physical release address within one pinned reservation history. -/
public abbrev Slot := Hydra.Completion.Key × Nat

/-- Ledger domain and instance. A reopened handle may check them using
a different path or verification callback. -/
public def scope (store : Store) : Option (String × String) :=
  store.authority.lineage.map fun pin => (pin.domain, pin.identity)

/-- Read the named units from the charged envelope. The plan requires
two successful canonical decodes before this function is used. -/
public def units (call : GrantCall) (resource : String) : Nat :=
  match Binding.decode call.request.descriptor with
  | .error _ => 0
  | .ok b => ((b.demand.find? (·.name == resource)).map (·.units)).getD 0

/-- The provider's interpretation of a fresh grant between two held-set
observations. Replay of a historical receipt alone does not imply freshness. -/
public def Fresh (store : Store) (before both : Finset Slot) (limit : String → Nat)
    (charge : Slot → String → Nat) (call : GrantCall) (n : Nat) (s t : World) : Prop :=
  store.authority.grant call.key call.operation call.request s =
    .ok (.grant (.recorded (.granted n))) t →
  let slot := (call.key, n)
  slot ∉ before ∧ both = insert slot before ∧ charge slot = units call ∧
    ∀ r, (charge slot r : Int) ≤ (limit r : Int) - load charge before r

/-- A grant and observed overlap within one protected ledger. The provider
must attribute both reads and the fresh comparison to consecutive cuts of
that history. The previous charge needs a physical hold of its own. -/
public structure Overlap (p : Plan) (store : Store) (pin : String × String)
    (before both : Finset Slot) (limit : String → Nat) (charge : Slot → String → Nat) : Prop where
  /-- Scope of the grant writer. -/
  lineage : scope store = some pin
  /-- The predecessor is still charged. -/
  held : (p.previous.key, p.predecessor) ∈ before
  /-- Attribution of its units to the original demand. -/
  bound : charge (p.previous.key, p.predecessor) = units p.previous
  /-- The fresh replacement transaction between two observations. -/
  grant : ∃ s a b t xs ys, store.authority.held s = .ok xs a ∧ xs.toList.toFinset = before ∧
    store.authority.grant p.proposal.key p.proposal.operation p.proposal.request a =
      .ok (.grant (.recorded (.granted (p.predecessor + 1)))) b ∧
    store.authority.held b = .ok ys t ∧ ys.toList.toFinset = both ∧
    Fresh store before both limit charge p.proposal (p.predecessor + 1) a b

variable {p : Plan} {store current : Store} {pin : String × String}
  {before both remaining : Finset Slot} {limit : String → Nat} {charge : Slot → String → Nat}

/-- The successful comparison adds the replacement's exact demand and
retains the predecessor within the same limits, including unrelated load. -/
public theorem Overlap.charged (h : Overlap p store pin before both limit charge) :
    (p.previous.key, p.predecessor) ∈ both ∧
    (p.previous.key, p.predecessor + 1) ∈ both ∧ withinCapacity limit charge both ∧
    ∀ r, load charge both r = units p.previous r + load charge before r := by
  obtain ⟨_, _, _, _, _, _, _, _, ran, _, _, step⟩ := h.grant
  obtain ⟨fresh, inserted, bound, room⟩ := step ran
  obtain ⟨a, b, ha, hb, same⟩ := p.sameDemand
  rw [inserted]
  refine ⟨Finset.mem_insert_of_mem h.held, by rw [p.sameKey]; simp,
    (withinCapacity_insert_iff_headroom _ _ _ _ fresh).mpr room, fun r => ?_⟩
  unfold load; rw [Finset.sum_insert fresh, bound]; simp only [units, ha, hb, same]

/-- The provider's projection of one successful release onto the next
held-set read. Stability of the held set up to this release is external. -/
public def ReflectsRelease (store : Store) (both remaining : Finset Slot)
    (s t : World) : Prop :=
  ∀ key n, store.authority.release key n s = .ok true t →
    ∃ xs u, store.authority.held t = .ok xs u ∧ xs.toList.toFinset = remaining ∧
      remaining = both.erase (key, n)

/-- The new hold and all unrelated holds survive. Since the two demands
coincide, each resource returns to its pre-replacement load. -/
public theorem Overlap.released (h : Overlap p store pin before both limit charge)
    {s t : World} (reopened : scope current = some pin)
    (step : ReflectsRelease current both remaining s t)
    (release : current.authority.release p.previous.key p.predecessor s = .ok true t) :
    scope current = scope store ∧
    (∃ xs u, current.authority.held t = .ok xs u ∧ xs.toList.toFinset = remaining) ∧
    remaining = both.erase (p.previous.key, p.predecessor) ∧
    (p.previous.key, p.predecessor + 1) ∈ remaining ∧
    ∀ r, load charge remaining r = load charge before r := by
  obtain ⟨xs, u, read, saved, exact⟩ := step _ _ release
  obtain ⟨old, next, _, sum⟩ := h.charged
  refine ⟨reopened.trans h.lineage.symm, ⟨xs, u, read, saved⟩, exact,
    exact ▸ Finset.mem_erase.mpr ⟨by simp, next⟩, fun r => ?_⟩
  have added := sum r
  conv at added => lhs; rw [← Finset.insert_erase old]
  unfold load at added
  rw [Finset.sum_insert (Finset.notMem_erase _ _), h.bound] at added
  rw [exact]; exact Nat.add_left_cancel added

variable {e : Type} {route : Protected e p.authority}
  {s t u v w z : World} {evidence : Seal}
  {answer : Except e (JournalAuthority.Receipt p.authority Profiles.Admission)}
  {history : World → World → History → History → Prop}
  {drained : Descriptor → Nat → IetsJournal.TerminalOutcome → String → Prop}

/-- Physical and journal alternatives for the predecessor. The manager
attributes the exact unit, outcome and count to the descriptor. A cancellation
requires a paired fence that excludes every later creation. -/
public def Disposition (p : Plan) (route : Protected e p.authority)
    (history : World → World → History → History → Prop)
    (drained : Descriptor → Nat → IetsJournal.TerminalOutcome → String → Prop)
    (evidence : Seal) : Prop :=
  evidence.call = p.previous ∧ evidence.assignment = p.predecessor ∧ evidence.descriptor = p.old ∧
    ((∃ join, evidence.joined = some join ∧
      drained p.old evidence.terminal.reportCount evidence.terminal.outcome join.unit) ∨
     (evidence.terminal.reportCount = 0 ∧ evidence.terminal.outcome = Prelaunch.outcome ∧
      evidence.joined = none ∧ ∃ a b receipt initial final,
        route.prelaunch (retirement p.old) a = .ok (.ok receipt) b ∧
        (receipt.value = .created ∨ receipt.value = .replayed) ∧
        history a b initial final ∧
        ∀ recovered, Preserves final recovered → ∀ source,
          (Hydra.Evaluation.Prelaunch.begin (recovered p.old.attempt) source).1 ≠ .created))

/-- The predecessor settlement, its reason for discharge and the
specific successful release at the end of the call. -/
public def Settled (p : Plan) (store : Store) (route : Protected e p.authority)
    (history : World → World → History → History → Prop)
    (drained : Descriptor → Nat → IetsJournal.TerminalOutcome → String → Prop)
    (evidence : Seal) (u z : World) : Prop :=
  settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route)
    p.previous p.predecessor (·.quiescent true) true u =
      .ok (.ok (.settled evidence .stale true)) z ∧
  (∃ x y result, Sent store route p.previous p.old p.predecessor result x y) ∧
  Disposition p route history drained evidence ∧
  ∃ c d proposal, store.authority.resolve p.previous.key p.previous.request.claimant
    p.predecessor proposal c = .ok .stale d ∧
    store.authority.release p.previous.key p.predecessor d = .ok true z

/-- A protected stop, including replay after a lost retirement reply. -/
public theorem unused {decision}
    (sent : Sent store route p.previous p.old p.predecessor answer s t)
    (again : store.authority.lookupGrantReceipt p.previous.key p.previous.operation p.previous.request u =
      .ok (some (.recorded (.granted p.predecessor))) v)
    (probe : observeSeal IetsInventoryProfile.executionDecoder (.bound route sent.1) p.previous p.predecessor v =
      .ok (.error (.journal .unknownAttempt)) w ∨
      ∃ prior, observeSeal IetsInventoryProfile.executionDecoder (.bound route sent.1) p.previous p.predecessor v =
        .ok (.ok (some prior)) w ∧ prior.terminal.outcome = Prelaunch.outcome)
    (paired : PairedRetirement route p.old history)
    (done : settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route)
      p.previous p.predecessor (·.quiescent true) true u =
      .ok (.ok (.settled evidence decision true)) z) :
    Settled p store route history drained evidence u z := by
  obtain ⟨rfl, _, _, a, b, c, d, receipt, _, _, _, _, _, fence, won, _, call, assignment,
    work, count, outcome, joined, resolve, release, initial, final, _, trace, _, denied⟩ :=
      retired sent p.prior again probe paired done
  exact ⟨done, ⟨s, t, answer, sent⟩, ⟨call, assignment, work, .inr ⟨count, outcome, joined, a, b, receipt, initial,
    final, fence, won, trace, denied⟩⟩, c, d, _, resolve, release⟩

/-- A logical command outcome can settle through this branch only with
a join. Manager coverage of the unit is supplied independently. -/
public theorem completed {profile : Lean.Json} {n : Nat} {outcome : IetsJournal.TerminalOutcome} {join : Option IetsJournal.ExecutionJoin}
    (sent : Sent store route p.previous p.old p.predecessor answer s t)
    (ordinary : IetsInventoryProfile.ofBinding p.old.profileBinding = .ok none)
    (profileRead : Lean.Json.parse p.old.profileBinding = .ok profile)
    (policy : ManagedIets.enabled (profile.getObjVal? "bindingDescriptor").toOption = .ok true)
    (again : store.authority.lookupGrantReceipt p.previous.key p.previous.operation p.previous.request u =
      .ok (some (.recorded (.granted p.predecessor))) v) {page}
    (read : Remote.pollFresh (IetsJournal.executionReader route.reader.reader) p.old.attempt p.old.source 0 none 1 v = .ok (.ok page) w)
    (marker : page.terminal = some ⟨n, outcome, join⟩) (command : ∀ reason, outcome ≠ .prelaunchRejected reason)
    (manager : ∀ j, join = some j → drained p.old n outcome j.unit)
    (done : settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route)
      p.previous p.predecessor (·.quiescent true) true u = .ok (.ok (.settled evidence .stale true)) z) :
    Settled p store route history drained evidence u z := by
  refine ⟨done, ⟨s, t, answer, sent⟩, ?_⟩
  rw [sent.command p.prior ordinary profileRead policy again read marker command true true] at done
  cases join with
  | none => cases done
  | some j =>
    simp only [Option.isSome_some, ↓reduceIte] at done
    have ⟨d, resolved, release, hse⟩ : ∃ d,
        store.authority.resolve p.previous.key p.previous.request.claimant p.predecessor
          (match outcome with | .completed => .succeeded | .commandFailed _ _ => .failed | .prelaunchRejected _ => .failed) w = .ok .stale d ∧
        store.authority.release p.previous.key p.predecessor d = .ok true z ∧
        ({ call := p.previous, assignment := p.predecessor, descriptor := p.old,
           terminal := { reportCount := n, outcome := outcome }, joined := some j } : Seal) = evidence := by
      apply Triple.of_ok done; set_option experimental.vcgen true in vcgen
      rename_i _ s1 hresolve _ hrelease heq hstate; cases heq; subst hstate; exact ⟨s1, hresolve, hrelease, rfl⟩
    subst evidence; exact ⟨⟨rfl, rfl, rfl, .inl ⟨j, rfl, manager j rfl⟩⟩, w, d, _, resolved, release⟩

/-- Replay after a hidden successful creation on the replacement. This
trace requires a protected history through listener replacement, paired
delivery and owner observations, and stable holds until settlement. -/
public theorem installed {front back : Hydra.Evaluator.Grpc.Endpoint} {first last : Invocation}
    {cause : IO.Error} {reply : Profiles.Admission} {x y : World} (overlap : Overlap p store pin before both limit charge)
    (reopened : scope current = some pin)
    (cut : begin store (.bound (Protected.grpc p.authority p.proposal.request.claimant front)) p.proposal s =
      .ok (.error (.start (.transport cause))) t)
    (retry : begin current (.bound (Protected.grpc p.authority p.proposal.request.claimant back)) p.proposal x = .ok (.ok reply) y)
    (old : ∀ n a, store.authority.lookupGrantReceipt p.proposal.key p.proposal.operation
      p.proposal.request s = .ok (some (.recorded (.granted n))) a → n = p.predecessor + 1)
    (stable : ∀ n a, current.authority.lookupGrantReceipt p.proposal.key p.proposal.operation
      p.proposal.request x = .ok (some (.recorded (.granted n))) a → n = p.predecessor + 1)
    (hidden : LostReply store p.proposal p.next front p.authority p.authority first cause s t)
    (heard : Delivered current p.proposal p.next back p.authority p.authority last x y)
    (initial : Owner first p.next) (fresh : first.prior = none) (again : Owner last p.next) (kept : Extends (first.after p.next) last.prior)
    (settled : Settled p store route history drained evidence u z)
    (step : ∀ c d proposal, store.authority.resolve p.previous.key p.previous.request.claimant
      p.predecessor proposal c = .ok .stale d → ReflectsRelease store both remaining d z) :
    p.next.attempt.invocation = p.old.attempt.invocation ∧ p.old.attempt.number < p.next.attempt.number ∧ p.next.operation ≠ p.old.operation ∧
    scope current = scope store ∧
    Sent store (Protected.grpc p.authority p.proposal.request.claimant front) p.proposal p.next (p.predecessor + 1) (.error (.transport cause)) s t ∧
    first.Handled p.next .admitted ∧ last.prior = some (.producer p.next.source) ∧
    (∃ receipt, Sent current (Protected.grpc p.authority p.proposal.request.claimant back)
      p.proposal p.next (p.predecessor + 1) (.ok receipt) x y ∧ receipt.value = reply) ∧
    reply = .existing ∧ Exchange p.authority last p.next reply ∧
    (p.previous.key, p.predecessor) ∈ both ∧ (p.previous.key, p.predecessor + 1) ∈ both ∧ withinCapacity limit charge both ∧
    (∀ r, load charge both r = units p.previous r + load charge before r) ∧ Disposition p route history drained evidence ∧
    (∃ xs a, store.authority.held z = .ok xs a ∧ xs.toList.toFinset = remaining) ∧ remaining = both.erase (p.previous.key, p.predecessor) ∧
    (p.previous.key, p.predecessor + 1) ∈ remaining ∧ ∀ r, load charge remaining r = load charge before r := by
  obtain ⟨_, invocation, higher, distinct, _⟩ := validReplacement_at p.valid
  obtain ⟨_, result, sent, handled⟩ := lost p.replacement cut old hidden initial.1 initial.2
  cases admitted_of_fresh fresh handled
  have prior := kept (.producer p.next.source) (by rw [Invocation.after, fresh]; rfl)
  obtain ⟨n, receipt, sentAgain, visible, confirmed, _, exchange⟩ := accepted
    (client := ⟨current, Protected.grpc p.authority p.proposal.request.claimant back, x, y⟩)
    p.replacement retry (paired _ heard again.1 again.2)
  obtain ⟨a, _, read, _⟩ := sentAgain.2.2; cases stable n a read
  obtain ⟨one, two, bounded, sum⟩ := overlap.charged
  obtain ⟨_, _, disposition, c, d, proposal, resolve, release⟩ := settled
  obtain ⟨_, after, erased, survives, restored⟩ := overlap.released overlap.lineage (step c d proposal resolve) release
  exact ⟨invocation, higher, distinct, reopened.trans overlap.lineage.symm, sent, handled, prior,
    ⟨receipt, sentAgain, visible⟩, handled.existing confirmed kept, exchange, one, two, bounded,
    sum, disposition, after, erased, survives, restored⟩

end Settlement

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc