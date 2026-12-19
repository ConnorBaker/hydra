module

public import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
public import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
public import HydraSystemLaws.EvaluationRpc.Start.Observation
public import HydraEvaluationRpcLaws.Page.Observation
public import HydraEvaluationRpcLaws.ReportRanges.Fallback
import all HydraEvaluationNixCache.Profiles
import all HydraAdmission.RemoteEvaluationWork.Descriptor
import all HydraEvaluationApi.Profiles.Binding
import all HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import all HydraSystemLaws.EvaluationRpc.Start.Observation
import all HydraSystemLaws.Profiles.ManagedObservation
import all HydraEvaluationRpcLaws.ReportRanges.Fallback

/-! Discharge the service application in the managed restart exchange
from the native StartAtAuthority payloads. Transport delivery must match
the particular call after the two ledger observations. -/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc

open Hydra.Evaluator
open Hydra.Evaluator.Grpc.Start
open Hydra.Completion.ResourceReservation (Store)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The Start input retained by the named evaluation descriptor. -/
public def submission (w : Descriptor) : Legacy.Submission :=
  ⟨⟨w.attempt, w.profile⟩, w.profileBinding.toUTF8, w.operation⟩

/-- The managed invocation before interpreting its journal decision. -/
public def invoked (i : Invocation) : Legacy.Invocation := ⟨i.service, i.initial, i.final⟩

/-- The raw response belongs to the handler for this dispatch. The grant
receipt and dispatch can be separate reads. No service result is assumed. -/
public def Delivered (store : Store) (call : GrantCall) (work : Descriptor)
    (endpoint : Hydra.Evaluator.Grpc.Endpoint) (server id : JournalAuthority.Id)
    (i : Invocation) (s t : Token) : Prop :=
  ∀ n u v, store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted n))) u →
    store.authority.dispatch call.key u =
      .ok (some ⟨call.operation, call.request.claimant, n, call.request.descriptor⟩) v →
    Authority.Delivered (invoked i) server id (submission work) endpoint v t

/-- Trace the configured Begin through its two grant reads to the
qualified client. Attribution to a candidate invocation still requires
delivery evidence for this call. -/
public theorem configured_response {store call endpoint} {id : JournalAuthority.Id}
    {work : Descriptor} {s t : Token} {claimant : UInt64} {budget : Nat}
    {result : Except Hydra.Evaluator.Grpc.Start.Error Profiles.Admission}
    (candidate : Legacy.Invocation) (server : JournalAuthority.Id)
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin store (.bound (Protected.grpc id claimant endpoint budget)) call s =
      .ok (result.mapError Error.start) t) :
    work.authority = id.val ∧ call.request.claimant = claimant ∧
    (Authority.identity (submission work)).source = work.source ∧
    ∃ n answer u v,
      store.authority.lookupGrantReceipt call.key call.operation call.request s =
        .ok (some (.recorded (.granted n))) u ∧
      store.authority.dispatch call.key u =
        .ok (some ⟨call.operation, call.request.claimant, n, call.request.descriptor⟩) v ∧
      answer.map JournalAuthority.Receipt.value = result ∧
      Legacy.Received endpoint (fun deadline =>
        Authority.receive endpoint deadline (Authority.encode id (Authority.identity (submission work))))
        maxAuthorityReplyBytes (Authority.decodeReply id (Authority.identity (submission work))) v t answer ∧
      Authority.Result candidate server id (submission work) endpoint v t answer := by
  obtain ⟨n, answer, ⟨auth, valid, u, v, lookup, dispatch, start⟩, eq⟩ :=
    begin_sent (result := result) decoded ran
  exact ⟨auth, valid, rfl, n, answer, u, v, lookup, dispatch, eq,
    Authority.observed (q := submission work) (server := server) (id := id)
      (i := candidate) (endpoint := endpoint) start⟩

/-- Supply the paired-handler premise of Restart.accepted or Restart.recovered
for the protected gRPC route. The owner law concerns just the selected
profile, token and invocation. -/
public theorem paired {store call endpoint s t} {id server : JournalAuthority.Id}
    {work : Descriptor} {i : Invocation} (claimant : UInt64)
    (delivered : Delivered store call work endpoint server id i s t)
    (managed : i.service.managedAt work.profile)
    (owner : ∀ start, i.service.Managed work.profile start →
      ∀ (profile : Profiles.Profile) (exe : String) result,
        profile.binding exe = work.profileBinding.toUTF8 →
        start work.attempt profile exe work.operation i.initial = .ok result i.final →
        (Hydra.Evaluation.Prelaunch.begin i.prior
          (Profiles.journalBinding (profile.binding exe) (some work.operation))).1 = result) :
    ∀ n receipt, Sent store (Protected.grpc id claimant endpoint) call work n (.ok receipt) s t →
      i.Handled work receipt.value := by
  rintro n receipt ⟨_, _, u, v, grant, dispatch, run⟩
  have paired := delivered n u v grant dispatch
  have applied := (Authority.attributed (q := submission work) (i := invoked i) (server := server)
    (endpoint := endpoint) (id := id) run) paired
  exact ⟨managed, applied.2, owner⟩

/-- External evidence that this failed receive lost a successful handler
response. The client alone cannot distinguish it from a cut before delivery.
The handler may run on a different IO thread, after the caller has returned. -/
public def LostReply (store : Store) (call : GrantCall) (work : Descriptor)
    (endpoint : Hydra.Evaluator.Grpc.Endpoint) (server id : JournalAuthority.Id)
    (i : Invocation) (cause : IO.Error) (s t : Token) : Prop :=
  let request := Authority.encode id (Authority.identity (submission work))
  ∀ n u v deadline w, store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted n))) u →
    store.authority.dispatch call.key u =
      .ok (some ⟨call.operation, call.request.claimant, n, call.request.descriptor⟩) v →
    (liftM endpoint.deadline : IO Nat) v = .ok deadline w →
    Authority.receive endpoint deadline request w = .error cause t →
    ∃ bytes, Authority.handle i.service server #[request] i.initial = .ok (bytes, .ok) i.final

/-- Invert the named Begin that returned a transport error. Pair the
failed native receive with its handler to recover the original managed
call used by a replayed visit. The particular admission result is derived. -/
public theorem lost {store call endpoint s t cause} {id server : JournalAuthority.Id}
    {work : Descriptor} {i : Invocation} {claimant : UInt64} {budget assignment : Nat}
    (decoded : interpret call.request.descriptor = .ok work)
    (ran : begin store (.bound (Protected.grpc id claimant endpoint budget)) call s =
      .ok (.error (.start (.transport cause))) t)
    (stable : ∀ n u, store.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted n))) u → n = assignment)
    (paired : LostReply store call work endpoint server id i cause s t)
    (managed : i.service.managedAt work.profile)
    (owner : ∀ start, i.service.Managed work.profile start →
      ∀ (profile : Profiles.Profile) (exe : String) result,
        profile.binding exe = work.profileBinding.toUTF8 →
        start work.attempt profile exe work.operation i.initial = .ok result i.final →
        (Hydra.Evaluation.Prelaunch.begin i.prior
          (Profiles.journalBinding (profile.binding exe) (some work.operation))).1 = result) :
    server = id ∧ ∃ hidden,
      Sent store (Protected.grpc id claimant endpoint budget) call work assignment (.error (.transport cause)) s t ∧
      i.Handled work hidden := by
  obtain ⟨n, result, sent, answer⟩ :=
    begin_sent (result := .error (Hydra.Evaluator.Grpc.Start.Error.transport cause)) decoded ran
  cases result with
  | ok => cases answer
  | error failure =>
    have same : failure = .transport cause := Except.error.inj answer
    subst failure
    obtain ⟨u, v, grant, dispatch, run⟩ := sent.2.2
    obtain ⟨deadline, w, clock, cut⟩ := Authority.attributed (i := invoked i) (q := submission work)
      (server := server) (endpoint := endpoint) (id := id) (answer := .error (.transport cause)) run
    obtain ⟨bytes, handled⟩ := paired n u v deadline w grant dispatch clock cut
    have codec := (Authority.submission_codec (q := submission work) (id := id)
      (endpoint := endpoint) (result := .error (.transport cause)) run).resolve_right
      (by rintro ⟨_, h⟩; cases h)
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
    by simp [copy, Hydra.Evaluation.Prelaunch.begin], ?_⟩
  intro retained
  have impossible := retained (.producer expected) rfl
  dsimp [copy] at impossible
  cases impossible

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
public theorem Owner.retained {i : Invocation} {work : Descriptor} {start : Profiles.ManagedStart}
    {stored : ByteArray} {t : Token}
    (configured : i.service.Managed work.profile start)
    (prior : source i.prior = some stored)
    (checked : ∀ (profile : Profiles.Profile) (exe : String),
      start work.attempt profile exe work.operation i.initial =
        .ok (if stored == Profiles.journalBinding (profile.binding exe) (some work.operation)
          then .replayed else .conflict) t) :
    Owner i work := by
  refine ⟨(Profiles.Service.managedAt_iff _ _).mpr ⟨start, configured⟩, ?_⟩
  intro selected chosen profile exe result _ returned
  unfold Profiles.Service.Managed at configured chosen
  have same := Option.some.inj (chosen.symm.trans configured)
  subst selected
  rw [checked] at returned
  cases returned
  rcases before : i.prior with _ | ⟨_ | _⟩ <;>
    simp only [before, source, reduceCtorEq, Option.some.injEq] at prior <;> subst stored <;>
    simp only [Hydra.Evaluation.Prelaunch.begin, beq_iff_eq] <;> simp only [eq_comm]

open Hydra.Evaluator.Grpc.Fallback (Ranged acknowledged)

/-- Recover the managed creation and its acknowledged writes after a
lost reply. A successful range fallback for a stored JSONL record on
the reopened route yields one fresh decoded report at that position
when the byte-zero marker is absent or valid and no prior seal is supplied.
The caller must supply physical ordering, callback and journal attribution,
delivery, and the common protection cut. -/
public theorem resumed_producer {old current : Store} {call : GrantCall} {work : Descriptor}
    {id original server : JournalAuthority.Id} {claimant : UInt64}
    {before after : Hydra.Evaluator.Grpc.Endpoint} {first last : Invocation}
    {s t u v : Token} {cause : IO.Error} {answer : Profiles.Admission}
    {state : Hydra.AuthorityPromotion.State Remote.PageHistory.Entry}
    {journal : Journal.Store ByteArray ByteArray ByteArray} {origin : Token}
    {written : List ByteArray}
    (decoded : interpret call.request.descriptor = .ok work)
    (cut : begin old (.bound (Protected.grpc id claimant before)) call s =
      .ok (.error (.start (.transport cause))) t)
    (retry : begin current (.bound (Protected.grpc id claimant after)) call u = .ok (.ok answer) v)
    (stable : ∀ n a m b, old.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted n))) a →
      current.authority.lookupGrantReceipt call.key call.operation call.request u =
        .ok (some (.recorded (.granted m))) b → n = m)
    (hidden : LostReply old call work before original id first cause s t)
    (heard : Delivered current call work after server id last u v)
    (initial : Owner first work) (fresh : first.prior = none)
    (again : Owner last work)
    (kept : Hydra.Evaluation.Prelaunch.Extends (first.after work) last.prior)
    (produced : ∀ start, first.service.Managed work.profile start →
      ∀ (profile : Profiles.Profile) (exe : String), profile.binding exe = work.profileBinding.toUTF8 →
        start work.attempt profile exe work.operation first.initial = .ok .created first.final →
        ∃ outcome b, Remote.PageHistory.Writes state journal work.attempt work.source
          origin written outcome b) :
    work.authority = id.val ∧
      (∃ n receipt, Sent old (Protected.grpc id claimant before) call work n (.error (.transport cause)) s t ∧
        Sent current (Protected.grpc id claimant after) call work n (.ok receipt) u v ∧
        receipt.value = answer) ∧
      first.Handled work .admitted ∧
      (∃ outcome b, Remote.PageHistory.Writes state journal work.attempt work.source
        origin written outcome b) ∧
      answer = .existing ∧
      Exchange id last work answer ∧
      ∀ handler ordinal limit budget x y (line : String) (report : Iets.Report),
        written[ordinal]? = some line.toUTF8 →
        Iets.parseLine line = .ok report →
        Ranged state handler Hydra.Evaluator.Grpc.PageWire.maxMetadataBytes
          after id work.attempt ordinal limit budget x y →
        ∃ snap, Remote.PageHistory.Served state work.attempt snap ∧
          snap.rows[ordinal]? = some line.toUTF8 ∧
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
    (client := ⟨current, Protected.grpc id claimant after, u, v⟩) decoded retry
    (paired claimant heard again.1 again.2)
  obtain ⟨a, _, grant, _⟩ := sent.2.2
  obtain ⟨_, reply, sentBefore, applied⟩ := lost (claimant := claimant) (assignment := n) decoded cut
    (fun m b grant' => stable m b n a grant' grant) hidden initial.1 initial.2
  have admitted : reply = .admitted := by
    have decision := applied.decision.2.2
    rw [fresh] at decision
    cases reply
    · rfl
    · cases decision
  subst reply
  obtain ⟨start, managed⟩ := (Profiles.Service.managedAt_iff ..).mp applied.1
  obtain ⟨_, _, profile, exe, binding, ran⟩ :=
    Profiles.Service.managed_admission (request := ⟨work.attempt, work.profile⟩) managed applied.2.1
  obtain ⟨outcome, b, writes⟩ := produced start managed profile exe binding ran
  refine ⟨sent.1, ⟨n, receipt, sentBefore, sent, visible⟩, applied, ⟨outcome, b, writes⟩,
    applied.existing confirmed kept, exchange, ?_⟩
  intro handler ordinal limit budget x y line report stored parsed ranged
  obtain ⟨snap, served, row, read⟩ := acknowledged writes stored ranged
  refine ⟨snap, served, row, read, ?_⟩
  exact IetsJournal.poll_line read ranged.1.1 (List.getElem?_eq_some_iff.mp row).choose parsed

/-- Resume a named dispatch after a lost Start reply. The original
managed creation must account for the protected producer writes. The
retried Start and single-row read can use a reopened listener. The caller supplies
physical ordering, the owner’s journal and begin point, pairings for all
three exchanges and the common protected cut. -/
public theorem resumed_report {old current : Store} {call : GrantCall} {work : Descriptor}
    {id original server : JournalAuthority.Id} {claimant : UInt64}
    {before after : Hydra.Evaluator.Grpc.Endpoint} {first last : Invocation}
    {s t u v x y : Token} {cause : IO.Error} {answer : Profiles.Admission}
    {state : Hydra.AuthorityPromotion.State Remote.PageHistory.Entry}
    {journal : Journal.Store ByteArray ByteArray ByteArray} {origin : Token}
    {written : List ByteArray} {ordinal : Nat} {value : ByteArray}
    {page : Journal.Page ByteArray ByteArray ByteArray}
    (decoded : interpret call.request.descriptor = .ok work)
    (cut : begin old (.bound (Protected.grpc id claimant before)) call s =
      .ok (.error (.start (.transport cause))) t)
    (retry : begin current (.bound (Protected.grpc id claimant after)) call u = .ok (.ok answer) v)
    (stable : ∀ n a m b, old.authority.lookupGrantReceipt call.key call.operation call.request s =
      .ok (some (.recorded (.granted n))) a →
      current.authority.lookupGrantReceipt call.key call.operation call.request u =
        .ok (some (.recorded (.granted m))) b → n = m)
    (hidden : LostReply old call work before original id first cause s t)
    (heard : Delivered current call work after server id last u v)
    (initial : Owner first work) (fresh : first.prior = none)
    (again : Owner last work)
    (kept : Hydra.Evaluation.Prelaunch.Extends (first.after work) last.prior)
    (produced : ∀ start, first.service.Managed work.profile start →
      ∀ (profile : Profiles.Profile) (exe : String), profile.binding exe = work.profileBinding.toUTF8 →
        start work.attempt profile exe work.operation first.initial = .ok .created first.final →
        ∃ outcome b, Remote.PageHistory.Writes state journal work.attempt work.source
          origin written outcome b)
    (stored : written[ordinal]? = some value)
    (selected : Hydra.Evaluator.Grpc.Page.Selected state after id work.attempt ordinal x y)
    (read : (Protected.grpc id claimant after).reader.reader.readPage work.attempt ordinal 1 x =
      .ok (.page page) y) :
    work.authority = id.val ∧
      (∃ n receipt, Sent old (Protected.grpc id claimant before) call work n (.error (.transport cause)) s t ∧
        Sent current (Protected.grpc id claimant after) call work n (.ok receipt) u v ∧
        receipt.value = answer) ∧
      first.Handled work .admitted ∧
      (∃ outcome b, Remote.PageHistory.Writes state journal work.attempt work.source
        origin written outcome b) ∧
      answer = .existing ∧
      Exchange id last work answer ∧ page.attempt = work.attempt ∧ page.source = work.source ∧
      page.start = ordinal ∧ page.reports = #[⟨ordinal, value⟩] ∧
      ∃ snap, Remote.PageHistory.Served state work.attempt snap ∧ snap.rows[ordinal]? = some value ∧
        page.terminal = snap.terminal := by
  obtain ⟨authority, both, admitted, written, existing, exchange, _⟩ :=
    resumed_producer decoded cut retry stable hidden heard initial fresh again kept produced
  obtain ⟨outcome, b, writes⟩ := written
  exact ⟨authority, both, admitted, ⟨outcome, b, writes⟩, existing, exchange,
    Hydra.Evaluator.Grpc.Page.acknowledged writes stored selected read⟩

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc
