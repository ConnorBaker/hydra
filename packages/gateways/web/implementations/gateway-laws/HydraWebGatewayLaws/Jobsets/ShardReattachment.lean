module
public import HydraWeb.Jobsets.Sharded
public import HydraWeb.Jobsets.Durable
public import HydraWeb.Jobsets.IetsDurableEvaluator
public import HydraWeb.Jobsets.NativeWorker
public import HydraEvaluationLaws.Remote.Poll
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraAdmissionLaws.LiveAdmission
public import HydraWebLocalLaws.Jobsets
public import HydraFoundationProof.WP
import all HydraWeb.Jobsets.Sharded
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.NativeWorker
import all HydraWeb.Jobsets.EvaluationAdmission
import all HydraAdmission.LiveAdmission
import all HydraWorker.WorkerDispatch.Grant
import all HydraEvaluationLaws.Remote.Poll

/-! Shard relocation, reattachment, IETS durable evaluator, and native worker laws. -/

namespace Hydra.Web.Jobsets.ShardConfig
/-- Relocation preserves the logical journal, selected profile, and the
origin of any artifacts produced by that worker. -/
private theorem Plan.resolve_preserves_producer {live : Plan} {retained current : Worker}
    (resolved : live.resolve retained = some current) :
    current.authority = retained.authority ∧ current.profile = retained.profile ∧
      current.originStore = retained.originStore := by
  have exact := Array.find?_some resolved
  simp only [sameProducer, Bool.and_eq_true_iff, beq_iff_eq] at exact; exact ⟨exact.1.1, exact.1.2, exact.2⟩
end Hydra.Web.Jobsets.ShardConfig

namespace Hydra.Web.Jobsets.Sharded
open Hydra.Controller Hydra.Controller.ShardAuthority Hydra.Evaluator Hydra.WP
open Hydra.Protocol.EvaluationPages
open Journal (Attempt)
local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Reader" => Journal.Reader ByteArray ByteArray ByteArray
local notation "Answer" => Journal.ReadResult ByteArray ByteArray ByteArray
local notation "Result" => Except Grpc.Start.Error Profiles.Opening
variable {reader : Reader} {attempt : Attempt} {source : ByteArray} {s t : Token}

/-- The route must serve the original authority, profile and artifact origin.
The retained assignment must name the exact attempt and attributed bytes. -/
public theorem resolved {live : Option ShardConfig.Plan} {worker current : ShardConfig.Worker}
    {identity : JournalBinding.Identity} {input : ParallelEvaluation.Input} {expected : ByteArray}
    (found : resolve live worker identity attempt source = some current)
    (bound : input.profileBindingFrom source = some expected) :
    identity = JournalBinding.Identity.ofAttempt worker.authority attempt worker.originStore
      (Profiles.journalBinding expected input.operation) ∧
    current.authority = worker.authority ∧ current.profile = worker.profile ∧
      current.originStore = worker.originStore := by
  unfold resolve at found; split at found <;> try contradiction
  cases live with | none => contradiction | some plan =>
    rw [← input.profileBindingFrom_sound bound]
    exact ⟨beq_iff_eq.mp ‹_›, ShardConfig.Plan.resolve_preserves_producer (live := plan) found⟩
/-- Neither the direct nor the reserved original action runs after a move.
An unsuccessful grant check prevents even the probe. -/
public theorem moved (request : Profiles.Request) (binding source : ByteArray)
    (reader : Reader) (guard : IO Unit) (original : IO Result) :
    openJournal true request binding source reader guard original request binding = (do
      guard
      return (← reattach reader request.attempt source).mapError fun cause =>
        .invalidReply s!"Relocated evaluator did not serve the original journal ({repr cause})") := by
  simp only [openJournal, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.not_true,
    Bool.false_eq_true, ExceptT.run_bind, ExceptT.run_mk]
  change (ExceptT.lift guard).run >>= _ = _
  rw [ExceptT.run_lift, map_eq_pure_bind, bind_assoc]; simp only [pure_bind]
/-- A different request or expected binding aborts before any action. -/
public theorem crossed {request supplied : Profiles.Request} {expected binding : ByteArray}
    (different : supplied ≠ request ∨ binding ≠ expected)
    (moved : Bool) (reader : Reader) (guard : IO Unit) (original : IO Result) (s : Token) :
    ∃ message, openJournal moved request expected source reader guard original supplied binding s =
      .ok (.error (.invalidRequest message)) s := by
  have reject : (supplied == request && binding == expected) = false := by rcases different with h | h <;> simp [h]
  simp only [openJournal, reject, Bool.false_eq_true, ↓reduceIte, ExceptT.run_bind]
  rw [show (throw (Grpc.Start.Error.invalidRequest "the shard opening differs from its retained attempt") :
    ExceptT Grpc.Start.Error IO Unit).run = pure (.error _) from rfl, pure_bind]
  exact ⟨_, EIO.pure_eq _ _⟩

open Hydra.WP Std.WP
section
set_option experimental.vcgen true
/-- The raw synchronous request and response. Receiving a message does not
by itself establish a valid page. -/
public def Exchange (attempt : Attempt) (source : ByteArray) (answer : Answer) : Prop :=
  let request : Payload ByteArray ByteArray ByteArray := .pull attempt 0 1
  ∃ final, (endpointLts ByteArray ByteArray ByteArray).MTr
      ⟨endpoints (.initial attempt source) 1 answer, fun _ _ => request⟩
      [.com .consumer .journal request,
       .com .journal .consumer (.reply answer : Payload ByteArray ByteArray ByteArray)] final ∧
    final.store .consumer () = .reply answer ∧ ∀ role, final.net role = .nil
/-- The actual successful read projects to one accepted session response.
There is no admission receipt, even for a sealed page. -/
public theorem observed {opening : Profiles.Opening}
    (run : reattach reader attempt source s = .ok (.ok opening) t) :
    opening = .observed ∧ ∃ page, reader.readPage attempt 0 1 s = .ok (.page page) t ∧
      page.attempt = attempt ∧ page.source = source ∧
      let cursor := Cursor.initial attempt source
      Accepts cursor 1 page ∧ Exchange attempt source (.page page) ∧
      ∃ next, ∃ reply : Message ByteArray (.awaiting cursor 1) next, reply.response = some (.page page) := by
  apply Triple.of_ok run; unfold reattach
  vcgen <;> subst_vars <;> (cases h : ‹Except Remote.Error _› <;> simp [Except.map, h] at *; subst_vars)
  · rfl
  · let cursor : Cursor ByteArray ByteArray := .initial attempt source
    obtain ⟨_, raw, call, accepts, _⟩ := Remote.Poll.fresh (before := cursor) ‹Remote.pollFresh _ _ _ _ _ _ _ = _›
    refine ⟨raw, call, accepts.sameAttempt, accepts.sameSource, accepts, exchange_trace cursor 1 (.page raw), ?_⟩
    by_cases drained : (cursor.advance raw).Drained
    · exact ⟨_, .finish _ _ _ accepts drained, rfl⟩
    · exact ⟨_, .more _ _ _ accepts drained, rfl⟩
/-- A checked rejection retains the actual reply and the exact validator
error. Malformed messages project only to the raw exchange. -/
public theorem rejected {cause : Remote.Error}
    (run : reattach reader attempt source s = .ok (.error cause) t) :
    Remote.pollFresh reader attempt source 0 none 1 s = .ok (.error cause) t ∧
      ∃ answer, reader.readPage attempt 0 1 s = .ok answer t ∧ Exchange attempt source answer := by
  apply Triple.of_ok run; unfold reattach
  vcgen <;> subst_vars <;> (cases h : ‹Except Remote.Error _› <;> simp [Except.map, h] at *; subst_vars)
  · exact ‹Remote.pollFresh _ _ _ _ _ _ _ = _›
  · apply Triple.of_ok ‹Remote.pollFresh _ _ _ _ _ _ _ = _›; unfold Remote.pollFresh
    simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    vcgen <;> subst_vars <;> exact ⟨_, ‹_›, exchange_trace (Cursor.initial (Outcome := ByteArray) attempt source) 1 _⟩
/-- An unknown attempt yields the unavailable branch of the page session. -/
public theorem unknown (read : reader.readPage attempt 0 1 s = .ok .unknown t) :
    reattach reader attempt source s = .ok (.error .unknownAttempt) t ∧
      let cursor : Cursor ByteArray ByteArray := .initial attempt source
      Path ByteArray (.ready cursor) (.unavailable cursor .unknown) := by
  refine ⟨?_, .tail (.single ⟨.pull _ 1 (by decide)⟩) ⟨.unknownAttempt _ _⟩⟩
  unfold reattach Remote.pollFresh
  simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  rw [EIO.bind_of_ok _ read, pure_bind, EIO.pure_eq]; rfl
/-- A reader exception leaves the original cursor eligible for retry. -/
public theorem interrupted {cause : IO.Error} (run : reattach reader attempt source s = .error cause t) :
    reader.readPage attempt 0 1 s = .error cause t ∧
      let cursor : Cursor ByteArray ByteArray := .initial attempt source
      Path ByteArray (.ready cursor) (.retry cursor) := by
  open Hydra.WP Std.WP in
  refine ⟨?_, .tail (.single ⟨.pull _ 1 (by decide)⟩) ⟨.transportFailure _ _⟩⟩
  apply Triple.of_error run; unfold reattach Remote.pollFresh
  simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte]; vcgen; subst_vars; assumption
private theorem transfer {u v : Token} {replacement : Reader} {reply : Answer}
    {result : Except Remote.Error Profiles.Opening}
    (old : reader.readPage attempt 0 1 s = .ok reply t)
    (new : replacement.readPage attempt 0 1 u = .ok reply v)
    (before : ∃ final, reattach reader attempt source s = .ok result final) :
    reattach replacement attempt source u = .ok result v := by
  obtain ⟨_, before⟩ := before
  unfold reattach Remote.pollFresh at before ⊢
  simp only [show (1 == (0 : Nat)) = false from rfl, Bool.false_eq_true, ↓reduceIte, bind_assoc] at before ⊢
  obtain ⟨a, y, r', rest⟩ := EIO.bind_ok before; rw [old] at r'
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj r'; rw [EIO.bind_of_ok _ new]
  cases reply <;> dsimp only at rest ⊢ <;>
    (try (split at rest <;> simp only [*, Bool.false_eq_true, ↓reduceIte])) <;>
    (simp only [pure_bind] at rest ⊢; obtain ⟨hq, _⟩ := EIO.pure_ok rest; rw [hq, EIO.pure_eq])

section History
open Remote.PageHistory
variable {state : Hydra.AuthorityPromotion.State Entry} {opening : Profiles.Opening}
end History

end
end Hydra.Web.Jobsets.Sharded

namespace Hydra.Web.Jobsets.IetsDurableEvaluator
open Lean Hydra.Controller Hydra.Evaluator
open Hydra.Evaluator.Journal (Reader)
/-- The scheduled reader requires the winning authority. For a roster
receipt the journal must be provisioned. An existing single-owner
registration instead requires the exact original name. -/
public theorem observer_available (authority endpoint winner encode) (run : DurableReceipt)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    (observer authority endpoint winner encode reconstructionBytes).available run ↔
      run.binding.producer.shards = none ∧ winner = authority ∧
      (run.binding.producer.authority = some authority ∨
        (run.binding.producer.authority = none ∧ JournalAuthority.valid authority)) ∧
      run.binding.producer.operation.isSome := by
  cases h : run.binding.producer.authority <;> simp [observer, journalResolver, accepts, h, and_assoc]
/-- An opened observer exposes the retained receipt and a journal reader
for the requested endpoint. The result says nothing about remote delivery. -/
public theorem observer_connected {authority endpoint winner encode reconstructionBytes}
    {run : DurableReceipt} {s t : Hydra.WP.World} {attached : DurableEvaluator.Session ByteArray}
    (ok : (observer authority endpoint winner encode reconstructionBytes).connect run s = .ok attached t) :
    ∃ provider route v, ∃ ev : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray,
      EvaluationAdmission.endpointFor authority endpoint reconstructionBytes v = .ok route t ∧
      attached = DurableEvaluator.session run ev ∧ ev.source = run.binding.producer.reportSource ∧
      ev.reader = journal provider route.reader := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok; simp only [observer, journalResolver]
  set_option experimental.vcgen true in vcgen; simp_all [EIO.pure_ok_iff]
  exact ⟨_, _, ⟨_, ‹EvaluationAdmission.endpointFor _ _ _ _ = _›⟩,
    _, ‹DurableEvaluator.session _ _ = attached›.symm, rfl, rfl⟩
end Hydra.Web.Jobsets.IetsDurableEvaluator

namespace Hydra.Web.Jobsets.NativeWorker
open Lean Hydra.Completion Hydra.Controller.WorkerDispatch Hydra.Evaluator Hydra.Agent Hydra.Controller
/-- Retirement eligibility survives logical reconciliation in the sense
that the same grant cannot commit its first decision in any later state of
the same authority. Physical quiescence still needs worker evidence. -/
public theorem retirement_has_no_later_first_commit {before after : Authorized.State}
    (steps : Relation.ReflTransGen Authorized.State.Step before after) (key : Key)
    (assignment : Authorized.Assignment) (outcome : Outcome)
    (eligible : permitsRetirement assignment (before key) = true) :
    (after.resolve key assignment outcome).1 ≠ .committed := by
  cases snapshot : before key with
  | unknown => simp [snapshot, permitsRetirement] at eligible
  | pending current => cases current with | none => simp [snapshot, permitsRetirement] at eligible | some successor =>
    have bound : assignment < successor := by simpa [snapshot, permitsRetirement] using eligible
    simp [Authorized.State.stale_through_steps steps key (by simp [snapshot, Authorized.Entry.assignment] : (before key).assignment = some successor) bound outcome]
  | terminal _ recorded =>
    intro committed; have pending := (Authorized.State.resolve_commits_iff after key assignment outcome).mp committed
    have observed := Authorized.State.decisions_subset_steps steps
      (by change before.history.read key = .terminal recorded
          simp [Authorized.State.history, History.read, snapshot, Authorized.Entry.observe] : (key, recorded) ∈ before.history.decisions)
    change after.history.read key = .terminal recorded at observed
    simp [Authorized.State.history, History.read, pending, Authorized.Entry.observe] at observed
end Hydra.Web.Jobsets.NativeWorker

namespace Hydra.Web.Jobsets.NativeAdmission
open Hydra.Controller
/-- The authorization callback returns a submission result exactly when
the captured work contains this first call and the action yields that
result. This includes the same final I/O state. -/
public theorem authorize_some_iff (work : Array (LiveAdmission.Work UInt64 UInt64 String))
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (submit : BaseIO (PreparedGrant.Result call)) (result : PreparedGrant.Result call) (s t : Hydra.WP.World) :
    authorize work call submit s = .ok (some result) t ↔
      (∃ row ∈ work, row.kind = .realization ∧
        ∃ offer ∈ row.placements, offer.firstCall row.key = call) ∧
      submit s = ⟨result, t⟩ := by
  open Hydra.WP Std.WP in
  unfold authorize; simp [Array.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Array.mem_iff_getElem]
  refine ⟨fun ok => ?_, fun ⟨h, hsub⟩ => ?_⟩
  · apply Triple.of_ok ok; set_option experimental.vcgen true in vcgen <;> simp_all
  · rw [ite_eq_left h, map_eq_pure_bind]
    exact (Hydra.WP.EIO.bind_of_ok _ (Hydra.WP.EIO.lift_BaseIO_eq _ s |>.trans (by rw [hsub]))).trans
      (Hydra.WP.EIO.pure_eq _ _)
end Hydra.Web.Jobsets.NativeAdmission

namespace Hydra.Web.Jobsets.NativeWorker
open Hydra.Controller Hydra.Completion Hydra.Evaluator Hydra.Controller.WorkerDispatch
end Hydra.Web.Jobsets.NativeWorker
