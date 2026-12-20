module

public import HydraQueueSQLiteLaws.NamedEvaluationConsumer.Service
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.History
public import HydraWebGatewayLaws.Jobsets.ScheduledRead
public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
public import HydraFoundationProof.WP
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraWebGatewayLaws.Http.ReadRecovery
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.History
import all HydraWeb.Jobsets.NamedQueue
import all HydraWebGatewayLaws.Jobsets.ScheduledRead
import all HydraAdmission.EvaluationEnrollment.Selection
import all HydraAdmission.RemoteEvaluationWork
import all HydraAdmission.RemoteEvaluationWork.NamedCapacity
import all HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import all HydraEvaluationApi.Journal
import all HydraWeb.Jobsets.Durable

/-! Correlate the historical page and the subsequent evaluator enrollment
lookup with one protected trigger. The two reads can use different serving
cuts. The Start callback remains a separate runtime observation. -/

namespace Hydra.Web.Jobsets.NamedPublication

open Hydra.Controller Hydra.Completion Hydra.Evaluator
open RealizationHandoff (SelectedIntent)
open EvaluationEnrollment ScheduledRead NativeAttribution DurableService
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (registration_iff)
open Hydra.Protocol.JobsetRegistryRead (observe)
open Hydra.WP Std.WP
local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × Raw)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Journal.Attempt → Prop
local notation "Rows" => Array (SelectedIntent × Key)
local notation "Reports" => DurableReceipt → String → UInt64 → Nat → IO Rows

variable {s t : World} {cfg : NamedQueue.Config} {registry : Port} {raw : Raw}
  {store : ReservedStore} {reports : Reports} {run : DurableReceipt}
  {grant : NamedQueue.EvaluationGrant} {selected : Rows}

/-- A successful enrollment lookup cannot silently substitute a later
invocation, even if its producer binding and request are identical. -/
public theorem registered_enrollment {roster : Array GrantOffer} {u : World}
    (hit : registry.lookup (scopeBytes run.scope) run.triggerId.toUTF8 s = .ok (some raw) u)
    (read : NamedQueue.registeredOffers registry cfg run s = .ok roster t) :
    raw.attempt = run.attempt ∧ NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster ∧ t = u := by
  unfold NamedQueue.registeredOffers at read
  obtain ⟨_, _, lookup, read⟩ := EIO.bind_ok read
  cases hit.symm.trans lookup
  obtain ⟨_, _, parsed, read⟩ := EIO.bind_ok read
  obtain ⟨_, _, launch, read⟩ := EIO.bind_ok read
  split at read
  · rename_i matchRow
    simp only [Bool.and_eq_true] at matchRow
    have exactAttempt (x y : Journal.Attempt) (h : (x == y) = true) : x = y := by
      cases x
      cases y
      change (_ == _ && _ == _) = true at h
      simpa using h
    refine ⟨exactAttempt _ _ matchRow.1.1, ?_⟩
    have done := IO.ofExcept_ok read
    obtain ⟨json, rfl⟩ := IO.ofExcept_ok parsed
    obtain ⟨_, rfl⟩ := IO.ofExcept_ok launch
    unfold NamedQueue.decodeOffers
    rw [json]
    exact ⟨done.1, done.2.symm⟩
  · exfalso
    apply Triple.of_ok read
    set_option experimental.vcgen true in vcgen

/-- The original roster, its ordered grant scan and the report read that
immediately followed it. No choice of a latest run is involved. -/
public def Assigned (cfg : NamedQueue.Config) (store : ReservedStore) (reports : Reports)
    (run : DurableReceipt) (raw : Raw) (grant : NamedQueue.EvaluationGrant)
    (selected : Rows) (s t : World) : Prop :=
  ∃ roster answers u, NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster ∧
    Scan store (attemptKey run) roster.toList s answers u ∧
    selectGrant answers = .ok (some (grant.authority, grant.operation, grant.assignment)) ∧
    reports run grant.authority grant.operation grant.assignment u = .ok selected t

private theorem assigned {u : World}
    (hit : registry.lookup (scopeBytes run.scope) run.triggerId.toUTF8 s = .ok (some raw) u)
    (ok : NamedQueue.readAssignment registry cfg store reports run s = .ok (some (grant, selected)) t) :
    Assigned cfg store reports run raw grant selected u t := by
  unfold NamedQueue.readAssignment at ok
  obtain ⟨choice, v, winner, rest⟩ := EIO.bind_ok ok
  rcases choice with _ | ⟨authority, operation, assignment⟩
  · cases (EIO.pure_ok rest).1
  obtain ⟨_, _, rows, done⟩ := EIO.bind_ok rest
  obtain ⟨hEq, rfl⟩ := EIO.pure_ok done
  cases hEq
  have first := winner
  unfold NamedQueue.winner at first
  obtain ⟨roster, _, enrolled, _⟩ := EIO.bind_ok first
  obtain ⟨_, decode, rfl⟩ := registered_enrollment hit enrolled
  obtain ⟨answers, scan, picked⟩ := (winner_iff enrolled).mp winner
  exact ⟨roster, answers, v, decode, scan, picked, rows⟩

/-- Pair an accepted trigger with the page and assignment recovered from
the later GET. Each read has its own serving view and IO states. Either
view may already contain newer registrations. -/
public theorem protected_assignment {front : Hydra.Jobset.Service} {initial replacement : DurableService}
    {wake} {old current : Port} {p n token : String} {force replayed : Bool} {id : Nat}
    {issued : Issued} {before : Log} {pageView lookupView : View} {page : Array DurableReceipt}
    {a b u v w : World} {gateway : NamedQueue.Gateway}
    (start : @Hydra.Jobset.Service.trigger front = initial.trigger wake)
    (uses : initial.Uses old)
    (triggered : Hydra.Web.Http.dispatch front (.trigger p n force (some token)) s =
      .ok (.observed (.registered id replayed)) t)
    (covered : Protects before initial old p n token force replayed s)
    (pages : Serves issued before (scopeBytes (p, n)) pageView)
    (opened : replacement.Uses current)
    (served : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 a =
      .ok (observe pageView (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) b)
    (read : replacement.inventoryPage (p, n) (id - 1).toUInt64 1 a = .ok page b)
    (first : page[0]? = some run)
    (lookups : Serves issued before (scopeBytes (p, n)) lookupView)
    (lookup : registry.lookup (scopeBytes (p, n)) token.toUTF8 u =
      .ok (observe lookupView (.lookup (scopeBytes (p, n)) token.toUTF8)) v)
    (installed : gateway.evaluation = NamedQueue.readAssignment registry cfg store reports)
    (chosen : gateway.evaluation run u = .ok (some (grant, selected)) w) :
    ∃ raw x, initial.Recorded old (p, n) token force replayed raw s x ∧
      run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = force ∧
      Decodes (p, n) token raw run ∧ (wake run x).state = t ∧
      raw.attempt.invocation.toNat = id ∧ page = #[run] ∧
      registry.lookup (scopeBytes (p, n)) token.toUTF8 u = .ok (some raw) v ∧
      Assigned cfg store reports run raw grant selected v w := by
  obtain ⟨valid, submit⟩ := registration_iff.mp triggered
  rw [start] at submit
  obtain ⟨receipt, x, accepted, number, woke⟩ := (registered_iff valid).mp submit
  obtain ⟨raw, saved, decoded⟩ := register_recorded uses accepted
  have protectedRow := covered _ _ saved
  have hit := protected_page pages protectedRow
  rw [← decoded.attempt, number] at hit
  rw [hit] at served
  cases read.symm.trans (NativeAttribution.singleton opened decoded served)
  simp only [Array.getElem?_singleton] at first
  cases first
  obtain ⟨scope, key, force⟩ := receipt.property
  rw [Hydra.Web.Http.ReadRecovery.lookup_saved lookups protectedRow] at lookup
  rw [installed] at chosen
  refine ⟨raw, x, saved, scope, key, force, decoded, woke, by rw [← decoded.attempt, number], rfl, lookup,
    assigned ?_ chosen⟩
  · rwa [scope, key]

open RemoteEvaluationWork

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String

private theorem reflected {key : Key} {op : UInt64} {request : GrantRecovery.Request UInt64 String}
    {n : Nat} {cut : Ledger}
    (faithful : Faithful store key (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (hit : store.lookupGrantReceipt key op request s = .ok (some (.recorded (.granted n))) t) :
    cut.records (key, op) = some ⟨request, .granted n⟩ := by
  obtain ⟨ledger, steps, observed⟩ := faithful _ _ _ _ _ hit
  exact EvaluationEnrollment.recorded
    (GrantRecovery.State.lookupGrantReceipt_survives_steps steps key op request observed)

private theorem step {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x with
  | error => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem source {α β : Type} {xs : Array α} {ys : Array β} {v : β}
    {f : α → Except String β} (ok : xs.mapM f = .ok ys) (mem : v ∈ ys.toList) :
    ∃ x, f x = .ok v := by
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp] at ok
  obtain ⟨values, done, ret⟩ := step ok
  cases ret
  rw [List.toList_toArray] at mem
  clear ok
  generalize xs.toList = l at done
  induction l generalizing values with
  | nil => rw [List.mapM_nil] at done; cases done; cases mem
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨y, first, rest⟩ := step done
    obtain ⟨_, tail, final⟩ := step rest
    cases final
    rcases List.mem_cons.mp mem with rfl | prior
    · exact ⟨x, first⟩
    · exact ih _ prior tail

private theorem label {request : GrantRecovery.Request UInt64 String}
    {roster : Array GrantOffer} {work : Descriptor}
    (decode : NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster)
    (offered : (grant.authority, grant.operation, request) ∈ roster.toList)
    (valid : NamedCapacity.interpret request.descriptor = .ok work) :
    work.authority = grant.authority ∧ request.expected = none := by
  unfold NamedQueue.decodeOffers at decode
  obtain ⟨_, _, h⟩ := step decode
  unfold NamedQueue.offers at h
  obtain ⟨_, _, h⟩ := step h
  split at h <;> try cases h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, h⟩ := source h offered
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  obtain ⟨_, _, h⟩ := step h
  unfold grantOffer at h
  obtain ⟨w, parsed, h⟩ := step h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨same, _, rfl⟩ := h
  cases valid.symm.trans parsed
  exact ⟨same, rfl⟩

private structure RecordedWitness (cfg : NamedQueue.Config) (raw : Raw) (run : DurableReceipt)
    (grant : NamedQueue.EvaluationGrant) (cut : Ledger) where
  roster : Array GrantOffer
  request : GrantRecovery.Request UInt64 String
  decode : NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster
  offered : (grant.authority, grant.operation, request) ∈ roster.toList
  stored : cut.records (attemptKey run, grant.operation) = some ⟨request, .granted grant.assignment⟩

private theorem Assigned.recorded {cut : Ledger}
    (chosen : Assigned cfg store reports run raw grant selected s t)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut)) :
    Nonempty (RecordedWitness cfg raw run grant cut) := by
  obtain ⟨roster, answers, _, decode, scan, picked, _⟩ := chosen
  obtain ⟨_, _, split, _, _⟩ := (selectGrant_some ..).mp picked
  have member : (grant.authority, grant.operation, some (.recorded (.granted grant.assignment))) ∈ answers :=
    by rw [split]; simp
  obtain ⟨candidate, offered, _, _, hit⟩ := ScheduledRead.Scan.positive scan member
  have stored := reflected historical hit
  exact ⟨⟨roster, candidate, decode, offered, stored⟩⟩

private structure BeginWitness {e : Type} {id : JournalAuthority.Id}
    (cfg : NamedQueue.Config) (raw : Raw) (run : DurableReceipt)
    (grant : NamedQueue.EvaluationGrant) (route : Protected e id)
    (writer : ResourceReservation.Store) (request : GrantRecovery.Request UInt64 String)
    (cut : Ledger) (a b : World) (result : Except e Profiles.Admission) where
  roster : Array GrantOffer
  work : Descriptor
  answer : Except e (JournalAuthority.Receipt id Profiles.Admission)
  decode : NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster
  offered : (grant.authority, grant.operation, request) ∈ roster.toList
  stored : cut.records (attemptKey run, grant.operation) = some ⟨request, .granted grant.assignment⟩
  interpreted : NamedCapacity.interpret request.descriptor = .ok work
  sent : NamedCapacity.Sent writer route ⟨attemptKey run, grant.operation, request⟩ work grant.assignment answer a b
  response : answer.map JournalAuthority.Receipt.value = result
  authority : grant.authority = id.val
  predecessor : request.expected = none
  start : ∀ token, run.binding.producer.operation = some token →
    Compatible run.attempt run.binding.producer.profile run.binding.producer.journalSource token
      (grant.authority, grant.operation, request) →
    work.source = run.binding.producer.reportSource ∧
    ∃ u, route.start ⟨run.attempt, run.binding.producer.profile⟩
      run.binding.producer.journalSource token u = .ok answer b

private theorem assigned_begin {e : Type} {id : JournalAuthority.Id}
    {route : Protected e id} {writer : ResourceReservation.Store}
    {request : GrantRecovery.Request UInt64 String} {cut : Ledger}
    {a b : World} {result : Except e Profiles.Admission}
    (chosen : Assigned cfg store reports run raw grant selected s t)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (original : Faithful writer.authority (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (began : NamedCapacity.begin writer (.bound route)
      ⟨attemptKey run, grant.operation, request⟩ a = .ok (result.mapError Error.start) b) :
    Nonempty (BeginWitness cfg raw run grant route writer request cut a b result) := by
  obtain ⟨rec⟩ := chosen.recorded historical
  cases decoded : NamedCapacity.interpret request.descriptor with
  | error msg =>
    unfold NamedCapacity.begin RemoteEvaluationWork.beginUsing at began
    rw [ExceptT.run_bind] at began
    obtain ⟨_, _, hchk, rest⟩ := EIO.bind_ok began
    unfold RemoteEvaluationWork.checkedUsing at hchk
    simp only [decoded] at hchk
    rw [ExceptT.run_bind] at hchk
    obtain ⟨_, _, hdesc, hrest⟩ := EIO.bind_ok hchk
    change (pure (Except.error (Error.invalidDescriptor msg)) : IO _) a = _ at hdesc
    obtain ⟨hd, rfl⟩ := EIO.pure_ok hdesc
    cases hd
    obtain ⟨hchkEq, rfl⟩ := EIO.pure_ok hrest
    cases hchkEq
    obtain ⟨hfin, _⟩ := EIO.pure_ok rest
    cases result <;> cases hfin
  | ok work =>
    obtain ⟨n, answer, sent, response⟩ := NamedCapacity.begin_sent (call := ⟨attemptKey run,
      grant.operation, request⟩) decoded began
    have emitted := sent
    obtain ⟨authority, _, _, u, checked, _, invoked⟩ := emitted
    have issued := reflected original checked
    have eq := Option.some.inj (rec.stored.symm.trans issued)
    injection eq with hreq hreceipt
    injection hreceipt with hn
    subst hn
    have hoffered := rec.offered
    have hstored := rec.stored
    rw [hreq] at hoffered hstored
    obtain ⟨name, predecessor⟩ := label rec.decode hoffered decoded
    refine ⟨⟨rec.roster, work, answer, rec.decode, hoffered, hstored, decoded, sent, response,
      name.symm.trans authority, predecessor, ?_⟩⟩
    rintro token operation ⟨_, _, built, made, matched⟩
    cases decoded.symm.trans matched
    obtain ⟨attempt, _, profile, bytes, op, sourceEq, _⟩ := created made
    rw [attempt, profile, bytes, op] at invoked
    exact ⟨by rw [ProducerBinding.reportSource, operation]; exact sourceEq, u, invoked⟩

/-- Compare separate observations of the same grant operation. Neither the
charged request nor the assignment is assumed equal. The two positive
lookups must be faithful to states that extend to one common grant cut.
The final specialization requires the selected charge to decode the
registered inputs. The result can be admission, replay or Start failure. -/
public theorem Assigned.begin {e : Type} {id : JournalAuthority.Id}
    {route : Protected e id} {writer : ResourceReservation.Store}
    {request : GrantRecovery.Request UInt64 String} {cut : Ledger}
    {a b : World} {result : Except e Profiles.Admission}
    (chosen : Assigned cfg store reports run raw grant selected s t)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (original : Faithful writer.authority (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (began : NamedCapacity.begin writer (.bound route)
      ⟨attemptKey run, grant.operation, request⟩ a = .ok (result.mapError Error.start) b) :
    ∃ roster work answer,
      NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster ∧
      (grant.authority, grant.operation, request) ∈ roster.toList ∧
      cut.records (attemptKey run, grant.operation) = some ⟨request, .granted grant.assignment⟩ ∧
      NamedCapacity.interpret request.descriptor = .ok work ∧
      NamedCapacity.Sent writer route ⟨attemptKey run, grant.operation, request⟩ work grant.assignment answer a b ∧
      answer.map JournalAuthority.Receipt.value = result ∧
      grant.authority = id.val ∧ request.expected = none ∧
      ∀ token, run.binding.producer.operation = some token →
        Compatible run.attempt run.binding.producer.profile run.binding.producer.journalSource token
          (grant.authority, grant.operation, request) →
        work.source = run.binding.producer.reportSource ∧
        ∃ u, route.start ⟨run.attempt, run.binding.producer.profile⟩
          run.binding.producer.journalSource token u = .ok answer b := by
  obtain ⟨w⟩ := assigned_begin chosen historical original began
  exact ⟨w.roster, w.work, w.answer, w.decode, w.offered, w.stored, w.interpreted, w.sent,
    w.response, w.authority, w.predecessor, w.start⟩

open NamedEvaluationConsumer

/-- A sealed protected inspection itself supplies an assignment. The lookup
must return the original registration, even if another run is now latest. -/
public theorem sealed_assignment {routes : Array RemoteEvaluator} {budget : Nat}
    {session : DurableEvaluator.Session ByteArray} {marker : Journal.Terminal EvaluationOutcome}
    {u : World}
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid grant.authority)
    (hit : registry.lookup (scopeBytes run.scope) run.triggerId.toUTF8 s = .ok (some raw) u)
    (ok : RemoteEvaluator.inspect routes (NamedQueue.readAssignment registry cfg store reports) run budget s =
      .ok (some (grant, selected, .ok (session, .ok (.sealed marker)))) t) :
    ∃ w, Assigned cfg store reports run raw grant selected u w ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes grant.authority run marker w t budget := by
  have inspected := ok
  unfold RemoteEvaluator.inspect NamedQueue.readAssignment at inspected
  obtain ⟨_, _, choice, _⟩ := EIO.bind_ok inspected
  obtain ⟨_, _, picked, _⟩ := EIO.bind_ok choice
  unfold NamedQueue.winner at picked
  obtain ⟨roster, _, enrolled, _⟩ := EIO.bind_ok picked
  obtain ⟨_, decode, rfl⟩ := registered_enrollment hit enrolled
  obtain ⟨answers, v, w, scan, winner, rows, rest⟩ := ScheduledRead.protected_sealed eligible enrolled ok
  exact ⟨w, ⟨roster, answers, v, decode, scan, winner, rows⟩, rest⟩

/-- Match a held row to the gateway by key and numeric grant operation.
The grant histories must extend to a common cut. Equality of the request,
assignment and protected journal follows from that comparison. The queue
opportunity includes open settlement and a fresh dispatch check. -/
public theorem Assigned.issued {e : Type} {id : JournalAuthority.Id} {x : Target e id}
    {exe table} {writer : ResourceReservation.Store} {history receipts dispatch cut : Ledger}
    {a : World} {scope : Scope} {trigger : String} {token : ByteArray}
    (decoded : Decodes scope trigger raw run)
    (chosen : Assigned cfg store reports run raw grant selected s t)
    (operation : run.binding.producer.operation = some token)
    (compatible : ∀ roster, NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster →
      ∀ row ∈ roster.toList, Compatible run.attempt run.binding.producer.profile
        run.binding.producer.journalSource token row)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut))
    (later : Relation.ReflTransGen GrantRecovery.State.Step history cut)
    (record : history.records (x.grant.call.key, x.grant.call.operation) =
      some ⟨x.grant.call.request, .granted x.grant.assignment⟩)
    (key : x.grant.call.key = attemptKey run)
    (op : x.grant.call.operation = grant.operation)
    (ready : x.Opportunity exe writer table history receipts dispatch a) :
    x.Issued exe writer table a ∧
    cut.records (attemptKey run, grant.operation) =
      some ⟨x.grant.call.request, .granted grant.assignment⟩ ∧
    x.grant.assignment = grant.assignment ∧ grant.authority = id.val ∧
    x.work.attempt = raw.attempt ∧ x.work.operation = token ∧
    x.work.source = run.binding.producer.reportSource ∧
    ∃ u v answer, x.remote.start ⟨raw.attempt, run.binding.producer.profile⟩
      run.binding.producer.journalSource token u = .ok answer v ∧
      task exe writer table x.grant a = finish (answer.map JournalAuthority.Receipt.value) v := by
  have issued := ready.issued record
  have held := GrantRecovery.State.records_survive_steps later record
  rw [key, op] at held
  obtain ⟨rec⟩ := chosen.recorded historical
  have eq := (Option.some.inj (rec.stored.symm.trans held))
  injection eq with same assigned
  injection assigned with number
  have hreq := rec.offered
  rw [same] at hreq
  obtain ⟨_, _, work, made, interpreted⟩ := compatible rec.roster rec.decode _ hreq
  have h : work = x.work := Except.ok.inj (interpreted.symm.trans x.decoded)
  subst work
  obtain ⟨attempt, authority, profile, bytes, original, source, _⟩ := created made
  have routed := attempt.trans decoded.attempt
  refine ⟨issued, by rw [← same]; exact rec.stored, number.symm, authority.symm.trans x.authority,
    routed, original, by rw [ProducerBinding.reportSource, operation]; exact source, ?_⟩
  obtain ⟨_, _, _, v, answer, _, _, sent, _, _, _, done⟩ := issued
  obtain ⟨_, _, _, u, _, _, start⟩ := sent
  rw [routed, profile, bytes, original] at start
  exact ⟨u, v, answer, start, done⟩

open Hydra.Protocol.JobsetRegistration

local notation "Command" => Hydra.Protocol.JobsetRegistration.Service.Command
  (ByteArray × ByteArray) ByteArray ByteArray
local notation "Response" => JobsetRunRegistry.Registration ByteArray ByteArray
local notation "Event" => Hydra.ConcurrentGrants.Invocation Command Response

/-- Recover a scheduled registration whose first caller need not have
observed any receipt. The protected command position supplies acceptance,
never the error itself. Later rows at other addresses cannot supply the
recovered invocation, even to a separately opened enrollment reader. -/
public theorem protected_unanswered {replacement : DurableService}
    {scope : Scope} {trigger : String} {force : Bool} {candidate : ByteArray}
    {a : JobsetRunRegistry.Allocation} {prior view : List Command}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat}
    (valid : ¬ trigger.trimAscii.isEmpty = true)
    (accepted : (AllocationHistory.register a (AllocationHistory.recover a prior)
      (⟨⟨(scopeBytes scope, trigger.toUTF8), forceBytes force⟩, candidate⟩ : Command)).1 = .accepted raw)
    (protectedCalls : prior ++ [⟨⟨(scopeBytes scope, trigger.toUTF8), forceBytes force⟩, candidate⟩]
      <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view)
    (opened : replacement.Uses registry)
    (lookup : registry.lookup (scopeBytes scope) trigger.toUTF8 s =
      .ok ((AllocationHistory.recover a view).history (scopeBytes scope, trigger.toUTF8)) t)
    (decoded : Decodes scope trigger raw run) :
    replacement.register scope trigger force s = .ok (.accepted run true) t ∧
      run.attempt = raw.attempt ∧ raw.binding = candidate ∧
      ∀ address row, address ≠ (scopeBytes scope, trigger.toUTF8) →
        (AllocationHistory.recover a view).history address = some row →
        row.attempt.invocation ≠ run.attempt.invocation ∧
        ∀ (reader : Port) (cfg : NamedQueue.Config) (x y z : World) (roster : Array GrantOffer),
          reader.lookup (scopeBytes run.scope) run.triggerId.toUTF8 x = .ok (some row) y →
          NamedQueue.registeredOffers reader cfg run x ≠ .ok roster z := by
  have kept := protectedCalls.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
  have agrees := AllocationHistory.after_register (a := a) kept
  rw [accepted] at agrees
  obtain ⟨saved, request, binding⟩ := agrees
  rw [saved] at lookup
  refine ⟨register_retained valid (retained_of_lookup opened lookup (congrArg ByteArray.data request) decoded),
    decoded.attempt, binding, ?_⟩
  intro address row changed later
  have different : row.attempt.invocation ≠ run.attempt.invocation := by
    intro eq
    obtain ⟨_, _, pin⟩ := a.exists_reserve
    rw [decoded.attempt] at eq
    exact changed (AllocationHistory.same_invocation pin pin (fun _ => .inl (List.prefix_refl _))
      later saved eq).2.1
  refine ⟨different, ?_⟩
  intro reader cfg x y z roster hit read
  exact different (congrArg Journal.Attempt.invocation (registered_enrollment hit read).1)

/-- Compare a successful first registration with the actual Ensure occurrence
after its empty lookup. A racing caller may already see a replay. Retaining
that order across promotion suffices to replay the full receipt directly
on the replacement, even if it has a different resolver. -/
public theorem protected_first {initial replacement : DurableService} {old : Port}
    {scope : Scope} {trigger : String} {force replayed : Bool}
    {a : JobsetRunRegistry.Allocation} {calls : List Event} {log view : List Command}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {x y z : World}
    (valid : ¬ trigger.trimAscii.isEmpty = true)
    (uses : initial.Uses old)
    (miss : old.lookup (scopeBytes scope) trigger.toUTF8 s = .ok none z)
    (first : initial.register scope trigger force s = .ok (.accepted run replayed) t)
    (compared : ∀ candidate u reply, initial.Candidate scope candidate z u →
      old.ensure (scopeBytes scope) trigger.toUTF8 (forceBytes force) candidate u = .ok reply t →
      ∃ i ∈ calls, i.call = ⟨⟨(scopeBytes scope, trigger.toUTF8), forceBytes force⟩, candidate⟩ ∧
        ∃ n, i.reply = some (n, reply))
    (explained : Hydra.InvocationHistory.Explains (AllocationHistory.register a)
      (AllocationHistory.empty a) calls log)
    (protectedCalls : log <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view)
    (opened : replacement.Uses registry)
    (lookup : registry.lookup (scopeBytes scope) trigger.toUTF8 x =
      .ok ((AllocationHistory.recover a view).history (scopeBytes scope, trigger.toUTF8)) y) :
    ∃ raw, Decodes scope trigger raw run ∧ run.scope = scope ∧ run.triggerId = trigger ∧
      (AllocationHistory.recover a log).history (scopeBytes scope, trigger.toUTF8) = some raw ∧
      (∃ i ∈ calls, i.call = ⟨⟨(scopeBytes scope, trigger.toUTF8), raw.request⟩, raw.binding⟩) ∧
      registry.lookup (scopeBytes scope) trigger.toUTF8 x = .ok (some raw) y ∧
      replacement.register scope trigger force x = .ok (.accepted run true) y := by
  obtain ⟨raw, ⟨request, recorded⟩, decoded⟩ := register_recorded uses first
  rcases recorded with ⟨hit, _⟩ | ⟨_, _, candidate, missing, built, ensured, _⟩
  · cases miss.symm.trans hit
  cases miss.symm.trans missing
  obtain ⟨i, mem, call, _, reply⟩ := compared _ _ _ built ensured
  have stored := (AllocationHistory.returned_run (run := raw) explained mem reply
    (by cases replayed <;> simp)).1
  rw [call] at stored
  have retained := (AllocationHistory.protected_retry stored protectedCalls steps served candidate).1
  rw [retained] at lookup
  have address : run.scope = scope ∧ run.triggerId = trigger := by
    have observed := decoded.2 y
    unfold receipt at observed
    obtain ⟨_, _, _, rest⟩ := EIO.bind_ok observed
    obtain ⟨_, _, _, done⟩ := EIO.bind_ok rest
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok done
    cases hEq
    exact ⟨rfl, rfl⟩
  refine ⟨raw, decoded, address.1, address.2, stored, AllocationHistory.originating_call explained stored, lookup,
    register_retained valid ?_⟩
  cases opened
  exact ⟨raw, y, lookup, request, decoded.2 y⟩

/-- One sealed inspection fixes the request and selected journal for every
typed Begin on this attempt and grant operation that compares to the same
ledger history. Different callers may supply different routes and see
different replies. A Start error does not imply an unused attempt. -/
public theorem sealed_starts {routes : Array RemoteEvaluator} {budget : Nat}
    {session : DurableEvaluator.Session ByteArray} {marker : Journal.Terminal EvaluationOutcome}
    {scope : Scope} {trigger : String} {token : ByteArray} {cut : Ledger} {u : World}
    (decoded : Decodes scope trigger raw run)
    (operation : run.binding.producer.operation = some token)
    (compatible : ∀ roster, NamedQueue.decodeOffers cfg raw.binding run.attempt = .ok roster →
      ∀ row ∈ roster.toList, Compatible run.attempt run.binding.producer.profile
        run.binding.producer.journalSource token row)
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid grant.authority)
    (hit : registry.lookup (scopeBytes run.scope) run.triggerId.toUTF8 s = .ok (some raw) u)
    (ok : RemoteEvaluator.inspect routes (NamedQueue.readAssignment registry cfg store reports) run budget s =
      .ok (some (grant, selected, .ok (session, .ok (.sealed marker)))) t)
    (historical : Faithful store (attemptKey run)
      (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut)) :
    ∃ w request, Served session routes grant.authority run marker w t budget ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      cut.records (attemptKey run, grant.operation) = some ⟨request, .granted grant.assignment⟩ ∧
      ∀ {e : Type} {id : JournalAuthority.Id} (route : Protected e id)
        (writer : ResourceReservation.Store) proposed (a b : World) (result : Except e Profiles.Admission),
        Faithful writer.authority (attemptKey run)
          (fun state => Relation.ReflTransGen GrantRecovery.State.Step state cut) →
        NamedCapacity.begin writer (.bound route) ⟨attemptKey run, grant.operation, proposed⟩ a =
          .ok (result.mapError Error.start) b →
        proposed = request ∧ grant.authority = id.val ∧
        ∃ v answer, route.start ⟨raw.attempt, run.binding.producer.profile⟩
          run.binding.producer.journalSource token v = .ok answer b ∧
          answer.map JournalAuthority.Receipt.value = result := by
  obtain ⟨w, chosen, receipt, source, served⟩ := sealed_assignment eligible hit ok
  obtain ⟨rec⟩ := chosen.recorded historical
  refine ⟨w, rec.request, served, receipt, source, rec.stored, ?_⟩
  intro e id route writer proposed a b result faithful began
  obtain ⟨bw⟩ := assigned_begin chosen historical faithful began
  obtain ⟨_, v, sent⟩ := bw.start token operation (compatible bw.roster bw.decode _ bw.offered)
  rw [decoded.attempt] at sent
  have eq := Option.some.inj (bw.stored.symm.trans rec.stored)
  injection eq with same
  exact ⟨same, bw.authority, v, bw.answer, sent, bw.response⟩

end Hydra.Web.Jobsets.NamedPublication
