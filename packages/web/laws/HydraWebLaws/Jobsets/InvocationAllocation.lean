import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
import HydraAdmission.EvaluationEnrollment.Selection
import Batteries.Tactic.OpenPrivate
import HydraWeb.Jobsets.EvaluationAdmission
import HydraFoundation.EST
import HydraWebLaws.Jobsets.ShardAllocation
import HydraWebLaws.Jobsets.GatewayObservation
import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory

/-! Attribution at the direct evaluator admission boundary. A successful
construction chooses a grant request. The store's response, the worker's
Start and the continuity of each writer require separate observations. -/

namespace Hydra.Web.Jobsets.EvaluationAdmission

open Hydra.Controller.JobsetRunRegistry
open Hydra.Controller.RemoteEvaluationWork (GrantCall Descriptor)
open Hydra.Protocol.JobsetRegistration
open Hydra.Protocol.JobsetRegistration.AllocationHistory
open DurableService
open private Producer.call from HydraWeb.Jobsets.EvaluationAdmission
open private receipt from HydraWeb.Jobsets.Durable

local notation "Command" => Service.Command (ByteArray × ByteArray) ByteArray ByteArray
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The request shared by opening a journal and checking an existing grant. -/
def Producer.grant (p : Producer) : GrantCall := Producer.call p

/-- Construction must match the stored authority and use the exact retained
attempt, profile binding and operation. A replacement transport can change. -/
theorem forRun_exact {pool : Pool} {authority endpoint run budget} {p : Producer} {s t : Token}
    (prepared : pool.forRun authority endpoint run budget s = .ok p t) :
    run.binding.producer.authority = some authority ∧
    ∃ operation descriptor,
      run.binding.producer.operation = some operation ∧
      Descriptor.create run.attempt authority run.binding.producer.profile
        run.binding.producer.journalSource operation = .ok descriptor ∧
      p.grant = ⟨⟨run.attempt.invocation, run.attempt.number⟩, 0, ⟨0, none, descriptor.encode⟩⟩ := by
  simp only [Pool.forRun] at prepared
  split at prepared
  · rename_i matched
    refine ⟨by simpa using matched, ?_⟩
    cases op : run.binding.producer.operation with
    | none => rw [op] at prepared; cases prepared
    | some operation =>
      rw [op] at prepared
      simp only [Pool.producer] at prepared
      split at prepared
      · obtain ⟨descriptor, _, made, next⟩ := Hydra.EST.bind_ok.mp prepared
        obtain ⟨_, _, _, done⟩ := Hydra.EST.bind_ok.mp next
        cases done
        refine ⟨operation, descriptor, rfl, ?_, rfl⟩
        cases result : Descriptor.create run.attempt authority run.binding.producer.profile
            run.binding.producer.journalSource operation with
        | error => rw [result] at made; cases made
        | ok => rw [result] at made; cases made; rfl
      · cases prepared
  · cases prepared

private theorem same_request {left right : DurableReceipt}
    {pool pool' : Pool} {authority authority' endpoint endpoint' budget budget'}
    {p q : Producer} {s t u v : Token}
    (prepared : pool.forRun authority endpoint left budget s = .ok p t)
    (prepared' : pool'.forRun authority' endpoint' right budget' u = .ok q v)
    (binding : left.binding = right.binding) (attempt : left.attempt = right.attempt) :
    authority = authority' ∧ p.grant = q.grant := by
  obtain ⟨auth, op, d, operation, made, grant⟩ := forRun_exact prepared
  obtain ⟨auth', op', d', operation', made', grant'⟩ := forRun_exact prepared'
  rw [binding] at auth operation
  obtain rfl := Option.some.inj (auth.symm.trans auth')
  obtain rfl := Option.some.inj (operation.symm.trans operation')
  rw [attempt, binding] at made
  obtain rfl := Except.ok.inj (made.symm.trans made')
  exact ⟨rfl, by rw [grant, grant', attempt]⟩

private theorem same_binding {run scope token left scope' token' right}
    (first : Decodes scope token run left) (second : Decodes scope' token' run right) (s : Token) :
    left.binding = right.binding := by
  have a := first.2 s
  have b := second.2 s
  unfold receipt at a b
  obtain ⟨request, _, submitted, after⟩ := Hydra.EST.bind_ok.mp a
  obtain ⟨binding, _, decoded, done⟩ := Hydra.EST.bind_ok.mp after
  erw [Hydra.EST.bind_of_ok _ submitted, Hydra.EST.bind_of_ok _ decoded] at b
  cases done
  cases b
  rfl

/-- In a common range plan with one history per owner, equal admission
keys identify the original scoped registration and grant parameters, even
across a change of pool handle or endpoint. This identifies the encoded
scope. It does not assert that two stores share a grant history. -/
theorem same_grant
    {a b : Allocation} {history later : List Command} {owner other : String}
    {ranges : Array InvocationRange} {scope scope' : Scope} {token token' : String}
    {run run' : Run ByteArray ByteArray} {left right : DurableReceipt}
    {pool pool' : Pool} {authority authority' endpoint endpoint' budget budget'}
    {p q : Producer} {s t u v : Token}
    (reserved : Allocation.reserve owner ranges = .ok a)
    (reserved' : Allocation.reserve other ranges = .ok b)
    (lineage : owner = other → history <+: later ∨ later <+: history)
    (one : (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (two : (recover b later).history (scopeBytes scope', token'.toUTF8) = some run')
    (decoded : Decodes scope token run left)
    (decoded' : Decodes scope' token' run' right)
    (prepared : pool.forRun authority endpoint left budget s = .ok p t)
    (prepared' : pool'.forRun authority' endpoint' right budget' u = .ok q v)
    (equal : p.grant.key = q.grant.key) :
    owner = other ∧ scopeBytes scope = scopeBytes scope' ∧ token = token' ∧ run = run' ∧
      left.binding = right.binding ∧ authority = authority' ∧ p.grant = q.grant := by
  obtain ⟨_, _, _, _, _, grant⟩ := forRun_exact prepared
  obtain ⟨_, _, _, _, _, grant'⟩ := forRun_exact prepared'
  have invocation : run.attempt.invocation = run'.attempt.invocation := by
    rw [← decoded.attempt, ← decoded'.attempt]
    rw [grant, grant'] at equal
    exact congrArg (·.request) equal
  obtain ⟨same, address, rfl⟩ := same_invocation reserved reserved' lineage one two invocation
  obtain ⟨scopes, tokens⟩ := Prod.mk.inj address
  have matching : token = token' := by
    cases token
    cases token'
    cases tokens
    rfl
  have binding := same_binding decoded decoded' s
  have attempt := decoded.attempt.trans decoded'.attempt.symm
  exact ⟨same, scopes, matching, rfl, binding, same_request prepared prepared' binding attempt⟩

/-- A protected registration and a faithful lookup recover the original
receipt. Preparing that receipt again yields the same grant request,
without assuming equal keys or assuming either grant was issued. -/
theorem recover_request
    {a : Allocation} {history : List Command} {scope : Scope} {token : String}
    {receipt : DurableReceipt} {pool : Pool} {authority endpoint budget} {p : Producer} {i j : Token}
    {service replacement : DurableService} {registry next : Registry ByteArray ByteArray ByteArray ByteArray}
    {s t u v : Token} {force replayed : Bool}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {view : List Command}
    (valid : ¬ token.trimAscii.isEmpty = true)
    (uses : service.Uses registry)
    (accepted : service.register scope token force s = .ok (.accepted receipt replayed) t)
    (stored : ∀ run, Recorded service registry scope token force replayed run s t →
      (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (protectedCalls : history <+: before.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step before after)
    (served : after.CanServe epoch view)
    (attached : replacement.Uses next)
    (lookup : next.lookup (scopeBytes scope) token.toUTF8 u =
      .ok ((recover a view).history (scopeBytes scope, token.toUTF8)) v)
    (prepared : pool.forRun authority endpoint receipt budget i = .ok p j) :
    replacement.register scope token force u = .ok (.accepted receipt true) v ∧
    ∀ (other : Pool) authority' endpoint' budget' (q : Producer) k l,
      other.forRun authority' endpoint' receipt budget' k = .ok q l →
      authority = authority' ∧ p.grant = q.grant := by
  refine ⟨Sharded.recover_registration valid uses accepted stored protectedCalls steps served attached lookup, ?_⟩
  exact fun _ _ _ _ _ _ _ retry => same_request prepared retry rfl rfl

open Hydra.Evaluator
open Hydra.Controller.RemoteEvaluationWork (Protected)
open private Producer.endpoint Producer.store Pool.store from HydraWeb.Jobsets.EvaluationAdmission

/-- Opening a direct evaluator journal, including terminal replay, passes
through the exact pool reservation and a recorded successful grant. -/
theorem journal_grant {p : Producer} {s t : Token} {result}
    (opened : p.openJournal s = .ok result t) :
    ∃ assignment u v, (Producer.store p).reserve p.grant.key s = .ok () u ∧
      (Producer.store p).grant p.grant.key p.grant.operation p.grant.request u =
        .ok (.grant (.recorded (.granted assignment))) v := by
  unfold Producer.openJournal at opened
  obtain ⟨_, u, reserved, rest⟩ := Hydra.EST.bind_ok.mp opened
  obtain ⟨granted, v, issued, rest⟩ := Hydra.EST.bind_ok.mp rest
  split at rest <;> try cases rest
  exact ⟨_, u, v, reserved, issued⟩

open Hydra.Completion.GrantRecovery (State)

/-- The registration and grant progress through separate histories. A
replacement serving the pinned owner recovers the original receipt. If its
pool reads the advanced ledger, the open-journal check recovers the exact
grant that passed admission. Its current hold is a separate observation. -/
theorem independent_reopen
    {a : Allocation} {history : List Command} {scope : Scope} {token : String}
    {receipt : DurableReceipt} {pool other : Pool} {authority endpoint budget} {p q : Producer} {i j : Token}
    {service replacement : DurableService} {registry next : Registry ByteArray ByteArray ByteArray ByteArray}
    {s t u v : Token} {force replayed : Bool}
    {before after : Hydra.AuthorityPromotion.State Command} {epoch : Nat} {view : List Command}
    {original gateway listener pin : ByteArray} {authority' endpoint' budget' result}
    {k l x y z w : Token} {first later : State UInt64 UInt64 String}
    (valid : ¬ token.trimAscii.isEmpty = true)
    (uses : service.Uses registry)
    (accepted : service.register scope token force s = .ok (.accepted receipt replayed) t)
    (stored : ∀ run, Recorded service registry scope token force replayed run s t →
      (recover a history).history (scopeBytes scope, token.toUTF8) = some run)
    (protectedCalls : history <+: before.protectedLog)
    (steps : Relation.ReflTransGen (Provision a)
      (some ((Assignment.mk a (some original)).binding, before)) (some (pin, after)))
    (authorized : Authorized a gateway listener pin)
    (served : after.CanServe epoch view)
    (attached : replacement.Uses next)
    (lookup : next.lookup (scopeBytes scope) token.toUTF8 u =
      .ok ((recover a view).history (scopeBytes scope, token.toUTF8)) v)
    (prepared : pool.forRun authority endpoint receipt budget i = .ok p j)
    (started : p.start x = .ok result y)
    (recorded : ∀ assignment m n,
      (Producer.store p).reserve p.grant.key x = .ok () m →
      (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
        .ok (.grant (.recorded (.granted assignment))) n →
      first.lookupGrantReceipt p.grant.key p.grant.operation p.grant.request =
        some (.recorded (.granted assignment)))
    (advanced : Relation.ReflTransGen State.Step first later)
    (resumed : other.forRun authority' endpoint' receipt budget' k = .ok q l)
    (read : (Producer.store q).lookupGrantReceipt q.grant.key q.grant.operation q.grant.request z =
      .ok (later.lookupGrantReceipt q.grant.key q.grant.operation q.grant.request) w) :
    gateway = original ∧ listener = original ∧
    replacement.register scope token force u = .ok (.accepted receipt true) v ∧
    authority = authority' ∧ p.grant = q.grant ∧ q.checkOpen z = .ok () w ∧
    ∃ assignment m n, (Producer.store p).reserve p.grant.key x = .ok () m ∧
      (Producer.store p).grant p.grant.key p.grant.operation p.grant.request m =
        .ok (.grant (.recorded (.granted assignment))) n ∧
      (Producer.store q).lookupGrantReceipt p.grant.key p.grant.operation p.grant.request z =
        .ok (some (.recorded (.granted assignment))) w := by
  obtain ⟨run, seen, decoded⟩ := register_recorded uses accepted
  obtain ⟨caller, writer, visible, _⟩ :=
    authorized_retry (stored run seen) protectedCalls steps served authorized run.binding
  rw [visible] at lookup
  have replay := register_retained valid (retained_of_lookup attached lookup seen.1 decoded)
  obtain ⟨same, grant⟩ := same_request prepared resumed rfl rfl
  unfold Producer.start at started
  obtain ⟨_, _, opened, _⟩ := Hydra.EST.bind_ok.mp started
  obtain ⟨assignment, m, n, reserved, issued⟩ := journal_grant opened
  have retained := State.lookupGrantReceipt_survives_steps advanced _ _ _
    (recorded assignment m n reserved issued)
  rw [← grant, retained] at read
  refine ⟨caller, writer, replay, same, grant, ?_, assignment, m, n, reserved, issued, read⟩
  rw [grant] at read
  exact Hydra.EST.bind_ok.mpr ⟨_, _, read, rfl⟩

/-- Preparation with a provisioned identity has no ordinary endpoint branch. -/
private theorem protected_route {pool : Pool} {id : JournalAuthority.Id} {endpoint run budget}
    {p : Producer} {s t : Token}
    (prepared : pool.forRun id.val endpoint run budget s = .ok p t) :
    Producer.endpoint p = .bound (Protected.grpc id 0 endpoint budget) ∧ Producer.store p = Pool.store pool := by
  simp only [Pool.forRun] at prepared
  split at prepared
  case isFalse => cases prepared
  cases op : run.binding.producer.operation with
  | none => rw [op] at prepared; cases prepared
  | some operation =>
    rw [op] at prepared
    simp only [Pool.producer] at prepared
    split at prepared
    case isFalse => cases prepared
    obtain ⟨_, _, _, next⟩ := Hydra.EST.bind_ok.mp prepared
    obtain ⟨_, _, found, done⟩ := Hydra.EST.bind_ok.mp next
    have valid := id.property
    have marker : id.val.startsWith JournalAuthority.marker = true := by
      simp only [JournalAuthority.valid, Bool.and_eq_true] at valid
      exact valid.1.1
    simp only [endpointFor, marker, ↓reduceIte, JournalAuthority.parse, valid, ↓reduceDIte] at found
    cases found
    cases done
    exact ⟨rfl, rfl⟩

/-- Terminal replay is distinct from the Begin branch. A returned admission
or a Start error both identify the Begin call and its exact grant. -/
private theorem opened {p : Producer} {s t : Token} {result : Except Grpc.Start.Error Profiles.Admission}
    (ran : p.openJournal s = .ok (result.map Profiles.Opening.admission) t) :
    ∃ u, Hydra.Controller.RemoteEvaluationWork.begin (Producer.store p) (Producer.endpoint p) p.grant u =
      .ok (result.mapError Hydra.Controller.RemoteEvaluationWork.Error.start) t := by
  unfold Producer.openJournal at ran
  obtain ⟨_, _, _, rest⟩ := Hydra.EST.bind_ok.mp ran
  obtain ⟨granted, _, _, rest⟩ := Hydra.EST.bind_ok.mp rest
  split at rest <;> try cases rest
  obtain ⟨terminal, u, _, rest⟩ := Hydra.EST.bind_ok.mp rest
  split at rest
  · cases result <;> cases rest
  obtain ⟨reply, _, began, done⟩ := Hydra.EST.bind_ok.mp rest
  split at done
  · cases result <;> cases done
    exact ⟨u, began⟩
  · cases result <;> cases done
    exact ⟨u, began⟩
  · obtain ⟨_, _, _, after⟩ := Hydra.EST.bind_ok.mp done
    split at after <;> cases result <;> cases after
  · cases done

/-- The Start client uses the registered arguments after exact
grant and dispatch checks, including when the Start answer is lost. -/
theorem protected_start {pool : Pool} {id : JournalAuthority.Id} {endpoint run budget}
    {p : Producer} {s t i j : Token} {result : Except Grpc.Start.Error Profiles.Admission}
    (prepared : pool.forRun id.val endpoint run budget s = .ok p t)
    (codec : ∀ token d, run.binding.producer.operation = some token →
      Descriptor.create run.attempt id.val run.binding.producer.profile
        run.binding.producer.journalSource token = .ok d → Descriptor.decode d.encode = .ok d)
    (ran : p.openJournal i = .ok (result.map Profiles.Opening.admission) j) :
    run.binding.producer.authority = some id.val ∧
    p.grant.key = ⟨run.attempt.invocation, run.attempt.number⟩ ∧
    ∃ token work assignment answer u v,
      run.binding.producer.operation = some token ∧
      Hydra.Controller.RemoteEvaluationWork.Sent (Pool.store pool) (Protected.grpc id 0 endpoint budget)
        p.grant work assignment answer u j ∧
      Grpc.Start.startAtAuthorityOn endpoint id ⟨run.attempt, run.binding.producer.profile⟩
        run.binding.producer.journalSource token v = .ok answer j ∧
      answer.map JournalAuthority.Receipt.value = result := by
  obtain ⟨auth, token, d, op, created, grant⟩ := forRun_exact prepared
  obtain ⟨route, store⟩ := protected_route prepared
  obtain ⟨u, began⟩ := opened ran
  rw [route, store] at began
  have decoded : Descriptor.decode p.grant.request.descriptor = .ok d := by rw [grant]; exact codec token d op created
  obtain ⟨n, answer, sent, mapped⟩ :=
    Hydra.Controller.RemoteEvaluationWork.begin_sent (result := result) decoded began
  obtain ⟨attempt, _, profile, binding, operation, _⟩ := Hydra.Controller.EvaluationEnrollment.created created
  obtain ⟨_, v, _, _, start⟩ := sent.2.2
  rw [attempt, profile, binding, operation] at start
  exact ⟨auth, by rw [grant], token, d, n, answer, u, v, op, sent, start, mapped⟩

end Hydra.Web.Jobsets.EvaluationAdmission
