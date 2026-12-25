module

public import HydraAuthority.AuthorityPromotion
public import HydraFoundationAlgebras.FencedCell

/-!
# Authority promotion

An exclusive routing lane reserves one exact promotion. It withholds routing
until the coordinator observes a durable exclusion of the former writer, the
candidate's applied prefix, and the same candidate serving as the new writer.
The former writer's fence reports the final protected position, which can have
advanced while its route was being closed.

The backend establishes the physical exclusion and the meaning of an applied
position on a verified history. The routing lane persists the operation and
installs its route atomically. A half-completed operation remains reserved
until exact recovery, including when activation succeeded and its reply was
lost. The coordinator never selects a different candidate on that operation.
-/

namespace Hydra.Completion.Promotion

/-- A position on one verified journal history. Comparisons require a common
lineage, as equal positions on divergent histories convey different evidence.
Persisted JSON uses fields `lineage` and `offset`; see `Position.toWithLineage`
for the bridge to `Hydra.Semantics.FencedCell.WithLineage`. -/
public structure Position where
  /-- The history against which the position was interpreted. -/
  lineage : String
  /-- The applied position in that history. -/
  offset : Nat
  deriving DecidableEq, Repr

/-- Embed a promotion position into the shared `WithLineage` carrier. -/
@[expose] public def Position.toWithLineage (position : Position) :
    Hydra.Semantics.FencedCell.WithLineage String Nat :=
  ⟨position.lineage, position.offset⟩

/-- Project a `WithLineage String Nat` back into a promotion position. -/
@[expose] public def Position.ofWithLineage
    (value : Hydra.Semantics.FencedCell.WithLineage String Nat) : Position :=
  ⟨value.lineage, value.pos⟩

@[simp] public theorem Position.ofWithLineage_toWithLineage (position : Position) :
    Position.ofWithLineage position.toWithLineage = position := by
  cases position; rfl

@[simp] public theorem Position.toWithLineage_ofWithLineage
    (value : Hydra.Semantics.FencedCell.WithLineage String Nat) :
    (Position.ofWithLineage value).toWithLineage = value := by
  cases value; rfl

/-- This position is at least the required one on the same verified lineage. -/
@[expose] public def Position.Covers (position required : Position) : Prop :=
  position.lineage = required.lineage ∧ required.offset ≤ position.offset

public instance (position required : Position) : Decidable (position.Covers required) :=
  inferInstanceAs (Decidable (position.lineage = required.lineage ∧ required.offset ≤ position.offset))

/-- Coverage is transitive on the same history. -/
public theorem Position.Covers.trans {a b c : Position} (ab : a.Covers b) (bc : b.Covers c) :
    a.Covers c :=
  ⟨ab.1.trans bc.1, Nat.le_trans bc.2 ab.2⟩

/-- A writer incarnation named by one route. -/
public structure Route where
  /-- The stable writer endpoint identity in this deployment. -/
  writer : String
  /-- The epoch used to distinguish writer incarnations. -/
  epoch : Nat
  deriving DecidableEq, Repr

/-- The immutable request stored under one promotion operation. -/
public structure Request where
  /-- Operation identity within this routing scope. -/
  operation : String
  /-- The scope of the route and its observational contract. -/
  scope : String
  /-- The route that this operation is allowed to replace. -/
  expected : Route
  /-- The exact route proposed for installation. -/
  candidate : Route
  /-- The protected position at reservation. The fence may report more. -/
  watermark : Position
  deriving DecidableEq, Repr

/-- Reject malformed identities and require a newer writer incarnation. The
candidate may use the same endpoint when the provider can fence by incarnation. -/
public def Request.valid (request : Request) : Bool :=
  decide (request.candidate.epoch > request.expected.epoch) &&
    !request.scope.isEmpty && !request.operation.isEmpty &&
    !request.expected.writer.isEmpty && !request.candidate.writer.isEmpty &&
    !request.watermark.lineage.isEmpty

/-- The new route of a well-formed request advances its epoch. -/
public theorem Request.epoch_advances {request : Request} (valid : request.valid = true) :
    request.expected.epoch < request.candidate.epoch := by
  simp only [Request.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.1.1.1.1

/-- Evidence from the authority capable of excluding the former writer and
closing old acknowledgement admission for this exact operation. -/
public structure Fence where
  /-- The exact request fenced by the provider. -/
  request : Request
  /-- The final protected position observed at the fencing boundary. -/
  watermark : Position
  deriving DecidableEq, Repr

/-- The role observed at the authenticated candidate. -/
public inductive Role where
  /-- The candidate has not activated for this operation. -/
  | standby
  /-- The candidate is writable in the storage engine for this exact
  operation. Admission of ordinary calls requires a published route. -/
  | writer
  deriving DecidableEq, Repr

/-- An applied prefix observed on the exact candidate. -/
public structure Observation where
  /-- The reserved promotion under which the candidate was observed. -/
  request : Request
  /-- The role observed together with the applied position. -/
  role : Role
  /-- An applied position, measured on the verified history of the request. -/
  applied : Position
  deriving DecidableEq, Repr

/-- Evidence required in one durable route installation receipt. -/
public structure Receipt where
  /-- The immutable request whose route was installed. -/
  request : Request
  /-- The exclusion and final protection observed before activation. -/
  fence : Fence
  /-- The applied prefix already observed before requesting activation. -/
  replayed : Observation
  /-- The applied prefix observed while confirming the writer role. -/
  activated : Observation
  deriving DecidableEq, Repr

/-- The checked data required before attempting candidate activation. -/
public structure Ready where
  private mk ::
  /-- The exact reserved request. -/
  request : Request
  /-- The final fence for the former writer. -/
  fence : Fence
  /-- An applied position on the candidate. -/
  replayed : Observation
  /-- The proposed epoch advances. -/
  valid : request.valid = true
  /-- The fence belongs to this request. -/
  fencedRequest : fence.request = request
  /-- The fence covers the position retained at reservation. -/
  fencedPosition : fence.watermark.Covers request.watermark
  /-- The replay observation belongs to this request. -/
  replayedRequest : replayed.request = request
  /-- The applied position covers the final fence, even if protection advanced. -/
  replayedPosition : replayed.applied.Covers fence.watermark

/-- A proposed route with checked observations of fencing, replay, and
activation. The constructor checks observations supplied by the backend. Their
physical interpretation is the responsibility of that backend. -/
public structure VerifiedPromotion where
  private mk ::
  /-- The checked preconditions for candidate activation. -/
  ready : Ready
  /-- The resulting writer observation. -/
  activated : Observation
  /-- The activated candidate belongs to this request. -/
  activatedRequest : activated.request = ready.request
  /-- The candidate was observed in its writer role. -/
  activatedRole : activated.role = .writer
  /-- The activated view covers the earlier applied observation. -/
  activatedPosition : activated.applied.Covers ready.replayed.applied

/-- The exact data persisted by the route authority upon installation. -/
public def VerifiedPromotion.receipt (promotion : VerifiedPromotion) : Receipt :=
  ⟨promotion.ready.request, promotion.ready.fence, promotion.ready.replayed, promotion.activated⟩

/-- The new writer covers both the final protected fence and the position
retained at reservation. -/
public theorem VerifiedPromotion.protects (promotion : VerifiedPromotion) :
    promotion.activated.applied.Covers promotion.ready.fence.watermark ∧
    promotion.activated.applied.Covers promotion.ready.request.watermark := by
  have fence := promotion.activatedPosition.trans promotion.ready.replayedPosition
  exact ⟨fence, fence.trans promotion.ready.fencedPosition⟩

/-- A supplied interpretation of the applied observations establishes the
denotation's promotion precondition. This interpretation must validate the
lineage, the final protected fence, and the meaning of the reported positions. -/
public theorem VerifiedPromotion.denotesCanPromote
    (promotion : VerifiedPromotion) (before : AuthorityPromotion.State Entry)
    (journal : Position → List Entry)
    (sameEpoch : before.writer.epoch = promotion.ready.request.expected.epoch)
    (coversFence : before.protectedLog <+: journal promotion.ready.fence.watermark)
    (prefixSound : ∀ {applied required}, applied.Covers required → journal required <+: journal applied) :
    before.CanPromote ⟨promotion.ready.request.candidate.epoch, journal promotion.activated.applied⟩ := by
  exact ⟨sameEpoch ▸ Request.epoch_advances promotion.ready.valid,
    coversFence.trans (prefixSound promotion.protects.1)⟩

private def validFence (request : Request) (fence : Fence) : Prop :=
  fence.request = request ∧ fence.watermark.Covers request.watermark

private instance (request : Request) (fence : Fence) : Decidable (validFence request fence) :=
  inferInstanceAs (Decidable (fence.request = request ∧ fence.watermark.Covers request.watermark))

/-- Check exact fencing and applied replay evidence before activating a
candidate. The backend supplies the interpretation of these observations. -/
public def Ready.check (request : Request) (fence : Fence) (replayed : Observation) : Option Ready := do
  if valid : request.valid = true then
    if fenced : validFence request fence then
      if exactReplay : replayed.request = request then
        if applied : replayed.applied.Covers fence.watermark then
          return ⟨request, fence, replayed, valid, fenced.1, fenced.2, exactReplay, applied⟩
  none

private def activate? (ready : Ready) (activated : Observation) : Option VerifiedPromotion := do
  if exactWriter : activated.request = ready.request then
    if writer : activated.role = .writer then
      if applied : activated.applied.Covers ready.replayed.applied then
        return ⟨ready, activated, exactWriter, writer, applied⟩
  none

/-- Revalidate a stored receipt before exposing it. The serialization and
storage adapter supplies the exact operation that was recorded. -/
public def verify (receipt : Receipt) : Option VerifiedPromotion := do
  let ready ← Ready.check receipt.request receipt.fence receipt.replayed
  activate? ready receipt.activated

/-- Checking a receipt preserves every recorded field. -/
public theorem receipt_of_verify {receipt : Receipt} {promotion : VerifiedPromotion}
    (checked : verify receipt = some promotion) : promotion.receipt = receipt := by
  change (Ready.check receipt.request receipt.fence receipt.replayed).bind _ = some promotion at checked
  obtain ⟨ready, prepared, activated⟩ := Option.bind_eq_some_iff.mp checked
  unfold Ready.check at prepared
  repeat' split at prepared <;> try contradiction
  injection prepared with exactReady
  subst ready
  unfold activate? at activated
  repeat' split at activated <;> try contradiction
  injection activated with exactPromotion
  subst promotion
  cases receipt
  rfl

/-- A checked installation yields a receipt that reconstructs the same
checked evidence on recovery. -/
public theorem verify_receipt (promotion : VerifiedPromotion) :
    verify promotion.receipt = some promotion := by
  rcases promotion with ⟨⟨request, fence, replayed, valid, fencedRequest, fencedPosition,
    replayedRequest, replayedPosition⟩, activated, activatedRequest, activatedRole,
    activatedPosition⟩
  simp [verify, VerifiedPromotion.receipt, Ready.check, activate?, validFence, valid,
    fencedRequest, fencedPosition, replayedRequest, replayedPosition,
    activatedRequest, activatedRole, activatedPosition]

/-- Reservation or historical lookup for an exact attempt. -/
public inductive Begin where
  /-- The exact reservation is durable and ready for the next observation. -/
  | pending
  /-- The operation has already published the route in the supplied receipt. -/
  | completed (receipt : Receipt)
  /-- An eligible predecessor route and reservation are unavailable. -/
  | refused
  /-- The operation identity was already bound to a different request. -/
  | conflict
  deriving DecidableEq, Repr

/-- The result of the atomic route installation. -/
public inductive Install where
  /-- The durable receipt from the first installation of this operation. -/
  | published (receipt : Receipt)
  /-- The installation guard was not satisfied. -/
  | refused
  /-- The reservation or operation identity belongs to another request. -/
  | conflict
  deriving DecidableEq, Repr

/-- Durable routing authority for each scope. `begin` atomically compares the
expected route and protected position and reserves an exclusive operation. It
replays historical receipts before comparing the current route. A scope
with a pending operation cannot issue new route observations or admit a
different candidate. `install` compares that exact reservation, publishes
the new route and protected watermark, and retains the receipt in one commit.
An uncertain reply must permit an exact retry through either operation. -/
public structure Routes where
  /-- Reserve this request or observe its already recorded receipt. -/
  begin : Request → IO Begin
  /-- Install only the exact checked candidate for the reservation. -/
  install : VerifiedPromotion → IO Install

/-- The operational capabilities trusted by a promotion. Each effect is
idempotent under the immutable request identity, and the coordinator never
adopts effects belonging to a different operation. -/
public structure Backend where
  /-- Durably exclude the former incarnation from commits and authoritative
observations, and recover the final protected watermark. The fence stays in
force through promotion and writer restart. -/
  fence : Request → IO (Option Fence)
  /-- Read the candidate's applied prefix. A writer observation here must
confirm an activation belonging to this same reserved operation. Merely
receiving or flushing journal bytes supplies no applied observation. -/
  replay : Request → IO (Option Observation)
  /-- Activate or recover the activation of this exact candidate. The
operation checks candidate identity and history at the effect, and confirms
  the applied writer role before returning an observation. Ordinary operations
  on the candidate require admission through the published route. A delayed
  or repeated activation cannot reopen an incarnation excluded by a later fence. -/
  activate : Ready → IO (Option Observation)

/-- The boundary where a promotion was refused or awaits another observation. -/
public inductive Stage where
  /-- The routing authority has no eligible reservation. -/
  | reservation
  /-- The former writer's exclusion could not be verified. -/
  | fence
  /-- The candidate's applied prefix has not been verified. -/
  | replay
  /-- The candidate's activation has not been confirmed. -/
  | activation
  /-- The result of route installation has not been confirmed. -/
  | install
  deriving DecidableEq, Repr

/-- The observed outcome of one attempt to promote or recover a writer. -/
public inductive Result where
  /-- This operation has installed the route in the receipt. A later
  promotion may already have replaced it. -/
  | published (receipt : Receipt)
  /-- A stage could not establish its required evidence. -/
  | refused (stage : Stage)
  /-- The request conflicts with another operation. -/
  | conflict
  /-- The request's identities or proposed epoch were invalid. -/
  | invalidRequest
  deriving DecidableEq, Repr

private def replayReceipt (request : Request) (receipt : Receipt) (stage : Stage) : Result :=
  if receipt.request = request ∧ (verify receipt).isSome then .published receipt
  else .refused stage

/-- Drive the exact promotion. A refusal leaves any successful reservation
pending. An I/O error can leave an effect uncertain. Retrying the same
request observes the durable receipt or re-observes the same fence and
candidate. Route installation happens only after all guards pass. -/
public def run (routes : Routes) (backend : Backend) (request : Request) : IO Result := do
  if !request.valid then
    return .invalidRequest
  match ← routes.begin request with
  | .completed receipt => return replayReceipt request receipt .reservation
  | .refused => return .refused .reservation
  | .conflict => return .conflict
  | .pending =>
    let some fence ← backend.fence request | return .refused .fence
    unless validFence request fence do
      return .refused .fence
    let some replayed ← backend.replay request | return .refused .replay
    let some ready := Ready.check request fence replayed | return .refused .replay
    let some activated ← backend.activate ready | return .refused .activation
    let some promotion := activate? ready activated | return .refused .activation
    match ← routes.install promotion with
    | .published receipt => return replayReceipt request receipt .install
    | .refused => return .refused .install
    | .conflict => return .conflict

end Hydra.Completion.Promotion
