module

public import HydraQueueLaws.GroupEvaluationBudget.Coverage
import all HydraQueueLaws.GroupEvaluationBudget.Coverage
public import HydraQueuePostgres.GroupEvaluationBudget
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile

/-! What must the installed writers establish? `World` orders calls; it is not a
database image. Supply the actual commit observations, including effects whose
reply was lost. These contracts are not a claim that `libpq`, the PostgreSQL
server, or a particular set of deployed writers supplies that interpretation. -/

namespace Hydra.Controller.GroupEvaluationBudget.Postgres

open Hydra.Completion Hydra.WP Std.WP
open NamedEvaluationMaterialization.Postgres
open Hydra.Evaluator RemoteEvaluationWork
open Hydra.Sql (Session)
local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Independent of the journal rewrite: the transfer constructor re-encodes
only the work, never a new demand. Validating the stored bytes when reopening
is a separate codec and database obligation. -/
private theorem candidate_fields {intent original target work call}
    (ok : Successor.candidate intent original target = .ok (work, call)) :
    call.key = original.call.key ∧ call.operation = intent.operation ∧
    ∃ old binding, original.work = .ok old ∧
      ResourceReservation.Binding.decode original.call.request.descriptor = .ok binding ∧
      old.authority ≠ target.val ∧ NamedEvaluationConsumer.validReplacement old work
        original.call.operation intent.operation target.val ∧
      work.attempt = ⟨old.attempt.invocation, intent.attempt⟩ ∧ work.operation = intent.token ∧
      call.request.claimant = original.call.request.claimant ∧ call.request.expected = some 0 ∧
      ResourceReservation.Binding.encode {binding with work := work.encode} = .ok call.request.descriptor := by
  simp only [Successor.candidate, Except.unless_throw_ok_iff, Except.bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨old, prior, _, made, valid, binding, decoded, _, encoded, rfl, rfl⟩ := ok
  have facts := Descriptor.created made
  simp only [Bool.and_eq_true, bne_iff_ne] at valid
  exact ⟨rfl, rfl, old, binding, prior, decoded, valid.1, valid.2, facts.1, facts.2.2.2.2.1, rfl, rfl, encoded⟩

/-- For a pooled reservation the same candidate builder replaces the work but
not the registered vector. This is not the SQL proof for a fenced takeover. -/
public theorem reservedDemand {l : ManagedWarm.Transfer grouped} {i : Successor.Intent}
    {id : JournalAuthority.Id} {route : Protected ε id} {policy service r s t}
    (ok : Successor.reserve l i route (some policy) service s = .ok r t) :
    ∃ work : Descriptor, ∃ binding,
      ResourceReservation.Binding.decode r.original.call.request.descriptor = .ok binding ∧
      r.successor.key = r.original.call.key ∧
      r.successor.request.claimant = r.original.call.request.claimant ∧
      ResourceReservation.Binding.encode {binding with work := work.encode} = .ok r.successor.request.descriptor := by
  apply Triple.of_ok ok; unfold Successor.reserve
  set_option experimental.vcgen true in vcgen
  subst_vars
  obtain ⟨key, _, _, _, _, decoded, _, _, _, _, claimant, _, encoded⟩ := candidate_fields ‹_›
  exact ⟨_, _, decoded, key, claimant, encoded⟩

/-- The managed writer can repair several keys at one durable commit. Its
finite internal explanation may change the managed rows only. Local grants
and unresolved permissions cannot disappear and return inside the proof.
Intermediate row images are not observable commits or admission points. -/
public def ManagedBatch (a b : Cut) : Prop :=
  Relation.ReflTransGen (fun x y => Cut.Step x y ∧ x.ledger = y.ledger ∧ x.pending = y.pending) a b

/-- An inactive SQL tombstone and an absent row are distinguishable by
later operations. Deletion is an extra internal step, not equality of states. -/
public theorem ManagedBatch.removeInactive (c : Cut) (t : State)
    (keep : ∀ row ∈ c.group.grants, row.held → row ∈ t.grants) :
    ManagedBatch c {c with group := t} :=
  Relation.ReflTransGen.single ⟨.extend t keep, rfl, rfl⟩

public theorem ManagedBatch.path {a b : Cut} (h : ManagedBatch a b) :
    Relation.ReflTransGen Cut.Step a b ∧ a.ledger = b.ledger ∧ a.pending = b.pending := by
  unfold ManagedBatch at h
  induction h with
  | refl => exact ⟨.refl, rfl, rfl⟩
  | tail _ step ih => exact ⟨ih.1.tail step.1, ih.2.1.trans step.2.1, ih.2.2.trans step.2.2⟩

/-- A closed run is sampled at every individual durable change of either pool
and every issue, abort and commit of a permission. At quiescence the last cut
may repeat. The projection is independently supplied, not chosen after seeing
a desired conclusion. These are **open** writer obligations, including when
the caller times out, the owner exits, or a different connection does repair. -/
public structure WriterCuts (policy : Policy) (cut : Nat → Cut) : Prop where
  /-- Start before admitting any work; resume by preserving this prefix. -/
  initial : (cut 0).due = ∅
  /-- A single exchange, or a managed-only batch (including stutter). -/
  commits : ∀ n, ManagedBatch (cut n) (cut (n+1)) ∨ Cut.Step (cut n) (cut (n+1))
  /-- The same checked capacity, including the optional cap, at every cut. -/
  fixed : ∀ n, (cut n).group.policy = policy
  /-- Snapshot key uniqueness and exclusive replacement, not local count bounds. -/
  paired : ∀ n, (cut n).Pairing
  /-- Managed writes, including reconciliation upserts, preserve the budget. -/
  fits : ∀ n, (cut n).group.fitsPolicy

/-- A single proof for arbitrary interleavings. Both bounds are observations
at the *same* cut. This says nothing about reclamation or physical Starts. -/
public theorem WriterCuts.safety {policy cut} (ok : WriterCuts policy cut) (n : Nat) :
    (cut n).covered ∧ (∀ lim ∈ policy.canonicalLimits.toList, (cut n).localDemand lim.name ≤ lim.maximum) ∧
    ∀ cap, policy.maxPerLane = some cap → ∀ lane, laneHeldCount (cut n).ledger lane ≤ cap := by
  have path : Relation.ReflTransGen Cut.Step (cut 0) (cut n) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rcases ok.commits n with batch | step
      · exact ih.trans batch.path.1
      · exact .tail ih step
  refine ⟨(Cut.bracket ok.initial path).1, ?_⟩
  simpa only [ok.fixed n] using Cut.withinPolicy ok.initial path (ok.paired n) (ok.fits n)

/-- Membership must survive even at **later** commits after an error. A
bounded report or a terminal status is not evidence that no permission is live. -/
public def SafeDrop (cut : Nat → Cut) (before after : Nat) (id : GrantId) : Prop :=
  ∀ n, before ≤ n → n < after → ∀ b ∈ held (cut n).group.grants, b.1 = id →
    b ∉ held (cut (n+1)).group.grants → b ∉ (cut (n+1)).due

/-- An independently supplied commit index for the two IO observations, not
an elapsed time. Quantify over the *actual* outcome: an exception still owes
a coherent interval. Overlapping calls may cover the same cuts. A late effect
outside this interval still belongs to the full run in `WriterCuts`. -/
public def Across {α : Type} (index : World → Nat) (action : IO α) (start : World)
    (post : Nat → Nat → Except IO.Error α → Prop) : Prop :=
  match action start with
  | .ok value t => index start ≤ index t ∧ post (index start) (index t) (.ok value)
  | .error err t => index start ≤ index t ∧ post (index start) (index t) (.error err)

/-- Exact billing coordinates after the *writer's* name normalization. Keep
presence of zero charges and the distinction from the raw descriptor bytes. -/
public def Billed (e row : HoldEntry) : Prop :=
  canonicalDemand e.demand = .ok row.demand ∧ row.id = e.id ∧
    row.assignment = e.assignment ∧ row.claimant = e.claimant

public theorem Billed.unique {e a b : HoldEntry} (ha : Billed e a) (hb : Billed e b) :
    a.binding = b.binding := by
  have := Except.ok.inj (ha.1.symm.trans hb.1)
  simp only [HoldEntry.binding, this, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1, ha.2.2.2, hb.2.2.2]

/-- **Open** projection: every local write still able to commit retains its
own permission. `mayCommit` is determined at the local transaction boundary,
not by the managed row or by observing a reply. The adapters must distinguish
caller tokens and cover the actual SQL grant cut, including after disconnect. -/
public def Pending (cut : Nat → Cut) (mayCommit : Nat → String → HoldEntry → Prop) : Prop :=
  ∀ n tok e, mayCommit n tok e → ∃ row, Billed e row ∧ (tok, row.binding) ∈ (cut n).pending

/-- An unresolved caller is protected through the entire interval. -/
public theorem WriterCuts.inflight {policy cut} (ok : WriterCuts policy cut)
    {mayCommit} (pending : Pending cut mayCommit) {n tok e} (live : mayCommit n tok e) :
    ∃ row, Billed e row ∧ row.binding ∈ held (cut n).group.grants := by
  obtain ⟨row, same, live⟩ := pending n tok e live
  exact ⟨row, same, (ok.safety n).1 (.inr ⟨_, live, rfl⟩)⟩

/-- **Open**, for the exact installed ledger. A positive
answer must be backed at a cut inside the call. It is not evidence of physical
Start, a fresh admission, or a right that remains live after the response. -/
public def Acquisition (cut : Nat → Cut) (index : World → Nat) (session : Session) (policy : Policy)
    (e : HoldEntry) (start : World) : Prop :=
  Across index (acquireHold session policy e.id e.assignment e.claimant e.demand) start fun i j reply =>
    SafeDrop cut i j e.id ∧ (reply = .ok true →
      ∃ n, i ≤ n ∧ n ≤ j ∧ ∃ g ∈ (cut n).group.grants, g.held ∧ Billed e g)

/-- **Open**: unlike discounted staging, this independently funded
successor must be billed as an ordinary hold. Join the caller at the actual
managed cut; retain confirmed assignment rows even after release. -/
public def Funded (cut : Nat → Cut) (index : World → Nat) (session : Session) (policy : Policy)
    (id : GrantId) (claimant : UInt64) (charges : Array ResourceReservation.Charge)
    (token : String) (start : World) : Prop :=
  Across index (acquireSuccessor session policy id claimant charges token) start fun i j reply =>
    SafeDrop cut i j id ∧ (reply = .ok true → ∃ n, i ≤ n ∧ n ≤ j ∧ ∃ g ∈ (cut n).group.grants,
      g.held ∧ Billed ⟨id, 1, claimant, charges, true, none, #[token]⟩ g ∧
      g.swappingFrom = none ∧ token ∈ g.stageTokens)

/-- **Open**: a successful stage retains this caller's token on the correct
successor and leaves any other pending writer covered. A lost response does
not imply that the stage did not happen. -/
public def Staging (cut : Nat → Cut) (index : World → Nat) (session : Session) (policy : Policy)
    (pred : GrantId) (e : HoldEntry) (tok : String) (start : World) : Prop :=
  Across index (beginTakeoverSwap session policy pred e.id e.assignment e.claimant e.demand tok)
    start fun i j reply => SafeDrop cut i j pred ∧ SafeDrop cut i j e.id ∧
      (reply = .ok true → ∃ n, i ≤ n ∧ n ≤ j ∧ ∃ g ∈ (cut n).group.grants,
        g.held ∧ Billed e g ∧ g.predId? = some pred ∧ tok ∈ g.stageTokens)

/-- **Open**: cancellation cannot license a drop from a stale absence. Safety
also applies to all other pending leases if the cancelling caller timed out.
`ledger` must belong to the exact protected lane. -/
public def Cancellation (cut : Nat → Cut) (index : World → Nat) (session : Session)
    (ledger : Hydra.Sql.WriteTx) (pred succ : GrantId) (tok : String) (start : World) : Prop :=
  Across index (cancelTakeoverSwap session ledger pred succ tok) start fun i j _ =>
    SafeDrop cut i j succ ∧ SafeDrop cut i j pred

/-- **Open**: finalization must not release a locally possible predecessor;
an active receipt observes the matching held successor. Historical
confirmation must find both rows retired without a fresh debit. -/
public def Completion (cut : Nat → Cut) (index : World → Nat) (session : Session)
    (policy : Policy) (pred : GrantId) (e : HoldEntry) (start : World) : Prop :=
  Across index (completeTakeoverSwapWith session policy pred e.id e.assignment e.claimant e.demand)
    start fun i j reply => SafeDrop cut i j pred ∧ (∀ status, reply = .ok status →
      ∃ n, i ≤ n ∧ n ≤ j ∧ (cut n).idle pred ∧ ∃ g ∈ (cut n).group.grants,
        Billed e g ∧ g.swappingFrom = none ∧ g.stageTokens.isEmpty ∧
        match status with
        | .active => g.held = true
        | .retired => g.held = false ∧ (cut n).idle e.id ∧
          ∃ p ∈ (cut n).group.grants, p.id = pred ∧ p.held = false)

/-- **Open**: one local statement for both sets of rows does not make that
snapshot current at the later managed write. No stale resurrection past the
installed bound and no uncovered successor, including on interruption. -/
public def Repair (cut : Nat → Cut) (index : World → Nat) (session : Session)
    (ledger : Tx) (lane : String) (start : World) : Prop :=
  Across index (reconcileLane session ledger lane) start fun i j _ =>
    (∀ id, id.ledgerHistory = lane → SafeDrop cut i j id) ∧
    ∀ n, i ≤ n → n ≤ j → (cut n).group.fitsPolicy

/-- **Open**: releasing a locally absent key requires fencing late writers.
The opt-in quiescent cleanup flag is not itself evidence of such a fence. -/
public def Release (cut : Nat → Cut) (index : World → Nat) (session : Session)
    (ledger : Tx) (id : GrantId) (absent : Bool) (start : World) : Prop :=
  Across index (releaseHold session ledger id absent) start fun i j _ => SafeDrop cut i j id

/-- The exact no-drop test follows from the trace invariant, not from a
count comparison or a successful read on one ledger. -/
public theorem WriterCuts.noDrop {policy cut} (ok : WriterCuts policy cut) (i j : Nat) (id : GrantId) :
    SafeDrop cut i j id := by
  intro n _ _ b _ _ dropped due
  exact dropped ((ok.safety (n+1)).1 due)

public theorem WriterCuts.repairs {policy cut} (ok : WriterCuts policy cut)
    (index : World → Nat) (session : Session) (ledger : Tx) (lane : String) (s : World)
    (ordered : Across index (reconcileLane session ledger lane) s (fun _ _ _ => True)) :
    Repair cut index session ledger lane s := by
  unfold Repair
  unfold Across at *
  split at ordered <;> simp_all only [and_true, ok.noDrop, ok.fits, implies_true]

end Hydra.Controller.GroupEvaluationBudget.Postgres
