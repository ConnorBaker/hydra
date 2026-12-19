module

public import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart
public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
public import HydraCompletionApi.Capacity
public import HydraCompletionLaws.Capacity
import all HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart
import HydraFoundationProof.WP

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc

open Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Store Binding)
open Hydra.Capacity
open Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

open Hydra.Protocol.EvaluationRecovery (Plan validReplacement_at)
open Hydra.Protocol.EvaluationPrelaunch (History Preserves)
open Hydra.Evaluation.Prelaunch (Extends)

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
    (charge : Slot → String → Nat) (call : GrantCall) (n : Nat) (s t : Token) : Prop :=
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
    (withinCapacity_insert_iff_headroom _ _ _ _ fresh).mpr room, ?_⟩
  intro r
  unfold load
  rw [Finset.sum_insert fresh, bound]
  simp only [units, ha, hb, same]

/-- The provider's projection of one successful release onto the next
held-set read. Stability of the held set up to this release is external. -/
public def ReflectsRelease (store : Store) (both remaining : Finset Slot)
    (s t : Token) : Prop :=
  ∀ key n, store.authority.release key n s = .ok true t →
    ∃ xs u, store.authority.held t = .ok xs u ∧ xs.toList.toFinset = remaining ∧
      remaining = both.erase (key, n)

/-- The new hold and all unrelated holds survive. Since the two demands
coincide, each resource returns to its pre-replacement load. -/
public theorem Overlap.released (h : Overlap p store pin before both limit charge)
    {s t : Token} (reopened : scope current = some pin)
    (step : ReflectsRelease current both remaining s t)
    (release : current.authority.release p.previous.key p.predecessor s = .ok true t) :
    scope current = scope store ∧
    (∃ xs u, current.authority.held t = .ok xs u ∧ xs.toList.toFinset = remaining) ∧
    remaining = both.erase (p.previous.key, p.predecessor) ∧
    (p.previous.key, p.predecessor + 1) ∈ remaining ∧
    ∀ r, load charge remaining r = load charge before r := by
  obtain ⟨xs, u, read, saved, exact⟩ := step _ _ release
  obtain ⟨old, next, _, sum⟩ := h.charged
  refine ⟨reopened.trans h.lineage.symm, ⟨xs, u, read, saved⟩, exact, ?_, ?_⟩
  · rw [exact]
    exact Finset.mem_erase.mpr ⟨by simp, next⟩
  intro r
  have added := sum r
  conv at added => lhs; rw [← Finset.insert_erase old]
  unfold load at added
  rw [Finset.sum_insert (Finset.notMem_erase _ _), h.bound] at added
  rw [exact]
  exact Nat.add_left_cancel added

variable {e : Type} {route : Protected e p.authority}
  {s t u v w z : Token} {evidence : Seal}
  {answer : Except e (JournalAuthority.Receipt p.authority Profiles.Admission)}
  {history : Token → Token → History → History → Prop}
  {drained : Descriptor → Nat → IetsJournal.TerminalOutcome → String → Prop}

/-- Physical and journal alternatives for the predecessor. The manager
attributes the exact unit, outcome and count to the descriptor. A cancellation
requires a paired fence that excludes every later creation. -/
public def Disposition (p : Plan) (route : Protected e p.authority)
    (history : Token → Token → History → History → Prop)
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
    (history : Token → Token → History → History → Prop)
    (drained : Descriptor → Nat → IetsJournal.TerminalOutcome → String → Prop)
    (evidence : Seal) (u z : Token) : Prop :=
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
public theorem completed {profile : Lean.Json} {n : Nat} {outcome : IetsJournal.TerminalOutcome}
    {join : Option IetsJournal.ExecutionJoin}
    (sent : Sent store route p.previous p.old p.predecessor answer s t)
    (ordinary : IetsInventoryProfile.ofBinding p.old.profileBinding = .ok none)
    (profileRead : Lean.Json.parse p.old.profileBinding = .ok profile)
    (policy : ManagedIets.enabled (profile.getObjVal? "bindingDescriptor").toOption = .ok true)
    (again : store.authority.lookupGrantReceipt p.previous.key p.previous.operation p.previous.request u =
      .ok (some (.recorded (.granted p.predecessor))) v)
    {page}
    (read : Remote.pollFresh (IetsJournal.executionReader route.reader.reader)
      p.old.attempt p.old.source 0 none 1 v = .ok (.ok page) w)
    (marker : page.terminal = some ⟨n, outcome, join⟩)
    (command : ∀ reason, outcome ≠ .prelaunchRejected reason)
    (manager : ∀ j, join = some j → drained p.old n outcome j.unit)
    (done : settleSuperseded IetsInventoryProfile.executionDecoder store (.bound route)
      p.previous p.predecessor (·.quiescent true) true u =
      .ok (.ok (.settled evidence .stale true)) z) :
    Settled p store route history drained evidence u z := by
  refine ⟨done, ⟨s, t, answer, sent⟩, ?_⟩
  rw [sent.command p.prior ordinary profileRead policy again read marker command true true] at done
  cases join with
  | none => cases done
  | some j =>
    simp only [Option.isSome_some, ↓reduceIte] at done
    have ⟨d, resolved, release, hse⟩ : ∃ d,
        store.authority.resolve p.previous.key p.previous.request.claimant p.predecessor
          (match outcome with
            | .completed => .succeeded
            | .commandFailed _ _ => .failed
            | .prelaunchRejected _ => .failed) w = .ok .stale d ∧
        store.authority.release p.previous.key p.predecessor d = .ok true z ∧
        ({ call := p.previous, assignment := p.predecessor, descriptor := p.old,
           terminal := { reportCount := n, outcome := outcome }, joined := some j } : Seal) = evidence := by
      apply Triple.of_ok done
      set_option experimental.vcgen true in vcgen
      rename_i s0 s1 hresolve s2 hrelease heq hstate
      cases heq
      subst hstate
      exact ⟨s1, hresolve, hrelease, rfl⟩
    exact ⟨⟨by rw [← hse], by rw [← hse], by rw [← hse],
      .inl ⟨j, by rw [← hse], by rw [← hse]; exact manager j rfl⟩⟩,
      w, d, _, resolved, release⟩

/-- Replay after a hidden successful creation on the replacement. This
trace requires a protected history through listener replacement, paired
delivery and owner observations, and stable holds until settlement. -/
public theorem installed {front back : Hydra.Evaluator.Grpc.Endpoint} {first last : Invocation}
    {cause : IO.Error} {reply : Profiles.Admission} {x y : Token}
    (overlap : Overlap p store pin before both limit charge)
    (reopened : scope current = some pin)
    (cut : begin store (.bound (Protected.grpc p.authority p.proposal.request.claimant front))
      p.proposal s = .ok (.error (.start (.transport cause))) t)
    (retry : begin current (.bound (Protected.grpc p.authority p.proposal.request.claimant back))
      p.proposal x = .ok (.ok reply) y)
    (old : ∀ n a, store.authority.lookupGrantReceipt p.proposal.key p.proposal.operation
      p.proposal.request s = .ok (some (.recorded (.granted n))) a → n = p.predecessor + 1)
    (stable : ∀ n a, current.authority.lookupGrantReceipt p.proposal.key p.proposal.operation
      p.proposal.request x = .ok (some (.recorded (.granted n))) a → n = p.predecessor + 1)
    (hidden : LostReply store p.proposal p.next front p.authority p.authority first cause s t)
    (heard : Delivered current p.proposal p.next back p.authority p.authority last x y)
    (initial : Owner first p.next) (fresh : first.prior = none)
    (again : Owner last p.next) (kept : Extends (first.after p.next) last.prior)
    (settled : Settled p store route history drained evidence u z)
    (step : ∀ c d proposal, store.authority.resolve p.previous.key p.previous.request.claimant
      p.predecessor proposal c = .ok .stale d → ReflectsRelease store both remaining d z) :
    p.next.attempt.invocation = p.old.attempt.invocation ∧
    p.old.attempt.number < p.next.attempt.number ∧ p.next.operation ≠ p.old.operation ∧
    scope current = scope store ∧
    Sent store (Protected.grpc p.authority p.proposal.request.claimant front)
      p.proposal p.next (p.predecessor + 1) (.error (.transport cause)) s t ∧
    first.Handled p.next .admitted ∧ last.prior = some (.producer p.next.source) ∧
    (∃ receipt, Sent current (Protected.grpc p.authority p.proposal.request.claimant back)
      p.proposal p.next (p.predecessor + 1) (.ok receipt) x y ∧ receipt.value = reply) ∧
    reply = .existing ∧ Exchange p.authority last p.next reply ∧
    (p.previous.key, p.predecessor) ∈ both ∧ (p.previous.key, p.predecessor + 1) ∈ both ∧
    withinCapacity limit charge both ∧
    (∀ r, load charge both r = units p.previous r + load charge before r) ∧
    Disposition p route history drained evidence ∧
    (∃ xs a, store.authority.held z = .ok xs a ∧ xs.toList.toFinset = remaining) ∧
    remaining = both.erase (p.previous.key, p.predecessor) ∧
    (p.previous.key, p.predecessor + 1) ∈ remaining ∧
    ∀ r, load charge remaining r = load charge before r := by
  obtain ⟨_, invocation, higher, distinct, _⟩ := validReplacement_at p.valid
  obtain ⟨_, result, sent, handled⟩ := lost p.replacement cut old hidden initial.1 initial.2
  have created : result = .admitted := by
    have decision := handled.decision.2.2
    rw [fresh] at decision
    cases result
    · rfl
    · cases decision
  subst result
  have prior := kept (.producer p.next.source) (by rw [Invocation.after, fresh]; rfl)
  obtain ⟨n, receipt, sentAgain, visible, confirmed, _, exchange⟩ := accepted
    (client := ⟨current, Protected.grpc p.authority p.proposal.request.claimant back, x, y⟩)
    p.replacement retry (paired _ heard again.1 again.2)
  obtain ⟨a, _, read, _⟩ := sentAgain.2.2
  have number := stable n a read
  subst n
  obtain ⟨one, two, bounded, sum⟩ := overlap.charged
  obtain ⟨_, _, disposition, c, d, proposal, resolve, release⟩ := settled
  obtain ⟨_, after, erased, survives, restored⟩ :=
    overlap.released overlap.lineage (step c d proposal resolve) release
  exact ⟨invocation, higher, distinct, reopened.trans overlap.lineage.symm, sent, handled, prior,
    ⟨receipt, sentAgain, visible⟩, handled.existing confirmed kept, exchange, one, two, bounded,
    sum, disposition, after, erased, survives, restored⟩

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc
