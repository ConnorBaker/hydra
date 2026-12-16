import Batteries.Tactic.OpenPrivate
import HydraWebLaws.Jobsets.NativeAttribution.Open
import HydraWebLaws.Jobsets.NativeAttribution.Display
import HydraStoreLaws.PublicationRefinement.Joint.Retention
import HydraExecutionLaws.JobPublication.Reads
import HydraStoreLaws.PublicationRefinement.Joint.Interval

/-! One selected positive report, one native result and one receiving
verification. Provider observations remain distinct and require an
assignment history. A byte-identical payload does not identify a run. -/

namespace Hydra.Web.Jobsets.NativeAttribution

open Hydra.Controller Hydra.Agent Hydra.Completion Hydra.Evaluator
open NativePublication NativeWorker
open Hydra.Store Hydra.Store.PublicationEvidence
open Hydra.Store.PublicationRefinement Hydra.Store.PublicationRefinement.Joint
open Hydra.JobPublication Hydra.Availability
open private RemoteService RemoteService.readUnreserved RemoteService.readRun RemoteService.stores
  in Hydra.Web.Jobsets.openScheduledService
open private RunObservation in RemoteService.readRun
open private Stores.worker in RemoteService.readUnreserved
open private Pool.store Pool.publication Publication.destination Publication.journal
  in NativeWorker.Pool.observePublication
open private Pool.config Pool.tools from HydraWeb.Jobsets.NativeWorker

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The configured destination indexes the observation by the dispatch
and retention handle. All semantic conclusions use the same final query. -/
def Receiving (target : Destination) (result : Completed) (root : Artifact)
    (pin : Retention.Retained) (registry : Retention.Registry) (tag : String) (t : Token) : Prop :=
  target.targets result registry pin.handle.key ∧
    pin.observation.roots = #[root] ∧
    VerifiedRead registry tag pin t ∧
    ∀ view : DestinationObservation Artifact String, Interprets registry tag pin t view →
      view.resolve root.path = some root ∧
      AddressedClosure.usable view.references view.resolve view.accepted {root} ∧
      referenceClosure view.resolved.refersTo {root} =
        referenceClosure (recordedView pin.original).resolved.refersTo {root} ∧
      referenceClosure view.resolved.refersTo {root} ⊆ view.accepted

private theorem receiving_capture {target : Destination} {result : Completed}
    {current : Current target result} {registry : Retention.Registry} {tag : String} {a b : Token}
    (configured : target.targets result registry current.retained.handle.key)
    (captured : PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ current.retained.observation.roots
      (some current.retained.original) a = .ok current.retained.observation b) :
    Receiving target result result.receipt.result.artifact current.retained registry tag b := by
  have verified := retained_read captured
  refine ⟨configured, current.exactRoot, verified, ?_⟩
  intro view meaning
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verify, last, same⟩ := capture_calls captured
  obtain ⟨rows, trusted⟩ := meaning _ _ _ _ verify last
  have coherent := verified_rows (receiver := view) same rows trusted
  have usable := current.retained.observation.usable coherent
  obtain ⟨closure, accepted⟩ := verified.closure meaning
  have roots : {x | x ∈ current.retained.observation.roots} =
      ({result.receipt.result.artifact} : Set Artifact) := by
    ext x
    simp [current.exactRoot]
  rw [roots] at usable closure accepted
  refine ⟨?_, usable, closure, closure.symm ▸ accepted⟩
  have checked := current.retained.observation.checked
  simp only [checkClosure, Bool.and_eq_true] at checked
  have resolved := of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp checked.1.2
    result.receipt.result.artifact (by simp [current.exactRoot]))
  obtain ⟨_, found, identity⟩ := Option.map_eq_some_iff.mp resolved
  exact (coherent found).1.trans (congrArg some identity)

/-- A retained native read identifies the exact root, including NAR hash
and size. The final recursive query must be interpreted together with
verification, including all addresses and direct references. -/
theorem receiving {target : Destination} {result : Completed} {current : Current target result}
    {journal : NativePublication.Journal} {s t : Token}
    (observed : NativePublication.observe journal target result s = .ok (some current) t) :
    ∃ registry tag b, Receiving target result result.receipt.result.artifact current.retained registry tag b := by
  obtain ⟨registry, tag, _, _, configured, _, _, _, a, b, captured⟩ := observe_exact observed
  rw [← current.exactRoot] at captured
  exact ⟨registry, tag, b, receiving_capture configured captured⟩

/-- Evidence for this journal, result and exact reference at the commit
callback's input and output states. The default requires a positive reply. -/
abbrev LinkEvidence := NativePublication.Journal → Completed → ByteArray → Token → Token → Prop

/-- The final recursive query ends at `b`. Its selector is the configured
receiver's. No exclusion is assumed between that read and journal commit. -/
def AcceptedCapture (journal : NativePublication.Journal) (target : Destination)
    (result : Completed) (current : Current target result) (registry : Retention.Registry)
    (tag : String) (s b t : Token) (evidence : LinkEvidence := Journal.accepted) : Prop :=
  Receiving target result result.receipt.result.artifact current.retained registry tag b ∧
  current.retained.observation.selector = registry.client.store ∧
  result.receipt.result.storeDir = registry.storeDir.toString ∧
  ∃ v x y a, journal.read result s = .ok none v ∧
    registry.observeReference current.retained.handle.reference tag x = .ok (.retained current.retained) y ∧
    PublicationEvidence.capture registry.nix registry.client
      ⟨registry.destination, tag, registry.storeDir⟩ current.retained.observation.roots
      (some current.retained.original) a = .ok current.retained.observation b ∧
    evidence journal result current.retained.handle.reference y t

/-- Only the capture branch supplies verification. A historical replay
compares the root and reference without requiring current retention. -/
theorem publish_at_capture {target : Destination} {result : Completed}
    {journal : NativePublication.Journal} {s t : Token}
    (ok : NativePublication.publish journal target result s = .ok true t) :
    (∃ registry key ref v, target.targets result registry key ∧
      result.receipt.result.storeDir = registry.storeDir.toString ∧
      journal.read result s = .ok (some ref) v ∧
      registry.matchesReference key ref #[result.receipt.result.artifact] v = .ok true t) ∨
    ∃ current registry tag b, AcceptedCapture journal target result current registry tag s b t := by
  obtain ⟨registry, key, ref, v, configured, scope, prior | fresh⟩ := publish_exact ok
  · exact .inl ⟨registry, key, ref, v, configured, scope, prior⟩
  obtain ⟨read, current, tag, x, y, reference, operation, observed, ⟨a, b, captured⟩, accepted⟩ := fresh
  subst key ref
  rw [← current.exactRoot] at captured
  exact .inr ⟨current, registry, tag, b, receiving_capture configured captured,
    (capture_result captured).2.1, scope, v, x, y, a, read, observed, captured, accepted⟩

/-- A fresh successful observation under the same configuration recovers
the exact handle if the journal returns the accepted link. Only equality
of the two reachable sets also needs the registry to preserve the bound
metadata. Each capture has its own final query and interpretation. -/
theorem AcceptedCapture.recheck {target : Destination} {result : Completed}
    {journal later : NativePublication.Journal} {before now : Current target result}
    {registry : Retention.Registry} {tag : String} {s b t x y : Token}
    {evidence : LinkEvidence}
    (first : AcceptedCapture journal target result before registry tag s b t evidence)
    (again : NativePublication.observe later target result x = .ok (some now) y)
    (link : ∀ ref u read v, evidence journal result ref u t →
      later.read result x = .ok (some read) v → ref = read) :
    before.retained.handle = now.retained.handle ∧
    now.retained.observation.selector = registry.client.store ∧
    ∃ fresh z, Receiving target result result.receipt.result.artifact now.retained registry fresh z ∧
      (∃ u v a, later.read result x = .ok (some now.retained.handle.reference) u ∧
        registry.observeReference now.retained.handle.reference fresh v = .ok (.retained now.retained) y ∧
        PublicationEvidence.capture registry.nix registry.client
          ⟨registry.destination, fresh, registry.storeDir⟩ now.retained.observation.roots
          (some now.retained.original) a = .ok now.retained.observation z) ∧
      ∀ previous view, Interprets registry tag before.retained b previous →
        Interprets registry fresh now.retained z view →
        sameMetadata now.retained.original before.retained.original = true →
        let root := result.receipt.result.artifact
        referenceClosure view.resolved.refersTo {root} =
          referenceClosure previous.resolved.refersTo {root} ∧
        ∀ lost, usable view.resolved.refersTo (view.accepted \ lost) {root} ↔
          Disjoint (referenceClosure previous.resolved.refersTo {root}) lost := by
  obtain ⟨prior, _, _, _, _, _, _, _, observed, _, accepted⟩ := first
  obtain ⟨other, fresh, u, v, configured, _, read, live, a, z, captured⟩ := observe_exact again
  have same : registry = other := prior.1.1.symm.trans configured.1
  subst other
  have decoded := (NamedReceipt.Handoff.active_capture observed).1
  rw [link _ _ _ _ accepted read] at decoded
  rw [← now.exactRoot] at captured
  have current := receiving_capture configured captured
  refine ⟨Except.ok.inj (decoded.symm.trans (NamedReceipt.Handoff.active_capture live).1),
    (capture_result captured).2.1, fresh, z, current, ⟨u, v, a, read, live, captured⟩, ?_⟩
  intro previous view oldMeaning newMeaning stable root
  have roots : {a | a ∈ before.retained.observation.roots} = ({root} : Set Artifact) := by
    ext a
    simp [before.exactRoot, root]
  have replay := fun lost => prior.2.2.1.replay oldMeaning current.2.2.1 newMeaning
    (now.exactRoot.trans before.exactRoot.symm) stable lost
  simp only [roots] at replay
  exact ⟨(replay ∅).1, fun lost => (replay lost).2⟩

/-- Acknowledgment by the publishing command, including replay. The
capture may precede this invocation. A replay reads the exact original
reference and checks its binding to this dispatch and artifact. -/
def Acknowledged (journal : NativePublication.Journal) (target : Destination)
    (result : Completed) (current : Current target result) (registry : Retention.Registry)
    (tag : String) (s b t : Token) (evidence : LinkEvidence := Journal.accepted) : Prop :=
  NativePublication.publish journal target result s = .ok true t ∧
  ∃ original start stop, AcceptedCapture original target result current registry tag start b stop evidence ∧
    ((original = journal ∧ start = s ∧ stop = t) ∨
      ∃ v, journal.read result s = .ok (some current.retained.handle.reference) v ∧
        registry.matchesReference current.retained.handle.key current.retained.handle.reference
          #[result.receipt.result.artifact] v = .ok true t)

/-- A positive journal read needs an authentic earlier command on a
missing link. The protected history relates its commit to this read.
No assumption about availability at the later command is used. -/
theorem acknowledged {journal : NativePublication.Journal} {target : Destination}
    {result : Completed} {s t : Token}
    (ok : NativePublication.publish journal target result s = .ok true t)
    (history : ∀ ref v, journal.read result s = .ok (some ref) v →
      ∃ original start u stop,
        original.read result start = .ok none u ∧
        NativePublication.publish original target result start = .ok true stop ∧
        ∀ saved y, original.accepted result saved y stop → saved = ref) :
    ∃ current registry tag b, Acknowledged journal target result current registry tag s b t := by
  rcases publish_at_capture ok with ⟨registry, key, ref, v, configured, _, read, matched⟩ |
    ⟨current, registry, tag, b, fresh⟩
  · obtain ⟨original, start, _, stop, missing, published, link⟩ := history ref v read
    rcases publish_at_capture published with ⟨_, _, _, _, _, _, previous, _⟩ |
      ⟨current, other, tag, b, fresh⟩
    · rw [missing] at previous
      cases previous
    have same := fresh.1.1
    have registryEq := configured.1.symm.trans same.1
    have keyEq := configured.2.symm.trans same.2
    obtain ⟨_, _, _, _, _, _, _, accepted⟩ := fresh.2.2.2
    have saved := link _ _ accepted
    subst registry key ref
    exact ⟨current, other, tag, b, ok, original, start, stop, fresh, .inr ⟨v, read, matched⟩⟩
  · exact ⟨current, registry, tag, b, ok, journal, s, t, fresh, .inl ⟨rfl, rfl, rfl⟩⟩

/-- A fresh successful command has its own acceptance. For a retry, an
insertion from the protected history can establish the original link
even if that call returned an I/O error instead of a positive reply. -/
def linked (inserted : LinkEvidence) : LinkEvidence := fun original result ref y stop =>
  original.accepted result ref y stop ∨
    (inserted original result ref y stop ∧
      ∃ cause, original.replied result ref y (.error cause stop))

/-- Relate a replay read to the exact command that inserted this link.
Only a replay needs history. The provider identifies the original write. -/
def InsertionHistory (inserted : LinkEvidence) (journal : NativePublication.Journal)
    (target : Destination) (result : Completed) (s : Token) : Prop :=
  ∀ ref v, journal.read result s = .ok (some ref) v →
  ∃ original start y stop, Issued original target result ref start y ∧
    inserted original result ref y stop ∧
    (NativePublication.publish original target result start = .ok true stop ∨
      ∃ cause, NativePublication.publish original target result start = .error cause stop)

/-- The history identifies the exact insertion and the issuing command,
separately from its return value. Neither a byte-identical copied row
nor an operation returning an error establishes that storage premise. -/
theorem acknowledged_inserted {journal : NativePublication.Journal} {target : Destination}
    {result : Completed} {s t : Token} (inserted : LinkEvidence)
    (ok : NativePublication.publish journal target result s = .ok true t)
    (history : InsertionHistory inserted journal target result s) :
    ∃ current registry tag b, Acknowledged journal target result current registry tag s b t
      (linked inserted) := by
  rcases publish_at_capture ok with ⟨registry, key, ref, v, configured, _, read, matched⟩ |
    ⟨current, registry, tag, b, fresh⟩
  · obtain ⟨original, start, y, stop, issued, stored, answer⟩ := history ref v read
    obtain ⟨other, current, tag, u, x, targetEq, scope, saved, missing, live, a, b, captured⟩ :=
      issued.capture
    have registryEq := configured.1.symm.trans targetEq.1
    have keyEq := configured.2.symm.trans targetEq.2
    subst registry key ref
    rw [← current.exactRoot] at captured
    refine ⟨current, other, tag, b, ok, original, start, stop,
      ⟨receiving_capture targetEq captured, (capture_result captured).2.1, scope,
        u, x, y, a, missing, live, captured, ?_⟩, .inr ⟨v, read, matched⟩⟩
    have reply := issued.reply
    rcases answer with accepted | ⟨cause, lost⟩
    · rw [accepted] at reply
      exact .inl reply
    · rw [lost] at reply
      exact .inr ⟨stored, cause, reply⟩
  · obtain ⟨receiving, selector, scope, v, x, y, a, read, live, captured, accepted⟩ := fresh
    exact ⟨current, registry, tag, b, ok, journal, s, t,
      ⟨receiving, selector, scope, v, x, y, a, read, live, captured, .inl accepted⟩,
      .inl ⟨rfl, rfl, rfl⟩⟩

local notation "View" => DestinationObservation Artifact String

/-- The verification command and final recursive read jointly certify the
recorded closure at capture. No journal timestamp serves as that read. -/
theorem Acknowledged.at_capture {journal target result current registry tag s b t evidence}
    (ack : Acknowledged journal target result current registry tag s b t evidence)
    {view : View} (meaning : Interprets registry tag current.retained b view) :
    Present current.retained.observation view ∧
    required current.retained.observation ⊆ view.accepted := by
  obtain ⟨_, _, _, _, accepted, _⟩ := ack
  obtain ⟨_, _, _, _, _, _, captured, _⟩ := accepted.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, verify, last, same⟩ := capture_calls captured
  obtain ⟨rows, trusted⟩ := meaning _ _ _ _ verify last
  exact present_of_coherent (verified_rows same rows trusted)

/-- Carry the recorded roots to one receiving view through zero or more
changes of protection. The caller identifies these views with actual
observations. This relation alone does not date them or promise acceptance
between them. -/
def ProtectedUntil (receipt : PublicationEvidence.Receipt) : View → View → Prop :=
  Relation.ReflTransGen fun before after =>
    ∃ active, Protected {a | a ∈ receipt.roots} active before after

/-- Each handoff preserves the registered closure, including its direct references. -/
theorem ProtectedUntil.present {receipt first last}
    (steps : ProtectedUntil receipt first last) (initial : Present receipt first) :
    Present receipt last := by
  induction steps with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨_, protectedStep⟩ := step
    exact ih.next protectedStep

/-- A prior acknowledgement cannot supply protection to a later observation
missing even one dependency. Another root can still be live there. -/
theorem Acknowledged.dropped {journal target result current registry tag s b t evidence}
    (ack : Acknowledged journal target result current registry tag s b t evidence)
    {first last : View} (meaning : Interprets registry tag current.retained b first)
    {object : Artifact} (needed : object ∈ required current.retained.observation)
    (gone : last.resolve object.path = none) :
    ¬ ProtectedUntil current.retained.observation first last := by
  intro steps
  have found := (steps.present (ack.at_capture meaning).1 object needed).1
  rw [gone] at found
  cases found

/-- Equal endpoint observations admit the empty path. Removing one required
registration at an intervening cut rules out a protected path through that
cut even when policy accepts every object there. -/
theorem Acknowledged.temporary_loss {journal target result current registry tag s b t evidence}
    (ack : Acknowledged journal target result current registry tag s b t evidence)
    {first : View} (meaning : Interprets registry tag current.retained b first)
    {object : Artifact} (needed : object ∈ required current.retained.observation) :
    let gap := {first with
      resolve := fun p => if p = object.path then none else first.resolve p
      accepted := Set.univ }
    let receipt := current.retained.observation
    ProtectedUntil receipt first first ∧
      ¬ (ProtectedUntil receipt first gap ∧ ProtectedUntil receipt gap first) := by
  intro gap receipt
  exact ⟨Relation.ReflTransGen.refl, fun path =>
    ack.dropped meaning needed (last := gap) (by simp [gap]) path.1⟩

/-- Interpret each acknowledged capture at its own final query. Each
output can reach the common receiving view in a different number of
steps, with different active GC roots at each step. Joint publication
at that view requires one allowed interpretation for all results and
acceptance there of every object in their captured closures. -/
theorem acknowledged_shared_cut_iff {Fact : Type*} {evidence : LinkEvidence}
    (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (drv : String) (names : Set String)
    (result : names → Completed) (target : Destination)
    (current : ∀ i, Current target (result i)) (view : View)
    (selection : ∀ i, (result i).receipt.result.derivationPath = drv ∧
      (result i).receipt.result.outputName = i.val)
    (reads : ∀ i, ∃ journal registry tag s b t first,
      Acknowledged journal target (result i) (current i) registry tag s b t evidence ∧
      Interprets registry tag (current i).retained b first ∧
      ProtectedUntil (current i).retained.observation first view) :
    (fun i => (result i).receipt.result.artifact) ∈
      directResults allowed (fun _ => none) drv [] names view facts ↔
    (∃ interpretation ∈ allowed facts, ∀ i,
      interpretation.output (result i).receipt.result.derivationPath
        (result i).receipt.result.outputName = some (result i).receipt.result.artifact) ∧
    ∀ i, required (current i).retained.observation ⊆ view.accepted := by
  let answer := fun i => (result i).receipt.result.artifact
  change (answer ∈ Hydra.Realization.admissibleResults allowed (fun _ => none) drv [] names facts ∧
    AddressedClosure.usable view.references view.resolve view.accepted (Set.range answer)) ↔ _
  rw [Hydra.Realization.mem_admissibleResults_iff, usable_range_iff]
  apply and_congr
  · simp only [Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq,
      exists_eq_left', fun i => (selection i).1, fun i => (selection i).2, answer]
  · apply forall_congr'
    intro i
    obtain ⟨_, _, _, _, _, _, _, ack, interpreted, protectedView⟩ := reads i
    have present := protectedView.present (ack.at_capture interpreted).1
    have roots : {a | a ∈ (current i).retained.observation.roots} = ({answer i} : Set Artifact) := by
      ext a
      simp [(current i).exactRoot, answer]
    rw [← roots]
    constructor
    · intro usable
      have resolved := ((AddressedClosure.usable_iff_resolved_usable_and_total
        _ _ _ _ view.resolved.refersTo (fun _ _ => Iff.rfl)).mp usable).1
      have closure : referenceClosure view.resolved.refersTo
          {a | a ∈ (current i).retained.observation.roots} = required (current i).retained.observation :=
        present.transfer.exact.2.1
      rw [Availability.usable_iff, closure] at resolved
      exact resolved
    · exact fun accepted => (present.transfer_iff.mpr accepted).exact.1

/-- Each capture already describes the common receiving view or reaches it
in one protected step. -/
theorem acknowledged_publication_iff {Fact : Type*} {evidence : LinkEvidence}
    (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact))
    (facts : Set Fact) (drv : String) (names : Set String)
    (result : names → Completed) (target : Destination)
    (current : ∀ i, Current target (result i)) (view : View)
    (selection : ∀ i, (result i).receipt.result.derivationPath = drv ∧
      (result i).receipt.result.outputName = i.val)
    (reads : ∀ i, ∃ journal registry tag s b t first,
      Acknowledged journal target (result i) (current i) registry tag s b t evidence ∧
      Interprets registry tag (current i).retained b first ∧
      (first = view ∨ ∃ active, Protected {a | a ∈ (current i).retained.observation.roots}
        active first view)) :
    (fun i => (result i).receipt.result.artifact) ∈
      directResults allowed (fun _ => none) drv [] names view facts ↔
    (∃ interpretation ∈ allowed facts, ∀ i,
      interpretation.output (result i).receipt.result.derivationPath
        (result i).receipt.result.outputName = some (result i).receipt.result.artifact) ∧
    ∀ i, required (current i).retained.observation ⊆ view.accepted := by
  apply acknowledged_shared_cut_iff (evidence := evidence) allowed facts drv names result target
    current view selection
  intro i
  obtain ⟨_, _, _, _, _, _, _, ack, meaning, carry⟩ := reads i
  refine ⟨_, _, _, _, _, _, _, ack, meaning, ?_⟩
  rcases carry with rfl | step
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single step

open private publishCompleted Pool.completed from HydraWeb.Jobsets.NativeWorker
open private completed selected from HydraWebLaws.Jobsets.NativeAttribution.Display

private theorem checked_publication {remote : RemoteConfig} {pool : Pool} {store key job output}
    {s t : Token} (mode : Pool.store pool = .inr store)
    (ok : remote.advanceWorker pool key job output s = .ok () t) :
    ∃ result u, publishCompleted pool store key job output result u = .ok true t := by
  unfold RemoteConfig.advanceWorker at ok
  obtain ⟨result, _, advanced, done⟩ := Hydra.EST.bind_ok.mp ok
  cases result <;> cases done
  split at advanced
  · unfold Pool.advanceGranted at advanced
    obtain ⟨⟨_, _⟩, _, _, advanced⟩ := Hydra.EST.bind_ok.mp advanced
    obtain ⟨grant, _, _, advanced⟩ := Hydra.EST.bind_ok.mp advanced
    cases grant <;> try cases advanced
    rw [mode] at advanced
    obtain ⟨_, _, _, accepted⟩ := Hydra.EST.bind_ok.mp advanced
    exact ⟨_, _, accepted⟩
  · unfold Pool.advance at advanced
    rw [mode] at advanced
    obtain ⟨_, _, _, accepted⟩ := Hydra.EST.bind_ok.mp advanced
    exact ⟨_, _, accepted⟩

/-- A completed native step with publication installed need not be a
publication. Split at the actual terminal observation. On success the
selected call and publication are for the same recovered worker result. -/
theorem advanceWorker_publication {remote : RemoteConfig} {pool : Pool} {store pub scope}
    {key job output} {s t : Token} (mode : Pool.store pool = .inr store)
    (installed : Pool.publication pool = some pub)
    (dynamic : (Pool.config pool).dynamicScope = some scope)
    (ok : remote.advanceWorker pool key job output s = .ok () t) :
    (∃ u status, Pool.completed pool store key job output u = .ok (status, none) t ∧
      status ≠ .terminal .succeeded) ∨
    ∃ result expected offer u v,
      NativePublication.readCompleted store (LiveAdmission.Placement.firstCall offer key) u =
        .ok (.terminal .succeeded, some result) v ∧
      NativePublication.publish (Publication.journal pub) (Publication.destination pub) result v =
        .ok true t ∧
      result.handle.key = key ∧ offer.claimant = 0 ∧ offer.operation = 0 ∧
      expected.profile = scope.key ∧
      LaunchDescriptor.encode expected = .ok result.handle.dispatch.descriptor ∧
      expected.derivationPath = job.drvPath ∧ expected.outputName = output ∧
      (LaunchDescriptor.decode result.handle.dispatch.descriptor = .ok (.exact expected) →
        result.receipt.result.derivationPath = job.drvPath ∧ result.receipt.result.outputName = output) := by
  obtain ⟨prior, u, done⟩ := checked_publication mode ok
  unfold publishCompleted at done
  rw [installed] at done
  obtain ⟨⟨status, answer⟩, v, seen, done⟩ := Hydra.EST.bind_ok.mp done
  dsimp only at done
  split at done
  · cases answer with
    | none => cases done
    | some result =>
      obtain ⟨success, _, published, done⟩ := Hydra.EST.bind_ok.mp done
      cases success <;> cases done
      obtain ⟨expected, offer, chosen, offered, read⟩ := completed seen
      obtain ⟨drv, name, profile, _, _, _, _, encoded, claimant, operation⟩ := selected dynamic chosen offered
      obtain ⟨_, _, _, _, _, _, _, _, handle, _⟩ := readCompleted_exact read
      refine .inr ⟨result, expected, offer, u, v, read, published, ?_, claimant, operation,
        profile, ?_, drv, name, ?_⟩
      · rw [handle]; rfl
      · rw [handle]; exact encoded
      intro decoded
      obtain ⟨derivation, selectedOutput, _⟩ := result.receipt.known_output decoded
      exact ⟨derivation.trans drv, selectedOutput.trans name⟩
  · cases done
    have other : status ≠ .terminal .succeeded := by assumption
    cases answer with
    | none => exact .inl ⟨_, _, seen, other⟩
    | some _ =>
      obtain ⟨_, _, _, _, read⟩ := completed seen
      exact (other (readCompleted_exact read).1).elim

/-- A single direct output is published at the verified receiving capture
exactly when one allowed realization supplies that artifact. The command
can be a replay of an earlier insertion whose reply was lost. -/
theorem publish_singleton_iff {Fact : Type*}
    {journal : NativePublication.Journal} {target : Destination} {result : Completed}
    {s t : Token} {drv output : String} (inserted : LinkEvidence)
    (ok : NativePublication.publish journal target result s = .ok true t)
    (history : InsertionHistory inserted journal target result s)
    (selection : result.receipt.result.derivationPath = drv ∧ result.receipt.result.outputName = output) :
    ∃ current registry tag b, Acknowledged journal target result current registry tag s b t
        (linked inserted) ∧
      ∀ view, Interprets registry tag current.retained b view →
        ∀ (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact)) facts,
          (fun _ => result.receipt.result.artifact) ∈
            directResults allowed (fun _ => none) drv [] {output} view facts ↔
          ∃ interpretation ∈ allowed facts,
            interpretation.output drv output = some result.receipt.result.artifact := by
  obtain ⟨current, registry, tag, b, ack⟩ := acknowledged_inserted inserted ok history
  refine ⟨current, registry, tag, b, ack, ?_⟩
  intro view meaning allowed facts
  have exactSelection (i : ({output} : Set String)) : result.receipt.result.derivationPath = drv ∧
      result.receipt.result.outputName = i.val :=
    ⟨selection.1, selection.2.trans (Set.mem_singleton_iff.mp i.property).symm⟩
  rw [acknowledged_publication_iff (evidence := linked inserted) allowed facts drv {output}
    (fun _ => result) target (fun _ => current) view exactSelection
    (fun _ => ⟨journal, registry, tag, s, b, t, view, ack, meaning, .inl rfl⟩)]
  have : Nonempty ({output} : Set String) := ⟨⟨output, rfl⟩⟩
  simp only [selection.1, selection.2, forall_const, (ack.at_capture meaning).2, and_true]

/-- The ordinary gateway and registration codec round trip this particular
positive job. Sharded evidence has a different envelope. -/
def OrdinaryCodec (job : Iets.Job) : Prop :=
  ∃ text json, String.fromUTF8? (WorkEvidence.encode job.drvPath job.outputs) = some text ∧
    Lean.Json.parse text = .ok json ∧ (json.getObjVal? "parent").isOk = false ∧
    Lean.fromJson? json = .ok (⟨job.drvPath, job.outputs, none⟩ : WorkEvidence)

private theorem decode_job {item : Intent} {job : Iets.Job} {s t : Token} {decoded : WorkEvidence}
    (codec : OrdinaryCodec job) (encoded : item.evidence = WorkEvidence.encode job.drvPath job.outputs)
    (read : WorkEvidence.decode item s = .ok decoded t) :
    decoded = ⟨job.drvPath, job.outputs, none⟩ := by
  obtain ⟨text, json, valid, parsed, ordinary, accepted⟩ := codec
  simp only [WorkEvidence.decode, encoded, valid] at read
  erw [Hydra.EST.bind_of_ok _ (show IO.ofExcept (Lean.Json.parse text) s = .ok json s by rw [parsed]; rfl)] at read
  simp only [ordinary, Bool.false_eq_true, ↓reduceIte] at read
  erw [Hydra.EST.bind_of_ok _ (show IO.ofExcept (Lean.fromJson? json) s =
    .ok (⟨job.drvPath, job.outputs, none⟩ : WorkEvidence) s by rw [accepted]; rfl)] at read
  cases read
  rfl

/-- Matching the path is insufficient when the receiving store resolves
it to a different NAR in the same interpreted view. -/
theorem Receiving.reject_stale {target result root pin registry tag t}
    (read : Receiving target result root pin registry tag t)
    {view : DestinationObservation Artifact String} {other : Artifact}
    (meaning : Interprets registry tag pin t view)
    (resolved : view.resolve other.path = some other)
    (same : other.path = root.path) (changed : other ≠ root) : False := by
  rw [same] at resolved
  exact changed (Option.some.inj (resolved.symm.trans (read.2.2.2 view meaning).1))

/-- An exact worker receipt, the gateway's displayed fields and a single
receiving observation. The terminal bytes and live store evidence are
separate, even on a replay of the same assignment. -/
def AtDestination (x : Sample) (job : Iets.Job) (route : DynamicScope)
    (pool : Pool) (build : Jobset.Build) (info : Jobset.Publication) (path : String) : Prop :=
  build.selection = ⟨x.name, x.output⟩ ∧ build.status = .succeeded ∧
  build.derivationPath = job.drvPath ∧ x.receipt.result.derivationPath = job.drvPath ∧
  x.receipt.result.outputName = x.output ∧ x.receipt.result.path = path ∧
  Outputs.agrees job.outputs x.output path = true ∧
  ∃ pub result current expected store s t u registry tag b,
    Pool.publication pool = some pub ∧ info = ⟨(Publication.destination pub).name, true, none⟩ ∧
    Pool.store pool = .inr store ∧ store.read x.handle.key s = .ok (.terminal (.succeeded x.bytes)) t ∧
    result.handle = x.handle ∧ result.receipt.result = x.receipt.result ∧
    LaunchDescriptor.decode x.handle.dispatch.descriptor = .ok (.exact expected) ∧
    expected.profile = route.key ∧ expected.originStore = some route.originStore ∧
    expected.targetStore = some route.targetStore ∧
    NativePublication.observe (Publication.journal pub) (Publication.destination pub) result u =
      .ok (some current) b ∧
    ∃ final, Receiving (Publication.destination pub) result x.receipt.result.artifact
      current.retained registry tag final

open ReportMaterialization
open RemoteEvaluationWork (Descriptor)
local notation "Event" => Iets.Report × String
local notation "Checkpoint" => Core.State ByteArray Nat String (Array String) Event Iets.Job Iets.Diagnostic EvaluationOutcome
local notation "Page" => Core.Progress ByteArray Nat String (Array String) Event Iets.Job Iets.Diagnostic EvaluationOutcome String ByteArray
local notation "Register" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Note" => Intent → Key → IO Unit
local notation "Reader" => Journal.Reader ByteArray Event EvaluationOutcome

variable {r : DurableReceipt} {x : Sample} {scope : Hydra.Web.Jobsets.Scope} {token authority : String}
  {pool : EvaluationAdmission.Pool} {endpoint : Hydra.Evaluator.Grpc.Endpoint} {reconstructionBytes : Nat}
  {p : EvaluationAdmission.Producer} {s t u v : Token} {registry : Register} {note : Note}
  {reader : Reader} {prior : Checkpoint} {limit : Nat} {progress : Page} {a b : Token}

/-- Follow a single registration returned by the materializer into the
gateway read of that same intent and key. The original input, registry
and worker histories must be anchored independently of the displayed
path. The launch descriptor and ordinary job use local codec premises. -/
theorem Seen.at_destination {allocation : JobsetRunRegistry.Allocation} {cut : Cut} {item : Intent}
    {service : RemoteService} {observed : Option RunObservation}
    {native : Pool} {route : DynamicScope} {build : Jobset.Build}
    {info : Jobset.Publication} {path : String} {start stop : Token}
    (seen : Seen allocation cut x) (valid : cut.intents.Valid)
    (address : x.address = (DurableService.scopeBytes scope, token.toUTF8))
    (decoded : DurableService.Decodes scope token x.run r)
    (issued : pool.forRun authority endpoint r reconstructionBytes s = .ok p t)
    (checked : p.checkOpen u = .ok () v)
    (reflected : Reflected cut p u v registry item x.handle.key)
    (anchored : prior.table.source = ⟨r.attempt.invocation.toNat, r.binding.source, r.binding.arguments⟩)
    (applied : Applied r prior reader limit registry note progress a b)
    (selected : (item, x.handle.key) ∈ progress.registrations)
    (worker : Stores.worker (RemoteService.stores service) = some native.observer)
    (dynamic : (Pool.config native).dynamicScope = some route)
    (read : RemoteService.readUnreserved service observed item x.handle.key start = .ok build stop)
    (publication : build.publication = some info) (advertised : build.outputPath = some path)
    (terminal : ∀ store, Pool.store native = .inr store → ∀ raw h assignment i j bytes,
      WorkEvidence.decode item start = .ok raw h →
      store.authority x.handle.key h = .ok (.terminal assignment .succeeded) i →
      store.read x.handle.key i = .ok (.terminal (.succeeded bytes)) j →
      cut.worker.read x.handle.key = .terminal (.succeeded bytes))
    (jobCodec : ∀ job : Iets.Job, item.evidence = WorkEvidence.encode job.drvPath job.outputs →
      OrdinaryCodec job)
    (descriptorCodec : ∀ (expected : LaunchDescriptor.Expected) descriptor,
      expected.profile = route.key → expected.storeDir = some (Pool.tools native).storeDir.toString →
      expected.originStore = some route.originStore → expected.targetStore = some route.targetStore →
      LaunchDescriptor.encode expected = .ok descriptor →
      LaunchDescriptor.decode descriptor = .ok (.exact expected)) :
    ∃ work : Descriptor, ∃ page z row job,
      work.attempt = x.run.attempt ∧ work.authority = authority ∧
      r.binding.producer.authority = some authority ∧
      work.profileBinding.toUTF8 = r.binding.producer.journalSource ∧
      some work.operation = r.binding.producer.operation ∧
      x.evaluation = ⟨0, none, work.encode⟩ ∧
      reader.readPage work.attempt prior.cursor.next limit a = .ok (.page page) z ∧
      page.attempt = work.attempt ∧ page.source = work.source ∧
      row ∈ page.reports ∧ row.ordinal = x.ordinal ∧ row.report.1.name = x.name ∧
      row.report.1.result = .ok job ∧ (∃ declared, (x.output, declared) ∈ job.outputs) ∧
      progress.state.table.interpret.result.membership x.name =
        some (⟨r.attempt.invocation.toNat, r.binding.source, r.binding.arguments⟩, job) ∧
      item = ⟨x.origin, x.ordinal, x.evidence⟩ ∧
      AtDestination x job route native build info path := by
  obtain ⟨work, page, z, row, job, declared, _, evaluation, _, _, attempt, owner, auth, _,
    profile, operation, reported, pageAttempt, pageSource, member, ordinal, name, answer,
    offer, membership, _, evidence, output, exactItem, _⟩ :=
    seen.from_open valid address decoded issued checked reflected applied selected
  rw [anchored] at membership
  refine ⟨work, page, z, row, job, attempt, owner, auth, profile, operation, evaluation,
    reported, pageAttempt, pageSource, member, ordinal, name, answer, ⟨declared, offer⟩,
    membership, exactItem, ?_⟩
  obtain ⟨raw, store, pub, result, live, assignment, bytes, expected, h, i, j, k,
    parsed, stores, configured, won, recorded, _, captured, _, _, accepted, selection, success,
    _, drv, destination, displayed, encoded, _, _, routeKey, dir, origin, target, _, agrees⟩ :=
      published worker dynamic read publication advertised
  have encodedJob : item.evidence = WorkEvidence.encode job.drvPath job.outputs := by
    rw [exactItem]; exact evidence
  have jobEq := decode_job (jobCodec job encodedJob) encodedJob parsed
  have descriptor := descriptorCodec expected _ routeKey dir origin target encoded
  obtain ⟨receiptDrv, _, pathEq⟩ := agrees descriptor
  have shared := terminal store stores raw h assignment i j bytes parsed won recorded
  obtain ⟨handle, receipt, _⟩ := seen.matches_read live recorded (by
    intro decision returned
    rw [recorded] at returned
    cases returned
    exact shared) accepted
  have bytesEq : x.bytes = bytes := by
    have same := seen.terminal.symm.trans shared
    cases same
    rfl
  rw [jobEq] at drv pathEq
  rw [exactItem] at selection pathEq
  have buildDrv : build.derivationPath = job.drvPath := drv
  obtain ⟨receiver, tag, final, proof⟩ := receiving captured
  refine ⟨selection, success, buildDrv, ?_, output, ?_, pathEq, pub, result, live, expected,
    store, i, j, k, receiver, tag, stop, configured, destination, stores, ?_, handle.symm,
    receipt.symm, ?_, routeKey, origin, target, captured, final, ?_⟩
  · rw [receipt, receiptDrv, buildDrv]
  · rw [receipt, displayed]
  · rw [bytesEq]; exact recorded
  · rw [handle]; exact descriptor
  · rw [receipt]; exact proof

end Hydra.Web.Jobsets.NativeAttribution
