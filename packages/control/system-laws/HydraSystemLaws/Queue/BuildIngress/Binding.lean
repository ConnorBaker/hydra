module

public import HydraAdmissionLaws.LiveAdmission
public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraFoundationProof.WP
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueueLaws.BuildIngress
public import HydraQueueLaws.BuildIngress.Storage
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraQueueRpcLaws.BuildIngress
public import HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraWorker.ExecutionAuthority.CompletionHistory
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraQueue.BuildIngress
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueRpcLaws.BuildIngress
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerLaws.WorkerDispatch.RecoveredReport

/-! Scoped backend-neutral BuildIngress operations parameterized by `Storage`:
Submit and Observe identify configured lookups, registration calls, and
observed grant pages without depending on SQLite. Matching observations to
one protected database history requires an independent deployment argument. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Protocol.AuthorityCall
open Hydra.WP Std.WP
open Lean (Json)

section Laws

variable (S : Storage) {scope : Scope} {service : Service} {a b u v : World}
  {config : S.Config} {id : Identity} {build : Build} {key : Key}
  {db : S.Backend} {targets : Array (Build × ByteArray)}

/-- The configured read supplies the expected-key check for the
projected response. This proves neither persistent history nor delivery. -/
public theorem observe_answered {q : Query} {result : Observation}
    (configured : S.openService config u = .ok (scope, service) v)
    (called : Invoked scope service.observe q.id q.expected result a b) (old) :
    Answered (ObservedAt scope service a b) q old [(q, result)] (q, result) := by
  obtain ⟨_, _, hcfg⟩ := S.selected configured
  exact answered_iff.mpr ⟨rfl, ⟨rfl, (S.observe_ok hcfg called.2).1⟩, called⟩

/-- Registration reads use the stored target after checking its evidence,
even when the current approval list has changed. -/
public theorem registered_local {expected : Option Key} {decision grant}
    (configured : S.openService config u = .ok (scope, service) v)
    (called : Invoked scope service.observe id expected (.registered key build decision grant) a b) :
    LocalBuild build := by
  obtain ⟨_, _, hcfg⟩ := S.selected configured
  obtain ⟨_, _, _, _, _, lookup, _⟩ :=
    (S.observe_ok hcfg called.2).2 key build decision grant rfl
  obtain ⟨_, stored⟩ := S.stored_lookup lookup
  exact S.local_stored stored

private def Indexed (db : S.Backend) (id : Identity) (build : Build) (key : Key)
    (bytes : ByteArray) (a b : World) : Prop :=
  ∃ json, S.lookup db id a = .ok (some (build, key, json)) b ∧ S.Stored db build json bytes

/-- The exact evidence behind a registered submission. An existing lookup
replays its own bytes. On a miss the configured approval must contain the
attempted build and evidence. A conflict needs a second lookup, whose
winning bytes may differ from the attempted placement evidence. -/
public def SubmittedBy (config : S.Config) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray) (a b : World) : Prop :=
  ∃ db targets, S.Configured config scope service db targets ∧
    (Indexed S db id build key bytes a b ∨
    ∃ mid attempted, S.lookup db id a = .ok none mid ∧
      targets.find? (·.1 == build) = some (build, attempted) ∧
      ((bytes = attempted ∧ S.ensured db id attempted (.registered key) mid b) ∨
       ∃ cut, S.ensured db id attempted .conflict mid cut ∧ Indexed S db id build key bytes cut b))

/-- A registered Observe starts with the checked lookup of this build
and key. Its later decision and grant come from a separate read. -/
public def ObservedBy (config : S.Config) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray) (a : World) : Prop :=
  ∃ db targets mid, S.Configured config scope service db targets ∧ Indexed S db id build key bytes a mid

/-- Shared evidence identifies the exact submitted build, even for an initial
miss, a replay or a second lookup after another writer won the race. -/
public theorem SubmittedBy.same_build {S : Storage} {config next : S.Config}
    {scope scope' : Scope} {service other : Service}
    {id : Identity} {build found : Build} {key : Key}
    {bytes : ByteArray} {a b c : World}
    (submitted : SubmittedBy S config scope service id build key bytes a b)
    (observed : ObservedBy S next scope' other id found key bytes c) :
    found = build := by
  obtain ⟨_, _, _, _, _, _, hit⟩ := observed
  apply Option.some.inj
  rw [← S.stored_frozen hit]
  obtain ⟨_, _, opened, ⟨_, _, hs⟩ | ⟨_, _, _, selected, ⟨rfl, _⟩ | ⟨_, _, _, _, hc⟩⟩⟩ := submitted
  exacts [S.stored_frozen hs, S.configured_frozen opened selected, S.stored_frozen hc]

/-- A registered Submit comes from precisely the requested build. A
successful ensure need not have allocated a fresh identifier. -/
public theorem submit_origin
    (configured : S.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.submit id build (.registered key) a b) :
    ∃ bytes, SubmittedBy S config scope service id build key bytes a b := by
  obtain ⟨db, targets, opened⟩ := S.selected configured
  rcases S.submit_ok opened invoked.2 with ⟨_, _, json, looked, returned⟩ |
    ⟨mid, looked, ⟨_, h, _⟩ | ⟨bytes, picked, ⟨h, _⟩ | ⟨_, h, issued⟩ | ⟨cut, _, _, json, issued, read, returned⟩⟩⟩
  · obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp returned
    exact ⟨_, db, targets, opened, .inl ⟨json, looked, (S.stored_lookup looked).choose_spec⟩⟩
  · cases h
  · cases h
  · cases h
    exact ⟨bytes, db, targets, opened, .inr ⟨mid, bytes, looked, picked, .inl ⟨rfl, issued⟩⟩⟩
  · obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp returned
    exact ⟨_, db, targets, opened, .inr ⟨mid, bytes, looked, picked, .inr ⟨cut, issued, json, read, (S.stored_lookup read).choose_spec⟩⟩⟩

/-- A registered read honors the expected key and returns the indexed
binding. The saved build need not still appear among the approved targets. -/
public theorem observe_origin {expected : Option Key} {decision grant}
    (configured : S.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected
      (.registered key build decision grant) a b) :
    (∀ k, expected = some k → k = key) ∧
      ∃ bytes, ObservedBy S config scope service id build key bytes a := by
  obtain ⟨db, targets, opened⟩ := S.selected configured
  have obs := S.observe_ok opened invoked.2
  obtain ⟨mid, json, _, _, _, lookup, _⟩ := obs.2 key build decision grant rfl
  exact ⟨obs.1, _, db, targets, mid, opened, json, lookup, (S.stored_lookup lookup).choose_spec⟩

open RealizationInventory ReportMaterialization
open DurableQueue (firstRealization lastRealization)

/-- One complete ordered image at a storage transaction boundary. The
inventory checker replays allocations in the configured unsigned range. -/
public structure Snapshot where
  /-- All registration rows in allocation order. -/
  rows : Array Row
  /-- Reference registry at this cut. -/
  model : Model
  /-- Replay the rows inside the named realization range. -/
  checked : Inventory.check firstRealization lastRealization rows = some model

/-- The original approval used at first allocation. The deployment supplies
the principal and policy applicable to this key and scoped token. An
unseen commit needs no successful application reply. -/
public def Approved (allows : Key → Identity → S.Config → Prop) (id : Identity)
    (bytes : ByteArray) (key : Key) : Prop :=
  ∃ config service db targets u v work,
    allows key id config ∧ S.openService config u = .ok (id.toScope, service) v ∧
    S.Configured config id.toScope service db targets ∧
    targets.find? (·.1 == work) = some (work, bytes)

/-- Trust only an append-only inventory whose direct rows have an original
policy witness. A fresh policy on a replacement need not allow a replay. -/
@[expose] public def Protected (allows : Key → Identity → S.Config → Prop) (cut : Snapshot) : Prop :=
  ∀ id bytes key, (directIntent id bytes, key) ∈ cut.rows → Approved S allows id bytes key

@[expose] public def Snapshot.Extends (earlier later : Snapshot) : Prop :=
  Inventory.continues firstRealization lastRealization earlier.rows later.rows = true

open Hydra.Protocol.ReportMaterialization (recorded)

public theorem Snapshot.Extends.trans {early mid late : Snapshot}
    (left : early.Extends mid) (right : mid.Extends late) : early.Extends late := by
  simp only [Snapshot.Extends, Inventory.continues, Bool.and_eq_true, decide_eq_true_eq] at left right ⊢
  exact ⟨⟨left.1.1, right.1.2⟩, left.2.trans right.2⟩

public theorem Snapshot.Extends.keeps {early late : Snapshot} (later : early.Extends late)
    {bytes : ByteArray} (seen : recorded early.model (directIntent id bytes) key) :
    recorded late.model (directIntent id bytes) key := by
  obtain ⟨_, _, _, left, right, _, suffix⟩ := Inventory.continues_history later
  cases Option.some.inj (early.checked.symm.trans left); cases Option.some.inj (late.checked.symm.trans right)
  exact suffix ▸ Runtime.history_keeps _ _ _ _ seen

/-- Map the local transaction boundaries of this application call to
images on one protected history. -/
public def Transactions (config : S.Config) (scope : Scope) (service : Service)
    (id : Identity) (cut : World → Snapshot) : Prop :=
  ∀ db targets, S.Configured config scope service db targets →
    (∀ a b, S.lookup db id a = .ok none b →
      ∃ seen : Snapshot, (cut a).Extends seen ∧ seen.Extends (cut b) ∧
        seen.model.bindings (directIntent id ByteArray.empty).origin = none) ∧
    (∀ build key bytes a b, Indexed S db id build key bytes a b →
      ∃ seen : Snapshot, (cut a).Extends seen ∧ seen.Extends (cut b) ∧
        (directIntent id bytes, key) ∈ seen.rows) ∧
    (∀ work bytes result a b, targets.find? (·.1 == work) = some (work, bytes) →
      S.ensured db id bytes result a b →
      ∃ before after : Snapshot, (cut a).Extends before ∧
        before.model.ensure (lastRealization.toNat + 1) (directIntent id bytes) =
          (result, after.model) ∧ before.Extends after ∧ after.Extends (cut b))

/-- The first hit, the successful write and the second hit after a racing
conflict all establish the same binding at callback return. -/
public theorem SubmittedBy.retained {S : Storage} {config : S.Config}
    {scope : Scope} {service : Service} {id : Identity} {build : Build} {key : Key}
    {bytes : ByteArray} {a b : World} {cut : World → Snapshot}
    (submitted : SubmittedBy S config scope service id build key bytes a b)
    (tx : Transactions S config scope service id cut) :
    (cut a).Extends (cut b) ∧ recorded (cut b).model (directIntent id bytes) key := by
  obtain ⟨db, targets, configured, trace⟩ := submitted
  obtain ⟨miss, read, write⟩ := tx db targets configured
  rcases trace with hit | ⟨mid, attempted, absent, allowed, ⟨rfl, called⟩ | ⟨_, raced, hit⟩⟩
  · obtain ⟨seen, prior, later, present⟩ := read _ _ _ _ _ hit
    exact ⟨prior.trans later, later.keeps ((Inventory.check_exact seen.checked _ _).mpr present)⟩
  · obtain ⟨before, after, prior, committed, step, later⟩ := write _ _ _ _ _ allowed called
    obtain ⟨_, first, returned, _⟩ := miss _ _ absent
    exact ⟨(first.trans returned).trans (prior.trans (step.trans later)),
      later.keeps (Runtime.hidden_receipt (initial := before.model) [] committed []).2⟩
  · obtain ⟨_, _, prior, _, step, later⟩ := write _ _ _ _ _ allowed raced
    obtain ⟨_, first, returned, _⟩ := miss _ _ absent
    obtain ⟨seen, next, last, present⟩ := read _ _ _ _ _ hit
    exact ⟨((first.trans returned).trans (prior.trans step)).trans (later.trans (next.trans last)),
      last.keeps ((Inventory.check_exact seen.checked _ _).mpr present)⟩

/-- An indexed winner may have been admitted on a different listener.
A miss followed by a successful ensure uses this listener's approved bytes. -/
public def RegistrationSource (allows : Key → Identity → S.Config → Prop) (config : S.Config)
    (scope : Scope) (service : Service) (id : Identity) (build : Build) (key : Key)
    (bytes : ByteArray) (a b : World) : Prop :=
  ∃ db targets, S.Configured config scope service db targets ∧
    ((∃ s, Indexed S db id build key bytes s b) ∨
      (allows key id config ∧ targets.find? (·.1 == build) = some (build, bytes) ∧
        ∃ mid, S.lookup db id a = .ok none mid ∧
          S.ensured db id bytes (.registered key) mid b))

/-- External permission for the actual allocator transaction. Reads and
conflicts need no new allocation authority. -/
public def MayRegister (allows : Key → Identity → S.Config → Prop) (config : S.Config)
    (scope : Scope) (service : Service) (id : Identity) (a b : World) : Prop :=
  ∀ db targets mid bytes key, S.Configured config scope service db targets →
    S.lookup db id a = .ok none mid → S.ensured db id bytes (.registered key) mid b →
    allows key id config

public theorem SubmittedBy.source {S : Storage} {config : S.Config}
    {scope : Scope} {service : Service} {id : Identity} {build : Build} {key : Key}
    {bytes : ByteArray} {a b : World} {allows : Key → Identity → S.Config → Prop}
    (submitted : SubmittedBy S config scope service id build key bytes a b)
    (permit : MayRegister S allows config scope service id a b) :
    RegistrationSource S allows config scope service id build key bytes a b := by
  obtain ⟨db, targets, opened, trace⟩ := submitted; refine ⟨db, targets, opened, ?_⟩
  rcases trace with hit | ⟨mid, attempted, absent, selected, ⟨rfl, called⟩ | ⟨_, _, read⟩⟩
  · exact .inl ⟨a, hit⟩
  · exact .inr ⟨permit _ _ _ _ _ opened absent called, selected, mid, absent, called⟩
  · exact .inl ⟨_, read⟩

/-- The successful read starts with its own indexed lookup. -/
public theorem ObservedBy.retained {S : Storage} {config : S.Config}
    {scope : Scope} {service : Service} {id : Identity} {build : Build} {key : Key}
    {bytes : ByteArray} {a : World} {cut : World → Snapshot}
    (observed : ObservedBy S config scope service id build key bytes a)
    (tx : Transactions S config scope service id cut) :
    ∃ mid, (cut a).Extends (cut mid) ∧
      recorded (cut mid).model (directIntent id bytes) key := by
  obtain ⟨db, targets, mid, configured, hit⟩ := observed
  obtain ⟨seen, prior, later, found⟩ := (tx db targets configured).2.1 _ _ _ _ _ hit
  exact ⟨mid, prior.trans later, later.keeps ((Inventory.check_exact seen.checked _ _).mpr found)⟩

/-- After a hidden commit, replacements must continue the same checked
prefix. This gives both key uniqueness and replay independent of capacity. -/
public theorem Snapshot.confirmed {S : Storage} {allows : Key → Identity → S.Config → Prop}
    {early late : Snapshot} {id : Identity} {key : Key} {bytes : ByteArray}
    (protectedRows : Protected S allows late)
    (earlier : recorded early.model (directIntent id bytes) key)
    (later : early.Extends late) :
    late.model.Valid ∧ Approved S allows id bytes key ∧
      ∀ upper, late.model.ensure upper (directIntent id bytes) = (.registered key, late.model) :=
  have kept := later.keeps earlier
  ⟨(Inventory.check_valid late.checked).2.1,
    protectedRows _ _ _ ((Inventory.check_exact late.checked _ _).mp kept),
    fun upper => late.model.ensure_replay upper _ _ kept⟩

section Grant

/-- The frozen placements and their complete decision page in one Observe call. -/
public def DecisionPage (config : S.Config) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (entry : Authorized.Entry) (g : Option Grant) (offers : Array Offer) (reads : Receipts offers)
    (a b : World) : Prop :=
  ∃ db targets mid json,
    S.Configured config scope service db targets ∧
    S.lookup db id a = .ok (some (build, key, json)) mid ∧ S.Stored db build json bytes ∧
    S.DecodedPlacements db json offers ∧
    S.RunDecisionPage db id key offers entry g reads mid b

/-- The page including a winning grant. -/
public def GrantPage (config : S.Config) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (entry : Authorized.Entry) (g : Grant) (offers : Array Offer) (reads : Receipts offers)
    (a b : World) : Prop :=
  DecisionPage S config scope service id build key bytes entry (some g) offers reads a b

/-- The indexed placement and the corresponding receipt check in the same
invocation. -/
public def Compared (config : S.Config) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (entry : Authorized.Entry) (g : Grant) (p : Offer) (a b : World) : Prop :=
  ∃ (offers : Array Offer) (reads : Receipts offers) (i : Fin offers.size),
    GrantPage S config scope service id build key bytes entry g offers reads a b ∧
    offers[i] = p ∧ p.operation = g.operation ∧ reads[i] = some (.recorded (.granted g.assignment))

/-- The winning row names the claimant of the very offer whose indexed
receipt matched, even when a different claimant holds another assignment. -/
public theorem Compared.claimant {S : Storage} {config : S.Config}
    {scope : Scope} {service : Service} {id : Identity} {build : Build} {key : Key}
    {bytes : ByteArray} {entry : Authorized.Entry} {g : Grant} {p : Offer} {a b : World}
    (comparison : Compared S config scope service id build key bytes entry g p a b) :
    ∃ offers reads, GrantPage S config scope service id build key bytes entry g offers reads a b ∧
      p ∈ offers ∧ S.WinnerRow offers key entry g p := by
  obtain ⟨offers, reads, i, page, indexed, operation, _⟩ := comparison
  have mem := Array.mem_of_getElem indexed
  have ⟨_, _, _, _, _, _, _, _, ran⟩ := page
  exact ⟨offers, reads, page, mem, (S.singleton_page_some ran).2 p mem operation⟩

/-- Every registered observation, including an unassigned one, reads the
decision and all indexed comparisons in one decision-page transaction. -/
public theorem decision_read {config : S.Config} {scope : Scope} {service : Service}
    {id : Identity} {expected : Option Key} {key : Key} {build : Build} {decision g}
    {u v a b : World}
    (configured : S.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected
      (.registered key build decision g) a b) :
    ∃ bytes entry offers reads,
      DecisionPage S config scope service id build key bytes entry g offers reads a b ∧
      entry.observe = decision ∧
      ∀ grant, g = some grant →
        ∃ i : Fin offers.size, offers[i].operation = grant.operation ∧
          reads[i] = some (.recorded (.granted grant.assignment)) := by
  obtain ⟨db, targets, opened⟩ := S.selected configured
  obtain ⟨mid, json, offers, entry, reads, hlook, hdec, hpage, hobs, hgrant⟩ :=
    (S.observe_ok opened invoked.2).2 key build decision g rfl
  exact ⟨_, entry, offers, reads,
    ⟨db, targets, mid, json, opened, hlook, (S.stored_lookup hlook).choose_spec, hdec, hpage⟩,
    hobs, hgrant⟩

/-- A checked grant comes from the assignment of the returned entry. The
matching receipt is at the position of the named offer in the saved target. -/
public theorem grant_read {config : S.Config} {scope : Scope} {service : Service}
    {id : Identity} {expected : Option Key} {key : Key} {build : Build} {decision g}
    {u v a b : World}
    (configured : S.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected
      (.registered key build decision (some g)) a b) :
    ∃ bytes entry p, ObservedBy S config scope service id build key bytes a ∧
      Compared S config scope service id build key bytes entry g p a b ∧
      p.operation = g.operation ∧ entry.assignment = some g.assignment ∧ entry.observe = decision := by
  obtain ⟨bytes, entry, offers, reads, page, decisionEq, hit⟩ := decision_read S configured invoked
  have ⟨db, targets, mid, json, opened, lookup, stored, _, ran⟩ := page
  obtain ⟨i, opSame, ir⟩ := hit g rfl
  exact ⟨bytes, entry, offers[i], ⟨db, targets, mid, opened, json, lookup, stored⟩,
    ⟨offers, reads, i, page, rfl, opSame, ir⟩, opSame, (S.singleton_page_some ran).1, decisionEq⟩

/-- The authority and all indexed receipt reads reflect one cut of one ledger. -/
@[expose] public def Reflects (config : S.Config) (scope : Scope) (service : Service)
    (id : Identity) (build : Build) (key : Key) (bytes : ByteArray)
    (ledger : Ledger) (a b : World) : Prop :=
  ∀ entry g offers reads, GrantPage S config scope service id build key bytes entry g offers reads a b →
    ledger.authority key = entry ∧
    reads = offers.toVector.map fun p =>
      ledger.lookupGrantReceipt key p.operation ⟨p.claimant, none, p.descriptor⟩

/-- One read transaction on a named grant authority. The held flag is
a separate observation and can change after a successful resolution. -/
public structure GrantCut where
  /-- The grant projection at the page read. -/
  ledger : Ledger
  /-- Current charge flag by key and operation. -/
  held : Key → UInt64 → Bool

/-- Project the worker history onto the authority queried by BuildIngress. -/
public theorem GrantCut.reachable {cut : GrantCut}
    {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (history : Relation.ReflTransGen Hydra.Completion.GrantRecovery.State.Step .empty worker)
    (same : worker.map Hydra.Completion.Evidenced.Decision.status = cut.ledger) :
    Relation.ReflTransGen GrantRecovery.State.Step .empty cut.ledger := by
  rw [← same]
  exact GrantRecovery.State.map_steps Evidenced.Decision.status history

private def comparison (record : GrantRecovery.Record UInt64 String) (p : Offer) :
    GrantRecovery.Result :=
  if record.request.claimant ≠ p.claimant then .claimantMismatch
  else if record.request.expected ≠ none ∨ record.request.descriptor ≠ p.descriptor then .conflict
  else .recorded record.receipt

private theorem compare_record (record : GrantRecovery.Record UInt64 String) (p : Offer) :
    comparison record p = GrantRecovery.Record.classify record ⟨p.claimant, none, p.descriptor⟩ := by
  obtain ⟨⟨who, expected, descriptor⟩, receipt⟩ := record
  simp only [comparison, GrantRecovery.Record.classify, GrantRecovery.Request.mk.injEq]
  split_ifs <;> grind

/-- Provider boundary for the decision page. -/
public def PageRows (config : S.Config) (scope : Scope) (service : Service)
    (id : Identity) (key : Key) (cut : GrantCut) (b : World) : Prop :=
  ∀ db targets mid (offers : Array Offer) (entry : Authorized.Entry)
      (g : Option Grant) (reads : Receipts offers),
    S.Configured config scope service db targets →
    S.RunDecisionPage db id key offers entry g reads mid b →
    cut.ledger.authority key = entry ∧
    (∀ grant, g = some grant → cut.held key grant.operation = grant.chargeHeld) ∧
    ∀ i : Fin offers.size, reads[i] =
      (cut.ledger.records (key, offers[i].operation)).map (fun record => comparison record offers[i])

/-- Reassemble every scalar read into the complete reference page. -/
public theorem DecisionPage.exact {S : Storage} {config : S.Config}
    {scope : Scope} {service : Service} {id : Identity} {key : Key}
    {build : Build} {bytes : ByteArray} {entry : Authorized.Entry} {g : Option Grant}
    {offers : Array Offer} {reads : Receipts offers} {a b : World} {cut : GrantCut}
    (page : DecisionPage S config scope service id build key bytes entry g offers reads a b)
    (rows : PageRows S config scope service id key cut b) :
    cut.ledger.authority key = entry ∧
    (∀ grant, g = some grant → cut.held key grant.operation = grant.chargeHeld) ∧
    reads = offers.toVector.map fun p =>
      cut.ledger.lookupGrantReceipt key p.operation ⟨p.claimant, none, p.descriptor⟩ := by
  obtain ⟨db, targets, mid, _, opened, _, _, _, run⟩ := page
  obtain ⟨authority, charged, scalar⟩ := rows db targets mid offers entry g reads opened run
  refine ⟨authority, charged, Vector.ext fun i hi => ?_⟩
  rw [Vector.getElem_map]
  simpa only [GrantRecovery.State.lookupGrantReceipt, compare_record, Fin.getElem_fin,
    Array.toVector, Vector.getElem_mk] using scalar ⟨i, hi⟩

public theorem PageRows.reflects {S : Storage} {config : S.Config}
    {scope : Scope} {service : Service} {id : Identity} {key : Key}
    {cut : GrantCut} {b : World}
    (rows : PageRows S config scope service id key cut b) (build bytes a) :
    Reflects S config scope service id build key bytes cut.ledger a b := fun _ _ _ _ page =>
  let ⟨authority, _, exactReads⟩ := DecisionPage.exact page rows; ⟨authority, exactReads⟩

/-- The retained request, the issued dispatch and the selection for all later reads. -/
@[expose] public def SuccessfulOffer (ledger : Ledger) (key : Key) (g : Grant) (p : Offer) : Prop :=
  let req : GrantRecovery.Request UInt64 String := ⟨p.claimant, none, p.descriptor⟩
  let d : GrantRecovery.Dispatch UInt64 UInt64 String :=
    ⟨g.operation, p.claimant, g.assignment, p.descriptor⟩
  ledger.records (key, g.operation) = some ⟨req, .granted g.assignment⟩ ∧
    (∃ earlier, Relation.ReflTransGen GrantRecovery.State.Step .empty earlier ∧
      earlier.pendingDispatch key = some d ∧
      Relation.ReflTransGen GrantRecovery.State.Step earlier ledger) ∧
    ∀ later, Relation.ReflTransGen GrantRecovery.State.Step ledger later →
      GrantRecovery.State.successfulDispatch later key = some d

open GrantRecovery.State in
/-- A replacement grant increases the assignment. Hence a retained receipt
matching the successful assignment still selects its original dispatch. -/
public theorem Compared.successful {S : Storage} {config : S.Config}
    {scope : Scope} {service : Service} {id : Identity} {build : Build} {key : Key}
    {bytes : ByteArray} {entry : Authorized.Entry Outcome} {g : Grant} {offer : Offer} {a b : World}
    {ledger : Ledger}
    (comparison : Compared S config scope service id build key bytes entry g offer a b)
    (assigned : entry.assignment = some g.assignment)
    (success : entry.observe = .terminal .succeeded)
    (faithful : Reflects S config scope service id build key bytes ledger a b)
    (reachable : Relation.ReflTransGen GrantRecovery.State.Step .empty ledger) :
    SuccessfulOffer ledger key g offer := by
  unfold SuccessfulOffer; intro req d
  obtain ⟨offers, reads, i, page, atOffer, operation, atRead⟩ := comparison
  obtain ⟨state, rows⟩ := faithful _ _ _ _ page
  have hit : ledger.lookupGrantReceipt key g.operation req = some (.recorded (.granted g.assignment)) := by
    rw [rows, Fin.getElem_fin, Vector.getElem_map] at atRead
    rw [Fin.getElem_fin] at atOffer
    simpa only [Array.toVector, Vector.getElem_mk, atOffer, operation, req] using atRead
  have record := record_of_lookup hit; obtain ⟨earlier, prior, _, found, steps⟩ := issued_of_record reachable record
  have won : ledger.authority key = .terminal g.assignment .succeeded := by rw [state]; cases entry <;> cases success; cases assigned; rfl
  have latest := (issued_at found steps (by rw [won]; rfl)).1
  refine ⟨record, ⟨earlier, prior, found, steps⟩, fun later path => ?_⟩
  obtain ⟨done, current, saved⟩ := terminal_grant path won latest record
  simp [successfulDispatch, done, GrantRecovery.State.currentRecord, current, saved, req, d]

end Grant

end Laws

end Hydra.Controller.BuildIngress.Session
