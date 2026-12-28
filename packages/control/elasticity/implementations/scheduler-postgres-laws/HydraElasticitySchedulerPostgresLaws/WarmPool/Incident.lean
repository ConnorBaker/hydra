module

public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public import HydraFoundationProof.WP

/-! Fresh retirement versus replay on a retained elected fleet. The writer
supplies the incident transaction cuts even on reply loss; they exclude
other writers' effects. `faultFree` selects valid requests without transport,
codec, owner or database failure, not policy acceptance. -/

namespace Hydra.Controller.SchedulerPostgresHost.Group
open Hydra.WP
open Lean (Json toJson)
open Hydra.Completion ResourceReservedPostgres
open Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle)

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Launch" => DispatchHandle → Permission × Option RetainedManagedClaim
variable (cut : World → World → World × World) (faultFree : World → World → Prop)
  (gate : World → UInt64 → ActivationState) (grants : World → Ledger)
  (held : World → Finset HeldPage.Row) (launch : World → Launch)
  (directory : World → ExecutorDirectory.Snapshot ExecutorDirectory.Address)
  (generation : World → UInt64 → Nat)

/-! An incident receipt is scoped by claimant and evidence, *not* by current
occupant. Both migration and a repeat read return the historical coordinates.
A generation here identifies a request, not a gate's grant count. -/

section Incident
open Hydra.Semantics.WithReceipts
local notation "Incidents" => Map (UInt64 × String) (String × Bool) (Array HeldPage.Position)

/-- Exact replay cannot substitute the current inventory, even when the
claimant is unchanged. A change to either request field is a conflict. -/
public theorem incident_replay_or_conflict {saved : Incidents} {who proof mode never rows}
    (recorded : saved (who, proof) = some ⟨(mode, never), rows⟩)
    (requested : String × Bool) (current : Array HeldPage.Position) :
    replayOrRun saved (who, proof) requested current =
      (if (mode, never) = requested then .recorded rows else .conflict, saved) := by
  simp [replayOrRun, recorded]; split <;> rfl

/-- On the historical cutover, replacing replay with a fresh scan would
reconcile either nothing or 303. Neither equals the original receipt. -/
public theorem cutover_distinguishes_rescan (a b c : Key) (proof : String) (busy : Bool) :
    let old : Array HeldPage.Position := #[⟨a, 301⟩, ⟨b, 302⟩]
    let now : Array HeldPage.Position := if busy then #[⟨c, 303⟩] else #[]
    let request := ("host-termination", false)
    let saved : Incidents := (commit empty (22, proof) request old).2
    replayOrRun saved (22, proof) request now = (.recorded old, saved) ∧ old ≠ now := by
  intro old now request saved
  have recorded : saved (22, proof) = some ⟨request, old⟩ := by
    simp [saved, commit, empty, updateKey]
  exact ⟨by simp [replayOrRun, recorded], by cases busy <;> simp [old, now]⟩

/-- OPEN. Interpret the immutable legacy coordinates and the incident table
on the original fleet. `cut` brackets this call's protected incident transaction
(not concurrent work); `faultFree` selects uncontested, fault-free rounds.
Legacy rows lack the Boolean: first migration supports the canonical mode
pairing used by the historical CLI. A later conflict must be refused. -/
public def IncidentReplay (psql : System.FilePath) (cfg : GroupHostConfig)
    (legacy : World → UInt64 × String → Option (String × Array HeldPage.Position))
    (retired : World → UInt64 × String → Option (Array Json))
    (incidents : World → Incidents) (multiplicity : World → UInt64 × String → Nat) : Prop :=
  ∀ who proof mode never fallback s result t,
    (recoverPrejoinHost psql cfg who mode proof never fallback).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    let key := (who, proof)
    ∀ original flag rows,
      let record : Record (String × Bool) (Array HeldPage.Position) := ⟨(original, flag), rows⟩
      incidents u key = some record ∨
        (incidents u key = none ∧ legacy u key = some (original, rows) ∧ rows ≠ #[] ∧
          flag = (original == "never-admitted") ∧ (mode = original → never = flag)) →
      gate v = gate u ∧ directory v = directory u ∧ legacy v = legacy u ∧ grants v = grants u ∧
      (∀ k, k ≠ key ∨ incidents u key ≠ none → retired v k = retired u k) ∧
      held v = held u ∧ launch v = launch u ∧ generation v = generation u ∧
      let reconciled := rows.map fun pos => Json.mkObj [
        ("request", .str (toString pos.key.request)), ("generation", .str (toString pos.key.generation)),
        ("operation", .str (toString pos.operation)), ("claimant", .str (toString who)), ("mode", .str mode)]
      let migrated := incidents v = updateKey (incidents u) key (some record) ∧
        multiplicity v = Function.update (multiplicity u) key 1 ∧
        (incidents u key = none → retired v key = some reconciled)
      match result with
      | .error _ => (faultFree s t → (mode, never) ≠ (original, flag)) ∧
          ((incidents v = incidents u ∧ multiplicity v = multiplicity u ∧ retired v = retired u) ∨
            ((mode, never) = (original, flag) ∧ migrated))
      | .ok reply => (mode, never) = (original, flag) ∧ migrated ∧
          reply.getObjVal? "claimant" = .ok (toJson who) ∧ reply.getObjVal? "mode" = .ok (.str mode) ∧
          reply.getObjVal? "evidence" = .ok (.str proof) ∧
          reply.getObjVal? "replayed" = .ok (.bool true) ∧
          reply.getObjVal? "closedIdleGate" = .ok (.bool false) ∧
          reply.getObjVal? "retired" = .ok (.arr #[]) ∧
          reply.getObjVal? "reconciled" = .ok (.arr reconciled)

/-- OPEN. A *new* incident must not partially retire siblings if Start won
on any pending held grant. This is a rollback at the writer, not a claim
that earlier election and schema operations were never attempted. -/
public def ClaimedIncidentRefusal (psql : System.FilePath) (cfg : GroupHostConfig)
    (legacy : World → UInt64 × String → Option (String × Array HeldPage.Position))
    (retired : World → UInt64 × String → Option (Array Json))
    (incidents : World → Incidents) (multiplicity : World → UInt64 × String → Nat) : Prop :=
  ∀ who mode proof never fb s result t,
    (recoverPrejoinHost psql cfg who mode proof never fb).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    incidents u (who, proof) = none → legacy u (who, proof) = none → ∀ row ∈ held u,
      let d := row.call.handle row.assignment
      d.claimant = who → (grants u).pendingDispatch d.key = some d.dispatch →
      (launch u d).1 ∈ [Permission.claimed, .retiredClaimed] →
      result.isOk = false ∧ gate v = gate u ∧ held v = held u ∧ launch v = launch u ∧
      legacy v = legacy u ∧ incidents v = incidents u ∧ retired v = retired u ∧
      multiplicity v = multiplicity u ∧ grants v = grants u

/-- OPEN. Fresh termination evidence for an unclaimed batch, unlike an
incident retry. Every held row on the claimant must be a current winner
for this case. The provider attests termination for this fresh proof; the
writer has no legacy record for that evidence. `legacy` groups the retained
prejoin_recoveries coordinates in query order; `retired` is the complete
incident payload. Both are fixed on a hidden commit, not just on delivery. -/
public def RetireUnusedIncident (psql : System.FilePath) (cfg : GroupHostConfig)
    (incidents : World → Incidents) (multiplicity : World → UInt64 × String → Nat)
    (retired : World → UInt64 × String → Option (Array Json))
    (legacy : World → UInt64 × String → Option (String × Array HeldPage.Position))
    (attested : UInt64 → String → World → Prop) : Prop :=
  ∀ who proof s result t,
    (recoverPrejoinHost psql cfg who "host-termination" proof false none).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    let batch := (held u).filter (fun r => r.call.request.claimant = who)
    incidents u (who, proof) = none → legacy u (who, proof) = none →
    attested who proof u → batch.Nonempty →
    (∀ r ∈ batch,
      let d := r.call.handle r.assignment
      (grants u).pendingDispatch d.key = some d.dispatch ∧ launch u d = (.unrecorded, none)) →
    let key := (who, proof)
    let committed := (∃ rows : Array HeldPage.Row,
        rows.toList.Nodup ∧ rows.toList.toFinset = batch ∧
        (rows.map HeldPage.Row.position).toList.Nodup ∧
        incidents v = updateKey (incidents u) key
          (some ⟨("host-termination", false), rows.map HeldPage.Row.position⟩) ∧
        multiplicity v = Function.update (multiplicity u) key 1 ∧
        legacy v = Function.update (legacy u) key (some ("host-termination", rows.map HeldPage.Row.position)) ∧
        let payload := rows.map fun r => Json.mkObj [
          ("request", .str (toString r.call.key.request)), ("generation", .str (toString r.call.key.generation)),
          ("operation", .str (toString r.call.operation)), ("assignment", .str (toString r.assignment)),
          ("state", .str "retired-unused")]
        retired v = Function.update (retired u) key (some payload) ∧
        (∀ reply, result = .ok reply → reply.getObjVal? "retired" = .ok (.arr payload))) ∧
      held v = held u \ batch ∧
      gate v = (if cfg.allowDrain then Function.update (gate u) who (gate u who).close else gate u) ∧
      ∀ d, (∃ row ∈ batch, row.call.handle row.assignment = d) ∧ launch v d = (.retiredUnused, none) ∨
        (∀ row ∈ batch, row.call.handle row.assignment ≠ d) ∧ launch v d = launch u d
    grants v = grants u ∧ generation v = generation u ∧ directory v = directory u ∧
    match result with
    | .ok reply => committed ∧ reply.getObjVal? "replayed" = .ok (.bool false) ∧
        reply.getObjVal? "reconciled" = .ok (.arr #[]) ∧ reply.getObjVal? "claimant" = .ok (toJson who) ∧
        reply.getObjVal? "mode" = .ok (.str "host-termination") ∧ reply.getObjVal? "evidence" = .ok (.str proof)
    | .error _ => ¬faultFree s t ∧ (committed ∨ (incidents v = incidents u ∧
        multiplicity v = multiplicity u ∧ legacy v = legacy u ∧ retired v = retired u ∧ gate v = gate u ∧
        held v = held u ∧ launch v = launch u))

/-- Even if the first reply was lost, a committed termination incident
surviving until the second comparison suffices. Do not assume the gate,
charge set or occupants stayed unchanged between the two transactions. -/
public theorem hidden_incident_retry {psql cfg incidents multiplicity retired legacy attested}
    (fresh : RetireUnusedIncident cut faultFree gate grants held launch directory generation
      psql cfg incidents multiplicity retired legacy attested)
    (replay : IncidentReplay cut faultFree gate grants held launch directory generation
      psql cfg legacy retired incidents multiplicity)
    {who proof s err t u v x reply y a b}
    (lost : recoverPrejoinHost psql cfg who "host-termination" proof false none s = .error err t)
    (initial : cut s t = (u, v)) (new : incidents u (who, proof) = none)
    (noLegacy : legacy u (who, proof) = none) (evidence : attested who proof u)
    (pending : ∀ r ∈ held u, r.call.request.claimant = who →
      let d := r.call.handle r.assignment
      (grants u).pendingDispatch d.key = some d.dispatch ∧ launch u d = (.unrecorded, none))
    (batch : ∃ r ∈ held u, r.call.request.claimant = who)
    (committed : incidents v (who, proof) ≠ none)
    (retry : recoverPrejoinHost psql cfg who "host-termination" proof false none x = .ok reply y)
    (later : cut x y = (a, b)) (kept : Preserves (incidents v) (incidents a)) :
    ∃ rows : Array HeldPage.Position,
      rows.toList.toFinset = ((held u).filter (fun r => r.call.request.claimant = who)).image HeldPage.Row.position ∧
      legacy v (who, proof) = some ("host-termination", rows) ∧
      multiplicity v (who, proof) = 1 ∧ multiplicity b (who, proof) = 1 ∧
      gate b = gate a ∧ held b = held a ∧ launch b = launch a ∧
      reply.getObjVal? "retired" = .ok (.arr #[]) ∧
      reply.getObjVal? "reconciled" = .ok (.arr (rows.map fun pos => Json.mkObj [
        ("request", .str (toString pos.key.request)), ("generation", .str (toString pos.key.generation)),
        ("operation", .str (toString pos.operation)), ("claimant", .str (toString who)), ("mode", .str "host-termination")])) := by
  have first := fresh _ _ _ _ _ (EIO.toBaseIO_eq_error.mpr lost)
  rw [initial] at first
  have nonempty : ((held u).filter (fun r => r.call.request.claimant = who)).Nonempty := by
    obtain ⟨r, h, hw⟩ := batch; exact ⟨r, Finset.mem_filter.mpr ⟨h, hw⟩⟩
  obtain ⟨_, _, _, _, committed' | rollback⟩ := first new noLegacy evidence nonempty
    (fun r hr => pending r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
  · obtain ⟨⟨rs, _, allRows, _, saved, one, original, _⟩, _⟩ := committed'
    have seen : incidents v (who, proof) = some ⟨("host-termination", false), rs.map HeldPage.Row.position⟩ := by
      simp [saved, updateKey]
    have again := replay _ _ _ _ _ _ _ _ (EIO.toBaseIO_eq_ok.mpr retry)
    rw [later] at again
    obtain ⟨g, _, _, _, _, h, l, _, _, ⟨_, count, _⟩, _, _, _, _, _, empty, payload⟩ :=
      again _ _ _ (.inl (kept _ _ seen))
    refine ⟨rs.map HeldPage.Row.position, ?_, by simp [original], by simp [one], by simp [count], g, h, l, empty, payload⟩
    ext pos; simp [← allRows]
  · exact (committed (rollback.1 ▸ new)).elim

end Incident

end Hydra.Controller.SchedulerPostgresHost.Group
