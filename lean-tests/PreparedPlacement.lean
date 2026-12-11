import Hydra.Denotation.PreparedPlacement

open Hydra.Completion Hydra.PreparedPlacement
open Hydra.GrantProposal (Call)
open Hydra.ReservedGrant (Placement)

private abbrev Offer := Call UInt64 UInt64 (Placement Bool Bool String)
private abbrev Authority := Hydra.ProposalRetirement.State Bool Bool UInt64 UInt64 Bool String
private abbrev Scope := Hydra.Reservation.State Bool Bool
private abbrev Claim := Hydra.Reservation.Proposal Bool (Key × UInt64 × Bool)

private def old : Offer := ⟨⟨1, 0⟩, 10, ⟨1, none, ⟨false, [false], "old worker"⟩⟩⟩
private def successor : Offer := ⟨old.key, 11, ⟨2, none, ⟨true, [true], "new worker"⟩⟩⟩
private def caller : Caller UInt64 UInt64 (Placement Bool Bool String) := ⟨old, none⟩

private def initial : Authority :=
  .initial ⟨⟨∅, false⟩, GrantRecovery.State.empty.reserve old.key⟩

private def permitOld (state : Authority) : Authority :=
  { state with authority := {
      state.authority with reservation := { state.authority.reservation with context := true } } }

private def revokeOld (state : Authority) : Authority :=
  { state with authority := {
      state.authority with reservation := { state.authority.reservation with context := false } } }

private def eligible (state : Scope) (request : Claim) : Prop :=
  state.context = true ∨ request.claim.2.2 = true

private instance : DecidableRel eligible := fun state request => by
  unfold eligible
  infer_instance

private def submit (state : Authority) (offer : Offer) : Hydra.ProposalRetirement.Submission × Authority :=
  Hydra.ProposalRetirement.submit (fun (_ : Bool) (_ : Unit) => (1 : Nat))
    (fun _ _ _ => 1) (fun (_ : Scope) (_ : Claim) => True) eligible state offer

private def observed (state : Authority) (offer : Offer) : Read Unit :=
  .ok (Hydra.ProposalRetirement.lookup state offer)

private def deferred := submit initial old

#guard deferred.1 = .grant .reservationRefused
#guard observed deferred.2 old = .ok none
#guard recover .wait (observed deferred.2 old) = .wait
#guard recover .withdraw (observed deferred.2 old) = .requestRetirement
#guard recover .withdraw (.error () : Read Unit) = .wait
#guard (caller.observe old (observed deferred.2 old)).pending = some old
#guard (Hydra.ProposalRetirement.retire initial old false).1 = .declined
#guard (Caller.ofGrant (.pending old)).map Caller.pending = some (some old)

-- A healthy absent read and a temporary deferral still allow a delayed
-- submission to win if policy becomes permissive before retirement.
private def delayed := submit (permitOld deferred.2) old

#guard delayed.1 = .grant (.grant (.recorded (.granted 0)))

-- The already committed grant remains charged after eligibility is revoked.
private def grantWon := Hydra.ProposalRetirement.retire (revokeOld delayed.2) old true

#guard grantWon.1 = .observed (.comparison (.recorded (.granted 0)))
#guard grantWon.2.authority.reservation.held = {false}
#guard recover .withdraw (observed grantWon.2 old) = .settled (.comparison (.granted 0))
#guard (caller.observe old (observed grantWon.2 old)).resolution = some (.comparison (.granted 0))
#guard ((caller.observe old (observed grantWon.2 old)).observe old (.error () : Read Unit)).resolution =
  some (.comparison (.granted 0))

-- A retirement that won can be read after a lost reply, and only the exact
-- old proposal is settled by that evidence.
private def retirementWon := Hydra.ProposalRetirement.retire initial old true
private def afterSuccessor := (submit retirementWon.2 successor).2

#guard retirementWon.1 = .observed .retired
#guard (caller.observe old (.error () : Read Unit)).pending = some old
#guard (caller.observe successor (observed retirementWon.2 old)).pending = some old
#guard (caller.observe old (observed afterSuccessor old)).pending = none
#guard afterSuccessor.authority.reservation.held = {true}
#guard (submit (permitOld afterSuccessor) old).1 = .retired
