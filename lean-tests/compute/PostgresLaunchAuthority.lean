import HydraCompletionPostgres.Launch

open Hydra.Agent.RecoveryPostgres Hydra.Completion

-- A scoped constructor supplies the authority required to open the journal.
example : IO (ReservedStore × Hydra.Agent.Recovery.Journal UInt64 UInt64 String) :=
  openWith (LaunchAuthority.routed "scope" (pure none)) "pool" 1

private def rawTransaction : Hydra.Sql.Postgres.Transaction :=
  fun _ _ => pure ""

example : True := by
  -- Keep the binding and its runner opaque to the caller.
  fail_if_success
    have _ : LaunchAuthority := ⟨(LaunchAuthority.routed "scope" (pure none)).1, rawTransaction⟩
  fail_if_success
    have _ := openWith rawTransaction "pool" 1
  fail_if_success
    have _ := fun key dispatch => readClaimWith rawTransaction "pool" 1 key dispatch
  fail_if_success
    have _ := fun key dispatch => readLaunchableWith rawTransaction "pool" 1 key dispatch
  trivial

example (authority : LaunchAuthority) : LaunchAuthority := by
  fail_if_success constructor
  exact authority
