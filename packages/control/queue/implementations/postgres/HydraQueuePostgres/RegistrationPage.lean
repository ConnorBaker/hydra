module

public import HydraQueue.DurableQueue.RegistrationPage
public import HydraQueue.DurableQueue.RegistrationBinding
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraQueuePostgres.Cursor
public import HydraQueue.DurableQueue.RegistrationAdmission
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraFoundation.Distinct

namespace Hydra.Controller.DurableQueue.PostgresRegistration

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Lean (Json FromJson ToJson fromJson? toJson)

/-- Read from a dedicated invocation namespace and the scheduler's fixed
realization interval. The supplied reader must pin the authorized histories
in each transaction, including high-water and empty-page observations. -/
public def reader (read : String → IO String)
    (allocation : Option JobsetRunRegistry.Assignment := none) : RegistrationReader :=
  let selections := PostgresRealizationRegistration.inRange read firstRealization lastRealization
  { latestInvocation := fun scope => PostgresJobsetRunRegistry.latestInvocationUsing read scope allocation
    evaluationPage := fun scope after through limit =>
      PostgresJobsetRunRegistry.pageThroughUsing read scope after through limit allocation
    lastRequest := PostgresRealizationRegistration.lastRequestUsing selections
    realizationPage := PostgresRealizationRegistration.pageThroughUsing selections }

/-- Read one turn, then recheck both sides of the registration binding.
The caller owns a revision cursor for this exact roster and authorization.
Reading neither advances that cursor nor authorizes a submission. -/
public def page (read : String → IO String) (binding : RegistrationBinding)
    (limits : Array ResourceReservation.Limit) (scopes : Array String)
    (limit : Nat) (observe : IO WindowCursor)
    (allocation : Option JobsetRunRegistry.Assignment := none) : IO RegistrationPage := do
  unless scopes.allDistinct && 0 < limit && limit ≤ 256 do
    throw (IO.userError "invalid registration scope roster or page size")
  let found ← registrationPage observe ((reader read allocation).sources (.named limits) scopes limit)
  binding.verify
  return found

namespace Cursor

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Fixed deployment parameters for fresh admission. -/
public structure Scope where
  /-- Independently pinned scheduler ledger. -/
  pin : LedgerLineage
  /-- Named pool. -/
  pool : String
  /-- Provisioned resource limits. -/
  limits : Array ResourceReservation.Limit
  /-- Exactly the evaluation scopes served by this scheduler. -/
  scopes : Array String
  /-- Original registration pair and authorization rechecks. -/
  binding : RegistrationBinding
  /-- The immutable reservation and launch binding. -/
  mode : Mode := .ordinary
  /-- Present only for a dedicated managed realization roster. -/
  policy : Option RegistrationAdmission.ManagedPolicy
  /-- Optional pinned invocation range on the trigger source registry. -/
  allocation : Option JobsetRunRegistry.Assignment := none

/-- The logical identity serialized into the cursor row and every marker. -/
public structure Identity where
  /-- Versioned stream discriminator. -/
  stream : String
  /-- Reservation history. -/
  ledger : String
  /-- Exact named pool binding in hexadecimal. -/
  pool : String
  /-- Evaluation sources in traversal order. -/
  evaluations : Array String
  /-- Inclusive interval of the final realization source. -/
  realizations : UInt64 × UInt64
  /-- Authorized invocation history. -/
  evaluationOrigin : String
  /-- Authorized selection history. -/
  realizationOrigin : String
  /-- Authorized ledger activation, if any. -/
  activation : Option String
  /-- Whether the source required this activation at startup. -/
  pinned : Bool
  /-- Omission preserves the original serialized scope and journal name. -/
  policy? : Option RegistrationAdmission.ManagedPolicy
  deriving FromJson, ToJson, DecidableEq

private def Scope.poolBinding (s : Scope) :=
  (HeldPage.window s.pin s.pool s.limits 0 0 s.mode).binding
/-- Bind the same order as the common registration reader. -/
public def Scope.identity (s : Scope) : Identity :=
  let auth := s.binding.expected
  let stream := if s.policy.isSome then "managed-realization-v2" else "registration-v1"
  ⟨stream, s.pin.identity, Sql.encodeBlob s.poolBinding, s.scopes.qsort (· < ·),
   (firstRealization, lastRealization), auth.origin.evaluation, auth.origin.realization,
   auth.activation, s.binding.pinned, s.policy⟩
/-- Full key bytes. The database digest alone never identifies a roster. -/
public def Scope.key (s : Scope) := (toJson s.identity).compress.toUTF8
private def decodeIdentity (bytes : ByteArray) : Except String Identity :=
  PostgresSql.parseUtf8Json "invalid registration scope" bytes
/-- Require a canonical round trip and a duplicate-free roster. -/
public def Scope.valid (s : Scope) : Bool :=
  s.policy.all (fun p => s.mode == .managedWarm && s.scopes.isEmpty && p.valid) &&
    s.scopes.allDistinct && s.identity.evaluations.size == s.scopes.size &&
    decide ((decodeIdentity s.key).toOption = some s.identity)
private def inRole (evaluation : Bool) (key : UInt64) : Bool :=
  key == 0 || (isEvaluationRequest key == evaluation)

/-- Validate all saved positions, including sources not active this turn.
This new table has no legacy markers without cuts. -/
public def decode (s : Scope) (text : String) : Except String PagePosition := do
  let position : PagePosition ← PostgresSql.parseJsonAs text
  let some cuts := position.through | throw "missing registration cuts"
  let width := s.scopes.size + 1
  unless (toJson position).compress == text && position.after.size == width &&
      cuts.size == width && position.nextSource < width &&
      (List.range width).all (fun i =>
        let evaluation := decide (i < s.scopes.size)
        match position.after[i]?, cuts[i]? with
        | some after, some cut => inRole evaluation after && inRole evaluation cut && after ≤ cut
        | _, _ => false) do throw "invalid registration scan position"
  return position

/-- The stored envelope retains the scope even for equal-width rosters. -/
public def envelope (s : Scope) (text : String) :=
  (toJson (Sql.encodeBlob s.key, text)).compress
/-- Remove the envelope only after comparing its scope against the
configured key and checking the shape of the entire position. -/
public def unpack (s : Scope) (stored : String) : Except String String := do
  let (_, text) : String × String ← PostgresSql.parseJsonAs stored
  unless envelope s text == stored do throw "crossed registration marker"
  let _ ← decode s text
  return text
/-- Only the registration stream uses this marker codec. -/
public def Scope.cursor (s : Scope) : PostgresCursor.Scope :=
  ⟨.registration, s.pin, s.poolBinding, s.key, s.valid, fun m => discard (unpack s m)⟩
/-- Explicit setup on the original ledger. Reopening never installs a row. -/
public def provision (tx : Tx) (s : Scope) : IO Unit := do
  s.binding.verify
  PostgresCursor.provision tx .registration #[s.cursor]
/-- Wrap the generic planner marker and recheck the binding before the
revision comparison. The caller must supply the actual considered prefix. -/
public def advance (s : Scope) (saved : WindowCursor) (next : String) : IO Bool := do
  s.binding.verify
  saved.advance (envelope s next)
/-- Preserve the exact revision closure while exposing the common marker
to the scheduler. -/
public def observe (tx : Tx) (s : Scope) : IO WindowCursor := do
  let saved ← PostgresCursor.observe tx s.cursor
  let after ← IO.ofExcept (saved.after.mapM (unpack s))
  return ⟨after, advance s saved, true⟩
/-- One bounded turn using the original ledger, binding, roster and limits.
The supplied reader must guard the source histories in each transaction. -/
public def page (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat) : IO RegistrationPage :=
  PostgresRegistration.page read s.binding s.limits s.scopes limit (observe tx s) s.allocation

end Cursor
end Hydra.Controller.DurableQueue.PostgresRegistration
