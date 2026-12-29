module

public import HydraQueuePostgres.Setup
public import HydraFoundationProof.WP
import all HydraQueuePostgres.Setup
import all HydraSqlApi.Batch

/-! Caller observations: at an interrupted precommit, may this exact installation
resume here? At a committed history, which bytes may be replayed? The first group
of laws uses the actual (private) checks via `import all`. The open obligations
below also require external observations the checks do not supply. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup

open Lean (Json toJson)
open Hydra.Sql.Postgres (ServiceTarget)
open Hydra.WP Std.WP Hydra.Semantics.TwoStageLedger.Keyed

private theorem unitBind {α : Type} {act : IO Unit} {k : Unit → IO α} {r : α} {u v : World} :
    (act >>= k) u = .ok r v ↔ ∃ w, act u = .ok () w ∧ k () w = .ok r v := by
  rw [EIO.bind_ok_iff]; exact ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

private theorem pins {p : PlannedPins} {s l m : DbIdentity × Nat} {u v : World} :
    verifyPlannedIdentities p s l m u = .ok () v ↔
    u = v ∧ (∀ i ∈ p.srcIdentity, i = s.1) ∧ (∀ o ∈ p.srcOid, o = s.2) ∧
            (∀ i ∈ p.ledIdentity, i = l.1) ∧ (∀ o ∈ p.ledOid, o = l.2) ∧
            (∀ i ∈ p.manIdentity, i = m.1) ∧ (∀ o ∈ p.manOid, o = m.2) := by
  dsimp -zeta only [verifyPlannedIdentities]
  extract_lets checkOne
  have one (role : String) (id : Option DbIdentity) (oid : Option Nat) (db : DbIdentity × Nat) (a b : World) :
      checkOne role id oid db a = .ok () b ↔
        a = b ∧ (∀ i ∈ id, i = db.1) ∧ (∀ n ∈ oid, n = db.2) := by
    cases id <;> cases oid <;> simp [checkOne, EIO.pure_eq]
    all_goals split_ifs <;> simp_all only [EIO.throw_eq, EIO.bind_throw_eq, EIO.pure_eq,
      EST.Out.ok.injEq, reduceCtorEq, and_true, true_and, and_false]
  simp [unitBind, one, and_assoc]; tauto

/-- The common inspection and continuation check. A local row must reproduce the entire
managed plan; without a row we need an OID, even for a legacy plan. -/
public def PlannedMatch (k : InstallKind) : Prop :=
  ∀ (p : PlannedPins) s l m src led msg (u v : World),
    checkPlannedMatch k.label p s l m src led msg u = .ok () v ↔
      u = v ∧ (∀ i ∈ p.srcIdentity, i = s.1) ∧ (∀ o ∈ p.srcOid, o = s.2) ∧
      (∀ i ∈ p.ledIdentity, i = l.1) ∧ (∀ o ∈ p.ledOid, o = l.2) ∧
      (∀ i ∈ p.manIdentity, i = m.1) ∧ (∀ o ∈ p.manOid, o = m.2) ∧
      (match src with | none => p.srcOid.isSome = true | some (_, q) => q = some p) ∧
      (match led with | none => p.ledOid.isSome = true | some (_, q) => q = some p)

public theorem plannedMatch (k : InstallKind) : PlannedMatch k := by
  intro p s l m src led msg u v
  simp only [checkPlannedMatch, unitBind, pins]
  simp [requireLegacyPrecommitted]
  have prec (o : Option Nat) (x : Option (Bool × Option PlannedPins)) :
      precommittedMatches p x = true ∧ ¬(o = none ∧ x = none) ↔
      match x with | none => o.isSome = true | some (_, q) => q = some p := by
    rcases x with _ | ⟨_, _ | _⟩ <;> cases o <;> simp [precommittedMatches]
  rw [← prec, ← prec]
  split_ifs <;> simp [EIO.bind_throw_eq, EIO.pure_eq, EIO.throw_eq] <;> grind

variable {ε Issue Term : Type}

/-- Exactly the accepted requests: omitted inherits, explicit must agree, active requires election. -/
public def AttachmentGate (hooks : SetupHooks ε Issue Term) (c : Config Issue) (election : Bool) : Prop :=
  ∀ (ro : TripleReadOnly) (u v : World) (barrier : Bool),
    checkAttachBarrierRo hooks ro c election u = .ok barrier v ↔
    hooks.hasActivationBarrierRo ro.managed u = .ok barrier v ∧
      (∀ flag ∈ c.workerActivationBarrier, flag = barrier) ∧ (barrier → election)

public theorem attachmentGate (hooks : SetupHooks ε Issue Term) (c : Config Issue) (election : Bool) :
    AttachmentGate hooks c election := by
  intro ro u v barrier
  cases h : hooks.hasActivationBarrierRo ro.managed u with
  | error e t => simp [checkAttachBarrierRo, EIO.bind_eq, h]
  | ok b t =>
    unfold checkAttachBarrierRo; rw [EIO.bind_of_ok _ h]
    rcases c.workerActivationBarrier with _ | (_ | _) <;> cases b <;> cases election <;>
      simp [EIO.bind_throw_eq, EIO.pure_eq, -bind_pure_comp] <;> grind

/-- The index hit alone does not suffice. Both comparisons must have succeeded in the reply. -/
public def ReceiptChecks (tx : Hydra.Sql.ReadOnlyTx) (k : InstallKind) (raw : Json) : Prop :=
  ∀ (u v : World) (bytes : String), lookupSavedReceiptRo tx k.label raw u = .ok (some bytes) v →
    ∃ sql reply w, hasTableRo tx s!"{Hydra.Completion.ResourceReservedPostgres.table}.installation_receipts" u = .ok true w ∧
      tx.query sql w = .ok reply v ∧
      ((Json.parse reply).bind Lean.fromJson?) = .ok (⟨true, true, bytes⟩ : HashedLookupRow)

public theorem receiptChecks (tx : Hydra.Sql.ReadOnlyTx) (k : InstallKind) (raw : Json) :
    ReceiptChecks tx k raw := by
  intro u v bytes ok
  apply Triple.of_ok ok
  unfold lookupSavedReceiptRo lookupHashedRecordRo
  set_option experimental.vcgen true in vcgen
  · contradiction
  · rename_i present existsTable _ queried _ decoded checked bytesEq endEq
    cases endEq; cases bytesEq; cases existsTable
    refine ⟨_, _, _, present, queried, ?_⟩
    cases row; simp only [Bool.and_eq_true] at checked; simp [decoded, checked]
  · contradiction

/-- Even a candidate payload under the queried digest is not a receipt when the
reported kind or full-intent comparison fails. No collision assumption is needed. -/
public def WrongLookup (k : InstallKind) (raw : Json) (w : World) : Prop :=
  ∀ full payload msg reply (row : HashedLookupRow), ((Json.parse reply).bind Lean.fromJson?) = .ok row →
    row.intentMatch = false ∨ row.kindMatch = false →
    ∀ bytes t, lookupHashedRecordRo (.ofReader fun _ => pure reply) full payload k.label raw msg
        w ≠ .ok (some bytes) t

public theorem wrongLookup (k : InstallKind) (raw : Json) (w : World) : WrongLookup k raw w := by
  intro full payload msg reply row decoded mismatch bytes t
  simp only [lookupHashedRecordRo, Sql.ReadOnlyTx.ofReader, Sql.Tx.query, pure_bind]
  split <;> simp [EIO.pure_eq, IO.ofExcept_ok_iff, EIO.bind_ok_iff, decoded]
  split
  · grind
  · simp only [EIO.map_ok_iff, EIO.throw_eq, reduceCtorEq, false_and, not_false_eq_true, exists_false]

/-- A failed reread ends continuation before either missing precommit is issued. -/
public def VerifiedBeforeResume (k : InstallKind) (raw : Json) : Prop :=
  ∀ (w : TripleWrite) s l m (u v : World) e,
    verifyPrecommittedRo w.toReadOnly k raw s l m u = .error e v →
      resumePrecommitted w k raw s l m u = .error e v

public theorem verifiedBeforeResume (k : InstallKind) (raw : Json) : VerifiedBeforeResume k raw := by
  intro w s l m u v e failed
  unfold resumePrecommitted; rw [EIO.bind_of_error _ failed]

/-- After the managed plan is verified an interruption is exactly an error at a missing
precommit. Ledger failure requires either a saved source row or a successful source
precommit. Errors need not imply rollback. -/
public def ResumeInterrupted (k : InstallKind) (raw : Json) : Prop :=
  ∀ (w : TripleWrite) s l m (u v t : World) p src led e,
    verifyPrecommittedRo w.toReadOnly k raw s l m u = .ok (p, src, led) v →
    (resumePrecommitted w k raw s l m u = .error e t ↔
      (src = none ∧ precommitIntent w.sourceTx.toWrite k.label raw p v = .error e t) ∨
      (led = none ∧ ∃ x, ((src = none ∧ precommitIntent w.sourceTx.toWrite k.label raw p v = .ok () x) ∨
        (src.isSome ∧ x = v)) ∧ precommitIntent w.ledgerTx.toWrite k.label raw p x = .error e t))

public theorem resumeInterrupted (k : InstallKind) (raw : Json) : ResumeInterrupted k raw := by
  intro w s l m u v t p src led e verified
  unfold resumePrecommitted
  rw [EIO.bind_of_ok _ verified]
  cases src <;> cases led <;> simp [EIO.bind_error_iff, -bind_pure_comp, EIO.pure_eq]
  exact or_congr_right ⟨fun ⟨(), h⟩ => h, fun h => ⟨(), h⟩⟩

/-- With no diagnostic reread (attachment or continuation), failure ends the action at the
read-only preflight. The supplied hooks and transaction implementation must actually be read-only. -/
public def PreflightStops (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (c : Config Issue)
    (raw : Json) (kind : InstallKind) : Prop :=
  ∀ cont verify grouped limits offer evalLimits alloc (dest : DestinationMode Issue kind)
    (u v x y : World) capacity routes e,
    evaluatorLimits c evalLimits u = .ok capacity x →
    hooks.evaluatorRoutes c.rule.authority c.evaluationPlacement.claimant c.host c.port.toUInt16 x = .ok routes y →
    preflightDb hooks psql (TripleWrite.ofTargets psql c).toReadOnly c raw cont verify grouped limits offer
      capacity routes alloc dest y = .error e v →
    preflightAndApply hooks psql c raw cont verify grouped limits offer evalLimits alloc dest false u = .error e v

public theorem preflightStops (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (c : Config Issue)
    (raw : Json) (kind : InstallKind) : PreflightStops hooks psql c raw kind := by
  intro cont verify grouped limits offer evalLimits alloc dest u v x y capacity routes e lim seen failed
  unfold preflightAndApply
  rw [EIO.bind_of_ok _ lim, EIO.bind_of_ok _ seen]
  exact EIO.bind_of_error _ failed

open DurableQueue.PostgresAdmission.Identity

/-- From the input to `applyInstall` through generation of the actual precommit
parameters. The attachment does not mint a replacement destination history. -/
private def Generated {k : InstallKind} (pf : PreflightedInstall ε Issue k) (u : World)
    (p : PlannedPins) (x : World) : Prop :=
  ∃ a b, freshOrigin u = .ok a b ∧
    let (s, l, m) := pf.identities
    let base : PlannedPins := {
      evalOrigin := a, srcIdentity := some s.1, ledIdentity := some l.1,
      manIdentity := some m.1, srcOid := some s.2, ledOid := some l.2, manOid := some m.2 }
    match k with
    | .attachGroup => p = base ∧ x = b
    | .setup => ∃ d i wire j scope, freshOrigin b = .ok d i ∧ IO.getRandomBytes 32 i = .ok wire j ∧
        IO.getRandomBytes 32 j = .ok scope x ∧ p = { base with
          destOrigin := some d,
          wireHistory := some (Sql.encodeBlob wire), scope := some (Sql.encodeBlob scope),
          workerActivationBarrier := if pf.grouped && pf.workerBarrier then some true else none }

-- Isolate the generated pins and the three ordered writes. The successful
-- continuation is immaterial to both inversion and failure propagation.
private theorem freshApply {k : InstallKind} (hooks : SetupHooks ε Issue Term) (psql : System.FilePath)
    (w : TripleWrite) (pf : PreflightedInstall ε Issue k)
    (fresh : pf.continuing = false) (absent : pf.savedReceipt? = none) :
    ∃ (plan : IO PlannedPins) (finish : PlannedPins → IO Json),
      applyInstall hooks psql w pf = (plan >>= fun p => do
        precommitIntent w.managedTx.toWrite k.label pf.raw p
        precommitIntent w.sourceTx.toWrite k.label pf.raw p
        precommitIntent w.ledgerTx.toWrite k.label pf.raw p
        pure p >>= finish) ∧ (∀ u p x, plan u = .ok p x ↔ Generated pf u p x) := by
  generalize h : applyInstall hooks psql w pf = run
  simp -zeta only [applyInstall, absent, fresh, Bool.false_eq_true, ↓reduceIte] at h
  extract_lets -underBinder cfg finish at h
  clear_value finish
  subst run
  cases k <;> dsimp only <;> simp only [← bind_assoc]
  all_goals
    refine ⟨_, finish, rfl, ?_⟩
    intro u p x; simp only [EIO.bind_ok_iff, EIO.pure_ok_iff, Generated]
  · constructor
    · rintro ⟨a, b, first, d, i, dest, wire, j, readWire, scope, _, readScope, rfl, rfl⟩
      exact ⟨a, b, first, d, i, wire, j, scope, dest, readWire, readScope, rfl⟩
    · rintro ⟨a, b, first, d, i, wire, j, scope, dest, readWire, readScope, rfl⟩
      exact ⟨a, b, first, d, i, dest, wire, j, readWire, scope, _, readScope, rfl, rfl⟩
  · exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm

/-- Actual ordered call prefix including the failed IO call. The final error alone
cannot distinguish source failure from ledger failure. -/
private def FailedPrefix {k : InstallKind} (w : TripleWrite) (pf : PreflightedInstall ε Issue k)
    (u : World) (p : PlannedPins) (atLedger : Bool) (e : IO.Error) (failure : World) : Prop :=
  pf.continuing = false ∧ pf.savedReceipt? = none ∧
  ∃ x y, Generated pf u p x ∧ precommitIntent w.managedTx.toWrite k.label pf.raw p x = .ok () y ∧
    if atLedger then ∃ z, precommitIntent w.sourceTx.toWrite k.label pf.raw p y = .ok () z ∧
      precommitIntent w.ledgerTx.toWrite k.label pf.raw p z = .error e failure
    else precommitIntent w.sourceTx.toWrite k.label pf.raw p y = .error e failure

/-- No later installation work runs through the failed source or ledger call. -/
public def ApplyInterrupted (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (k : InstallKind) : Prop :=
  ∀ w (pf : PreflightedInstall ε Issue k) u p atLedger e failure,
    FailedPrefix w pf u p atLedger e failure → applyInstall hooks psql w pf u = .error e failure

public theorem applyInterrupted (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (k : InstallKind) :
    ApplyInterrupted hooks psql k := by
  rintro w pf u p atLedger e failure ⟨fresh, absent, x, y, made, managed, failed⟩
  obtain ⟨_, _, action, plan⟩ := freshApply hooks psql w pf fresh absent
  rw [action, EIO.bind_of_ok _ ((plan u p x).mpr made), EIO.bind_of_ok _ managed]
  split at failed
  · obtain ⟨_, source, ledger⟩ := failed
    rw [EIO.bind_of_ok _ source, EIO.bind_of_error _ ledger]
  · rw [EIO.bind_of_error _ failed]

/-- The same plan at the same apply input cannot describe both error sites, even
when the independent durable prefixes are identical (lost source commit reply
versus ledger rollback). -/
public def DistinctInterruptions (ε Issue : Type) (k : InstallKind) : Prop :=
  ∀ w (pf : PreflightedInstall ε Issue k) u p e x e' y,
    FailedPrefix w pf u p false e x → ¬FailedPrefix w pf u p true e' y

public theorem distinctInterruptions (ε Issue : Type) (k : InstallKind) : DistinctInterruptions ε Issue k := by
  rintro w pf u p e x e' y ⟨_, _, a, b, gen, committed, srcErr⟩ ⟨_, _, a', b', gen', committed', srcOk⟩
  have same : a = a' := by
    clear * - gen gen'
    cases k <;> simp only [Generated] at gen gen' <;> grind only [EST.Out.ok.injEq]
  cases same; rw [committed] at committed'; cases committed'
  simp only [Bool.false_eq_true, ↓reduceIte] at srcErr srcOk
  obtain ⟨_, done, _⟩ := srcOk
  rw [done] at srcErr; contradiction

/-- Every successful fresh apply ran the three precommits in order with identical pins.
This is an IO decomposition, not atomicity or independent evidence of their durability. -/
public def Precommitted (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (kind : InstallKind) : Prop :=
  ∀ (w : TripleWrite) (pf : PreflightedInstall ε Issue kind) (u v : World) receipt,
    pf.continuing = false → pf.savedReceipt? = none → applyInstall hooks psql w pf u = .ok receipt v →
    ∃ p x y z t, Generated pf u p x ∧
      precommitIntent w.managedTx.toWrite kind.label pf.raw p x = .ok () y ∧
      precommitIntent w.sourceTx.toWrite kind.label pf.raw p y = .ok () z ∧
      precommitIntent w.ledgerTx.toWrite kind.label pf.raw p z = .ok () t ∧
      p.srcIdentity = some pf.identities.1.1 ∧ p.srcOid = some pf.identities.1.2 ∧
      p.ledIdentity = some pf.identities.2.1.1 ∧ p.ledOid = some pf.identities.2.1.2 ∧
      p.manIdentity = some pf.identities.2.2.1 ∧ p.manOid = some pf.identities.2.2.2

public theorem precommitted (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (kind : InstallKind) :
    Precommitted hooks psql kind := by
  intro w pf u v receipt fresh absent done
  obtain ⟨_, _, action, plan⟩ := freshApply hooks psql w pf fresh absent
  rw [action] at done
  obtain ⟨p, x, generated, rest⟩ := EIO.bind_ok done
  obtain ⟨y, managed, rest⟩ := unitBind.mp rest
  obtain ⟨z, source, rest⟩ := unitBind.mp rest
  obtain ⟨t, ledger, _⟩ := unitBind.mp rest
  have made := (plan u p x).mp generated
  refine ⟨p, x, y, z, t, made, managed, source, ledger, ?_⟩
  obtain ⟨_, _, _, fields⟩ := made
  cases kind
  · obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := fields; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [fields.1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The read-only preparation of a fresh attachment cannot bypass the barrier check. -/
public def AttachChecked (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (c : Config Issue)
    (raw : Json) (election : Bool) : Prop :=
  ∀ ro verify limits offer capacity routes alloc existing (u v : World) pf,
    preflightDb hooks psql ro c raw false verify true limits offer capacity routes alloc
      (.existing existing election) u = .ok pf v →
    pf.savedReceipt? = none ∧ pf.config = c ∧ pf.raw = raw ∧
    ∃ x y, hooks.hasActivationBarrierRo ro.managed x = .ok pf.workerBarrier y ∧
      (∀ b ∈ c.workerActivationBarrier, b = pf.workerBarrier) ∧ (pf.workerBarrier → election)

public theorem attachChecked (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (c : Config Issue)
    (raw : Json) (election : Bool) : AttachChecked hooks psql c raw election := by
  intro ro verify limits offer capacity routes alloc existing u v pf ok
  apply Triple.of_ok ok
  simp only [preflightDb, Bool.false_eq_true, ↓reduceIte, List.mapM_cons, List.mapM_nil]
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals first | rfl | exact ⟨_, _, (attachmentGate hooks c election ro _ _ _).mp (by assumption)⟩

/-- Negative control: after local validation, changing a present policy, project,
jobset and range (even the allocation and raw intent) leaves the outcome and IO
of a fresh attachment's database preflight identical after forgetting its result.
This is not true of the subsequent locked enrollment. -/
public def PooledPreflight (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (c : Config Issue) : Prop :=
  ∀ ro (raw other : Json) policy replacement project jobset range alloc next verify limits offer capacity routes existing election,
    let run := fun input budget proj job pin assignment => do
      let _ ←
        preflightDb hooks psql ro { c with
          evaluationGroupBudget := some budget, project := proj, jobset := job, invocationRange := pin }
          input false verify true limits offer capacity
          routes assignment (.existing existing election)
      pure ()
    run raw policy c.project c.jobset c.invocationRange alloc = run other replacement project jobset range next

public theorem pooledPreflight (hooks : SetupHooks ε Issue Term) (psql : System.FilePath) (c : Config Issue) :
    PooledPreflight hooks psql c := by
  intro ro raw other policy replacement project jobset range alloc next verify limits offer capacity routes existing election run
  have bindIf {α β : Type} (p : Prop) [Decidable p] (a b : IO α) (f : α → IO β) :
      ((if p then a else b) >>= f) = if p then a >>= f else b >>= f := by split <;> rfl
  simp only [run, preflightDb, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, bindIf]
  repeat' first | (apply bind_congr; intro) | apply if_congr Iff.rfl
  all_goals rename_i hasPool; cases hasPool <;> simp only [bind_assoc, pure_bind, bindIf] <;> rfl

/-- With the same cluster and name, replacing an empty source by a different OID is
observable. In contrast, a legacy plan with two matching local copies accepts even
without OIDs. Neither check distinguishes two histories at the same identifiers. -/
public def ReplacementControl (k : InstallKind) (u : World) : Prop :=
  ∀ (p : PlannedPins) (s l m : DbIdentity × Nat) (oid : Nat),
    let modern := { p with
      srcIdentity := some s.1, ledIdentity := some l.1, manIdentity := some m.1,
      srcOid := some s.2, ledOid := some l.2, manOid := some m.2 }
    let legacy := { modern with srcOid := none, ledOid := none, manOid := none }
    (checkPlannedMatch k.label modern (s.1, oid) l m none none "" u = .ok () u ↔ oid = s.2) ∧
    (checkPlannedMatch k.label modern s (l.1, oid) m (some (false, some modern)) none "" u = .ok () u ↔ oid = l.2) ∧
    checkPlannedMatch k.label legacy (s.1, oid) l m (some (false, some legacy))
      (some (false, some legacy)) "" u = .ok () u ∧
    ¬ checkPlannedMatch k.label legacy s l m none none "" u = .ok () u

public theorem replacementControl (k : InstallKind) (u : World) : ReplacementControl k u := by
  intro p s l m oid
  have h := plannedMatch k; unfold PlannedMatch at h
  simp only [h]; simp [eq_comm]

/-! ## Open correspondence with independent observations

`audit` counts mutating statements (even rolled back) and, per configured service,
reports system, name, OID, dump, intent count and receipt count. `history` reads the
immutable rows under the full canonical request, not its digest; `stdout` measures
the bytes printed by this command. `installed` independently observes the serving
queue, barrier setting and enabled policy-history guard for this lane. Supply these
observations for a fenced maintenance interval, not arbitrary concurrent traffic. -/

local notation "Audit" => World → Nat × (ServiceTarget → String × String × Nat × ByteArray × Nat × Nat)
local notation "History" => World → ServiceTarget → State ByteArray String String
local notation "Installed" => World → ScheduledConfig.Config × Bool × Bool
local notation "Continuity" => World → ServiceTarget → ByteArray

variable [Lean.FromJson Issue] (hooks : SetupHooks ε Issue Term) (psql : System.FilePath)
  (audit : Audit) (stdout : World → World → String) (history : History) (installed : Installed)

/-- Successful recovery reaches stdout only after the managed lookup and the live
receipt checks; the argument to `println` is exactly the returned payload. -/
public def Recovered (path : System.FilePath) (kind : InstallKind) (verify : Bool) : Prop :=
  ∀ s t, executeCommand hooks (.recoverReceipt psql path kind.label verify) s = .ok () t →
    ∃ raw, ∃ c : Config Issue, ∃ u v w x saved,
      loadSetup path s = .ok (raw, c) u ∧
      let ro := (TripleWrite.ofTargets psql c).toReadOnly
      hasTableRo ro.managed s!"{Hydra.Completion.ResourceReservedPostgres.table}.installation_receipts" u = .ok true v ∧
      lookupSavedReceiptRo ro.managed kind.label raw v = .ok (some saved) w ∧
      verifyRecoveredReceiptRo hooks psql ro c saved verify w = .ok () x ∧ IO.println saved x = .ok () t

public theorem recovered (path : System.FilePath) (kind : InstallKind) (verify : Bool) :
    Recovered hooks psql path kind verify := by
  intro s t done
  apply Triple.of_ok done
  simp only [executeCommand, tryVerifySavedReceiptRo]
  set_option experimental.vcgen true in vcgen
  subst_vars
  rename_i loaded _ _ _ _ _ verified _ _ printed present found
  exact ⟨_, _, _, _, _, _, _, loaded, present, found, verified, printed⟩

/-- Open at each negative control: no stdout, no write attempt and no durable change. -/
public def RefusesBeforeWrites (cmd : SetupCommand) (s : World) : Prop :=
  ∃ e t, executeCommand hooks cmd s = .error e t ∧ stdout s t = "" ∧ audit t = audit s

/-- Open at each original or copied *committed* history, also after lost stdout. Reads
are allowed on faithful copies, not authority to finish a partial installation there. -/
public def ReplayReceipt (path : System.FilePath) (k : InstallKind) (verify : Bool)
    (saved : String) (s : World) : Prop :=
  (∀ cmd ∈ [SetupCommand.recoverReceipt psql path k.label verify, .continueSetup psql path k verify],
    ∃ t, executeCommand hooks cmd s = .ok () t ∧ stdout s t = saved ++ "\n" ∧ audit t = audit s) ∧
  ∃ r t, Json.parse saved = .ok r ∧ executeCommand hooks (.inspectInstallation psql path k verify) s = .ok () t ∧
    audit t = audit s ∧ stdout s t = (Json.mkObj [("status", .str "committed"), ("kind", .str k.label),
      ("resumable", .bool false), ("receipt", r)]).compress ++ "\n"

/-- Open: a foreign history, an unrecorded intent or a failed requested journal check
cannot return even a previously valid payload. `continuity` is the operator's independent
history identity per role, stable across faithful copies but not divergent forks. -/
public def RejectRecovery (path : System.FilePath) (k : InstallKind) (verify : Bool)
    (continuity : Continuity) (original s : World) : Prop :=
  ∃ raw, ∃ c : Config Issue, ∃ u, loadSetup path s = .ok (raw, c) u ∧
    ((∃ target ∈ [c.source, c.ledger, c.managed], continuity original target ≠ continuity s target) ∨
      (verify ∧ ∃ id e t, Hydra.Evaluator.JournalAuthority.parse c.rule.authority = .ok id ∧
        hooks.verifyLiveJournal c.host c.port.toUInt16 id u = .error e t) ∨
      ((history s c.managed (canonicalIntentBytes k.label raw)).bind (·.receipt)) = none) ∧
    RefusesBeforeWrites hooks audit stdout (.recoverReceipt psql path k.label verify) s ∧
    (∀ row ∈ history original c.managed (canonicalIntentBytes k.label raw), row.receipt.isSome →
      RefusesBeforeWrites hooks audit stdout (.inspectInstallation psql path k verify) s ∧
      RefusesBeforeWrites hooks audit stdout (.continueSetup psql path k verify) s)

/-- Open at a committed redirect (not the uninitialized case). Three read paths
must all fail without writes. `restored` is a separately sampled world after
routing back to the original histories, not a new installation. -/
public def CommittedRedirect (path : System.FilePath) (k : InstallKind) (verify : Bool)
    (continuity : Continuity) (original redirect restored : World) (saved : String) : Prop :=
  ∃ raw, ∃ c : Config Issue, ∃ plan,
    (∀ w ∈ [original, redirect, restored], ∃ u, loadSetup path w = .ok (raw, c) u) ∧
    history original c.managed (canonicalIntentBytes k.label raw) = some ⟨plan, some saved⟩ ∧
    (∃ db ∈ [c.source, c.ledger, c.managed], continuity original db ≠ continuity redirect db) ∧
    (∀ db ∈ [c.source, c.ledger, c.managed], continuity original db = continuity restored db ∧
      history original db = history restored db) ∧
    RejectRecovery hooks psql audit stdout history path k verify continuity original redirect ∧
    ReplayReceipt hooks psql audit stdout path k verify saved restored

public theorem redirectRefused {path k verify continuity original redirect restored saved}
    (h : CommittedRedirect hooks psql audit stdout history path k verify continuity original redirect restored saved) :
    RefusesBeforeWrites hooks audit stdout (.recoverReceipt psql path k.label verify) redirect ∧
    RefusesBeforeWrites hooks audit stdout (.inspectInstallation psql path k verify) redirect ∧
    RefusesBeforeWrites hooks audit stdout (.continueSetup psql path k verify) redirect := by
  obtain ⟨raw, c, plan, files, known, _, _, ⟨raw', c', _, load, _, recover, check⟩, _⟩ := h
  obtain ⟨_, read⟩ := files redirect (by simp)
  rw [read] at load; cases load
  exact ⟨recover, check _ known rfl⟩

/-- Check the request and the pending managed entry at the independently sampled
original deployment, not through the restarted route. Modern plans pin all three
identities. Legacy plans retain their exact bytes; check only pins they carried.
Do not require local intent rows here: one or both may still be missing. -/
private def OriginalPlan (path : System.FilePath) (k : InstallKind) (original : World)
    (raw : Json) (c : Config Issue) (plan : String) (p : PlannedPins) : Prop :=
  (∃ u present t, loadSetup path original = .ok (raw, c) u ∧
    readPrecommittedRo (TripleWrite.ofTargets psql c).toReadOnly.managed k raw (k == .attachGroup)
      u = .ok (some (present, some p)) t) ∧
  history original c.managed (canonicalIntentBytes k.label raw) = some ⟨plan, none⟩ ∧
  Hydra.Config.parseJsonAs plan = .ok p ∧
  let identity := fun db =>
    let (sys, name, oid, _) := (audit original).2 db
    ((⟨name, sys⟩ : DbIdentity), oid)
  let (s, l, m) := (identity c.source, identity c.ledger, identity c.managed)
  distinctDbIds s.1 l.1 m.1 ∧ verifyPlannedIdentities p s l m original = .ok () original

/-- Open on pre-receipt interruption. Use the original managed plan independently retained
by the operator. Require explicit refusal on redirects, not a fresh/empty status.
If the only durable row disappears with a managed redirect this is stronger than the
current inspection path. Test forks, leased continuation and journal verification. -/
public def InterruptedRefusal (path : System.FilePath) (k : InstallKind) (verify : Bool)
    (plan : String) (continuity : Continuity) (original s : World) : Prop :=
  ∃ raw, ∃ c : Config Issue, ∃ u, ∃ p : PlannedPins, loadSetup path s = .ok (raw, c) u ∧
    OriginalPlan psql audit history path k original raw c plan p ∧
    let key := canonicalIntentBytes k.label raw
    let wrong (target : ServiceTarget) (id : Option DbIdentity) (oid : Option Nat) :=
      let (sys, name, number, _) := (audit s).2 target
      (∃ i ∈ id, i.db ≠ name ∨ i.sysId ≠ sys) ∨ (∃ n ∈ oid, n ≠ number)
    let conflict (target : ServiceTarget) (oid : Option Nat) :=
      match history s target key with
      | none => oid = none ∨ ((audit s).2 target).2.2.2.2.1 ≠ 0
      | some row => row.binding ≠ plan
    ((∃ target ∈ [c.source, c.ledger, c.managed], continuity original target ≠ continuity s target) ∨
      (k = .setup ∧ c.issue.isSome) ∨
      (verify ∧ ∃ id e t, Hydra.Evaluator.JournalAuthority.parse c.rule.authority = .ok id ∧
        hooks.verifyLiveJournal c.host c.port.toUInt16 id u = .error e t) ∨
      wrong c.source p.srcIdentity p.srcOid ∨ wrong c.ledger p.ledIdentity p.ledOid ∨
      wrong c.managed p.manIdentity p.manOid ∨ history s c.managed key ≠ some ⟨plan, none⟩ ∨
      conflict c.source p.srcOid ∨ conflict c.ledger p.ledOid) ∧
    RefusesBeforeWrites hooks audit stdout (.inspectInstallation psql path k verify) s ∧
    RefusesBeforeWrites hooks audit stdout (.continueSetup psql path k verify) s

private def initial (psql path : System.FilePath) (k : InstallKind) (verify : Bool) : SetupCommand :=
  match k with | .setup => .setup psql path verify | .attachGroup => .attachGroup psql path verify

/-- Open after a crash or an installer error during a source or ledger precommit.
Compare on the original routes after draining outstanding effects. Only a prefix is
allowed; `committed` classifies the interrupted transaction independently of the reply.
A killed process need not have produced an IO result. -/
public def PrecommitCut (path : System.FilePath) (k : InstallKind) (atLedger committed : Bool)
    (s cut : World) (plan : String) : Prop :=
  ∃ raw, ∃ c : Config Issue, ∃ u, ∃ p : PlannedPins,
    loadSetup path s = .ok (raw, c) u ∧ Hydra.Config.parseJsonAs plan = .ok p ∧
    let key := canonicalIntentBytes k.label raw
    let pinned (target : ServiceTarget) (id : Option DbIdentity) (oid : Option Nat) :=
      let (sys, name, number, _) := (audit s).2 target
      let (sys', name', number', _) := (audit cut).2 target
      id = some ⟨name, sys⟩ ∧ oid = some number ∧ (sys', name', number') = (sys, name, number)
    pinned c.source p.srcIdentity p.srcOid ∧ pinned c.ledger p.ledIdentity p.ledOid ∧
    pinned c.managed p.manIdentity p.manOid ∧
    let recorded target := (history s target).record key plan = (.recorded, history cut target)
    let untouched target := history cut target = history s target ∧ (audit cut).2 target = (audit s).2 target
    recorded c.managed ∧
    (if atLedger || committed then recorded c.source else untouched c.source) ∧
    (if atLedger && committed then recorded c.ledger else untouched c.ledger)

private def ExistingBinding (raw : Json) (queue : ScheduledConfig.Config) : Prop :=
  ∃ d : ExistingManaged, raw.getObjValAs? ExistingManaged "existingManaged" = .ok d ∧
      queue.destination.evaluationOrigin = d.evaluationOrigin ∧ queue.destination.realizationOrigin = d.realizationOrigin ∧
      queue.destination.ledgerHistory = d.ledgerHistory ∧ queue.wireHistory = d.wireHistory ∧ queue.scope = d.scope ∧
      queue.destination.pool = d.pool ∧ queue.destination.resourceLimits = GroupExpansion.sortLimits d.resourceLimits

/-- Open on serviceable grouped installations, including restored interrupted ones.
`record` freezes the identical plan at all three databases; only managed acknowledges.
The single new receipt must describe the live lane, preserving all earlier entries. -/
public def CompleteInstallation (path : System.FilePath) (k : InstallKind) (verify continuing barrier : Bool)
    (s t : World) : Prop :=
  ∃ raw, ∃ c : Config Issue, ∃ u plan, ∃ p : PlannedPins, ∃ r : Json, ∃ queue : ScheduledConfig.Config,
    loadSetup path s = .ok (raw, c) u ∧ Hydra.Config.parseJsonAs plan = .ok p ∧
    let key := canonicalIntentBytes k.label raw
    let cmd := if continuing then SetupCommand.continueSetup psql path k verify else initial psql path k verify
    executeCommand hooks cmd s = .ok () t ∧ stdout s t = r.compress ++ "\n" ∧
    (∀ target ∈ [c.source, c.ledger], history t target = ((history s target).record key plan).2 ∧
      history t target key = some ⟨plan, none⟩) ∧
    let unchanged (target : ServiceTarget) (id : Option DbIdentity) (oid : Option Nat) :=
      let (sys, name, number, _, count, receipts) := (audit s).2 target
      let (sys', name', number', _, count', receipts') := (audit t).2 target
      (sys, name, number) = (sys', name', number') ∧
      (∀ i ∈ id, i = ⟨name, sys⟩) ∧ (∀ n ∈ oid, n = number) ∧
      (¬continuing → id.isSome ∧ oid.isSome) ∧
      count' = count + (if (history s target key).isSome then 0 else 1) ∧
      receipts' = receipts + (if target == c.managed then 1 else 0)
    unchanged c.source p.srcIdentity p.srcOid ∧ unchanged c.ledger p.ledIdentity p.ledOid ∧
    unchanged c.managed p.manIdentity p.manOid ∧
    let planned := ((history s c.managed).record key plan).2
    planned.acknowledge key plan r.compress = (.recorded, history t c.managed) ∧
    r.getObjValAs? ScheduledConfig.Config "managedWarmQueue" = .ok queue ∧
    (r.getObjVal? "workerActivationBarrier").toOption = (if barrier then some (.bool true) else none) ∧
    r.getObjValAs? String "project" = .ok c.project ∧ r.getObjValAs? String "jobset" = .ok c.jobset ∧
    r.getObjValAs? String "host" = .ok c.host ∧ r.getObjValAs? Nat "port" = .ok c.port ∧
    (∀ wire ∈ p.wireHistory, wire = queue.wireHistory) ∧ (∀ scope ∈ p.scope, scope = queue.scope) ∧
    (k = .setup → p.destOrigin.isSome ∧ p.wireHistory.isSome ∧ p.scope.isSome ∧
      p.workerActivationBarrier.getD false = barrier) ∧
    (∀ origin ∈ p.destOrigin, origin.evaluation = queue.destination.evaluationOrigin ∧
      origin.realization = queue.destination.realizationOrigin) ∧
    (k = .attachGroup → ExistingBinding raw queue) ∧
    installed t = (queue, barrier, true) ∧ queue.evaluator.registry = c.source ∧
    queue.evaluator.ledger = c.ledger ∧ queue.destination.ledger = c.managed ∧
    queue.destination.registry = c.managed ∧ queue.evaluator.evaluationOrigin = p.evalOrigin.evaluation ∧
    queue.evaluator.realizationOrigin = p.evalOrigin.realization ∧ queue.rule = c.rule ∧
    queue.evaluationPlacement = c.evaluationPlacement ∧ queue.evaluationGroupBudget = c.evaluationGroupBudget ∧
    queue.evaluator.invocationRange = c.invocationRange ∧
    ReplayReceipt hooks psql audit stdout path k verify r.compress t

/-- Open: restore original routes, inspect the managed-only or managed+source cut,
then complete once. This also covers legacy plans with *both* matching local rows,
and resumption before creation of policy history. A fresh re-invocation may attempt
a conflicting managed precommit on attachment; compare dumps here, not write count. -/
public def ResumeInstallation (path : System.FilePath) (k : InstallKind) (verify barrier : Bool) (s : World) : Prop :=
  RefusesBeforeWrites hooks audit stdout (.recoverReceipt psql path k.label verify) s ∧
  (∃ e x, executeCommand hooks (initial psql path k verify) s = .error e x ∧ stdout s x = "" ∧
    (audit x).2 = (audit s).2) ∧
  ∃ u t, executeCommand hooks (.inspectInstallation psql path k verify) s = .ok () u ∧ audit u = audit s ∧
    stdout s u = (Json.mkObj [("status", .str "interrupted_precommit"), ("kind", .str k.label),
      ("resumable", .bool true)]).compress ++ "\n" ∧
    CompleteInstallation hooks psql audit stdout history installed path k verify true barrier u t

/-- For a valid grouped request, identify the exact path to the read-only preflight.
Pure validations leave the world unchanged. IO validations (including optional
budget validation) must chain from the file read; attachment cannot skip them. -/
private def FreshInputs (raw : Json) (c : Config Issue) (k : InstallKind) (u v : World)
    (pf : PreflightedInstall ε Issue k) : Prop :=
  ∃ election realLimits evalLimits, raw.getObjValAs? Bool "groupedManaged" = .ok true ∧
    Hydra.Config.decodeObj raw (fun fields =>
      (fun e => (e, fields.get? "realizationResourceLimits", fields.get? "evaluationResourceLimits")) <$>
        Hydra.Config.fieldD fields "scalerElection" false) = .ok (election, realLimits, evalLimits) ∧
    c.invocationRange.mapM (·.assignment) = .ok pf.alloc ∧
    let budget := fun a b => match c.evaluationGroupBudget with
      | none => a = b
      | some policy => ∃ checked, GroupEvaluationBudget.Postgres.validatePolicy policy a = .ok checked b
    (match k, pf.destination with
    | .setup, .fresh mode admission =>
      groupedSetup c raw = .ok true ∧ (c.evaluationGroupBudget.isSome → c.invocationRange.isSome) ∧
      ∃ i j m, budget u i ∧ provisionMode hooks c election true i = .ok mode j ∧
        realizationLimits c realLimits true j = .ok pf.destLimits m ∧
        validateSetup hooks c true pf.destLimits m = .ok pf.offer v ∧
        hooks.provisionManagedAdmission raw pf.offer.worker pf.offer.claimant pf.offer.profile = .ok admission
    | .attachGroup, .existing existing el =>
      raw.getObjValAs? ExistingManaged "existingManaged" = .ok existing ∧ el = election ∧
      c.invocationRange.isSome ∧ c.controlledIntake.getD false = false ∧ c.issue = none ∧ c.controllerTerm = none ∧
      (raw.getObjVal? "workerActivationBarrier").toOption ≠ some .null ∧
      pf.destLimits = GroupExpansion.sortLimits existing.resourceLimits ∧ checkGroupedRule c.rule = .ok () ∧
      ∃ i j, Hydra.Completion.ResourceReservedPostgres.validateLimits existing.pool pf.destLimits u = .ok () i ∧
        validateSetup hooks c true pf.destLimits i = .ok pf.offer j ∧ budget j v)

/-- Open: identify the interrupted *call* separately from its durable effect. `failure`
is the result of apply, not the diagnostic wrapper. The same generated plan, request
and targets must survive restart. `cut` is independently supplied after resolving
outstanding transactions; `committed` is not inferred from an IO error. -/
public def InterruptedRetry (path : System.FilePath) (k : InstallKind) (verify barrier atLedger committed : Bool)
    (continuity : Continuity) (s failure cut : World) (plan : String) : Prop :=
  ∃ raw, ∃ c : Config Issue, ∃ u v i j start e, ∃ pf : PreflightedInstall ε Issue k, ∃ p : PlannedPins,
    loadSetup path s = .ok (raw, c) u ∧ pf.raw = raw ∧ pf.config = c ∧ pf.workerBarrier = barrier ∧
    FreshInputs hooks raw c k u v pf ∧
    evaluatorLimits c (raw.getObjVal? "evaluationResourceLimits").toOption v = .ok pf.capacity i ∧
    hooks.evaluatorRoutes c.rule.authority c.evaluationPlacement.claimant c.host c.port.toUInt16 i = .ok pf.routes j ∧
    let w := TripleWrite.ofTargets psql c
    preflightDb hooks psql w.toReadOnly c raw false verify true pf.destLimits pf.offer pf.capacity pf.routes
      pf.alloc pf.destination j = .ok pf start ∧
    FailedPrefix w pf start p atLedger e failure ∧ applyInstall hooks psql w pf start = .error e failure ∧
    plan = (toJson p).compress ∧ Hydra.Config.parseJsonAs plan = .ok p ∧
    (match k with
    | .attachGroup => executeCommand hooks (.attachGroup psql path verify) s = .error e failure ∧ stdout s failure = ""
    | .setup => ∃ a b t, reportRo "source" w.toReadOnly.source failure = .ok () a ∧
        reportRo "ledger" w.toReadOnly.ledger a = .ok () b ∧ reportRo "managed" w.toReadOnly.managed b = .ok () t ∧
        executeCommand hooks (.setup psql path verify) s = .error
          (IO.userError s!"Installation unconfirmed. Inspect all three databases before recovery. {e}") t ∧ stdout s t = "") ∧
    let key := canonicalIntentBytes k.label raw
    (∀ target ∈ [c.source, c.ledger, c.managed], continuity cut target = continuity s target ∧
      continuity failure target = continuity s target ∧
      (history failure target = history cut target ∨
        (target = (if atLedger then c.ledger else c.source) ∧ committed ∧
          (history failure target).record key plan = (.recorded, history cut target)))) ∧
    PrecommitCut (Issue := Issue) audit history path k atLedger committed s cut plan ∧
    history cut c.managed key = some ⟨plan, none⟩ ∧
    (∃ r, loadSetup path cut = .ok (raw, c) r) ∧
    ResumeInstallation hooks psql audit stdout history installed path k verify barrier cut ∧
    ∃ inspected t receipt, executeCommand hooks (.inspectInstallation psql path k verify) cut = .ok () inspected ∧
      (∃ r, loadSetup path inspected = .ok (raw, c) r) ∧ history inspected = history cut ∧
      executeCommand hooks (.continueSetup psql path k verify) inspected = .ok () t ∧
      history t c.managed key = some ⟨plan, some receipt⟩ ∧
      history t c.source key = some ⟨plan, none⟩ ∧ history t c.ledger key = some ⟨plan, none⟩ ∧
      stdout inspected t = receipt ++ "\n"

/-- Open at receipt commit after a lost reply. The caller supplies the original
plan bytes. Load the same request again on restart; replay is not explained by a
second install with a similar payload. History continuity permits faithful copies. -/
public def LostReceipt (path : System.FilePath) (k : InstallKind) (verify : Bool)
    (plan : String) (continuity : Continuity) (before cut : World) : Prop :=
  ∃ raw, ∃ c : Config Issue, ∃ p : PlannedPins, ∃ saved u,
    OriginalPlan psql audit history path k before raw c plan p ∧ loadSetup path cut = .ok (raw, c) u ∧
    let key := canonicalIntentBytes k.label raw
    (∀ db ∈ [c.source, c.ledger, c.managed], continuity before db = continuity cut db) ∧
    (∀ db ∈ [c.source, c.ledger], history before db key = some ⟨plan, none⟩ ∧ history cut db = history before db) ∧
    (history before c.managed).acknowledge key plan saved = (.recorded, history cut c.managed) ∧
    ReplayReceipt hooks psql audit stdout path k verify saved cut

/-- Control on the specification itself: changing just the supplied plan cannot
serve as evidence of either a redirect refusal or receipt recovery. Use the
original file and original managed entry, independently of the restart's answers. -/
public def ChangedPlan (path : System.FilePath) (k : InstallKind) (verify : Bool) : Prop :=
  ∀ plan continuity original s raw u (c : Config Issue), loadSetup path original = .ok (raw, c) u →
    history original c.managed (canonicalIntentBytes k.label raw) ≠ some ⟨plan, none⟩ →
    ¬ InterruptedRefusal hooks psql audit stdout history path k verify plan continuity original s ∧
    ¬ LostReceipt hooks psql audit stdout history path k verify plan continuity original s

public theorem changedPlan (path : System.FilePath) (k : InstallKind) (verify : Bool) :
    ChangedPlan hooks psql audit stdout history path k verify := by
  intro plan continuity original s raw u c loaded changed
  have impossible {r d pins} (h : OriginalPlan psql audit history path k original r (d : Config Issue) plan pins) : False := by
    obtain ⟨⟨_, _, _, read, _⟩, bound, _⟩ := h
    rw [loaded] at read; cases read
    exact changed bound
  constructor
  · rintro ⟨_, _, _, _, _, h, _⟩; exact impossible h
  · rintro ⟨_, _, _, _, _, h, _⟩; exact impossible h

/-- Control on the executable: even matching physical identities cannot rescue a
local precommit whose decoded plan disagrees with the managed row. -/
public def LocalPlanConflict (k : InstallKind) : Prop :=
  ∀ (p q : PlannedPins) s l m src led msg (u : World), p ≠ q →
    verifyPlannedIdentities p s l m u = .ok () u →
    (∃ present, src = some (present, some q) ∨ led = some (present, some q)) →
    checkPlannedMatch k.label p s l m src led msg u = .error (IO.userError msg) u

public theorem localPlanConflict (k : InstallKind) : LocalPlanConflict k := by
  rintro p q s l m src led msg u changed verified ⟨present, conflict⟩
  unfold checkPlannedMatch
  rw [EIO.bind_of_ok _ verified]
  rcases conflict with rfl | rfl <;>
    simp [precommittedMatches, Ne.symm changed, EIO.bind_throw_eq]

/-- The successful receipt transition changes exactly the entry at the request
loaded on restart. Even a different request with identical receipt bytes cannot
explain the transition. -/
public def LostReceiptKey (path : System.FilePath) (k : InstallKind) (verify : Bool) : Prop :=
  ∀ plan continuity before cut raw retry (c next : Config Issue) u v,
    LostReceipt hooks psql audit stdout history path k verify plan continuity before cut →
    loadSetup path before = .ok (raw, c) u → loadSetup path cut = .ok (retry, next) v →
    raw = retry ∧ c = next ∧
    (∃ saved, history cut c.managed (canonicalIntentBytes k.label retry) = some ⟨plan, some saved⟩ ∧
      ReplayReceipt hooks psql audit stdout path k verify saved cut) ∧
    ∀ key, history before c.managed key ≠ history cut c.managed key ↔ key = canonicalIntentBytes k.label retry

public theorem lostReceiptKey (path : System.FilePath) (k : InstallKind) (verify : Bool) :
    LostReceiptKey hooks psql audit stdout history path k verify := by
  intro plan continuity before cut raw retry c next u v h loaded reloaded
  obtain ⟨_, _, _, saved, _, ⟨⟨_, _, _, first, _⟩, pending, _⟩, second, _, _, recorded, replay⟩ := h
  rw [loaded] at first; cases first
  rw [reloaded] at second; cases second
  simp only [State.acknowledge, pending, ne_eq, not_true_eq_false, ↓reduceIte, Prod.mk.injEq] at recorded
  refine ⟨rfl, rfl, ⟨saved, ?_, replay⟩, ?_⟩
  · rw [← recorded.2]; simp [updateEntry]
  intro key
  rw [← recorded.2]
  by_cases same : key = canonicalIntentBytes k.label raw
  · subst key; simp [pending, updateEntry]
  · simp [updateEntry, same]

/-- With a faithful lookup, a different kind or changed canonical request on the
same managed database cannot recover the lost receipt. Require that it had no
receipt of its own before this commit: another valid lane need not fail. -/
public def UnrecordedReplay (path other : System.FilePath) (k alt : InstallKind) (verify : Bool) : Prop :=
  ∀ plan continuity before cut raw retry (c next : Config Issue) u x y z,
    LostReceipt hooks psql audit stdout history path k verify plan continuity before cut →
    loadSetup path before = .ok (raw, c) u → loadSetup other cut = .ok (retry, next) x →
    next.managed = c.managed →
    let key := canonicalIntentBytes alt.label retry
    let tx := (TripleWrite.ofTargets psql next).toReadOnly.managed
    key ≠ canonicalIntentBytes k.label raw → ((history before c.managed key).bind (·.receipt)) = none →
    hasTableRo tx s!"{Hydra.Completion.ResourceReservedPostgres.table}.installation_receipts" x = .ok true y →
    lookupSavedReceiptRo tx alt.label retry y = .ok ((history cut next.managed key).bind (·.receipt)) z →
    executeCommand hooks (.recoverReceipt psql other alt.label verify) cut =
      .error (IO.userError s!"no installation receipt recorded for {alt.label} intent") z

public theorem unrecordedReplay (path other : System.FilePath) (k alt : InstallKind) (verify : Bool) :
    UnrecordedReplay hooks psql audit stdout history path other k alt verify := by
  intro plan continuity before cut raw retry c next u x y z lost loaded changed same key tx different absent table read
  have original := lost
  have preserved : history before c.managed key = history cut c.managed key := by
    obtain ⟨_, _, _, _, _, _, reloaded, _⟩ := lost
    obtain ⟨rfl, _, _, exactKey⟩ := (lostReceiptKey hooks psql audit stdout history path k verify)
      plan continuity before cut _ _ _ _ _ _ original loaded reloaded
    exact not_not.mp (mt (exactKey key).mp different)
  rw [same, ← preserved, absent] at read
  dsimp only [tx] at read
  simp only [executeCommand, tryVerifySavedReceiptRo]
  erw [EIO.bind_of_ok _ changed, EIO.bind_of_ok _ table]
  simp only [↓reduceIte, bind_assoc, EIO.bind_of_ok _ read, pure_bind, EIO.throw_eq]

/-- Initial observations for the two-lane comparison: five distinct physical
identities, fresh B evaluators, A's one retained receipt and the independently
observed live A queue and barrier on the *same* managed target as B. -/
private def AttachmentBasis (a : System.FilePath) (savedA : String) (rawB : Json)
    (b : Config Issue) (barrier : Bool) (s : World) (empty : World → ServiceTarget → Bool)
    (liveA : Installed) : Prop :=
  ∃ rawA, ∃ aCfg : Config Issue, ∃ u plan r, ∃ q : ScheduledConfig.Config,
    loadSetup a s = .ok (rawA, aCfg) u ∧ Json.parse savedA = .ok r ∧
    r.getObjValAs? ScheduledConfig.Config "managedWarmQueue" = .ok q ∧
    (r.getObjVal? "workerActivationBarrier").toOption = (if barrier then some (.bool true) else none) ∧
    liveA s = (q, barrier, true) ∧ aCfg.managed = b.managed ∧
    q.evaluator.registry = aCfg.source ∧ q.evaluator.ledger = aCfg.ledger ∧
    q.destination.registry = b.managed ∧ q.destination.ledger = b.managed ∧
    ExistingBinding rawB q ∧
    let counts := fun target => ((audit s).2 target).2.2.2.2
    let identity := fun target => let (sys, _, oid, _) := (audit s).2 target; (sys, oid)
    let key := canonicalIntentBytes "setup" rawA
    ([aCfg.source, aCfg.ledger, b.source, b.ledger, b.managed].map identity).Nodup ∧
    (∀ db ∈ [aCfg.source, aCfg.ledger], counts db = (1, 0)) ∧
    counts b.managed = (1, 1) ∧ history s b.managed key = some ⟨plan, some savedA⟩ ∧
    (∀ db ∈ [aCfg.source, aCfg.ledger], history s db key = some ⟨plan, none⟩) ∧
    (∀ db ∈ [b.source, b.ledger], empty s db ∧ counts db = (0, 0) ∧ history s db = fun _ => none)

/-- The independent managed observation carries the immutable pool pins and
complete enrolled lanes. Compare policy up to canonical resource order, and the
selected inclusive range, not merely the presence of the optional setting. -/
private def PoolCompatible (raw : Json) (b : Config Issue)
    (observed : Option (String × String × GroupEvaluationBudget.State)) : Prop :=
  match observed, b.evaluationGroupBudget with
  | none, none => True
  | some (wire, scope, pool), some policy =>
    ∃ d : ExistingManaged, ∃ pin alloc, raw.getObjValAs? ExistingManaged "existingManaged" = .ok d ∧
      d.wireHistory = wire ∧ d.scope = scope ∧ pool.policy.equiv policy ∧
      b.invocationRange = some pin ∧ pin.assignment = .ok alloc ∧
      (∀ lane ∈ pool.lanes, (lane.project, lane.jobset) ≠ (b.project, b.jobset) ∧
        (lane.lastInvocation.toNat < alloc.allocation.first ∨ alloc.allocation.last < lane.firstInvocation.toNat))
  | _, _ => False

local notation "Pool" => World → ServiceTarget → Option (String × String × GroupEvaluationBudget.State)

/-- Open, stronger than today's presence check. Refuse an incompatible pool, policy,
jobset or invocation range *before* any intent. Run with independently compatible
barrier settings so a barrier diagnostic cannot masquerade as this refusal. -/
public def RejectPooledAttachment (path : System.FilePath) (verify : Bool)
    (pool : Pool) (a : System.FilePath) (savedA : String) (liveA : Installed)
    (empty : World → ServiceTarget → Bool) (s : World) : Prop :=
  ∃ raw, ∃ b : Config Issue, ∃ u, loadSetup path s = .ok (raw, b) u ∧
    AttachmentBasis audit history a savedA raw b (liveA s).2.1 s empty liveA ∧
    raw.getObjValAs? Bool "groupedManaged" = .ok true ∧
    raw.getObjValAs? Bool "scalerElection" = .ok true ∧
    b.workerActivationBarrier = some (liveA s).2.1 ∧
    (∀ policy ∈ b.evaluationGroupBudget, ∃ valid x, GroupEvaluationBudget.Postgres.validatePolicy policy u = .ok valid x) ∧
    (∃ pin alloc, b.invocationRange = some pin ∧ pin.assignment = .ok alloc) ∧
    ¬PoolCompatible raw b (pool s b.managed) ∧
    ∃ e t, executeCommand hooks (.attachGroup psql path verify) s = .error e t ∧
      audit t = audit s ∧ history t = history s ∧ stdout s t = "" ∧
      (∀ db ∈ [b.source, b.ledger, b.managed], history t db (canonicalIntentBytes "attach-group" raw) = none) ∧
      ReplayReceipt hooks psql audit stdout a .setup verify savedA t

/-- Successful attachment to the observed pool adds this exact lane. Check both
newly minted identities at enrollment: neither is supplied by the initial config.
The SQL reader sorts lanes, whereas `enrollLane` appends them. -/
private def AttachedLane (b : Config Issue) (pool : Pool) (s t : World) : Prop :=
  match pool s b.managed with
  | none => pool t b.managed = none
  | some (wire, scope, prior) =>
    ∃ pin alloc after expected, b.invocationRange = some pin ∧ pin.assignment = .ok alloc ∧
      let q := (installed t).1
      let lane : GroupEvaluationBudget.LaneSpec := ⟨b.project, b.jobset, q.evaluator.ledgerHistory,
        q.evaluator.evaluationOrigin, alloc.allocation.first.toUInt64, alloc.allocation.last.toUInt64⟩
      GroupEvaluationBudget.canEnrollLane prior.lanes lane = .ok () ∧ prior.enrollLane lane = .ok expected ∧
      pool t b.managed = some (wire, scope, after) ∧ after.policy = prior.policy ∧ after.grants = prior.grants ∧
      after.lanes.toList.Perm expected.lanes.toList

/-- Open for both barrier settings. B's conflicting request must leave A and the two
fresh databases untouched; changing just this flag to matching or omitted must allow
one B commit. The refused intent still has no receipt afterward. -/
public def CorrectedAttachment (a wrong retry : System.FilePath) (savedA : String)
    (verify barrier : Bool) (s : World) (empty : World → ServiceTarget → Bool)
    (liveA : Installed) (pool : Pool) : Prop :=
  ∃ bad good, ∃ b conflict : Config Issue, ∃ u v,
    loadSetup wrong s = .ok (bad, conflict) u ∧ loadSetup retry s = .ok (good, b) v ∧
    AttachmentBasis (Issue := Issue) audit history a savedA good b barrier s empty liveA ∧
    PoolCompatible good b (pool s b.managed) ∧
    bad.compress = (good.setObjVal! "workerActivationBarrier" (.bool (!barrier))).compress ∧
    (good.getObjVal? "workerActivationBarrier").toOption ∈ [none, some (.bool barrier)] ∧
    conflict = { b with workerActivationBarrier := some (!barrier) } ∧
    (∀ flag ∈ b.workerActivationBarrier, flag = barrier) ∧
    (∀ db ∈ [b.source, b.ledger, b.managed], history s db (canonicalIntentBytes "attach-group" good) = none) ∧
    ∃ x t, executeCommand hooks (.attachGroup psql wrong verify) s =
      .error (IO.userError "workerActivationBarrier mismatch on existing managed fleet") x ∧
      audit x = audit s ∧ history x = history s ∧ stdout s x = "" ∧
      pool x b.managed = pool s b.managed ∧ AttachedLane installed b pool x t ∧
      (∃ r, loadSetup retry x = .ok (good, b) r) ∧
      (∃ z, executeCommand hooks (.inspectInstallation psql retry .attachGroup verify) x = .ok () z ∧
        audit z = audit x ∧ stdout x z = (Json.mkObj [("status", .str "uninitialized"),
          ("kind", .str "attach-group"), ("resumable", .bool false)]).compress ++ "\n") ∧
      (∀ w ∈ [x, t], liveA w = liveA s ∧ ReplayReceipt hooks psql audit stdout a .setup verify savedA w ∧
        (∃ aRaw, ∃ aCfg : Config Issue, ∃ r r', loadSetup a s = .ok (aRaw, aCfg) r ∧
          loadSetup a w = .ok (aRaw, aCfg) r' ∧
          (∀ db ∈ [aCfg.source, aCfg.ledger], (audit w).2 db = (audit s).2 db)) ∧
        (∃ r, loadSetup wrong w = .ok (bad, conflict) r) ∧
        RefusesBeforeWrites hooks audit stdout (.recoverReceipt psql wrong "attach-group" verify) w ∧
        (∀ db ∈ [b.source, b.ledger, b.managed], history w db (canonicalIntentBytes "attach-group" bad) = none)) ∧
      CompleteInstallation hooks psql audit stdout history installed retry .attachGroup verify false barrier x t

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup
