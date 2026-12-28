module

public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public import HydraElasticitySchedulerPostgres.GroupFleet.Runtime
public import HydraFoundationProof.WP.Guard
import all Lean.Data.Json.Basic
import all HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup

/-! A configuration error names its member. A successful inspection names
one exact trigger, or reports a bounded capacity view. Neither is authority
to activate, mutate or start work. -/

namespace Hydra.Controller.SchedulerPostgresHost
open Hydra.Config Hydra.WP
open Lean (Json toJson fromJson?)
namespace Group

public def diagnostics {α : Type} : Validate String α → Array String
  | .ok _ => #[]
  | .error es => es

private theorem ap {α β : Type} (f : Validate String (α → β)) (x : Validate String α) :
    diagnostics (f <*> x) = diagnostics f ++ diagnostics x := by
  cases f <;> cases x <;> simp [Seq.seq, Validate.seq, diagnostics]

private theorem allErrors {α β : Type} (decode : α → Validate String β) (xs : Array α) :
    diagnostics (Validate.traverse decode xs) = xs.flatMap (diagnostics ∘ decode) := by
  rw [Validate.traverse, Array.flatMap_eq_foldl]
  refine (Array.foldl_hom diagnostics (g₂ := fun acc x => acc ++ diagnostics (decode x)) ?_).symm
  intro v x
  rw [ap]
  cases v <;> rfl

/-- Every field diagnostic keeps the original array position, even when
another member or another independent field is malformed. -/
public theorem indexed (items : Array Json) :
    diagnostics (decodeIndexedMembers (.arr items)) = items.zipIdx.flatMap fun (j,i) =>
      let errors := match j.getObj? with
        | .error msg => #[msg]
        | .ok o => diagnostics ((HasSchemaObj.schemaObj (α := HostMember)).checkObj o)
      errors.map fun e => s!"members[{i}]: {e}" := by
  unfold decodeIndexedMembers
  simp only [Json.getArr?, pure, Except.pure, allErrors]
  congr 1
  funext ⟨item,i⟩
  simp only [Function.comp_apply]
  cases item.getObj? with
  | error => rfl
  | ok obj => dsimp only; cases (HasSchemaObj.schemaObj (α := HostMember)).checkObj obj <;> simp [diagnostics, Validate.mapErrors]

private theorem skip {α : Type} (f : Validate String Unit) (x : Validate String α) :
    diagnostics (f *> x) = diagnostics f ++ diagnostics x := by
  cases f <;> cases x <;> simp [SeqRight.seqRight, Validate.seq, Functor.map, Validate.map, diagnostics]

private theorem schemaError {α β : Type} (f : SchemaObj (α → β)) (x : SchemaObj α) (o : JsonObj) :
    diagnostics ((f <*> x).run o) = diagnostics (f.run o) ++ diagnostics (x.run o) :=
  ap _ _

private theorem block {α : Type} {v : Validate String α} {x a b c d e f : Array String}
    (nonempty : x ≠ #[]) (eq : a ++ (b ++ x ++ c ++ d ++ e ++ f) = diagnostics v) :
    ∃ left right : Array String, v.toExceptString =
      .error (String.intercalate "; " (left ++ x ++ right).toList) := by
  refine ⟨a ++ b, c ++ d ++ e ++ f, ?_⟩
  cases v with
  | ok => simp [diagnostics] at eq; exact (nonempty eq.2.2.1).elim
  | error es =>
    change _ = es at eq
    subst es
    simp only [Array.append_assoc]; rfl

/-- Rendering the complete command configuration keeps the member errors
as a contiguous block, not just the first failure. -/
public theorem rendered {o : JsonObj} {items : Array Json} (found : o.get? "members" = some (.arr items))
    (bad : diagnostics (decodeIndexedMembers (.arr items)) ≠ #[]) :
    ∃ left right : Array String, fromJson? (α := GroupHostConfig) (.obj o) =
      .error (String.intercalate "; " (left ++ diagnostics (decodeIndexedMembers (.arr items)) ++ right).toList) := by
  unfold fromJson? instFromJsonGroupHostConfig
  dsimp only [SchemaObj.decode, decodeObj, Json.getObj?, Bind.bind, Except.bind, pure, Except.pure]
  generalize h : SchemaObj.checkObj _ o _ _ = val
  have eq := congrArg diagnostics h
  simp only [SchemaObj.checkObj, skip, schemaError, found] at eq
  exact block bad eq

open ExecutorDirectory
local notation "Inventory" => Snapshot Address

/-- **Open** at the actual election and return observations of one call.
The three cuts are respectively the last probe-side directory read, the
locked comparison, and the directory and activation samples used for output;
the latter need not be atomic with the gate sample. The declared projections
must be faithful even if the directory was changed by `hook`. -/
public def RegistrationResult (psql : System.FilePath) (cfg : GroupHostConfig)
    (directories : World → World → Inventory × Inventory × Inventory)
    (gate : World → World → UInt64 → WarmPool.Demand)
    (enabled : World → World → Bool) (activated : World → World → UInt64 → Option Hydra.Agent.WorkerInstance) : Prop :=
  ∀ who actor advertise hook s out t,
    registerGroupMemberWithHook psql cfg who actor advertise hook s = .ok out t →
    let (probed, elected, reported) := directories s t
    let role := Role.realization who
    let demand := gate s t who
    probed.revision role = elected.revision role ∧
    (probed.lookup role).map (·.worker) = (elected.lookup role).map (·.worker) ∧
    ∃ m, cfg.members.find? (·.claimant == who) = some m ∧
      let matched := (reported.lookup role).any fun e =>
        !e.draining && e.route == (⟨m.host, m.port⟩ : Address) && some e.worker == demand.admitted
      let hidden := demand.admitted.isSome && !matched
      let pending := enabled s t && !(demand.admitted.isSome && activated s t who == demand.admitted)
      out.getObjVal? "claimant" = .ok (toJson who) ∧ out.getObjVal? "elected" = .ok (.bool true) ∧
      out.getObjVal? "admitted" = .ok (toJson demand.admitted) ∧
      out.getObjVal? "gateOpenedUnadvertised" = .ok (.bool hidden) ∧
      out.getObjVal? "directoryMatches" = .ok (.bool matched) ∧
      out.getObjVal? "outcomeClass" = .ok (.str (if hidden then "unadvertised_open_gate"
        else if pending then "pending_activation" else "registered"))

/-- A directory change across the hook precludes a successful registration
under that correspondence, even if provider membership still holds. -/
public theorem RegistrationResult.changed {psql cfg directories gate enabled activated}
    (h : RegistrationResult psql cfg directories gate enabled activated)
    {who actor advertise hook s reply t}
    (different : (directories s t).1.revision (.realization who) ≠
      (directories s t).2.1.revision (.realization who)) :
    registerGroupMemberWithHook psql cfg who actor advertise hook s ≠ .ok reply t :=
  fun ok => different (h _ _ _ _ _ _ _ ok).1

open Hydra.Completion (Key Outcome Observation)

/-- The unit of selection is a binding; pending and unreserved instead range
over the left join with *all* generations. An unmatched binding contributes
one unknown obligation, a missing binding table contributes no measurement. -/
public def obligations (bindings : List UInt64) (rows : List (Key × Observation Outcome)) :=
  bindings.flatMap fun request =>
    let history := (rows.filter (fun p => p.1.request == request)).map Prod.snd
    if history.isEmpty then [.unknown] else history

public def waiting (work : List (Observation Outcome)) : Nat :=
  work.countP fun o => match o with | .terminal _ => false | _ => true

/-- A relational counterexample. This does not assert the two rows can be
produced by any particular fresh installation. -/
public theorem laterGeneration (r : UInt64) :
    let rows : List (Key × Observation Outcome) :=
      [(⟨r, 0⟩, .terminal .succeeded), (⟨r, 1⟩, .pending)]
    waiting (obligations [r] rows) = 1 ∧
    waiting (obligations [r] (rows.filter fun e => e.1.generation == 0)) = 0 ∧
    waiting (obligations [r] []) = 1 := by
  simp [waiting, obligations]

/-- Count *occurrences*, independent of SQL enumeration order. -/
public theorem obligations_perm {before after : List UInt64} {xs ys : List (Key × Observation Outcome)}
    (bindings : before.Perm after) (rows : xs.Perm ys) :
    (obligations before xs).Perm (obligations after ys) := by
  unfold obligations
  refine (bindings.flatMap_right _).trans ?_
  clear bindings
  induction after with
  | nil => exact .nil
  | cons r rest ih =>
    simp only [List.flatMap_cons]
    refine List.Perm.append ?_ ih
    have p := (rows.filter (fun e => e.1.request == r)).map Prod.snd
    have same : ∀ {a b : List (Observation Outcome)}, a.Perm b → a.isEmpty = b.isEmpty := by
      intro a b h; have := h.length_eq; cases a <;> cases b <;> simp_all
    rw [same p]; split <;> [exact .refl _; exact p]

/-- Public row observation, not an injective encoding of `Role`. -/
public def routeFields (role : Role) (v : PosVersioned Address) : Json :=
  let key := #[toJson role.toProd.1, toJson (toString v.revision.val)]
  .arr (key ++ match v.entry with
    | none => #[Json.null, Json.null, Json.null, toJson false]
    | some e => #[toJson e.worker, toJson e.route.host, toJson e.route.port, toJson e.draining])

public theorem journal_erased (who : UInt64) (a b : String) (different : a ≠ b) (v : PosVersioned Address) :
    Role.evaluation who a ≠ .evaluation who b ∧
    routeFields (.evaluation who a) v = routeFields (.evaluation who b) v :=
  ⟨by simp [different], by unfold routeFields; rfl⟩

/-- **Open** PostgreSQL correspondence. Supply one independently identified
statement snapshot of the pinned pool and directory, not later gate, revision
or probe samples. Include every role, even withdrawn or not configured here.
`none` means the binding table is absent (the separate existence probe must
remain valid). A reachable, healthy, well-formed installation must return the
observation unless oversized. The write audit covers failures as well. -/
public def Capacity (psql : System.FilePath) (cfg : GroupHostConfig) (start : World)
    (writes : World → World → Nat) (healthy : Prop)
    (binding : Option (List UInt64)) (requests : List (Key × Observation Outcome))
    (charged : List Hydra.Completion.ResourceReservedPostgres.HeldPage.Position)
    (dir : Inventory) (pulse : Nat) : Prop :=
  let entries := dir.entries.toList
  ∀ result t, (inspectGroup psql cfg).toBaseIO start = .mk result t →
    writes start t = 0 ∧ (healthy → entries.length ≤ 4096 → result.isOk) ∧
    ∀ reply, result = .ok reply → entries.length ≤ 4096 ∧
      dir.identity = ⟨"hydra_resource_reserved", cfg.wireHistory, cfg.scope⟩ ∧
      reply.getObjVal? "pulse" = .ok (toJson pulse) ∧
      match binding with
      | none => reply.getObjVal? "demand" = .ok .null
      | some selected =>
        let work := obligations selected requests
        ∃ d, reply.getObjVal? "demand" = .ok d ∧
          d.getObjVal? "selected" = .ok (toJson selected.length) ∧
          d.getObjVal? "pending" = .ok (toJson (waiting work)) ∧
          d.getObjVal? "unreserved" = .ok (toJson (work.count .unknown)) ∧
          d.getObjVal? "charged" = .ok (toJson charged.length) ∧
          d.getObjVal? "singleStatementSnapshot" = .ok (.bool true) ∧
          d.getObjVal? "pulse" = .ok (toJson pulse) ∧
          d.getObjVal? "routes" = .ok (toJson (entries.map fun (r, v) => routeFields r v))

end Group

namespace GroupFleet
open Hydra.Completion
local notation "Selection" => RealizationHandoff.SelectedIntent × Key

open DurableQueue.PostgresAdmission
open NamedEvaluationMaterialization.Postgres

/-- The identity-bearing fields of the ten-field assignment report. -/
public def labels (c : GroupConfig) (id : String) (row : Selection) : List (String × String) :=
  [("project", c.project), ("jobset", c.jobset), ("trigger", id),
   ("invocation", toString row.1.origin.attempt.invocation), ("request", toString row.2.request), ("generation", "0")]

private theorem fields {s t u} (report : Json) (xs : List (String × String))
    (ok : (forIn xs PUnit.unit fun (name,value) _ => do
      unless (← IO.ofExcept (report.getObjValAs? String name)) == value do
        throw (IO.userError "crossed assignment inspection")
      pure (.yield PUnit.unit) : IO PUnit) s = .ok u t) :
    ∀ x ∈ xs, report.getObjValAs? String x.1 = .ok x.2 := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨name,value⟩
    rw [List.forIn_cons] at ok
    obtain ⟨step, _, head, tail⟩ := EIO.bind_ok ok
    obtain ⟨observed, _, got, result⟩ := EIO.bind_ok head
    split at result
    · rename_i yes
      obtain ⟨rfl, _⟩ := EIO.pure_ok result
      cases eq_of_beq yes
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨(IO.ofExcept_ok got).1, ih tail⟩
    · exact (EIO.throw_bind_ok_absurd result).elim

/-- Success reads the same registration stamp and the same exact intent
on both sides of the scoped ledger query. This is an ordered bracket,
not a cross-database snapshot, a proof of no ABA, or a right to mutate. -/
public theorem bracketed {id env s t}
    (ok : inspectAssignmentGroupM id true env s = .ok () t) :
    ∃ link fleet u a b c d v w stamp query sql raw, ∃ row : Selection, ∃ report obj,
      openGroupContext env false true s = .ok (link, fleet) u ∧
      Identity.read link.evaluator.source link.evaluator.config query u = .ok stamp a ∧
      (readGroupAssignment link env.config id) a = .ok row b ∧
      Identity.read (Identity.scopedLedger link.destination.source link.destination.writer
        link.destination.config .managedWarm) link.destination.config sql b = .ok raw c ∧
      readGroupAssignment link env.config id "registration disappeared during assignment inspection" c = .ok row d ∧
      Identity.read link.evaluator.source link.evaluator.config query d = .ok stamp v ∧
      Json.parse raw = .ok report ∧ report.getObj? = .ok obj ∧ obj.size = 10 ∧
      (∀ x ∈ labels env.config id row, report.getObjValAs? String x.1 = .ok x.2) ∧
      IO.println report.compress w = .ok () t := by
  unfold inspectAssignmentGroupM at ok
  obtain ⟨⟨link, fleet⟩, u, opened, ok⟩ := EIO.bind_ok ok
  obtain ⟨before, a, reg, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨item,key⟩, b, first, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, ok⟩ := EIO.if_throw_ok ok
  obtain ⟨raw, c, read, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, ok⟩ := EIO.if_throw_ok ok
  obtain ⟨after, d, last, ok⟩ := EIO.bind_ok ok
  obtain ⟨finalStamp, v, again, ok⟩ := EIO.bind_ok ok
  obtain ⟨same, ok⟩ := EIO.unless_throw_ok ok
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨r, _, parse, ok⟩ := EIO.bind_ok ok
  obtain ⟨obj, _, shape, ok⟩ := EIO.bind_ok ok
  obtain ⟨size, ok⟩ := EIO.unless_throw_ok ok
  obtain ⟨_, w, loop, printed⟩ := EIO.bind_ok ok
  obtain ⟨_, _, prior, returned⟩ := EIO.bind_ok reg
  obtain ⟨_, returned⟩ := EIO.if_throw_ok returned
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok returned
  obtain ⟨_, _, finalRead, returned⟩ := EIO.bind_ok again
  obtain ⟨_, returned⟩ := EIO.if_throw_ok returned
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok returned
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨link, fleet, u, _, b, c, d, _, w, _, _, _, raw, (item,key), _, obj, opened, prior, first,
    read, last, finalRead, (IO.ofExcept_ok parse).1, (IO.ofExcept_ok shape).1, eq_of_beq size,
    fields r _ loop, printed⟩

/-- **Open** SQL and output correspondence. The two `runs` lists contain
*all* scopes for this token at the two actual registration statements. Take
`bindings` for the invocation, the full generation list for the selected
request, and assignment fields from the single scoped ledger statement.
The operator must supply the independent expected registration, state,
winner, held projection and ordered assignments from authenticated rows;
fidelity of the stamp comparison requires the binding-fingerprint assumption.
`healthy` means a legal, stable selection with functioning reads and output.
All semantic and SQL refusals leave stdout empty. `printFailed` only covers
a genuine failure in the final stdout write, not an earlier operation. -/
public def SingleSelection (id : String) (env : GroupEnv) (start : World)
    (writes : World → World → Nat) (output : World → World → List String)
    (printFailed : World → World → Prop) (healthy : Prop)
    (expected : Scheduled.Trigger) (runsBefore runsAfter : List Scheduled.Trigger)
    (row : Selection) (bindings : List Selection) (generations : List Key)
    (state winner occupied assignments : Json) : Prop :=
  let one := expected.token = id.toUTF8 ∧
    expected.scope = (toJson (env.config.project, env.config.jobset)).compress ∧
    expected.run.request.size > 0 ∧ expected.run.binding.size > 0 ∧
    expected.run.attempt.invocation = row.1.origin.attempt.invocation ∧
    runsBefore = [expected] ∧ runsAfter = [expected] ∧ bindings = [row] ∧
    generations = [row.2] ∧ row.2.generation = 0
  ∀ result t, (inspectAssignmentGroupM id true env).toBaseIO start = .mk result t →
    writes start t = 0 ∧ (healthy → one → result.isOk) ∧
    (result.isOk = false → ¬printFailed start t → output start t = []) ∧
    (result.isOk → one ∧ ∃ report : Json, output start t = [report.compress] ∧
      (∀ x ∈ labels env.config id row, report.getObjValAs? String x.1 = .ok x.2) ∧
      report.getObjVal? "state" = .ok state ∧ report.getObjVal? "winning" = .ok winner ∧
      report.getObjVal? "occupied" = .ok occupied ∧ report.getObjVal? "assignments" = .ok assignments ∧
      ∃ o, report.getObj? = .ok o ∧ o.size = 10)

end GroupFleet
end Hydra.Controller.SchedulerPostgresHost
