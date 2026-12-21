module
public import HydraWeb.Jobsets.NamedPublication
public import HydraWeb.Jobsets.Publication
public import HydraWeb.Jobsets.PublicationPaths
public import HydraWeb.Jobsets.SelectedPublication
public import HydraWeb.Jobsets.NamedCatalog
public import HydraWeb.Jobsets.CatalogSql
public import HydraWebLocalLaws.Jobsets
import HydraFoundationProof.WP
import all HydraWeb.Jobsets.NamedPublication
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.PublicationPaths
import all HydraWeb.Jobsets.SelectedPublication
import all HydraWeb.Jobsets.NamedCatalog
import all HydraWeb.Jobsets.CatalogSql

namespace Hydra.Web.Jobsets.NamedPublication
open Hydra.Controller Hydra.Completion
local notation "World" => ST.Internal.Void IO.RealWorld

/-- A successful optional observation consults the registration and original
checkpoint in order, then requests this exact winner at the configured
receiver. Faithful protected storage and reader interpretation are separate. -/
public theorem read_confirmed {cap : Capability} {sqlite db : System.FilePath} {cfg : NamedQueue.Config}
    {lineage : LedgerLineage} {scope : String} {run : DurableReceipt} {grant : NamedQueue.EvaluationGrant}
    {intent : RealizationHandoff.SelectedIntent} {q : NamedResult.Query} {r : NamedResult.Result q}
    {deadline : Nat} {s t : World} {pub : Hydra.Jobset.Publication}
    (success : (bind cap sqlite db cfg lineage scope).read run grant intent q r deadline s =
      ⟨some pub, t⟩) :
    ∃ raw registered citation evidence a b c clock root,
      registration sqlite db run s = .ok raw a ∧
      NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope cfg.resourceLimits
        run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
        q.selection.name q.selection.output a = .ok (citation, evidence, registered) b ∧ (registered == raw) = true ∧
      NamedQueue.citedReport run grant.authority grant.operation grant.assignment
        { intent with evidence := (Lean.Json.mkObj [("headlessReport", evidence)]).compress.toUTF8 } =
        .ok (q.derivationPath, q.outputs) ∧
      citation.request = q.key.request ∧ citation.generation = q.key.generation ∧
      IO.monoMsNow b = ⟨clock, c⟩ ∧ 0 < deadline - clock ∧
      cap.reader (deadline - clock) {
        selection := ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
          toString run.attempt.invocation, q.selection.name, q.selection.output⟩
        attempt := run.attempt.number, citation, evidence, winner := r.handle, receiver := cap.receiver
        workerPath := some r.evidence.outputPath, registration := some raw } c = ⟨.observed root, t⟩ ∧
      root.path = r.evidence.outputPath ∧ pub = ⟨cap.receiver, true, none⟩ := by
  open Hydra.WP Std.WP in
  have ok : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s = .ok (some pub) t := by
    change ((fun e : Except IO.Error (Option Jobset.Publication) => e.toOption.join) <$>
      (observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline).toBaseIO) s = ⟨some pub, t⟩ at success
    rw [BaseIO.map_eq, EIO.toBaseIO_eq] at success
    rcases hobs : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s with _ | (_ | _) <;>
      rw [hobs] at success <;> cases success; rfl
  apply Triple.of_OptionT_some ok; set_option experimental.vcgen true in vcgen <;> subst_vars
  · obtain ⟨_, hw1⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) _) s = _›
    obtain ⟨h2, hw2⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ == raw) = true)) _ = _›
    obtain ⟨h3, hw3⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ && citation.offers.contains _ = true))) _ = _›
    obtain ⟨h4, hw4⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((remaining != 0) = true)) _ = _›
    obtain ⟨h5, hw5⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ == r.evidence.outputPath) = true)) _ = _›
    simp only [OptionT.lift_some_iff, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at *
    obtain ⟨hcit_ok, hwcit⟩ := IO.ofExcept_ok ‹IO.ofExcept (NamedQueue.citedReport run grant.authority grant.operation grant.assignment _) _ = _›
    subst hw1 hw2 hwcit hw3 hw4 hw5; rcases h3 with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hcr⟩, hcg⟩, _⟩, _⟩, _⟩
    exact ⟨_, _, _, _, _, _, _, _, _, ‹registration _ _ _ _ = _›,
      ‹NamedDelivery.SQLite.Registration.read _ _ _ _ _ _ _ _ _ _ _ _ _ = _›, h2, hcit_ok,
      hcr, hcg, ‹IO.monoMsNow _ = _›, Nat.pos_of_ne_zero h4, ‹cap.reader _ _ _ = _›, h5, trivial⟩
  · exact (OptionT.fail_EIO_some_absurd ‹_›).elim
end Hydra.Web.Jobsets.NamedPublication

namespace Hydra.Web.Jobsets.Publication
open Hydra.Completion Hydra.Store
open Hydra.Completion.GrantRecovery (Dispatch)

/-- An attached observation cannot support two different winning
assignments or two different artifacts for this output. -/
public theorem Origin.supports_unique {origin : Origin} {key winner winner' output root root'}
    (first : origin.supports key winner output root) (second : origin.supports key winner' output root') :
    winner = winner' ∧ root = root' := by
  obtain ⟨_, _, d, a, _⟩ := first; obtain ⟨_, _, d', a', _⟩ := second; exact ⟨d.symm.trans d', a.symm.trans a'⟩

/-- A successful projection neither drops nor reorders roots. Every row
keeps its original decision and selection and displays exactly its own
receiving path and destination. Equal paths do not collapse two rows. -/
public theorem display_supported {destination requests history receipt builds}
    (shown : display destination requests history receipt = some builds) :
    receipt.scope.destination = destination ∧
    builds.size = history.size ∧ builds.size = receipt.roots.size ∧
      ∀ (i : Nat) (h : i < builds.size) (j : i < history.size) (k : i < receipt.roots.size),
        builds[i] = { history[i] with
          outputPath := some receipt.roots[i].path
          publication := some ⟨destination, true, none⟩ } := by
  dsimp only [display] at shown; split at shown <;> try contradiction
  cases shown; rename_i checked; obtain ⟨roots, rows, same, _⟩ := checked
  exact ⟨same, by simp [rows, roots], by simp [rows, roots], fun i h j k => by rw [Array.getElem_zipWith]⟩

/-- Two observations in a compatible family agree wherever both give
a path. Agreement alone cannot establish one physical realization. -/
public theorem compatiblePaths_agree {paths : Array ((List String × String) × String)}
    (compatible : compatiblePaths paths = true) {name first second}
    (left : (name, first) ∈ paths) (right : (name, second) ∈ paths) : first = second := by
  unfold compatiblePaths at compatible; rw [← Array.all_toList, List.all_eq_true] at compatible
  exact Option.some.inj ((eq_of_beq (compatible (name, first) (by simpa using left))).symm.trans
    (eq_of_beq (compatible (name, second) (by simpa using right))))
end Hydra.Web.Jobsets.Publication

namespace Hydra.Web.Jobsets.PublicationReads
open Hydra.Jobset Hydra.Evaluator
/-- Each row uses the cited derivation and a single declaration of its
output. A known literal path must agree with the realized path. -/
public theorem matchesBundle_iff (name : List String) (job : Iets.Job)
    (terminal : String → Option String) (builds : Array Build) :
    matchesBundle name job terminal builds = true ↔
      ∀ b ∈ builds.toList.filter (·.selection.name == name),
        b.derivationPath = job.drvPath ∧ b.outputPath = terminal b.selection.output ∧
        ∃ path expected, b.outputPath = some path ∧
          (job.outputs.filter (·.1 == b.selection.output)).toList.map Prod.snd = [expected] ∧
          ∀ literal ∈ expected, literal = path := by
  rw [matchesBundle, List.all_eq_true]
  exact forall_congr' fun b => forall_congr' fun _ => by cases b.outputPath <;> simp [OutputPath.agrees_iff, and_assoc]
end Hydra.Web.Jobsets.PublicationReads

namespace Hydra.Web.Jobsets.NamedCatalog
open Hydra.Controller Hydra.Completion Hydra.Jobset EvaluationEnrollment
/-- The original lookup succeeded once and the decision still names that
assignment. This only concerns the retained ledger, independently of launch. -/
public theorem correlated_terminal (n : Nat) (result : Outcome) (reads : List GrantRead)
    (authority : String) (op : UInt64) (m : Nat) :
    correlated (.terminal n result) reads = .ok (some (authority, op, m)) ↔
      m = n ∧ ∃ left right,
        reads = left ++ (authority, op, some (.recorded (.granted m))) :: right ∧
        Unassigned left ∧ Unassigned right := by
  rw [← selectGrant_some, correlated]
  cases selectGrant reads with
  | error => simp
  | ok _ =>
    simp only [assignment, Except.ok.injEq, beq_iff_eq]; split <;> rename_i h
    · exact ⟨fun out => by cases out; exact ⟨Option.some.inj h, rfl⟩, fun hm => congrArg _ hm.2⟩
    · simp only [reduceCtorEq, false_iff, not_and]; rintro rfl rfl; simp at h
end Hydra.Web.Jobsets.NamedCatalog

namespace Hydra.Web.Jobsets.CatalogSql
open Hydra.Jobset Hydra.Completion
/-- A pending assignment is reported exactly when a pending entry has an
assignment. Terminal decisions may still hold a reservation. -/
public theorem work_assigned (key : Key) (entry : Authorized.Entry) :
    (work key entry).assigned = some true ↔ ∃ n, entry = .pending (some n) := by
  cases entry with | pending current => cases current <;> simp [work] | _ => simp [work]
public theorem matchesGrant_iff (entry : Authorized.Entry) (g : GrantObservation) :
    matchesGrant entry g = true ↔ entry = .pending (some g.assignment) ∨
      ∃ outcome, entry = .terminal g.assignment outcome := by
  cases entry with | pending n => cases n <;> simp [matchesGrant] | _ => simp [matchesGrant]
end Hydra.Web.Jobsets.CatalogSql
