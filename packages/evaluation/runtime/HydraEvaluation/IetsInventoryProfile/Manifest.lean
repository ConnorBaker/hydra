module

public import HydraEvaluation.IetsInventoryProfile
public import HydraEvaluation.Profiles.LaunchBinding
public import HydraNix.IetsContext
import all HydraEvaluation.IetsInventoryJournal.Reader

/-! A narrow pre-Start comparison for one direct controlled collector. The
caller selects one output and protects the earlier stock observation. -/

namespace Hydra.Evaluator.IetsInventoryProfile.Manifest

open Lean IetsInventoryJournal

/-- A literal top-level job with one declared output and direct member names. -/
public structure Declared where
  /-- Single path segment. -/
  name : String
  /-- Direct literal dependencies, empty on leaves. -/
  members : List String
  /-- Stock Nix derivation path. -/
  drv : String
  /-- The single named output, out. -/
  output : String
  deriving FromJson, ToJson

/-- The complete job observation for this single-output stock declaration. -/
public def Declared.job (entry : Declared) : Iets.Job :=
  ⟨entry.drv, #[("out", some entry.output)]⟩

/-- Run stock Nix independently of the collector. Reject traversal outside
the finite top-level grammar. Only use a trusted self-contained expression
and a provisioned stock executable, with matching evaluation semantics. -/
public def declarations (stock expression : String)
    (context : Option IetsContext.Launch := none) : IO (List Declared) := do
  let inspect := r#"
    { jobs }:
    let literal = s: builtins.isString s && !(builtins.hasContext s) &&
          builtins.match "[a-z]+" s != null;
        read = name:
          let j = jobs.${name};
              members = if j._hydraAggregate or false then j.constituents
                        else assert !(j ? constituents); [];
          in assert literal name && j.type == "derivation" && j.outputs == ["out"];
             assert !(j._hydraGlobConstituents or false) && builtins.all literal members;
             { inherit name members; drv = j.drvPath; output = j.outPath; };
    in map read (builtins.attrNames jobs)
  "#
  let raw ← IO.Process.run {
    cmd := stock
    inheritEnv := context.isNone
    env := (context.map IetsContext.Launch.environment).getD #[]
    cwd := context.map fun _ => ⟨"/"⟩
    args := #["--eval", "--strict", "--json",
      "--pure-eval", "--option", "allow-import-from-derivation", "false", "--arg", "jobs", expression,
      "--expr", inspect] }
  IO.ofExcept (Lean.Json.parse raw >>= Lean.fromJson?)

/-- Exact comparison bytes. Authority for their original observation is external. -/
public def encode {geometry : ShardPlanner.Geometry} (stock root : String) (expected : Invocation geometry)
    (rows : List Declared) : ByteArray :=
  let producer := expected.producer
  let metadata := ("hydra.iets.literal.v1", stock, root, "out",
    geometry.count, geometry.depth.toNat, expected.chunk.val, producer.authority,
    producer.attempt.invocation, producer.attempt.number, producer.binding.data.map UInt8.toNat)
  (Json.mkObj [("binding", toJson metadata), ("jobs", toJson rows)]).compress.toUTF8

/-- Before Start, retain a fresh comparison in a private directory. Return
the exact bytes to pin independently. A partial write blocks reuse. The
caller serializes admission and protects the file across restart. -/
public def prepare (path scratch : System.FilePath) (profile : Profiles.Profile)
    (collector stock root : String) (attempt : Journal.Attempt) (operation : ByteArray) :
    IO ByteArray := do
  if ← path.pathExists then throw (IO.userError "manifest already exists")
  let some mode ← IO.ofExcept (ofDescriptor profile.bindingDescriptor)
    | throw (IO.userError "expected a mixed inventory profile")
  let (none, binding) ← IO.ofExcept (profile.launchBinding collector)
    | throw (IO.userError "expected a direct Iets collector")
  unless mode.geometry.count == 1 && Profiles.validOperation operation &&
      (System.FilePath.mk stock).isAbsolute do throw (IO.userError "invalid literal manifest context")
  let some launch ← IO.ofExcept (IetsContext.fromDescriptor profile.bindingDescriptor
    profile.source collector profile.evaluationArgs (some scratch))
    | throw (IO.userError "expected a controlled input")
  let args ← launch.prepare
  let some expression := args.back? | throw (IO.userError "missing verified expression")
  unless args.pop.back? == some "--expr" do throw (IO.userError "expected an inline expression")
  let rows ← declarations stock expression (some launch)
  unless rows.any (·.name == root) do throw (IO.userError "unknown aggregate root")
  let invocation := mode.invocation attempt (Profiles.journalBinding binding (some operation))
  let wire := encode stock root invocation rows
  IO.FS.withFile path .writeNew fun handle => do
    handle.write wire
    handle.flush
  return wire

variable {geometry : ShardPlanner.Geometry}

/-- Require every direct member without adding it to the selected outputs. -/
public def requirements (rows : List Declared) : List JobRequirement :=
  rows.map fun row => ⟨[row.name], row.members.map ([·])⟩

private def agrees (projection : Projection geometry) (row : Declared) : Bool :=
  match projection.answer [row.name] with
  | some (.ok job) => job.drvPath == row.drv && job.outputs == #[("out", some row.output)]
  | _ => false

/-- Decode the stock declarations from the caller's earlier pin. Parsing
does not authenticate the file or verify its launch binding. -/
public def entries (wire : ByteArray) : Option (List Declared) := do
  let text ← String.fromUTF8? wire
  let json ← (Json.parse text).toOption
  (json.getObjValAs? (List Declared) "jobs").toOption

/-- Check the caller's original pin, independently reopened bytes, and
the sealed journal. Return only the selected root at its physical ordinal.
The other declarations constrain discovery without selecting more work. -/
public def check (expected : Invocation geometry) (stock root : String) (pin wire : ByteArray)
    (sealed : Sealed geometry) : Option (Row geometry) := do
  guard (wire = pin ∧ geometry.count = 1)
  let rows ← entries wire
  guard (encode stock root expected rows = pin)
  let p ← sealed.requireClosure expected [root] (requirements rows)
  guard (rows.all (agrees p))
  p.reportAt [root]

variable {expected : Invocation geometry} {stock root : String} {pin wire : ByteArray}
  {sealed : Sealed geometry} {row : Row geometry}

private theorem checked (ok : check expected stock root pin wire sealed = some row) :
    wire = pin ∧ geometry.count = 1 ∧ ∃ rows p, entries pin = some rows ∧
      encode stock root expected rows = pin ∧
      sealed.requireClosure expected [root] (requirements rows) = some p ∧
      (∀ entry ∈ rows, agrees p entry = true) ∧ p.reportAt [root] = some row := by
  unfold check at ok
  simp only [Option.bind_eq_some_iff, Bind.bind] at ok
  obtain ⟨_, guardOk, rows, parsed, _, bound, p, complete, _, matchAll, hit⟩ := ok
  simp [guard, List.all_eq_true] at guardOk bound matchAll
  exact ⟨guardOk.1, guardOk.2, rows, p, guardOk.1 ▸ parsed, bound, complete, matchAll, hit⟩

private theorem matched {p : Projection geometry} {entry : Declared}
    (projected : sealed.project = .ok p) (same : agrees p entry = true) :
    ∃ job r, p.reportAt [entry.name] = some r ∧ sealed.Cites r ∧
      r.event = .report ⟨[entry.name], .ok job⟩ ∧
      job.drvPath = entry.drv ∧ job.outputs = #[("out", some entry.output)] := by
  unfold agrees at same
  split at same
  case h_2 => cases same
  rename_i job answer
  obtain ⟨r, found, event⟩ := Projection.answer_row answer
  exact ⟨job, r, found, Sealed.project_replay projected ▸ Projection.report_cited found,
    event, by simpa using same⟩

/-- The returned ordinal and bytes belong to the very journal checked
for the supplied invocation. A stock enumeration index is never substituted. -/
public theorem check_cited
    (ok : check expected stock root pin wire sealed = some row) :
    wire = pin ∧ geometry.count = 1 ∧ sealed.invocation.producer = expected.producer ∧
      sealed.invocation.chunk = expected.chunk ∧ sealed.Cites row ∧
      ∃ rows p, encode stock root expected rows = pin ∧
        sealed.requireClosure expected [root] (requirements rows) = some p ∧
        ∃ entry ∈ rows, entry.name = root ∧ ∃ job,
          row.event = .report ⟨[root], .ok job⟩ ∧
          job.drvPath = entry.drv ∧ job.outputs = #[("out", some entry.output)] := by
  obtain ⟨wireEq, count, rows, p, _, bound, complete, matchAll, hit⟩ := checked ok
  have closure := complete
  simp only [Sealed.requireClosure] at closure
  split at closure
  case isFalse => cases closure
  rename_i h
  obtain ⟨producer, chunk, _, member, _⟩ := h
  simp [requirements] at member
  obtain ⟨entry, listed, name⟩ := member
  obtain ⟨projected, _⟩ := Sealed.requireJobs_cited closure
  refine ⟨wireEq, count, producer, chunk, Sealed.project_replay projected ▸
    Projection.report_cited hit, rows, p, bound, complete, entry, listed, name, ?_⟩
  obtain ⟨job, r, found, _, event, paths⟩ := matched projected (matchAll entry listed)
  rw [name, hit] at found
  cases found
  exact ⟨job, name ▸ event, paths⟩

/-- Every independently pinned declaration has its own positive report
in this completed projection. Reading the pin fixes the rows without
assuming injectivity of JSON serialization. -/
public theorem check_members {rows : List Declared}
    (ok : check expected stock root pin wire sealed = some row)
    (earlier : entries pin = some rows) :
    ∃ p, sealed.project = .ok p ∧ p.reportAt [root] = some row ∧
      sealed.requireClosure expected [root] (requirements rows) = some p ∧
      ∀ entry ∈ rows, ∃ r, p.reportAt [entry.name] = some r ∧ sealed.Cites r ∧
        r.event = .report ⟨[entry.name], .ok entry.job⟩ := by
  obtain ⟨_, _, parsed, p, source, _, complete, matchAll, hit⟩ := checked ok
  cases Option.some.inj (source.symm.trans earlier)
  have projected : sealed.project = .ok p := by
    simp only [Sealed.requireClosure] at complete
    split at complete
    · exact (Sealed.requireJobs_cited complete).1
    · cases complete
  refine ⟨p, projected, hit, complete, ?_⟩
  intro entry listed
  obtain ⟨job, r, found, cited, event, drv, outputs⟩ := matched projected (matchAll entry listed)
  have eq : job = entry.job := congrArg₂ Iets.Job.mk drv outputs
  exact ⟨r, found, cited, eq ▸ event⟩

/-- A caller chooses the requested paths and actual dependency relation
independently of the replay. If stock declarations include every direct
edge and give the actual jobs at the requested names, discovery
agrees on the whole request, with physical witnesses for every job. -/
public theorem check_discovery {rows : List Declared}
    (ok : check expected stock root pin wire sealed = some row)
    (earlier : entries pin = some rows)
    (requested : List (List String)) (edge : List String → List String → Prop)
    (actual : List String → Option Iets.Job)
    (needed : ∀ path ∈ requested, Relation.ReflTransGen edge [root] path)
    (complete : ∀ entry ∈ rows, ∀ child, edge [entry.name] child → child ∈ entry.members.map ([·]))
    (stockJobs : ∀ entry ∈ rows, [entry.name] ∈ requested → actual [entry.name] = some entry.job) :
    ∃ p, sealed.project = .ok p ∧ p.reportAt [root] = some row ∧
      sealed.cover requested = some p ∧
      Set.EqOn p.discovery.lookup (fun path => (actual path).elim .absent .present)
        {path | path ∈ requested} ∧
      ∀ path ∈ requested, ∃ entry ∈ rows, path = [entry.name] ∧ actual path = some entry.job ∧
        ∃ r, p.reportAt path = some r ∧ sealed.Cites r ∧ r.event = .report ⟨path, .ok entry.job⟩ := by
  obtain ⟨p, projected, hit, closure, members⟩ := check_members ok earlier
  have covers : ∀ req ∈ requirements rows, ∀ child, edge req.target child → child ∈ req.members := by
    intro req listed
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp listed
    exact complete entry member
  have listed : ∀ path ∈ requested, ∃ entry ∈ rows, [entry.name] = path := by
    intro path requestedPath
    simpa [requirements] using
      Sealed.requireClosure_listed closure edge covers path (needed path requestedPath)
  have agree : Set.EqOn p.discovery.lookup (fun path => (actual path).elim .absent .present)
      {path | path ∈ requested} := by
    intro path requestedPath
    obtain ⟨entry, member, rfl⟩ := listed path requestedPath
    obtain ⟨r, found, _, event⟩ := members entry member
    dsimp only
    rw [stockJobs entry member requestedPath]
    apply (Hydra.Evaluation.Discovery.lookup_present_iff _ _ _).mpr
    simp [Projection.discovery, Projection.answer, found, event]
  refine ⟨p, projected, hit, Sealed.cover_of_eqOn projected agree, agree, ?_⟩
  intro path requestedPath
  obtain ⟨entry, member, rfl⟩ := listed path requestedPath
  exact ⟨entry, member, rfl, stockJobs entry member requestedPath, members entry member⟩

end Hydra.Evaluator.IetsInventoryProfile.Manifest
