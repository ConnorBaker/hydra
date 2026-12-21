module

public import HydraWeb.Jobsets.DurableEvaluator
public import HydraWeb.Jobsets.Publication
public import HydraWeb.Jobsets.NamedQueue
public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.SharedResult
public import HydraWebGatewayLaws.Jobsets.NamedPublication
public import HydraWebGatewayLaws.Jobsets.ReadObservation
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraWebGatewayLaws.Jobsets.NamedQueue
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraNixApi.Report
public import HydraEvaluationLaws.Execution.JobPublication.Reads
public import HydraEvaluationLaws.Execution.PublishedRelease
public import HydraSystemLaws.Store.PublicationRefinement.Joint
public import HydraFoundationProof.WP
import all HydraEvaluationLaws.Execution.JobPublication
import all HydraStore.PublicationEvidence
import all HydraSystemLaws.Store.PublicationRefinement
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.Remote
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
import all HydraWebGatewayLaws.Http.Endpoint
import all Std.Http.Data.Body.Full
import all HydraStore.Retention
import HydraStoreNixLaws.Retention

/-! A separate evidence check for one job in a successful durable display.
Use the original registration, a single terminal Nix bundle, and a joint
receiving capture. A historical verdict alone checks none of the paths. -/

namespace Hydra.Web.Jobsets.PublicationReads
open Hydra.Jobset Hydra.Evaluator Hydra.Store PublicationEvidence PublicationRefinement

local notation "Input" => Evaluation.InputObservation Nat String (Array String)
local notation "History" => Evaluation.MembershipHistory Journal.Attempt Nat String (Array String)
  (List String) Iets.Job Iets.Diagnostic

/-- Query the direct outputs of the cited job that the original trigger
requested. Output names are local to the full segmented job name. -/
public def request (run : DurableReceipt) (name : List String) (job : Iets.Job) :
    Capabilities.Request String String :=
  ⟨job.drvPath, [], ((run.binding.selections.toList.filter (·.name == name)).map Selection.output).toFinset⟩

variable {run : DurableReceipt} {name : List String} {job : Iets.Job} {evaluation : EvaluationStatus}
  {builds : Array Build} {accounting : DurableEvaluator.Accounting} {message : Option String}

private theorem selected_outputs (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    (name : List String) (job : Iets.Job) (output : String) :
    output ∈ (request run name job).names ↔
      ∃ b ∈ builds.toList.filter (·.selection.name == name), b.selection.output = output := by
  have inventory := ((displayRun_succeeded_iff ..).mp success).2.2.2
  simp only [request, List.mem_toFinset, List.mem_map, List.mem_filter, ← inventory.mem_iff]
  exact ⟨fun ⟨_, ⟨⟨b, m, rfl⟩, s⟩, o⟩ => ⟨b, ⟨m, s⟩, o⟩, fun ⟨b, ⟨m, s⟩, o⟩ => ⟨_, ⟨⟨b, m, rfl⟩, s⟩, o⟩⟩

private theorem resolves {receipt : Receipt} {view : JobPublication.DestinationObservation Artifact String}
    (coherent : Coherent receipt.table view.references view.resolve view.accepted)
    (a : Artifact) (member : a ∈ receipt.roots) : view.resolve a.path = some a :=
  ((Joint.present_of_coherent coherent).1 a ((Hydra.Availability.mem_referenceClosure ..).mpr ⟨a, member, .refl⟩)).1

section Capture
open Hydra.WP

end Capture

section Run

/-- Group the registered direct outputs by their full segmented job names. -/
public def registeredJobs (run : DurableReceipt) : Finset (List String) :=
  (run.binding.selections.toList.map Selection.name).toFinset

/-- Once the bundle checks and joint deliveries hold, the registered
answers are usable together and resolve at the displayed paths. Eligibility
requires exactly a matching job inventory, no fatal diagnostic and one
admitted interpretation per job supplying all its displayed rows. Output
names come from registration. Other outputs need not agree. -/
public theorem run_eligible_iff {Fact : Type*}
    {run : DurableReceipt} {evaluation : EvaluationStatus} {builds : Array Build}
    {accounting : DurableEvaluator.Accounting} {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    {history : History} {result} (recorded : history run.attempt = some result)
    (source : result.source = ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩)
    (job : List String → Iets.Job) (member : ∀ n : registeredJobs run, result.discovery.lookup n.val = .present (job n.val))
    {transcript : registeredJobs run → Store.Realization.ChainObservation} {origin receiving : registeredJobs run → Receipt}
    (query : ∀ n : registeredJobs run, Joint.Query (request run n.val (job n.val)) (transcript n) (origin n))
    (checked : ∀ n, matchesBundle n.val (job n.val) (transcript n).terminal.output? builds = true)
    (delivered : ∀ n, Protocol.JointObservation.Delivered Joint.check (query n) (receiving n))
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : ∀ n, Coherent (receiving n).table view.references view.resolve view.accepted) :
    let chosen := fun n => (query n).selected.result.output
    let names := fun name => ((request run name (job name)).names : Set String)
    let rows := fun name => builds.toList.filter (·.selection.name == name)
    let original : Input := ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    AddressedClosure.usable view.references view.resolve view.accepted (⋃ n, Set.range (chosen n)) ∧
    (∀ (n : registeredJobs run) (k : names n.val), view.resolve (chosen n k).path = some (chosen n k) ∧
      ∀ drv path, (∃ b ∈ rows n.val, b.selection.output = k.val ∧ b.derivationPath = drv ∧ b.outputPath = path) ↔
        drv = (job n.val).drvPath ∧ path = some (chosen n k).path) ∧
    ∀ (inventory : Set (List String)) (fatal : List String → Iets.Diagnostic → Prop)
      (allowed : Input → Iets.Job → Demand Fact (Hydra.Realization.Interpretation String String Artifact)) (facts : Set Fact),
    chosen ∈ (Release.published history run.attempt result inventory fatal allowed Iets.Job.drvPath
      (fun _ => none) (fun _ => []) names view facts recorded).eligible (registeredJobs run) ↔
      (↑(registeredJobs run) : Set (List String)) = inventory ∧
      (∀ name d, result.discovery.report name = some (.error d) → ¬ fatal name d) ∧
      ∀ n : registeredJobs run, ∃ i ∈ allowed original (job n.val) facts, ∀ b ∈ rows n.val,
        i.output (job n.val).drvPath b.selection.output = b.outputPath.bind view.resolve := by
  intro chosen names rows original
  have usable : AddressedClosure.usable view.references view.resolve view.accepted (⋃ n, Set.range (chosen n)) :=
    (Release.usable_iUnion view _).mpr fun n => by
      have ok := Protocol.JointObservation.delivered_iff.mp (delivered n); unfold Joint.check at ok
      exact checkDestination_usable (query n).selected ok (coherent n)
  have resolved (n : registeredJobs run) (k : names n.val) : view.resolve (chosen n k).path = some (chosen n k) :=
    resolves (coherent n) _ (by change chosen n k ∈ {a | a ∈ (receiving n).roots}; rw [Joint.roots_eq (delivered n)]; exact Set.mem_range_self k)
  have paths (n : registeredJobs run) (b : Build) (hb : b ∈ rows n.val) (k : names n.val) (same : b.selection.output = k.val) :
      b.derivationPath = (job n.val).drvPath ∧ b.outputPath = some (chosen n k).path :=
    ⟨((matchesBundle_iff ..).mp (checked n) b hb).1,
      ((matchesBundle_iff ..).mp (checked n) b hb).2.1.trans (by rw [same]; exact (query n).selected.terminalOutputs k)⟩
  refine ⟨usable, fun n k => ⟨resolved n k, fun drv path => ⟨by rintro ⟨b, hb, same, rfl, rfl⟩; exact paths n b hb k same,
    by rintro ⟨rfl, rfl⟩; obtain ⟨b, hb, same⟩ := (selected_outputs success n.val (job n.val) _).mp k.property
       exact ⟨b, hb, same, paths n b hb k same⟩⟩⟩, fun inventory fatal allowed facts => ?_⟩
  rw [Release.mem_published_iff, and_iff_left usable]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun n => ?_
  have outputs := selected_outputs success n.val (job n.val); rw [member n]
  simp only [Evaluation.Outcome.present.injEq, exists_eq_left', source,
    Hydra.Realization.mem_admissibleResults_iff, Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq]
  refine ⟨fun ⟨i, adm, sup⟩ => ⟨i, adm, fun b hb => ?_⟩, fun ⟨i, adm, sup⟩ => ⟨i, adm, fun k => ?_⟩⟩
  · let k : names n.val := ⟨b.selection.output, (outputs _).mpr ⟨b, hb, rfl⟩⟩
    rw [(paths n b hb k rfl).2, Option.bind_some, resolved n k]; exact sup k
  · obtain ⟨b, hb, same⟩ := (outputs _).mp k.property
    have answer := sup b hb; rwa [same, (paths n b hb k same).2, Option.bind_some, resolved n k] at answer

end Run

section Substitution
open Hydra.Store.PublicationEvidence Hydra.JobPublication

end Substitution
end Hydra.Web.Jobsets.PublicationReads

namespace Hydra.Web.Jobsets.Publication
open Hydra.Jobset Hydra.Completion Hydra.Store Hydra.WP

section Selected
open PublicationEvidence PublicationRefinement

-- The loops may reject a request early. None can produce a positive
-- receipt without executing the subsequent receiving read.
private theorem no_success {α β γ : Type} {xs : Array α} {state : γ}
    {step : α → Option (Option β) × γ → IO (ForInStep (Option (Option β) × γ))} {s t : World} {out}
    (run : forIn xs (none, state) step s = .ok out t)
    (safe : ∀ x b s y t, step x b s = .ok y t → y.value.1 = none ∨ y.value.1 = some none) :
    out.1 = none ∨ out.1 = some none := by
  have inv := show ∀ (l : List α) (b : Option (Option β) × γ) s, (b.1 = none ∨ b.1 = some none) →
      forIn l b step s = .ok out t → out.1 = none ∨ out.1 = some none by
    intro l; induction l with
    | nil => intro b s h ok; rw [List.forIn_nil] at ok; exact (EIO.pure_ok ok).1 ▸ h
    | cons x l ih =>
      intro b s _ ok; rw [List.forIn_cons] at ok; obtain ⟨y, u, first, rest⟩ := EIO.bind_ok ok
      cases y with
      | done b => exact (EIO.pure_ok rest).1 ▸ safe x _ s (.done b) u first
      | yield b => exact ih b u (safe x _ s (.yield b) u first) rest
  rw [← Array.forIn_toList] at run; exact inv xs.toList (none, state) s (.inl rfl) run

private theorem winners {d : Destination} {pool rows} {receipt : Receipt} {s t : World}
    (ok : d.captureWinners pool rows s = .ok (some receipt) t) :
    ∃ handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b := by
  unfold Destination.captureWinners at ok
  obtain ⟨⟨flag, _, _⟩, _, loop, rest⟩ := EIO.bind_ok ok
  rcases no_success loop (fun ⟨_, _⟩ b s y t h => by
      apply Triple.of_ok h; set_option experimental.vcgen true in vcgen <;> (subst_vars; simp)) with
    h | h <;> change flag = _ at h <;> subst h
  · obtain ⟨_ | ⟨capture, extra⟩, _, read, rest⟩ := EIO.bind_ok rest
    · cases (EIO.pure_ok rest).1
    dsimp only at rest; split at rest
    · obtain ⟨⟨early, _⟩, _, loop, ret⟩ := EIO.bind_ok rest
      rcases no_success loop (fun ⟨_, _⟩ b s y t h => by
          dsimp only at h
          generalize Std.Stream.next? b.2.2.2 = src at h; generalize Std.Stream.next? b.2.2.1 = dst at h
          rcases src with _ | ⟨_ | _, _⟩ <;> rcases dst with _ | ⟨_, _⟩ <;>
            first
            | exact (EIO.pure_ok h).1 ▸ .inl rfl
            | (dsimp only at h; split at h
               · obtain ⟨_, _, _, r⟩ := EIO.bind_ok h; exact (EIO.pure_ok r).1 ▸ .inl rfl
               · exact (EIO.pure_ok h).1 ▸ .inr rfl)) with
        h | h <;> change early = _ at h <;> subst h
      · simp only at ret; split at ret
        · cases (EIO.pure_ok ret).1; unfold Destination.captureSelectedOrigins at read
          obtain ⟨⟨flag, _, _⟩, _, loop, rest⟩ := EIO.bind_ok read
          rcases no_success loop (fun ⟨_, _⟩ b s y t h => by
              apply Triple.of_ok h; set_option experimental.vcgen true in vcgen <;> (subst_vars; simp)) with
            h | h <;> change flag = _ at h <;> subst h
          · obtain ⟨_, _, _, rest⟩ := EIO.bind_ok rest
            obtain ⟨_ | ⟨_, _⟩, _, observed, rest⟩ := EIO.bind_ok rest
            · cases (EIO.pure_ok rest).1
            obtain ⟨_, _, _, ret'⟩ := EIO.bind_ok rest; cases (EIO.pure_ok ret').1; exact ⟨_, _, _, _, _, observed⟩
          · cases (EIO.pure_ok rest).1
        · cases (EIO.pure_ok ret).1
      · cases (EIO.pure_ok ret).1
    · cases (EIO.pure_ok rest).1
  · cases (EIO.pure_ok rest).1

private theorem selected_read {d : Destination} {pool : EvidencedPool}
    {requests : Array Request} {selections : Array Selection} {s t : World} {builds : Array Build}
    (run : d.readSelected pool selections requests s = .ok builds t)
    {build : Build} (mem : build ∈ builds) {path} (shown : build.outputPath = some path) :
    ∃ receipt history handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b ∧
      exactSelections selections history = true ∧ display d.name requests history receipt = some builds := by
  unfold Destination.readSelected at run
  obtain ⟨rows, u, _, rest⟩ := EIO.bind_ok run
  let old := rows.map fun (q, r) => q.history d.name r.status
  have changed : builds ≠ old := fun h => by
    subst h; obtain ⟨⟨_, _⟩, _, hEq⟩ := Array.mem_map.mp mem; cases hEq ▸ shown
  dsimp +zetaHave only at rest; split at rest
  · rename_i inventory
    obtain ⟨_ | (_ | receipt), v, read, ret⟩ := EIO.bind_ok rest
    · cases changed (EIO.pure_ok ret).1.symm
    · cases changed (EIO.pure_ok ret).1.symm
    · obtain ⟨_, _, _, _, _, ok⟩ := winners (EIO.lift_toBaseIO_ok read)
      change (pure ((display d.name requests old receipt).getD old) : IO _) v = .ok builds t at ret
      cases eq : display d.name requests old receipt <;> rw [eq] at ret
      · cases changed (EIO.pure_ok ret).1.symm
      · obtain ⟨hEq, _⟩ := EIO.pure_ok ret; cases hEq; exact ⟨_, _, _, _, _, _, _, ok, inventory, eq⟩
  · cases changed (EIO.pure_ok rest).1.symm

private theorem opened_config {tools : Tools} {cfg : Config} {d : Destination} {a b : World}
    (opened : openDestination tools cfg a = .ok d b) :
    d.registry.nix = tools.nix ∧ d.registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      d.registry.destination = cfg.destination ∧ d.registry.storeDir = tools.storeDir ∧
      d.name = cfg.destination ∧ ∃ u v, IO.FS.realPath cfg.rootDirectory u = .ok d.registry.directory v := by
  apply Triple.of_ok opened; unfold openDestination Retention.openLocal
  set_option experimental.vcgen true in vcgen <;> simp_all [Config.client]
  all_goals (subst_vars; first | rfl | exact ⟨_, _, ‹_›⟩)

/-- One visible path requires a joint capture at the configured destination.
All rows use its roots in order. Faithful registrations and acceptance of the
verified paths at the final observation give joint usability. A separately
checked delivery of this receipt gives transfer from its coherent origin. -/
public theorem Destination.selected_capture {tools : Tools} {cfg : Config} {d : Destination}
    {pool : EvidencedPool} {requests : Array Request} {selections : Array Selection}
    {a b s t : World} {builds : Array Build}
    (opened : openDestination tools cfg a = .ok d b) (run : d.readSelected pool selections requests s = .ok builds t)
    {build : Build} (mem : build ∈ builds) {path} (shown : build.outputPath = some path) :
    ∃ (registry : Retention.Registry) (receipt : Receipt), ∃ handles tag attachments i j
        history expected start u v finish stdout live,
      registry.nix = tools.nix ∧ registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      registry.destination = cfg.destination ∧ registry.storeDir = tools.storeDir ∧
      (∃ p q, IO.FS.realPath cfg.rootDirectory p = .ok registry.directory q) ∧
      registry.observeSelectedWithAttachments handles tag i = .ok (some (receipt, attachments)) j ∧
      (builds.toList.map Build.selection).Perm selections.toList ∧
      display cfg.destination requests history receipt = some builds ∧ builds.size = receipt.roots.size ∧
      (∀ (n : Nat) (h : n < builds.size) (k : n < receipt.roots.size),
        builds[n].outputPath = some receipt.roots[n].path ∧ builds[n].publication = some ⟨cfg.destination, true, none⟩) ∧
      capture registry.nix registry.client ⟨cfg.destination, tag, tools.storeDir⟩ receipt.roots
        (some expected) start = .ok receipt finish ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client ⟨cfg.destination, tag, tools.storeDir⟩ receipt.roots live v finish ∧
      ∀ receiver : JobPublication.DestinationObservation Artifact String,
        (∀ p row, live[p]? = some row →
          receiver.resolve p = some (row.artifact p) ∧
            receiver.references (row.artifact p) = {address | address ∈ row.references}) →
        (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ x, receiver.resolve p = some x → x ∈ receiver.accepted) →
        let roots := {x | x ∈ receipt.roots}
        AddressedClosure.usable receiver.references receiver.resolve receiver.accepted roots ∧
        (∀ x ∈ receipt.roots, receiver.resolve x.path = some x) ∧
        ∀ request transcript origin (q : Joint.Query request transcript origin)
          (worker : JobPublication.DestinationObservation Artifact String),
          Protocol.JointObservation.Delivered Joint.check q receipt →
          Coherent origin.table worker.references worker.resolve worker.accepted →
          JobPublication.Transfer worker receiver roots := by
  obtain ⟨receipt, history, handles, tag, i, j, attachments, read, inventory, displayed⟩ :=
    selected_read run mem shown
  obtain ⟨nix, client, dest, dir, name, resolved⟩ := opened_config opened; rw [name] at displayed
  obtain ⟨_, count, size, rows⟩ := display_supported displayed
  have kept : builds.toList.map Build.selection = history.toList.map Build.selection :=
    List.ext_getElem (by simpa using count) fun n h k => by
      simp only [List.getElem_map, Array.getElem_toList]
      rw [rows n (by simpa using h) (by simpa using k) (by simpa [← size] using h)]
  rw [exactSelections_iff, ← kept] at inventory
  obtain ⟨_, expected, start, finish, captured⟩ := Joint.selected_capture read; rw [dest, dir] at captured
  obtain ⟨_, _, _, _, u, v, stdout, _, live, _, _, verify, last, same⟩ := capture_calls captured
  refine ⟨_, receipt, handles, tag, attachments, i, j, history, expected, start, u, v, finish,
    stdout, live, nix, client, dest, dir, resolved, read, inventory, displayed, size,
    fun n h k => by rw [rows n h (by rwa [← count]) k]; exact ⟨rfl, rfl⟩,
    captured, verify, last, fun receiver registration trusted => by
      intro roots; have coherent := Joint.verified_rows (receiver := receiver) same registration trusted
      exact ⟨receipt.usable coherent, fun x hx =>
        ((Joint.present_of_coherent coherent).1 x ((Hydra.Availability.mem_referenceClosure ..).mpr ⟨x, hx, .refl⟩)).1,
        fun _ _ _ _ _ delivery source => by rw [show roots = _ from Joint.roots_eq delivery]; exact Joint.transfer delivery source coherent⟩⟩

end Selected

section Http
open Lean Hydra.Store.PublicationEvidence Hydra.Web.Http.Observation
open Std.Http (URI)

/-- One visible path in a successful response identifies a joint capture
for all its rows. The selected endpoint and destination must be the ones
installed for this read. Delivery and continuity of authority are separate. -/
public theorem reserved_get {front : Jobset.Service} {service : RemoteService} {reserved : Hydra.Web.Jobsets.ReservedPublication}
    {req : Std.Http.Request Std.Http.Body.Stream} {p n epoch segment : String} {id : Nat}
    {path : URI.Path} {query : Option URI.Query} {ctx : Std.CancellationContext} {s a b : World}
    {tools : Tools} {cfg : Config} {bytes : ByteArray} (direct : RemoteService.scheduled service = none)
    (installed : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service))
    (opened : openDestination tools cfg a = .ok (Hydra.Web.Jobsets.ReservedPublication.destination reserved) b)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode = some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    ∃ (detail : Jobset.RunDetail), ∃ t rows r receipt requests c d,
      front.run p n epoch id s = .ok (some detail) t ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 ∧
      (RemoteService.durable service).inventoryPage (p,n) (id-1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.binding.producer.historyEpoch = some epoch ∧ receipt.attempt.invocation.toNat = id ∧
      (∃ all u v store, (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
        List.Forall₂ (FromIntent store) (all.filter (·.1.origin.attempt == receipt.attempt)).toList requests.toList) ∧
      (Hydra.Web.Jobsets.ReservedPublication.destination reserved).readSelected (Hydra.Web.Jobsets.ReservedPublication.pool reserved)
        receipt.binding.selections requests c = .ok detail.run.builds d ∧
      ∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
        (∃ held tag expected start finish,
          capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
            held.roots (some expected) start = .ok held finish ∧ detail.run.builds.size = held.roots.size ∧
          ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
            detail.run.builds[i].outputPath = some held.roots[i].path ∧
            detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩) ∧
        ∀ q (r : Option (NamedResult.Result q)), q.build r ∉ detail.run.builds := by
  obtain ⟨_, _, answer, t, _, served, rendered⟩ :=
    (historical_body_iff front ctx s target method parts parsed bytes).mp ok
  have paired := served; rw [route] at paired
  obtain ⟨rows, r, receipt, _, all, u, v, _, _, store, _, _, _, requests, c, d,
      page, first, inv, epoch, _, _, inventory, _, _, _, ordered, selected⟩ :=
    selected_history direct installed paired
  refine ⟨answer.val, t, rows, r, receipt, requests, c, d, served, rendered, page, first, epoch,
    inv, ⟨all, u, v, store, inventory, ordered⟩, selected, fun build mem path shown => ?_⟩
  obtain ⟨_, held, _, tag, _, _, _, _, expected, start, _, _, finish, _, _,
      nix, client, _, _, _, _, _, _, sizes, ordered, captured, _⟩ :=
    Destination.selected_capture opened selected mem shown
  refine ⟨⟨held, tag, expected, start, finish, nix ▸ client ▸ captured, sizes, ordered⟩,
    fun q r conflicting => by
      obtain ⟨i, h, eq⟩ := Array.getElem_of_mem conflicting
      have yes := eq ▸ (ordered i h (by rwa [← sizes])).2; rw [(q.displayed r path).2.2.1] at yes; contradiction⟩
end Http

section Trigger
open Hydra.Controller Hydra.Evaluator DurableEvaluator IetsDurableEvaluator DurableService NativeAttribution Hydra.Web.Http.ReadRecovery Std.WP
open Hydra.Web.Http.Observation (browser_start)

variable {service : RemoteService} {run : DurableReceipt} {s t : World}

/-- The initial IO state of the session call after opening a direct
resolver and allocating both local arrays and the consumption flag. -/
public def sessionStart (d : World) : World :=
  let tasks := IO.mkRef (#[] : Array (Task (Except IO.Error Bool))) d
  let confirmed := IO.mkRef (#[] : Array (RealizationHandoff.SelectedIntent × Completion.Key)) tasks.state
  (Std.Mutex.new true confirmed.state).state

open Lean (toJson)
open Std.Http (URI Header)
open Std.Async (ContextAsync EAsync)
open Hydra.Web.Http.Observation (handleRequest registered_reply)
open Hydra.Web.Jobsets.NativeAttribution (singleton)
open Hydra.Store.PublicationEvidence
local notation "Port" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Log" => Hydra.AuthorityPromotion.State (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray)
local notation "View" => Hydra.Protocol.JobsetRegistryRead.Snapshot ByteArray ByteArray ByteArray ByteArray
local notation "Issued" => Hydra.Protocol.JobsetRegistration.Service.Command (ByteArray × ByteArray)
  ByteArray ByteArray → Journal.Attempt → Prop

/-- Primary and retained evaluator routes in gateway order. -/
public def directRoutes (remote : RemoteConfig) :=
  remote.evaluator.toList.toArray ++ remote.retainedEvaluators

end Trigger
end Hydra.Web.Jobsets.Publication
