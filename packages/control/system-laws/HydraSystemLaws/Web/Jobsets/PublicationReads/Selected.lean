module

public import HydraWeb.Jobsets.SelectedPublication
public import HydraWebGatewayLaws.Jobsets.SelectedPublication
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraWebGatewayLaws.Jobsets.PublicationReads.History
public import HydraWeb.Jobsets.NamedResult
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraWebGatewayLaws.Jobsets.NamedResult.Runtime
public import HydraWeb.Jobsets.Remote
public import HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
public import HydraWebGatewayLaws.Jobsets.Remote
public import HydraFoundationProof.WP
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.SelectedPublication
import all HydraWeb.Jobsets.Remote
import all HydraWeb.Jobsets.Remote.Execution
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.Browser
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Jobsets.NativeAttribution.History
import all Std.Http.Data.Body.Full
import all HydraStore.Retention
import HydraStoreNixLaws.Retention
import HydraWebGatewayLaws.Jobsets.Verdict
import all HydraEvaluationLaws.Execution.JobPublication
import HydraSystemLaws.Store.PublicationRefinement.Joint.Interval

/-! Relate the reserved gateway's displayed paths to the joint receiving
read, historical GET responses, and browser submissions. -/

namespace Hydra.Web.Jobsets.Publication

open Hydra.Jobset Hydra.Completion Hydra.Store Hydra.WP

section Selected
open PublicationEvidence PublicationRefinement

-- The loops may reject a request early. None can produce a positive
-- receipt without executing the subsequent receiving read.
private theorem no_success {α β γ : Type} {xs : Array α} {state : γ}
    {step : α → Option (Option β) × γ → IO (ForInStep (Option (Option β) × γ))}
    {s t : World} {out}
    (run : forIn xs (none, state) step s = .ok out t)
    (safe : ∀ x b s y t, step x b s = .ok y t → y.value.1 = none ∨ y.value.1 = some none) :
    out.1 = none ∨ out.1 = some none := by
  rw [← Array.forIn_toList] at run
  suffices ∀ l (b : Option (Option β) × γ) s, (b.1 = none ∨ b.1 = some none) →
      forIn l b step s = .ok out t → out.1 = none ∨ out.1 = some none from
    this xs.toList (none, state) s (.inl rfl) run
  intro l; induction l with
  | nil => intro b s h ok; rw [List.forIn_nil] at ok; obtain ⟨rfl, _⟩ := EIO.pure_ok ok; exact h
  | cons x l ih =>
    intro b s _ ok; rw [List.forIn_cons] at ok
    obtain ⟨y, u, first, rest⟩ := EIO.bind_ok ok
    cases y with
    | done b => obtain ⟨rfl, _⟩ := EIO.pure_ok rest; exact safe x _ s (.done b) u first
    | yield b => exact ih b u (safe x _ s (.yield b) u first) rest

private theorem origins {d : Destination} {references origins} {receipt : Receipt} {s t : World}
    (ok : d.captureSelectedOrigins references s = .ok (some (receipt, origins)) t) :
    ∃ handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b := by
  unfold Destination.captureSelectedOrigins at ok
  obtain ⟨⟨flag, handles, seen⟩, u, loop, rest⟩ := EIO.bind_ok ok
  have inv := no_success loop (by
    rintro ⟨_, _⟩ b s y t h; apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen <;> (subst_vars; simp))
  rcases inv with h | h <;> change flag = _ at h <;> subst h
  · obtain ⟨tag, a, _, rest⟩ := EIO.bind_ok rest
    obtain ⟨_ | ⟨_, _⟩, b, observed, rest⟩ := EIO.bind_ok rest
    · cases (EIO.pure_ok rest).1
    obtain ⟨_, _, _, ret⟩ := EIO.bind_ok rest
    obtain ⟨hEq, _⟩ := EIO.pure_ok ret; cases hEq; exact ⟨_, _, _, _, _, observed⟩
  · cases (EIO.pure_ok rest).1

private theorem winners {d : Destination} {pool rows} {receipt : Receipt} {s t : World}
    (ok : d.captureWinners pool rows s = .ok (some receipt) t) :
    ∃ handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b := by
  unfold Destination.captureWinners at ok
  obtain ⟨⟨flag, refs, grants⟩, _, loop, rest⟩ := EIO.bind_ok ok
  have inv := no_success loop (by
    rintro ⟨_, _⟩ b s y t h; apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen <;> (subst_vars; simp))
  rcases inv with h | h <;> change flag = _ at h <;> subst h
  · obtain ⟨_ | ⟨capture, extra⟩, _, read, rest⟩ := EIO.bind_ok rest
    · cases (EIO.pure_ok rest).1
    dsimp only at rest; split at rest
    · obtain ⟨⟨early, _⟩, _, loop, ret⟩ := EIO.bind_ok rest
      have inv := no_success loop (by
        rintro ⟨request, winner⟩ b s y t h; dsimp only at h
        generalize Std.Stream.next? b.2.2.2 = src at h
        rcases src with _ | ⟨source, _⟩
        · obtain ⟨hEq, _⟩ := EIO.pure_ok h; cases hEq; exact .inl rfl
        generalize Std.Stream.next? b.2.2.1 = dst at h
        rcases dst with _ | ⟨root, _⟩
        · obtain ⟨hEq, _⟩ := EIO.pure_ok h; cases hEq; exact .inl rfl
        rcases source with _ | source
        · obtain ⟨hEq, _⟩ := EIO.pure_ok h; cases hEq; exact .inl rfl
        dsimp only at h; split at h
        · obtain ⟨_, _, _, r⟩ := EIO.bind_ok h
          obtain ⟨hEq, _⟩ := EIO.pure_ok r; cases hEq; exact .inl rfl
        · obtain ⟨hEq, _⟩ := EIO.pure_ok h; cases hEq; exact .inr rfl)
      rcases inv with h | h <;> change early = _ at h <;> subst h
      · simp only at ret; split at ret
        · obtain ⟨hEq, _⟩ := EIO.pure_ok ret; cases hEq; exact origins read
        · cases (EIO.pure_ok ret).1
      · cases (EIO.pure_ok ret).1
    · cases (EIO.pure_ok rest).1
  · cases (EIO.pure_ok rest).1

private theorem absent {rows : Array (Request × Evidenced.Observation ByteArray)}
    {name : String} {build : Build} (mem : build ∈ rows.map fun (q, r) => q.history name r.status) :
    build.outputPath = none := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Array.mem_map.mp mem; rfl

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
  have changed : builds ≠ old := fun h => by subst h; cases shown.symm.trans (absent mem)
  dsimp +zetaHave only at rest
  split at rest
  · rename_i inventory
    obtain ⟨_ | (_ | receipt), v, read, ret⟩ := EIO.bind_ok rest
    · cases changed (EIO.pure_ok ret).1.symm
    · cases changed (EIO.pure_ok ret).1.symm
    · obtain ⟨_, _, _, _, _, ok⟩ := winners (EIO.lift_toBaseIO_ok read)
      change (pure ((display d.name requests old receipt).getD old) : IO _) v = .ok builds t at ret
      cases eq : display d.name requests old receipt
      · rw [eq] at ret; cases changed (EIO.pure_ok ret).1.symm
      · rw [eq] at ret; obtain ⟨hEq, _⟩ := EIO.pure_ok ret; cases hEq
        exact ⟨_, _, _, _, _, _, _, ok, inventory, eq⟩
  · cases changed (EIO.pure_ok rest).1.symm

private theorem opened_config {tools : Tools} {cfg : Config} {d : Destination}
    {a b : World}
    (opened : openDestination tools cfg a = .ok d b) :
    d.registry.nix = tools.nix ∧ d.registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      d.registry.destination = cfg.destination ∧
      d.registry.storeDir = tools.storeDir ∧ d.name = cfg.destination ∧
      ∃ u v, IO.FS.realPath cfg.rootDirectory u = .ok d.registry.directory v := by
  apply Triple.of_ok opened
  unfold openDestination Retention.openLocal
  set_option experimental.vcgen true in vcgen <;> simp_all [Config.client]
  all_goals (subst_vars; first | rfl | exact ⟨_, _, ‹_›⟩)

/-- One visible path requires a joint capture at the configured destination.
All rows use its roots in order. Faithful registrations and acceptance of the
verified paths at the final observation give joint usability. A separately
checked delivery of this receipt gives transfer from its coherent origin. -/
public theorem Destination.selected_capture {tools : Tools} {cfg : Config} {d : Destination}
    {pool : EvidencedPool} {requests : Array Request} {selections : Array Selection}
    {a b s t : World} {builds : Array Build}
    (opened : openDestination tools cfg a = .ok d b)
    (run : d.readSelected pool selections requests s = .ok builds t)
    {build : Build} (mem : build ∈ builds) {path} (shown : build.outputPath = some path) :
    ∃ (registry : Retention.Registry) (receipt : Receipt), ∃ handles tag attachments i j
        history expected start u v finish stdout live,
      registry.nix = tools.nix ∧ registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      registry.destination = cfg.destination ∧
      registry.storeDir = tools.storeDir ∧
      (∃ p q, IO.FS.realPath cfg.rootDirectory p = .ok registry.directory q) ∧
      registry.observeSelectedWithAttachments handles tag i = .ok (some (receipt, attachments)) j ∧
      (builds.toList.map Build.selection).Perm selections.toList ∧
      display cfg.destination requests history receipt = some builds ∧
      builds.size = receipt.roots.size ∧
      (∀ (n : Nat) (h : n < builds.size) (k : n < receipt.roots.size),
        builds[n].outputPath = some receipt.roots[n].path ∧
          builds[n].publication = some ⟨cfg.destination, true, none⟩) ∧
      capture registry.nix registry.client ⟨cfg.destination, tag, tools.storeDir⟩ receipt.roots
        (some expected) start = .ok receipt finish ∧
      Command registry.nix registry.client #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query registry.nix registry.client ⟨cfg.destination, tag, tools.storeDir⟩
        receipt.roots live v finish ∧
      ∀ receiver : JobPublication.DestinationObservation Artifact String,
        (∀ p row, live[p]? = some row →
          receiver.resolve p = some (row.artifact p) ∧
            receiver.references (row.artifact p) = {address | address ∈ row.references}) →
        (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ x,
          receiver.resolve p = some x → x ∈ receiver.accepted) →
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
  obtain ⟨nix, client, dest, dir, name, resolved⟩ := opened_config opened
  rw [name] at displayed
  obtain ⟨_, count, size, rows⟩ := display_supported displayed
  have kept : builds.toList.map Build.selection = history.toList.map Build.selection := by
    apply List.ext_getElem
    · simpa using count
    · intro n h k
      simp only [List.getElem_map, Array.getElem_toList]
      have bound : n < builds.size := by simpa using h
      rw [rows n bound (by simpa using k) (by rwa [← size])]
  rw [exactSelections_iff, ← kept] at inventory
  obtain ⟨_, expected, start, finish, captured⟩ := Joint.selected_capture read
  rw [dest, dir] at captured
  obtain ⟨_, _, _, _, u, v, stdout, _, live, _, _, verify, last, same⟩ := capture_calls captured
  refine ⟨_, receipt, handles, tag, attachments, i, j, history, expected, start, u, v, finish,
    stdout, live, nix, client, dest, dir, resolved, read, inventory, displayed, size, ?_,
    captured, verify, last, ?_⟩
  · intro n h k
    rw [rows n h (by rwa [← count]) k]
    exact ⟨rfl, rfl⟩
  · intro receiver registration trusted roots
    have coherent := Joint.verified_rows (receiver := receiver) same registration trusted
    refine ⟨receipt.usable coherent, fun x hx =>
      ((Joint.present_of_coherent coherent).1 x ((Hydra.Availability.mem_referenceClosure ..).mpr ⟨x, hx, .refl⟩)).1, ?_⟩
    intro request transcript origin q worker delivery source
    rw [show roots = _ from Joint.roots_eq delivery]
    exact Joint.transfer delivery source coherent

/-- For all the direct outputs of one admitted job, one displayed path
fixes one answer from a joint capture. The receiving observation refers
to the final query of that capture. The job and selection attribution,
physical registration fidelity and acceptance remain caller premises. -/
public theorem Destination.selected_direct {Fact : Type*}
    {tools : Tools} {cfg : Config} {d : Destination}
    {pool : EvidencedPool} {requests : Array Request} {selections : Array Selection}
    {a b s t : World} {builds : Array Build}
    (opened : openDestination tools cfg a = .ok d b)
    (run : d.readSelected pool selections requests s = .ok builds t)
    {build : Build} (mem : build ∈ builds) {path} (shown : build.outputPath = some path)
    {job : List String} {drv : String} {names : Set String}
    (index : names ≃ Fin builds.size)
    (admitted : ∀ i, builds[index i].selection = ⟨job, i.val⟩ ∧
      builds[index i].derivationPath = drv) :
    ∃ (receipt : Receipt) (answer : names → Artifact), ∃ (registry : Retention.Registry),
      ∃ handles tag attachments i j history expected start u v finish stdout live,
      registry.nix = tools.nix ∧ registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      registry.destination = cfg.destination ∧ registry.storeDir = tools.storeDir ∧
      (∃ p q, IO.FS.realPath cfg.rootDirectory p = .ok registry.directory q) ∧
      registry.observeSelectedWithAttachments handles tag i = .ok (some (receipt, attachments)) j ∧
      display cfg.destination requests history receipt = some builds ∧
      (builds.toList.map Build.selection).Perm selections.toList ∧
      capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
        receipt.roots (some expected) start = .ok receipt finish ∧
      Command tools.nix ⟨tools.nixStore, cfg.store⟩ #["store", "verify", "--stdin"]
        (some (String.intercalate "\n" (receipt.table.toList.map Prod.fst) ++ "\n")) stdout u v ∧
      PublicationEvidence.Query tools.nix ⟨tools.nixStore, cfg.store⟩
        ⟨cfg.destination, tag, tools.storeDir⟩ receipt.roots live v finish ∧
      Set.range answer = {x | x ∈ receipt.roots} ∧
      (∀ i, builds[index i].outputPath = some (answer i).path) ∧
      ∀ receiver : JobPublication.DestinationObservation Artifact String,
        (∀ p row, live[p]? = some row →
          receiver.resolve p = some (row.artifact p) ∧
            receiver.references (row.artifact p) = {address | address ∈ row.references}) →
        (∀ p ∈ receipt.table.toList.map Prod.fst, ∀ x,
          receiver.resolve p = some x → x ∈ receiver.accepted) →
        (∀ i, (builds[index i].outputPath.bind receiver.resolve) = some (answer i)) ∧
        ∀ (allowed : Demand Fact (Hydra.Realization.Interpretation String String Artifact)) facts,
          answer ∈ JobPublication.directResults allowed (fun _ => none) drv [] names receiver facts ↔
          ∃ interpretation ∈ allowed facts, ∀ i,
            interpretation.output builds[index i].derivationPath builds[index i].selection.output =
              builds[index i].outputPath.bind receiver.resolve := by
  obtain ⟨registry, receipt, handles, tag, attachments, i, j, history, expected, start, u, v, finish,
    stdout, live, nix, client, dest, dir, location, read, inventory, displayed, size, rows, captured,
    verify, last, semantics⟩ := Destination.selected_capture opened run mem shown
  have bound (i : names) : (index i).val < receipt.roots.size := size ▸ (index i).isLt
  let answer := fun i => receipt.roots[(index i).val]'(bound i)
  have roots : Set.range answer = {x | x ∈ receipt.roots} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact Array.getElem_mem (bound i)
    · intro member
      obtain ⟨j, h, rfl⟩ := Array.getElem_of_mem member
      obtain ⟨i, hi⟩ := index.surjective ⟨j, by rwa [size]⟩
      exact ⟨i, by simp [answer, hi]⟩
  have paths (i) : builds[index i].outputPath = some (answer i).path :=
    (rows _ (index i).isLt (bound i)).1
  refine ⟨receipt, answer, registry, handles, tag, attachments, i, j, history,
    expected, start, u, v, finish, stdout, live, nix, client, dest, dir,
    location, read, displayed, inventory, nix ▸ client ▸ captured, nix ▸ client ▸ verify,
    nix ▸ client ▸ last, roots, paths, ?_⟩
  intro receiver faithful accepted
  obtain ⟨usable, resolves, _⟩ := semantics receiver faithful accepted
  have resolved (i) : builds[index i].outputPath.bind receiver.resolve = some (answer i) := by
    rw [paths]
    exact resolves _ (Array.getElem_mem (bound i))
  refine ⟨resolved, ?_⟩
  intro allowed facts
  change (answer ∈ Hydra.Realization.admissibleResults allowed (fun _ => none) drv [] names facts ∧
    AddressedClosure.usable receiver.references receiver.resolve receiver.accepted (Set.range answer)) ↔ _
  rw [roots, and_iff_left usable, Hydra.Realization.mem_admissibleResults_iff]
  simp only [Hydra.Realization.Interpretation.resolveChain_nil, Option.some.injEq, exists_eq_left',
    fun i => (admitted i).1, fun i => (admitted i).2, resolved]

end Selected

section Http
open Lean Hydra.Store.PublicationEvidence
open Std.Http (URI)
open Hydra.Web.Http.Observation

/-- One visible path in a successful response identifies a joint capture
for all its rows. The selected endpoint and destination must be the ones
installed for this read. Delivery and continuity of authority are separate. -/
public theorem reserved_get {front : Jobset.Service} {service : RemoteService} {reserved : Hydra.Web.Jobsets.ReservedPublication}
    {req : Std.Http.Request Std.Http.Body.Stream} {p n epoch segment : String} {id : Nat}
    {path : URI.Path} {query : Option URI.Query} {ctx : Std.CancellationContext} {s a b : World}
    {tools : Tools} {cfg : Config} {bytes : ByteArray}
    (direct : RemoteService.scheduled service = none)
    (installed : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service))
    (opened : openDestination tools cfg a = .ok (Hydra.Web.Jobsets.ReservedPublication.destination reserved) b)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (ok : ∃ response u, handleRequest front req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    ∃ (detail : Jobset.RunDetail), ∃ t rows r receipt requests c d,
      front.run p n epoch id s = .ok (some detail) t ∧
      bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
        else toJson detail).compress.toUTF8 ∧
      (RemoteService.durable service).inventoryPage (p,n) (id-1).toUInt64 1 s = .ok rows r ∧
      rows[0]? = some receipt ∧ receipt.binding.producer.historyEpoch = some epoch ∧
      receipt.attempt.invocation.toNat = id ∧
      (∃ all u v store, (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe u = .ok all v ∧
        List.Forall₂ (FromIntent store)
          (all.filter (·.1.origin.attempt == receipt.attempt)).toList requests.toList) ∧
      (Hydra.Web.Jobsets.ReservedPublication.destination reserved).readSelected (Hydra.Web.Jobsets.ReservedPublication.pool reserved)
        receipt.binding.selections requests c = .ok detail.run.builds d ∧
      ∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
        (∃ held tag expected start finish,
          capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
            held.roots (some expected) start = .ok held finish ∧
          detail.run.builds.size = held.roots.size ∧
          ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
            detail.run.builds[i].outputPath = some held.roots[i].path ∧
            detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩) ∧
        ∀ q (r : Option (NamedResult.Result q)), q.build r ∉ detail.run.builds := by
  obtain ⟨_, _, answer, t, _, served, rendered⟩ :=
    (historical_body_iff front ctx s target method parts parsed bytes).mp ok
  have paired := served
  rw [route] at paired
  obtain ⟨rows, r, receipt, _, all, u, v, _, _, store, _, _, _, requests, c, d,
      page, first, inv, epoch, _, _, inventory, _, _, _, ordered, selected⟩ :=
    selected_history direct installed paired
  refine ⟨answer.val, t, rows, r, receipt, requests, c, d, served, rendered, page, first, epoch,
    inv, ⟨all, u, v, store, inventory, ordered⟩, selected, ?_⟩
  intro build mem path shown
  obtain ⟨registry, held, _, tag, _, _, _, _, expected, start, _, _, finish, _, _,
      nix, client, _, _, _, _, _, _, sizes, ordered, captured, _⟩ :=
    Destination.selected_capture opened selected mem shown
  rw [nix, client] at captured
  have each : ∀ row ∈ answer.val.run.builds, row.publication = some ⟨cfg.destination, true, none⟩ := by
    intro row present
    obtain ⟨i, h, rfl⟩ := Array.getElem_of_mem present
    exact (ordered i h (by rwa [← sizes])).2
  refine ⟨⟨held, tag, expected, start, finish, captured, sizes, ordered⟩, ?_⟩
  intro q r conflicting
  have yes := each _ conflicting
  rw [(q.displayed r path).2.2.1] at yes
  contradiction

end Http

section Trigger
open Hydra.Controller Hydra.Evaluator DurableEvaluator
open IetsDurableEvaluator DurableService NativeAttribution
open Hydra.Web.Http.ReadRecovery
open Hydra.Web.Http.Observation (browser_start)
open Std.WP

variable {service : RemoteService} {run : DurableReceipt} {s t : World}

private theorem awaited {tasks : Array (Task (Except IO.Error Bool))}
    {evaluation : Except IO.Error Unit} {complete : Bool}
    (done : Hydra.Web.Jobsets.awaitBuilds tasks evaluation s = .ok complete t) :
    evaluation = .ok () := by
  unfold Hydra.Web.Jobsets.awaitBuilds at done
  obtain ⟨⟨a, b⟩, u, loop, finish⟩ := EIO.bind_ok done
  obtain ⟨_, _, valid, _⟩ := EIO.bind_ok finish
  obtain ⟨rfl, _⟩ := IO.ofExcept_ok valid
  clear done finish valid
  rw [← Array.forIn_toList] at loop
  generalize tasks.toList = xs at loop; generalize true = active at loop
  induction xs generalizing evaluation active s with
  | nil => rw [List.forIn_nil] at loop; exact congrArg Prod.fst (EIO.pure_ok loop).1
  | cons x xs ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨step, v, read, rest⟩ := EIO.bind_ok loop
    obtain ⟨answer, _, _, result⟩ := EIO.bind_ok read
    cases answer <;> obtain ⟨rfl, rfl⟩ := EIO.pure_ok result
    · cases ih _ rest
    · exact ih _ rest

/-- The initial IO state of the session call after opening a direct
resolver and allocating both local arrays and the consumption flag. -/
public def sessionStart (d : World) : World :=
  let tasks := IO.mkRef (#[] : Array (Task (Except IO.Error Bool))) d
  let confirmed := IO.mkRef (#[] : Array (RealizationHandoff.SelectedIntent × Completion.Key)) tasks.state
  (Std.Mutex.new true confirmed.state).state

/-- Even when some realizations are unsettled, a successful controller
return requires the direct session to have returned a marker. -/
public theorem coordinated {complete}
    (done : Hydra.Web.Jobsets.RemoteService.coordinateSingle service run s = .ok complete t) :
    ∃ attached d callback marker w,
      (RemoteService.evaluator service).open run s = .ok attached d ∧
      attached.coordinate (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)) 32
        { maxIdlePolls := 1200, wait := IO.sleep 250 } callback (sessionStart d) = .ok (.ok marker) w := by
  unfold Hydra.Web.Jobsets.RemoteService.coordinateSingle at done
  obtain ⟨attached, d, connected, done⟩ := EIO.bind_ok done
  obtain ⟨_, _, alloc₁, done⟩ := EIO.bind_ok done
  obtain ⟨_, _, alloc₂, done⟩ := EIO.bind_ok done
  obtain ⟨_, u, alloc₃, done⟩ := EIO.bind_ok done
  obtain ⟨_, _, checked, done⟩ := EIO.bind_ok done
  obtain ⟨_, _, _, done⟩ := EIO.bind_ok done
  obtain ⟨_, _, _, done⟩ := EIO.bind_ok done
  obtain rfl := awaited done
  obtain ⟨answer, w, action, rest⟩ := EIO.bind_ok (EIO.lift_toBaseIO_ok checked)
  have hStart : sessionStart d = u := by
    simp only [sessionStart, EIO.lift_BaseIO_ok alloc₁, EIO.lift_BaseIO_ok alloc₂, EIO.lift_BaseIO_ok alloc₃]
  cases answer with
  | ok marker => exact ⟨attached, d, _, marker, w, connected, hStart ▸ action⟩
  | error reason =>
    exfalso; cases reason with
    | materialization err => cases err <;> first
      | (obtain ⟨_, _, _, hthrow⟩ := EIO.bind_ok rest; exact EIO.throw_ok_absurd hthrow)
      | exact EIO.throw_ok_absurd rest
    | _ => exact EIO.throw_ok_absurd rest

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

/-- Follow a durable submission through direct recovery into the reserved
historical response. The GET reads from a descendant of the protection
point for the submission. Scheduling, request association and delivery are caller
obligations. A previously bound session can complete without Start. -/
public theorem trigger_capture {front : Jobset.Service} {current : Port}
    {p n token epoch segment : String} {body bytes : ByteArray}
    {post get : Std.Http.Request Std.Http.Body.Stream} {postPath getPath : URI.Path}
    {query₁ query₂ : Option URI.Query} {value : Header.Value} {id : Nat} {replayed complete : Bool}
    {ctx₁ ctx₂ : Std.CancellationContext} {c e g h i j : World}
    {issued : Issued} {before : Log} {late : View}
    {reserved : Hydra.Web.Jobsets.ReservedPublication} {tools : Tools} {cfg : Config}
    (start : @Jobset.Service.trigger front = (RemoteService.durable service).trigger
      (fun run => Hydra.Web.Jobsets.RemoteService.reconcile service run))
    (uses : (RemoteService.durable service).Uses current)
    (target : post.line.uri = .originForm postPath query₁) (method : post.line.method = .post)
    (parts : postPath.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "trigger"])
    (header : post.line.headers.get? (Header.Name.ofString! "content-type") = some value)
    (media : ((value.value.splitOn ";").headD "").trimAscii.toString.toLower = "application/json")
    (decoded : Http.Trigger.decode body = .ok (false, some token))
    (taken : ((liftM (EAsync.lift (Http.Trigger.submit front p n body)) : ContextAsync _) ctx₁ s).val.get =
      .ok (Http.Trigger.reply (.registered id replayed)))
    (covered : Protects before (RemoteService.durable service) current p n token false replayed s)
    (serving : Serves issued before (scopeBytes (p, n)) late)
    (direct : RemoteService.scheduled service = none)
    (configured : RemoteService.evaluator service =
      Resolver.combine ((directRoutes (RemoteService.remote service)).map fun route =>
        resolver route.authority route.endpoint none
          (fun job _ => WorkEvidence.encode job.drvPath job.outputs)
          (RemoteService.remote service).reconstructionBytes))
    (coordinator : ∀ run x, (RemoteService.durable service).register (p, n) token false s =
      .ok (.accepted run replayed) x →
      Hydra.Web.Jobsets.RemoteService.coordinateSingle service run c = .ok complete e ∧
      ∀ attached d, (RemoteService.evaluator service).open run c = .ok attached d →
        ∃ v, attached.observe (sessionStart d) = .ok (.ok .registered) v)
    (later : current.page (scopeBytes (p, n)) (id - 1).toUInt64 1 g =
      .ok (Protocol.JobsetRegistryRead.observe late (.page (scopeBytes (p, n)) (id - 1).toUInt64 1)) h)
    (installed : Hydra.Web.Jobsets.Stores.reservedPublication (RemoteService.stores service) = some reserved)
    (route : front.run = (RemoteService.durable service).readHistory (RemoteService.targets service)
      (Hydra.Web.Jobsets.RemoteService.readRun service))
    (opened : openDestination tools cfg i = .ok (Hydra.Web.Jobsets.ReservedPublication.destination reserved) j)
    (uri : get.line.uri = .originForm getPath query₂) (read : get.line.method = .get)
    (segments : getPath.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    (parsed : segment.toNat? = some id)
    (returned : ∃ response u, handleRequest front get ctx₂ g = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Hydra.Web.Http.StdHttpBridge.bodyData response.body = bytes) :
    ∃ run x raw attached callback marker v w route operation endpoint m d y z result,
      (RemoteService.durable service).register (p, n) token false s = .ok (.accepted run replayed) x ∧
      Hydra.Web.Jobsets.RemoteService.coordinateSingle service run c = .ok complete e ∧
      (RemoteService.evaluator service).open run c = .ok attached d ∧
      attached.observe (sessionStart d) = .ok (.ok .registered) v ∧
      attached.coordinate (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)) 32
        { maxIdlePolls := 1200, wait := IO.sleep 250 } callback (sessionStart d) = .ok (.ok marker) w ∧
      (liftM IO.checkCanceled : IO Bool) v = .ok false y ∧
      (RemoteService.durable service).Recorded current (p, n) token false replayed raw s x ∧
      run.scope = (p, n) ∧ run.triggerId = token ∧ run.force = false ∧
      Decodes (p, n) token raw run ∧
      (Hydra.Web.Jobsets.RemoteService.reconcile service run false x).state =
        ((liftM (EAsync.lift (Http.Trigger.submit front p n body)) : ContextAsync _) ctx₁ s).state ∧
      run.attempt.invocation.toNat = id ∧ run.binding.producer.historyEpoch = some epoch ∧
      (directRoutes (RemoteService.remote service)).filter (fun r => r.authority == route.authority) = #[route] ∧
      run.binding.producer.authority = some route.authority ∧
      run.binding.producer.operation = some operation ∧
      EvaluationAdmission.endpointFor route.authority route.endpoint
        (RemoteService.remote service).reconstructionBytes m = .ok endpoint d ∧
      endpoint.start ⟨run.attempt, run.binding.producer.profile⟩ run.binding.producer.journalSource
        operation y = .ok (.ok result) z ∧
      (RemoteService.durable service).inventoryPage (p,n) (id-1).toUInt64 1 g = .ok #[run] h ∧
      ∃ (detail : Jobset.RunDetail), ∃ t requests u v all l k store,
        front.run p n epoch id g = .ok (some detail) t ∧
        bytes = (if front.logsEnabled then (toJson detail).setObjVal! "logsEnabled" true
          else toJson detail).compress.toUTF8 ∧
        (Hydra.Web.Jobsets.Stores.intents (RemoteService.stores service)).observe l = .ok all k ∧
        List.Forall₂ (FromIntent store)
          (all.filter (·.1.origin.attempt == run.attempt)).toList requests.toList ∧
        (Hydra.Web.Jobsets.ReservedPublication.destination reserved).readSelected (Hydra.Web.Jobsets.ReservedPublication.pool reserved)
          run.binding.selections requests u = .ok detail.run.builds v ∧
        ∀ build ∈ detail.run.builds, ∀ path, build.outputPath = some path →
          ∃ held tag expected first last,
            capture tools.nix ⟨tools.nixStore, cfg.store⟩ ⟨cfg.destination, tag, tools.storeDir⟩
              held.roots (some expected) first = .ok held last ∧
            detail.run.builds.size = held.roots.size ∧
            ∀ (i : Nat) (h : i < detail.run.builds.size) (k : i < held.roots.size),
              detail.run.builds[i].outputPath = some held.roots[i].path ∧
              detail.run.builds[i].publication = some ⟨cfg.destination, true, none⟩ := by
  obtain ⟨_, paired⟩ := browser_start start uses target method parts header media
  obtain ⟨number, reused, equal, accepted⟩ := paired decoded taken
  cases registered_reply.mp (Prod.ext rfl equal :
    Http.Trigger.reply (.registered id replayed) = Http.Trigger.reply (.registered number reused))
  obtain ⟨num, flag, reply, submitted⟩ :=
    Hydra.Web.Http.Observation.accepted_submission start decoded taken
  cases registered_reply.mp (Prod.ext rfl reply :
    Http.Trigger.reply (.registered id replayed) = Http.Trigger.reply (.registered num flag))
  obtain ⟨_, _, parsedPost, dispatched⟩ := Hydra.Web.Http.Observation.submit_registered_iff.mp submitted
  rw [decoded] at parsedPost
  cases parsedPost
  obtain ⟨valid, call⟩ := Hydra.Web.Http.Observation.registration_iff.mp dispatched
  rw [start] at call
  obtain ⟨⟨run, _⟩, x, registration, number, woke⟩ := (registered_iff valid).mp call
  obtain ⟨raw, stored, matched⟩ := register_recorded uses registration
  obtain ⟨done, unbound⟩ := coordinator _ _ registration
  obtain ⟨attached, d, callback, marker, w, connected, action⟩ := coordinated done
  obtain ⟨v₀, first⟩ := unbound _ _ connected
  have linked := connected
  rw [configured] at connected
  have hit := protected_page serving (covered raw x stored)
  rw [← matched.attempt, number] at hit
  have latePage := later
  rw [hit] at latePage
  have exactPage := singleton uses matched latePage
  obtain ⟨_, _, _, scope, key, force, decodedRun, _, _, _,
      evaluator, operation, endpoint, m, y, z, result, unique, auth, op, resolved, permitted, called⟩ :=
    accepted covered serving uses later exactPage (by simp : run ∈ #[run]) connected first action
  obtain ⟨detail, t, actual, r, receipt, requests, u, v, answer, data, seen, head, epoch, id,
      ⟨all, l, k, store, observed, ordered⟩, selected, positive⟩ :=
    reserved_get direct installed route opened uri read segments parsed returned
  rw [exactPage] at seen
  cases seen
  cases head
  rw [← decodedRun.attempt] at called
  refine ⟨run, x, raw, attached, callback, marker, v₀, w, evaluator, operation, endpoint, m, d, y, z, result,
    registration, done, linked, first, action, permitted, stored, scope, key, force,
    matched, woke, id, epoch, unique, auth, op, resolved, called, exactPage,
    detail, t, requests, u, v, all, l, k, store, answer, data, observed, ordered, selected, ?_⟩
  exact fun build mem path shown => (positive build mem path shown).1

end Trigger

end Hydra.Web.Jobsets.Publication
