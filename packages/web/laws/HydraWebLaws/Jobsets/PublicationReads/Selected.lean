module

public import HydraWeb.Jobsets.SelectedPublication
public import HydraStoreLaws.PublicationRefinement.Joint.Retention
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.SelectedPublication
import all HydraWebLaws.Jobsets.PublicationReads.Capture
import all HydraStore.Retention
import all Init.System.IO
import all Init.System.ST
import HydraFoundation.EST

/-! Relate the reserved gateway's displayed paths to the joint receiving
read. The caller supplies the original inventory and completion history. -/

namespace Hydra.Web.Jobsets.Publication

open Hydra.Jobset Hydra.Completion Hydra.Store

local notation "Token" => ST.Internal.Void IO.RealWorld

open PublicationEvidence

-- The loops may reject a request early. None can produce a positive
-- receipt without executing the subsequent receiving read.
private theorem no_success {α β γ : Type} {xs : Array α} {state : γ}
    {step : α → Option (Option β) × γ → IO (ForInStep (Option (Option β) × γ))}
    {s t : Token} {out}
    (run : forIn xs (none, state) step s = .ok out t)
    (safe : ∀ x b s y t, step x b s = .ok y t → y.value.1 = none ∨ y.value.1 = some none) :
    out.1 = none ∨ out.1 = some none := by
  rw [← Array.forIn_toList] at run
  generalize xs.toList = l at run
  suffices ∀ (b : Option (Option β) × γ), (b.1 = none ∨ b.1 = some none) →
      forIn l b step s = .ok out t → out.1 = none ∨ out.1 = some none from
    this _ (.inl rfl) run
  clear run
  induction l generalizing s with
  | nil =>
    intro b h ok
    rw [List.forIn_nil] at ok
    cases ok
    exact h
  | cons x l ih =>
    intro b _ ok
    rw [List.forIn_cons] at ok
    obtain ⟨y, u, first, rest⟩ := EST.bind_ok.mp ok
    have inv := safe x b s y u first
    cases y with
    | done b => cases rest; exact inv
    | yield b => exact ih b inv rest

private theorem origins {d : Destination} {references origins} {receipt : Receipt} {s t : Token}
    (ok : d.captureSelectedOrigins references s = .ok (some (receipt, origins)) t) :
    ∃ handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b := by
  unfold Destination.captureSelectedOrigins at ok
  obtain ⟨⟨flag, handles, seen⟩, u, loop, rest⟩ := EST.bind_ok.mp ok
  have inv := no_success loop (by
    rintro ⟨_, _⟩ b s y t h
    obtain ⟨_, _, _, r⟩ := EST.bind_ok.mp h
    split at r <;> cases r
    · exact .inr rfl
    · exact .inl rfl)
  change flag = none ∨ flag = some none at inv
  rcases inv with rfl | rfl
  · obtain ⟨tag, a, _, rest⟩ := EST.bind_ok.mp rest
    obtain ⟨x, b, observed, rest⟩ := EST.bind_ok.mp rest
    rcases x with _ | ⟨_, _⟩
    · cases rest
    obtain ⟨_, _, _, ret⟩ := EST.bind_ok.mp rest
    cases ret
    exact ⟨_, _, _, _, _, observed⟩
  · cases rest

private theorem winners {d : Destination} {pool rows} {receipt : Receipt} {s t : Token}
    (ok : d.captureWinners pool rows s = .ok (some receipt) t) :
    ∃ handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b := by
  unfold Destination.captureWinners at ok
  obtain ⟨⟨flag, refs, grants⟩, _, loop, rest⟩ := EST.bind_ok.mp ok
  have inv := no_success loop (by
    rintro ⟨request, status⟩ b s y t h
    dsimp only at h
    split at h
    · obtain ⟨winner, _, _, r⟩ := EST.bind_ok.mp h
      split at r
      · split at r <;> cases r
        · exact .inl rfl
        · exact .inr rfl
      · cases r; exact .inr rfl
    · cases h; exact .inr rfl)
  change flag = none ∨ flag = some none at inv
  rcases inv with rfl | rfl
  · obtain ⟨x, _, read, rest⟩ := EST.bind_ok.mp rest
    rcases x with _ | ⟨capture, extra⟩
    · cases rest
    dsimp only at rest
    split at rest
    · obtain ⟨⟨early, _⟩, _, loop, ret⟩ := EST.bind_ok.mp rest
      have inv := no_success loop (by
        rintro ⟨request, winner⟩ b s y t h
        dsimp only at h
        generalize Std.Stream.next? b.2.2.2 = src at h
        rcases src with _ | ⟨source, _⟩
        · cases h; exact .inl rfl
        generalize Std.Stream.next? b.2.2.1 = dst at h
        rcases dst with _ | ⟨root, _⟩
        · cases h; exact .inl rfl
        rcases source with _ | source
        · cases h; exact .inl rfl
        dsimp only at h
        split at h
        · obtain ⟨_, _, _, r⟩ := EST.bind_ok.mp h
          cases r; exact .inl rfl
        · cases h; exact .inr rfl)
      change early = none ∨ early = some none at inv
      rcases inv with rfl | rfl
      · simp only at ret
        split at ret <;> cases ret
        exact origins read
      · cases ret
    · cases rest
  · cases rest

private theorem absent {rows : Array (Request × Evidenced.Observation ByteArray)}
    {name : String} {build : Build} (mem : build ∈ rows.map fun (q, r) => q.history name r.status) :
    build.outputPath = none := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Array.mem_map.mp mem
  rfl

private theorem selected_read {d : Destination} {pool : EvidencedPool}
    {requests : Array Request} {selections : Array Selection} {s t : Token} {builds : Array Build}
    (run : d.readSelected pool selections requests s = .ok builds t)
    {build : Build} (mem : build ∈ builds) {path} (shown : build.outputPath = some path) :
    ∃ receipt history handles tag a b attachments,
      d.registry.observeSelectedWithAttachments handles tag a = .ok (some (receipt, attachments)) b ∧
      exactSelections selections history = true ∧ display d.name requests history receipt = some builds := by
  unfold Destination.readSelected at run
  obtain ⟨rows, u, _, rest⟩ := EST.bind_ok.mp run
  let old := rows.map fun (q, r) => q.history d.name r.status
  have changed : builds ≠ old := by
    rintro rfl
    cases shown.symm.trans (absent mem)
  split at rest
  · rename_i inventory
    obtain ⟨result, v, read, ret⟩ := EST.bind_ok.mp rest
    rcases result with _ | (_ | receipt)
    · cases ret; exact (changed rfl).elim
    · cases ret; exact (changed rfl).elim
    · have observed : d.captureWinners pool rows u = .ok (some receipt) v := by
        let x := d.captureWinners pool rows
        change EST.Out.ok (x.toBaseIO u).val (x.toBaseIO u).state = EST.Out.ok _ _ at read
        unfold EIO.toBaseIO at read
        cases eq : x u <;> rw [eq] at read <;> cases read
        exact eq
      obtain ⟨_, _, _, _, _, ok⟩ := winners observed
      change (pure ((display d.name requests old receipt).getD old) : IO _) v = .ok builds t at ret
      cases eq : display d.name requests old receipt <;> rw [eq] at ret <;> cases ret
      · exact (changed rfl).elim
      · exact ⟨_, _, _, _, _, _, _, ok, inventory, eq⟩
  · cases rest; exact (changed rfl).elim

private theorem opened_config {tools : Tools} {cfg : Config} {d : Destination}
    {a b : Token}
    (opened : openDestination tools cfg a = .ok d b) :
    d.registry.nix = tools.nix ∧ d.registry.client = ⟨tools.nixStore, cfg.store⟩ ∧
      d.registry.destination = cfg.destination ∧
      d.registry.storeDir = tools.storeDir ∧ d.name = cfg.destination ∧
      ∃ u v, IO.FS.realPath cfg.rootDirectory u = .ok d.registry.directory v := by
  unfold openDestination at opened
  split at opened
  case isFalse => cases opened
  obtain ⟨⟨r, authority⟩, _, localRun, rest⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, ret⟩ := EST.bind_ok.mp rest
  cases ret
  unfold Retention.openLocal at localRun
  split at localRun
  case isFalse => cases localRun
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp localRun
  obtain ⟨_, _, resolved, rest⟩ := EST.bind_ok.mp rest
  split at rest <;> cases rest
  exact ⟨rfl, rfl, rfl, rfl, rfl, _, _, resolved⟩

open PublicationRefinement

/-- One visible path requires a joint capture at the configured destination.
All rows use its roots in order. Faithful registrations and acceptance of the
verified paths at the final observation give joint usability. A separately
checked delivery of this receipt gives transfer from its coherent origin. -/
public theorem Destination.selected_capture {tools : Tools} {cfg : Config} {d : Destination}
    {pool : EvidencedPool} {requests : Array Request} {selections : Array Selection}
    {a b s t : Token} {builds : Array Build}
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
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nix, client, dest, dir, resolved, read, inventory, displayed,
    size, ?_, captured, verify, last, ?_⟩
  · intro n h k
    rw [rows n h (by rwa [← count]) k]
    exact ⟨rfl, rfl⟩
  · intro receiver registration trusted roots
    have coherent := Joint.verified_rows (receiver := receiver) same registration trusted
    refine ⟨receipt.usable coherent, PublicationReads.resolves (receipt := receipt)
      (view := receiver) coherent, ?_⟩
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
    {a b s t : Token} {builds : Array Build}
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
  obtain ⟨registry, receipt, handles, tag, attachments, i, j, history, expected, start, u, v, finish, stdout, live,
    nix, client, dest, dir, location, read, inventory, displayed, size, rows, captured, verify, last, semantics⟩ :=
    Destination.selected_capture opened run mem shown
  rw [nix, client] at captured verify last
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
  refine ⟨receipt, answer, registry, handles, tag, attachments, i, j, history, expected,
    start, u, v, finish, stdout, live, nix, client, dest, dir, location, read, displayed, inventory, captured, verify,
    last, roots, paths, ?_⟩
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

end Hydra.Web.Jobsets.Publication
