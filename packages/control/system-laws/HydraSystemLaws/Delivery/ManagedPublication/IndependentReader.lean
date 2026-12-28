module

public import HydraSystemLaws.Delivery.ManagedPublication.LateCompletion
public import HydraStoreNixLaws.DurablePublication.Readback
import all HydraStoreNixLaws.DurablePublication.Readback
import all HydraSystemLaws.Delivery.ManagedPublication.Recovery

/-! A file selector designates a path in a *client's* mount namespace. The
publisher and reader can use different paths to the same immutable objects.
The same path on two hosts need not designate the same objects. -/

namespace Hydra.Controller.ManagedPublication

open Lean Hydra.Agent Hydra.Completion Hydra.Web.Jobsets
open NamedEvaluationMaterialization.Postgres RealizationHandoff
open Hydra.WP Hydra.Store PublicationEvidence DurablePublication
open NamedEvaluationMaterialization.Postgres.Issuer
local notation "Answer" => (Σ h, Hydra.Agent.NativeResult.Receipt h Hydra.Agent.NativeResult.DescriptorMode.named)
local notation "View" => JobPublication.DestinationObservation Artifact String

/-- Pinned metadata verification at the *receiving* client. The command is
necessary even on a cache called `file`; successful signature and content
verification require a faithful Nix implementation and acceptance policy. -/
public theorem VerifiedCopy.pinned {nix cache client dest root pub table opts s t}
    (copy : VerifiedCopy nix cache client dest root pub table opts s t) :
    ∃ raw a b, RemoteRows nix cache dest root raw table s a ∧ CheckedAt nix cache.store pub raw table a b := by
  obtain ⟨raw, a, b, _, _, seen, ran, _⟩ := copy
  exact ⟨raw, a, b, seen, Verified.checked ran⟩

/-- Facts supplied by a storage or mount operator. `namespaceAt` identifies
one immutable release, not merely a URL or account; `fenced` covers late
writers. The trust witness covers *each* exact path independently of the Nix
content-addressed acceptance rule. `signingAccess` follows the public key identity across file aliases. Neither provider decides Hydra settlement. -/
public structure Access (Release Principal : Type) where
  /-- Independently audited caller of the exact operation, selector and
  interval. `none` for a missing or ambiguous event. The selectors on
  publication and recovery are the ones consumed by their Nix commands. -/
  publisher : Release → System.FilePath → Nix.Client → String → Receipt → World → World → Option Principal
  receiver : Release → System.FilePath → String → Nix.Client → Receipt → World → World → Option Principal
  namespaceAt : Principal → String → World → Release
  canRead : Principal → Release → Prop
  canPublish : Principal → Release → Prop
  signingAccess : Principal → String → Prop
  initialized : Principal → String → Release → World → Prop
  durable : Release → World → String → Metadata → Prop
  signed : String → String → Metadata → Prop
  fetched : Principal → Release → World → World → String → Metadata → Prop
  fenced : Release → World → World → Prop
  stopped : Principal → World → Prop
  writes : Principal → Release → World → World → Nat

variable {Rel User : Type}

/-- **Open**, positive cold recovery after publisher loss. `start`, `signed`,
`cold`, `downloaded` and `pinned` are observed in the same deployment, linked
by its actual order `later`. The inputs are the *same* winner, receipt, key,
profile and signing and receiving cuts as the grouped recovery obligation.
Audit all closure objects, not just the root or the producer's metadata cache.
No receiver signing authority, fallback store or cache writes are permitted. -/
public def IndependentReader (a : Access Rel User) (release : Rel) (writer reader : User)
    (later : World → World → Prop) (target : Target) (readerUrl pub : String)
    (profile : Lean.Json) (writerNix nix nixStore : System.FilePath) (source : Nix.Client) (origin : Receipt)
    (copy : ColdCopy origin) (p : PublishedRecovery) (answer : Answer)
    (view : World → View) (roots : World → Set Artifact) (signed : World) : Prop :=
  let start := copy.publishing
  let cold := copy.reading
  let downloaded := copy.downloaded
  let pinned := copy.installed
  let remote := copy.remote
  let reg := copy.registry
  let pin := copy.pin
  let r := answer.snd
  let h := answer.fst
  let key := s!"published-{p.managedWarmQueue.wireHistory}-{h.key.request}-{h.key.generation}-{h.dispatch.assignment}"
  let dest : Nix.Client := ⟨nixStore, "local"⟩
  let scope : PublicationEvidence.Scope := ⟨p.receiver, key, "/nix/store"⟩
  writer ≠ reader ∧ a.canRead writer release ∧ a.canPublish writer release ∧
  a.signingAccess writer pub ∧ a.canRead reader release ∧ ¬ a.canPublish reader release ∧
  ¬ a.signingAccess reader pub ∧
  a.namespaceAt writer remote.destinationSelector signed = release ∧
  a.namespaceAt reader readerUrl cold = release ∧ a.fenced release signed pinned ∧
  later start signed ∧ later signed cold ∧ later cold downloaded ∧ later downloaded pinned ∧
  a.stopped writer cold ∧ a.writes reader release cold pinned = 0 ∧
  target.derivationMode = false ∧ p.trustedPublicKey = some pub ∧ remote.publicKey = pub ∧
  (CachePolicy.binaryCache readerUrl).readSelector = .ok readerUrl ∧
  origin.roots = #[r.result.artifact] ∧ r.closureSha256 = closureSha256 origin.table ∧
  publish writerNix source origin target start = .ok remote signed ∧
  reg.client = dest ∧ (view cold).resolve r.result.path = none ∧
  (recoverPublishedSchema.decode profile refusalStyle.unsupportedKey = .ok (true,p) ∧
    (CachePolicy.fromJsonFields profile >>= CachePolicy.readSelector) = .ok readerUrl ∧
    (∃ upload, target.selectors = .ok (remote.destinationSelector, upload) ∧
      a.publisher release writerNix source upload origin start signed = some writer) ∧
    a.receiver release nix readerUrl dest copy.received cold downloaded = some reader ∧
    a.initialized reader readerUrl release cold ∧ source.store = origin.selector ∧ reg.directory.toString = p.directory ∧
    reg.storeDir = "/nix/store" ∧ a.namespaceAt reader readerUrl downloaded = release ∧
    (∀ z, later signed z → later z pinned → a.namespaceAt reader readerUrl z = release) ∧
    (∀ x y, later x y → ¬ later y x) ∧ (∀ x y z, later x y → later y z → later x z)) ∧
  (∀ path entry, origin.table[path]? = some entry → (view cold).resolve path = none ∧
    a.signed pub path entry ∧ a.fetched reader release cold downloaded path entry ∧
    ∀ z, (z = signed ∨ later signed z) → (z = pinned ∨ later z pinned) → a.durable release z path entry) ∧
  ∃ opts,
    reg.lookupReference key copy.lookup = .ok none cold ∧
    verifyTrustOptions (some pub) cold = .ok opts cold ∧
    recover nix ⟨nixStore, readerUrl⟩ dest scope r.result.artifact (some r.closureSha256) (some pub) false cold =
      .ok copy.received downloaded ∧ sameObservation origin.table copy.received.table ∧
    reg.ensureWithVerifyOptions key copy.received opts none downloaded = .ok pin pinned ∧
    Received p key answer origin reg pin (view pinned) (roots pinned)

/-- Both pinned metadata checks, the digest of the actual received closure
and its usability at the receiving cut. This requires evidence the views
are coherent; it does not promise any lifetime after that cut. -/
public theorem IndependentReader.checked {a : Access Rel User} {release writer reader later target url pub
    profile writerNix nix nixStore source origin copy p answer view roots signed}
    (h : IndependentReader a release writer reader later target url pub profile writerNix nix nixStore source origin copy
      p answer view roots signed) :
    (∃ raw b, CheckedAt writerNix copy.remote.destinationSelector pub raw copy.remote.destinationTable b signed) ∧
    (∃ raw b c table, CheckedAt nix url pub raw table b c ∧
      closureSha256 table = answer.snd.closureSha256 ∧ sameObservation origin.table table) ∧
    AddressedClosure.usable (view copy.installed).references (view copy.installed).resolve (view copy.installed).accepted
      {answer.snd.result.artifact} := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same, _, _, _, sent, _, _, _, _,
    _, _, _, fetched, equal, _, installed⟩ := h
  have out := (published sent).pinned
  rw [same] at out
  obtain ⟨_, _, _, digest, _, _, copy, _⟩ := recover_checked fetched
  obtain ⟨_, _, _, _, check⟩ := copy.pinned
  exact ⟨out, ⟨_, _, _, _, check, digest, equal⟩, installed.transfer.1⟩

/-- A surviving local root can satisfy a retained lookup; it cannot pass
this cold-reader control. Equal publisher/receiver identities also fail. -/
public theorem IndependentReader.distinct {a : Access Rel User} {release writer reader later target url pub
    profile writerNix nix nixStore source origin copy p answer view roots signed}
    (h : IndependentReader a release writer reader later target url pub profile writerNix nix nixStore source origin copy
      p answer view roots signed) :
    writer ≠ reader ∧ (view copy.reading).resolve answer.snd.result.path = none ∧ ¬ a.canPublish reader release ∧
    a.namespaceAt writer copy.remote.destinationSelector signed = a.namespaceAt reader url copy.reading := by
  obtain ⟨diff, _, _, _, _, roReader, _, lhs, rhs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, absent, _⟩ := h
  exact ⟨diff, absent, roReader, lhs.trans rhs.symm⟩


/-- Even two authorized principals cannot replace each other at the
same recorded write or download. Identify the signed upload selector from
the target, not solely its read selector or the public signing key. -/
public theorem IndependentReader.attributed {a : Access Rel User} {release writer reader later target url pub
    profile writerNix nix nixStore source origin copy p answer view roots signed}
    (h : IndependentReader a release writer reader later target url pub profile writerNix nix nixStore source origin copy
      p answer view roots signed) {upload} (sel : target.selectors = .ok (copy.remote.destinationSelector, upload)) :
    a.publisher release writerNix source upload origin copy.publishing signed = some writer ∧
    a.receiver release nix url ⟨nixStore, "local"⟩ copy.received copy.reading copy.downloaded = some reader := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, ⟨_, same, actual⟩, observed, _⟩, _⟩ := h
  have eq := (Prod.mk.inj (Except.ok.inj (same.symm.trans sel))).2
  exact ⟨eq ▸ actual, observed⟩

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String (Evidenced.Decision ByteArray)

/-- **Open** positive deployment case. For mounted files require both URLs
to be absolute file selectors. The bridge alternative uses independently
provisioned HTTP(S) endpoints. The named key is distinct from either workload
identity. The caller supplies fresh publication, *not* cached replay. -/
public def HostedRecovery {Issue : Type} (a : Access Rel User) (release : Rel) (writer reader : User) (setup : Setup.Config Issue) (fleet : Setup.FleetHandle)
    (e d : DurableQueue.PostgresAdmission.Identity.Config) (election barrier : Bool)
    (psql nix nixStore : System.FilePath) (profile : Json) (p : PublishedRecovery)
    (budget : GroupEvaluationBudget.Policy) (pub cache token epoch : String) (force : Bool)
    (initial standby : DurableService) (gateway : Hydra.Jobset.Service) (run : DurableReceipt)
    (raw : Raw) (producer : Successor.Observation.Producer) (item : SelectedIntent)
    (answer : Answer) (cut : Ledger) (target : Target) (origin : Receipt)
    (workerNix : System.FilePath) (bundle : Store.Realization.Bundle) (signing signed : World)
    (worker : Grpc.NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray)))
    (complete committed : World) (copy : ColdCopy origin)
    (evaluation : Hydra.Jobset.Status) (submit resubmit history cold retry : World)
    (work : World → World → List ByteArray) (view : World → View) (roots : World → Set Artifact)
    (lost : World → Prop) (later : World → World → Prop) (ledger : World → Ledger) : Prop :=
  SignedRecovery setup fleet e d election barrier psql nix nixStore profile p budget pub cache token epoch force
    initial standby gateway run raw producer item answer cut target origin workerNix bundle signing signed
    worker read complete committed copy evaluation submit resubmit history cold retry work view roots lost later ledger ∧
  IndependentReader a release writer reader later target cache pub profile workerNix nix nixStore bundle.client
    origin copy p answer view roots signed ∧
  let url := copy.remote.destinationSelector
  let http := fun s : String => s.startsWith "http://" || s.startsWith "https://"
  target.policy = .binaryCache url ∧
    ((url.startsWith "file:///" ∧ cache.startsWith "file:///") ∨ (http url ∧ http cache))

end Hydra.Controller.ManagedPublication
