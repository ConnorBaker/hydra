module

public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraEvaluationLaws.Remote.Poll
public import HydraWebGatewayLaws.Jobsets.ReadObservation
import HydraWebLocalLaws.Jobsets
import all HydraAdmission.EvaluationEnrollment.Selection
import all HydraAdmission.RemoteEvaluationWork
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationApi.Remote
import all HydraEvaluation.IetsJournal.Reader
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraJobsetApi.Service.Types.Core
import all HydraRegistry.EvaluationWork
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.Remote.Scheduled
import all HydraWeb.Jobsets.Remote.Journal
import all HydraWeb.Jobsets.Remote.Service
import all HydraWeb.Jobsets.NamedQueue.Core
import all HydraWeb.Jobsets.NamedQueue.Catalog
import Init.Data.Array.Sort
import all HydraWeb.Jobsets.EvaluationAdmission

/-! Trace a scheduled seal from the original grant requests to the protected
journal reader. Registry and ledger truth are separate from the order of
the gateway calls. A marker can precede complete report accounting. -/

namespace Hydra.Web.Jobsets.ScheduledRead

open Hydra.Controller Hydra.Completion Hydra.Evaluator
open Hydra.Protocol EvaluationEnrollment Hydra.WP
open RealizationHandoff (SelectedIntent)

local notation "Token" => World
local notation "Rows" => Array (SelectedIntent × Key)
local notation "Registry" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray

/-- The historical lookup for each enrolled alternative in list order.
No common snapshot or current dispatch is assumed. -/
@[expose] public def Scan (store : ReservedStore) (key : Key) :
    List GrantOffer → Token → List GrantRead → Token → Prop :=
  Traversal fun offer s read t => ∃ result,
    store.lookupGrantReceipt key offer.2.1 offer.2.2 s = .ok result t ∧
    (offer.1, offer.2.1, result) = read

variable {store : ReservedStore} {key : Key} {s t u : Token}
  {run : DurableReceipt} {cfg : NamedQueue.Config} {reg : Registry}
  {roster : Array GrantOffer} {routes : Array RemoteEvaluator} {reconstructionBytes : Nat}
  {rows : DurableReceipt → String → UInt64 → Nat → IO Rows}

private def ask (store : ReservedStore) (key : Key) (offer : GrantOffer) : IO GrantRead := do
  return (offer.1, offer.2.1, ← store.lookupGrantReceipt key offer.2.1 offer.2.2)

private theorem scan_iff {xs : List GrantOffer} {ys : List GrantRead} :
    xs.mapM (ask store key) s = .ok ys t ↔ Scan store key xs s ys t := by
  apply List.mapM_ok_iff
  intro x u y v; unfold ask
  rw [bind_pure_comp, EIO.map_ok_iff]

public abbrev attemptKey (run : DurableReceipt) : Key := ⟨run.attempt.invocation, run.attempt.number⟩

/-- A successful winner lookup is exactly a complete ordered scan followed
by selection. In particular a provider exception cannot be a missing row. -/
public theorem winner_iff {result : Option SelectedGrant}
    (registered : NamedQueue.registeredOffers reg cfg run s = .ok roster u) :
    NamedQueue.winner reg cfg store run s = .ok result t ↔
      ∃ answers, Scan store (attemptKey run) roster.toList u answers t ∧ selectGrant answers = .ok result := by
  unfold NamedQueue.winner; rw [EIO.bind_of_ok _ registered]
  change (roster.mapM (ask store (attemptKey run)) >>= fun answers => IO.ofExcept (selectGrant answers.toList)) u = _ ↔ _
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp, bind_assoc]
  simp only [pure_bind, IO.bind_ofExcept_ok_iff, scan_iff]

local notation "Event" => Iets.Report × String
local notation "Reader" => Journal.Reader ByteArray Event EvaluationOutcome

open EvaluationPages (Payload endpointLts endpoints)

/-- The actual pull, validated page and the two endpoint messages for that page.
Seeing a seal does not imply the entire prefix was drained. -/
public def Pull (reader : Reader) (attempt : Journal.Attempt) (source : ByteArray)
    (marker : Journal.Terminal EvaluationOutcome) (s t : Token) : Prop :=
  ∃ page, reader.readPage attempt 0 1 s = .ok (.page page) t ∧ page.terminal = some marker ∧
    let cursor := EvaluationPages.Cursor.initial attempt source
    EvaluationPages.Accepts cursor 1 page ∧
    (∃ next, ∃ reply : EvaluationPages.Message Event (.awaiting cursor 1) next, reply.response = some (.page page)) ∧
    let request : Payload ByteArray Event EvaluationOutcome := .pull attempt 0 1
    ∃ final, (endpointLts ByteArray Event EvaluationOutcome).MTr
        ⟨endpoints cursor 1 (.page page), fun _ _ => request⟩
        [.com .consumer .journal request,
         .com .journal .consumer (.reply (.page page) : Payload ByteArray Event EvaluationOutcome)] final ∧
      final.store .consumer () = .reply (.page page) ∧ ∀ role, final.net role = .nil

public theorem sessionAt_pull {attempt : Journal.Attempt} {marker : Journal.Terminal EvaluationOutcome}
    {ev : DurableEvaluator Event Iets.Job Iets.Diagnostic Iets.Job ByteArray}
    (observed : (DurableEvaluator.sessionAt run attempt ev).observe s = .ok (.ok (.sealed marker)) t) :
    Pull ev.reader attempt ev.source marker s t := by
  unfold DurableEvaluator.sessionAt DurableEvaluator.observeAt at observed
  obtain ⟨_, _, lifted, last⟩ := ExceptT.bind_ok observed
  obtain ⟨answer, _, pulled, done⟩ := EIO.bind_ok (ExceptT.lift_ok_iff.mp lifted); obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  cases answer with
  | error err => cases err <;> cases (EIO.pure_ok last).1
  | ok p =>
    cases retained : p.terminal <;> simp only [Except.map, retained] at last; · cases (EIO.pure_ok last).1
    obtain ⟨hseal, rfl⟩ := EIO.pure_ok last; cases hseal
    let cursor : EvaluationPages.Cursor ByteArray EvaluationOutcome := .initial attempt ev.source
    obtain ⟨_, page, call, accepted, rfl⟩ := Remote.Poll.fresh (before := cursor) pulled
    refine ⟨page, call, retained, accepted, ?_, EvaluationPages.exchange_trace cursor 1 (.page page)⟩
    by_cases drained : (cursor.advance page).Drained
    · exact ⟨_, .finish _ _ _ accepted drained, rfl⟩
    · exact ⟨_, .more _ _ _ accepted drained, rfl⟩

private theorem session_pull {marker : Journal.Terminal EvaluationOutcome}
    {ev : DurableEvaluator Event Iets.Job Iets.Diagnostic Iets.Job ByteArray}
    (observed : (DurableEvaluator.session run ev).observe s = .ok (.ok (.sealed marker)) t) :
    Pull ev.reader run.attempt ev.source marker s t :=
  sessionAt_pull observed

variable {session : DurableEvaluator.Session ByteArray} {marker : Journal.Terminal EvaluationOutcome}

public theorem unique_openAt {α : Type} {resolve : α → DurableEvaluator.Resolver ByteArray} {xs : Array α}
    {expectedSource : Option ByteArray}
    (opened : (DurableEvaluator.Resolver.combine (xs.map resolve)).openAt run expectedSource s = .ok session t) :
    ∃ x, xs.filter (fun x => (resolve x).available run) = #[x] ∧
      (resolve x).available run ∧ (resolve x).connect run s = .ok session t := by
  unfold DurableEvaluator.Resolver.openAt DurableEvaluator.Resolver.combine at opened; dsimp only at opened
  split at opened; case isFalse => exact (EIO.throw_bind_ok_absurd opened).elim
  rename_i count; have size := beq_iff_eq.mp count; rw [Array.filter_map, Array.size_map] at size
  obtain ⟨x, one⟩ := Array.size_eq_one_iff.mp size; rw [Array.filter_map, one] at opened
  obtain ⟨_, _, call, done⟩ := EIO.bind_ok opened; split at done; swap; · exact (EIO.throw_bind_ok_absurd done).elim
  obtain ⟨⟨_⟩, rfl⟩ := EIO.pure_ok done; simp only [Function.comp_def] at one
  rw [show #[x].map resolve = #[resolve x] by simp] at call
  exact ⟨x, one, (Array.mem_filter.mp (show x ∈ xs.filter (fun x => (resolve x).available run) by rw [one]; simp)).2, call⟩

private theorem unique {α : Type} {resolve : α → DurableEvaluator.Resolver ByteArray} {xs : Array α}
    (opened : (DurableEvaluator.Resolver.combine (xs.map resolve)).open run s = .ok session t) :
    ∃ x, xs.filter (fun x => (resolve x).available run) = #[x] ∧
      (resolve x).available run ∧ (resolve x).connect run s = .ok session t :=
  unique_openAt (expectedSource := none) opened

/-- The connection starts in the report callback’s final state. The pull
uses the selected endpoint and retains the target attempt and source. -/
public def Served (session : DurableEvaluator.Session ByteArray) (routes : Array RemoteEvaluator) (authority : String)
    (run : DurableReceipt) (marker : Journal.Terminal EvaluationOutcome) (s t : Token)
    (reconstructionBytes : Nat := Grpc.maxReportBytes)
    (attempt : Option Journal.Attempt := none) (expectedSource : Option ByteArray := none)
    (successor : Bool := false) : Prop :=
  ∃ route, routes.filter (fun r => r.authority == authority) = #[route] ∧
    (successor = true → JournalAuthority.valid route.authority ∧
      ∀ original, run.binding.producer.authority = some original → original ≠ route.authority) ∧
    ∃ id : JournalAuthority.Id, id.val = authority ∧
    ∃ encode u, (IetsDurableEvaluator.observerAt route.authority route.endpoint authority
      attempt expectedSource successor encode reconstructionBytes).connect run s = .ok session u ∧
      session.observe u = .ok (.ok (.sealed marker)) t ∧
      ∃ provider, Pull (IetsDurableEvaluator.journal provider
      (Grpc.readerAtAuthority route.endpoint id reconstructionBytes).reader)
      (attempt.getD run.attempt) (expectedSource.getD run.binding.producer.reportSource) marker u t

private theorem observerAt_available_iff (authority endpoint winner attempt expectedSource successor encode)
    (run : DurableReceipt) (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    (IetsDurableEvaluator.observerAt authority endpoint winner attempt expectedSource successor encode
      reconstructionBytes).available run ↔
      run.binding.producer.shards = none ∧ winner = authority ∧
      (if successor then
        JournalAuthority.valid authority ∧
          ∀ original, run.binding.producer.authority = some original → original ≠ authority
       else
        run.binding.producer.authority = some authority ∨
          (run.binding.producer.authority = none ∧ JournalAuthority.valid authority)) ∧
      run.binding.producer.operation.isSome := by
  cases successor <;> cases h : run.binding.producer.authority <;>
    simp [IetsDurableEvaluator.observerAt, IetsDurableEvaluator.journalResolverAt,
      IetsDurableEvaluator.accepts, IetsDurableEvaluator.acceptsSuccessor, h, bne_iff_ne, and_assoc]

private theorem observerAt_connected {authority endpoint winner attempt expectedSource successor encode reconstructionBytes}
    {run : DurableReceipt} {s t : Token} {attached : DurableEvaluator.Session ByteArray}
    (ok : (IetsDurableEvaluator.observerAt authority endpoint winner attempt expectedSource successor encode
      reconstructionBytes).connect run s = .ok attached t) :
    ∃ provider route v,
      ∃ ev : DurableEvaluator Event Iets.Job Iets.Diagnostic Iets.Job ByteArray,
        EvaluationAdmission.endpointFor authority endpoint reconstructionBytes v = .ok route t ∧
        attached = (match attempt with
          | none => DurableEvaluator.session run ev
          | some target => DurableEvaluator.sessionAt run target ev) ∧
        ev.source = expectedSource.getD run.binding.producer.reportSource ∧
        ev.reader = IetsDurableEvaluator.journal provider route.reader := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok; unfold IetsDurableEvaluator.observerAt IetsDurableEvaluator.journalResolverAt
  cases attempt <;> (set_option experimental.vcgen true in vcgen; simp_all [EIO.pure_ok_iff])
  all_goals exact ⟨_, _, ⟨_, ‹EvaluationAdmission.endpointFor _ _ _ _ = _›⟩, _, by subst_vars; rfl, rfl, rfl⟩

private theorem protected_reader {authority : String} {endpoint : Grpc.Endpoint} {budget route}
    (valid : JournalAuthority.valid authority)
    (served : EvaluationAdmission.endpointFor authority endpoint budget s = .ok route t) :
    route.reader = (Grpc.readerAtAuthority endpoint ⟨authority, valid⟩ budget).reader := by
  have markerPrefix := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  unfold EvaluationAdmission.endpointFor at served
  simp only [markerPrefix, ite_true, JournalAuthority.parse, valid, dite_true,
    EIO.bind_ok_iff, IO.ofExcept_ok_iff, EIO.pure_ok_iff] at served
  obtain ⟨_, _, ⟨⟨_⟩, rfl⟩, rfl, _⟩ := served
  rfl

private theorem servedAt {winner : String} {attempt : Option Journal.Attempt}
    {expectedSource : Option ByteArray} {successor : Bool} {encode}
    (eligible : successor = true ∨ run.binding.producer.authority = none ∨ JournalAuthority.valid winner)
    (opened : (DurableEvaluator.Resolver.combine (routes.map fun route =>
      IetsDurableEvaluator.observerAt route.authority route.endpoint winner attempt expectedSource successor
        encode reconstructionBytes)).openAt run expectedSource s = .ok session u)
    (observed : session.observe u = .ok (.ok (.sealed marker)) t) :
    session.receipt = run ∧ session.source = expectedSource.getD run.binding.producer.reportSource ∧
      Served session routes winner run marker s t reconstructionBytes attempt expectedSource successor := by
  obtain ⟨route, one, available, call⟩ := unique_openAt opened
  obtain ⟨shards, rfl, modeOk, op⟩ :=
    (observerAt_available_iff route.authority route.endpoint winner attempt expectedSource successor
      encode run reconstructionBytes).mp available
  have valid : JournalAuthority.valid route.authority := by
    cases successor with
    | true => exact modeOk.1
    | false =>
      rcases eligible with absurd | openRoster | valid
      · cases absurd
      · simpa [openRoster] using modeOk
      · exact valid
  obtain ⟨provider, _, _, ev, served, hSess, src, reader⟩ := observerAt_connected call
  have pull : Pull (IetsDurableEvaluator.journal provider
      (Grpc.readerAtAuthority route.endpoint ⟨route.authority, valid⟩ reconstructionBytes).reader)
      (attempt.getD run.attempt) (expectedSource.getD run.binding.producer.reportSource) marker u t := by
    have p : Pull ev.reader (attempt.getD run.attempt) ev.source marker u t := by
      cases attempt <;> subst hSess <;> [exact session_pull observed; exact sessionAt_pull observed]
    rwa [src, reader, protected_reader valid served] at p
  have hReceipt : session.receipt = run := by cases attempt <;> subst hSess <;> rfl
  have hSource : session.source = expectedSource.getD run.binding.producer.reportSource := by
    cases attempt <;> subst hSess <;> exact src
  refine ⟨hReceipt, hSource, route, ?_, fun hs => by simpa [hs] using modeOk, ⟨_, valid⟩, rfl, encode, _, call, observed, provider, pull⟩
  convert one using 2; funext r; apply Bool.eq_iff_iff.mpr
  simp only [observerAt_available_iff, shards, op, beq_iff_eq]
  cases successor with
  | true => exact ⟨fun h => by rw [h]; exact ⟨trivial, rfl, modeOk, trivial⟩, fun h => h.2.1.symm⟩
  | false => grind

private theorem served {winner encode}
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid winner)
    (opened : (DurableEvaluator.Resolver.combine (routes.map fun route =>
      IetsDurableEvaluator.observer route.authority route.endpoint winner encode reconstructionBytes)).open run s =
        .ok session u)
    (observed : session.observe u = .ok (.ok (.sealed marker)) t) :
    session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes winner run marker s t reconstructionBytes :=
  by simpa [Option.getD_none] using
    servedAt (attempt := none) (expectedSource := none) (successor := false) (.inr eligible) opened observed

variable {grant : NamedQueue.EvaluationGrant} {found : Rows}

local notation "Assignment" => DurableReceipt → IO (Option (NamedQueue.EvaluationGrant × Rows))
variable {assignment : Assignment}

/-- Even an open or failed journal observation retains exactly the
grant and ordered rows supplied by the assignment callback. -/
public theorem assigned {result : EvaluationRead}
    (ok : RemoteEvaluator.inspect routes assignment run reconstructionBytes s = .ok (some (grant, found, result)) t) :
    ∃ u, assignment run s = .ok (some (grant, found)) u := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok; unfold RemoteEvaluator.inspect RemoteEvaluator.inspectAttemptWith
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    first | cases ‹none = some _› | (cases ‹some _ = some (grant, found, result)›; exact ⟨_, ‹_›⟩)

/-- A sealed observation connects the original receipt and report source
to the sole matching route starting at the assignment callback's return. -/
private theorem assigned_seal
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid grant.authority)
    (ok : RemoteEvaluator.inspect routes assignment run reconstructionBytes s =
      .ok (some (grant, found, .ok (session, .ok (.sealed marker)))) t) :
    ∃ u, assignment run s = .ok (some (grant, found)) u ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes grant.authority run marker u t reconstructionBytes := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok; unfold RemoteEvaluator.inspect RemoteEvaluator.inspectAttemptWith
  simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · cases ‹some _ = some (grant, found, _)›; exact ⟨_, ‹_›, served eligible ‹_› ‹_›⟩
  all_goals first | cases ‹none = some _› | cases ‹some _ = some (grant, found, _)›

/-- A sealed observation of a roster run or protected fixed journal follows the lookup sequence,
then calls the report reader for that grant and pulls from its sole route. -/
private theorem protected_sealed
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid grant.authority)
    (registered : NamedQueue.registeredOffers reg cfg run s = .ok roster u)
    (ok : RemoteEvaluator.inspect routes (NamedQueue.readAssignment reg cfg store rows) run reconstructionBytes s =
      .ok (some (grant, found, .ok (session, .ok (.sealed marker)))) t) :
    ∃ answers v w, Scan store (attemptKey run) roster.toList u answers v ∧
      selectGrant answers = .ok (some (grant.authority, grant.operation, grant.assignment)) ∧
      rows run grant.authority grant.operation grant.assignment v = .ok found w ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes grant.authority run marker w t reconstructionBytes := by
  obtain ⟨w, choice, pulled⟩ := assigned_seal eligible ok
  open Hydra.WP Std.WP in
  apply Triple.of_ok choice; unfold NamedQueue.readAssignment
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    first | cases ‹none = some _› |
      (cases ‹some _ = some (grant, found)›; obtain ⟨answers, scanned, selection⟩ := (winner_iff registered).mp ‹_›;
       exact ⟨answers, _, _, scanned, selection, ‹_›, pulled⟩)

/-- A sealed observation of a roster run follows the lookup sequence,
then calls the report reader for that grant and pulls from its sole route. -/
public theorem sealed
    (rosterRun : run.binding.producer.authority = none)
    (registered : NamedQueue.registeredOffers reg cfg run s = .ok roster u)
    (ok : RemoteEvaluator.inspect routes (NamedQueue.readAssignment reg cfg store rows) run reconstructionBytes s =
      .ok (some (grant, found, .ok (session, .ok (.sealed marker)))) t) :
    ∃ answers v w, Scan store (attemptKey run) roster.toList u answers v ∧
      selectGrant answers = .ok (some (grant.authority, grant.operation, grant.assignment)) ∧
      rows run grant.authority grant.operation grant.assignment v = .ok found w ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes grant.authority run marker w t reconstructionBytes :=
  protected_sealed (.inl rosterRun) registered ok

private theorem Scan.positive {xs ys a op n} (scan : Scan store key xs s ys t)
    (member : (a, op, some (.recorded (.granted n))) ∈ ys) :
    ∃ request, (a, op, request) ∈ xs ∧ ∃ before after,
      store.lookupGrantReceipt key op request before = .ok (some (.recorded (.granted n))) after := by
  obtain ⟨_, atIndex⟩ := List.getElem?_of_mem member
  obtain ⟨⟨_, _, request⟩, _, _, offered, _, call, eq⟩ := Traversal.getElem? scan atIndex
  cases eq; exact ⟨request, List.mem_of_getElem? offered, _, _, call⟩

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String

/-- Positive lookups reflect some admitted ledger state, possibly a
different cut of the protected history for each lookup. -/
public def Faithful (store : ReservedStore) (key : Key) (admitted : Ledger → Prop) : Prop :=
  ∀ op request n s t, store.lookupGrantReceipt key op request s = .ok (some (.recorded (.granted n))) t →
    ∃ ledger : Ledger, admitted ledger ∧ ledger.lookupGrantReceipt key op request = some (.recorded (.granted n))

/-- For a compatible roster and faithful positive replies, the winning
charged work and the attached session agree on protected authority,
attempt and source. This concerns a historical grant, even after release. -/
public theorem attributed {token : ByteArray} {admitted : Ledger → Prop}
    (rosterRun : run.binding.producer.authority = none)
    (original : run.binding.producer.operation = some token)
    (registered : NamedQueue.registeredOffers reg cfg run s = .ok roster u)
    (compatible : ∀ offer ∈ roster.toList, Compatible run.attempt run.binding.producer.profile
      run.binding.producer.journalSource token offer)
    (faithful : Faithful store (attemptKey run) admitted)
    (ok : RemoteEvaluator.inspect routes (NamedQueue.readAssignment reg cfg store rows) run reconstructionBytes s =
      .ok (some (grant, found, .ok (session, .ok (.sealed marker)))) t) :
    ∃ request work, (grant.authority, grant.operation, request) ∈ roster.toList ∧
      (∃ before after, store.lookupGrantReceipt (attemptKey run) grant.operation request before =
        .ok (some (.recorded (.granted grant.assignment))) after) ∧
      (∃ ledger : Ledger, admitted ledger ∧ ledger.records (attemptKey run, grant.operation) =
        some ⟨request, .granted grant.assignment⟩) ∧
      RemoteEvaluationWork.NamedCapacity.interpret request.descriptor = .ok work ∧
      work.authority = grant.authority ∧ work.requiresAuthority = true ∧
      work.attempt = session.receipt.attempt ∧ work.profile = run.binding.producer.profile ∧
      work.profileBinding.toUTF8 = run.binding.producer.journalSource ∧
      work.operation = token ∧ work.source = session.source := by
  obtain ⟨_, _, _, scan, picked, _, same, source, _⟩ := sealed rosterRun registered ok
  obtain ⟨_, _, split, _, _⟩ := (selectGrant_some ..).mp picked
  obtain ⟨request, offered, before, after, read⟩ :=
    scan.positive (a := grant.authority) (op := grant.operation) (n := grant.assignment) (by rw [split]; simp)
  obtain ⟨ledger, valid, recorded⟩ := faithful _ _ _ _ _ read
  have selected : selectGrant ([(grant.authority, grant.operation, request)].map (readAt (fun _ => ledger) run.attempt)) =
      .ok (some (grant.authority, grant.operation, grant.assignment)) := by
    change selectGrant [(grant.authority, grant.operation, ledger.lookupGrantReceipt (attemptKey run) grant.operation request)] = _
    rw [recorded]; rfl
  obtain ⟨req, work, listed, saved, _, decoded, route, protectedMode, attempt, profile, bytes, op, binding⟩ :=
    selected_work (profile := run.binding.producer.profile) (binding := run.binding.producer.journalSource)
      (token := token) _ (by simpa using compatible _ offered) selected
  obtain rfl : req = request := by simpa using listed
  rw [same, source, ProducerBinding.reportSource, original]
  exact ⟨req, work, offered, ⟨before, after, read⟩, ⟨ledger, valid, saved⟩, decoded, route, protectedMode, attempt, profile, bytes, op, binding⟩

/-- For an assignment-1 grant with a resolved successor attempt,
`RemoteEvaluator.inspectAttempt` routes to the unique matching successor
authority and pulls from its endpoint at the successor attempt and source. -/
public theorem inspectAttempt_routes_successor
    {attemptCb : DurableReceipt → IO (Option Journal.Attempt)}
    {producerSource : DurableReceipt → IO (Option ByteArray)}
    {succAttempt : Journal.Attempt}
    (succGrant : grant.assignment = 1)
    (ok : RemoteEvaluator.inspectAttempt routes assignment attemptCb run reconstructionBytes producerSource s =
      .ok (some (grant, found, .ok (session, .ok (.sealed marker)))) t)
    (pinned : ∀ u v a, assignment run s = .ok (some (grant, found)) u →
      attemptCb run u = .ok a v → a = some succAttempt) :
    ∃ u v w targetSource,
      assignment run s = .ok (some (grant, found)) u ∧
      attemptCb run u = .ok (some succAttempt) v ∧
      producerSource run v = .ok targetSource w ∧
      session.receipt = run ∧
      session.source = targetSource.getD run.binding.producer.reportSource ∧
      Served session routes grant.authority run marker w t reconstructionBytes
        (some succAttempt) targetSource true := by
  unfold RemoteEvaluator.inspectAttempt RemoteEvaluator.inspectAttemptWith at ok
  simp only [Bool.not_true, Bool.false_or] at ok
  obtain ⟨ans, u, hAssign, ok⟩ := EIO.bind_ok ok
  cases ans with | none => cases (EIO.pure_ok ok).1 | some gr =>
    rcases gr with ⟨grGrant, grRows⟩
    peel_eio at ok
    obtain ⟨a, v, hAttempt, targetSource, w, hSource, res, hBase, hEq⟩ := ok; cases hEq
    have ha := pinned u v a hAssign hAttempt; subst ha
    have hAction := EIO.lift_toBaseIO_ok hBase
    rw [succGrant] at hAction
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hAction
    peel_eio at hAction
    obtain ⟨sess, _, hOpen, obs, hRead, hPair⟩ := hAction; cases hPair
    have hs := servedAt (attempt := some succAttempt) (expectedSource := targetSource) (successor := true)
      (.inl rfl) hOpen hRead
    exact ⟨u, v, w, targetSource, hAssign, hAttempt, hSource, hs.1, hs.2.1, hs.2.2⟩

/-- The managed opener mounts registration, lookup and history on one
service. Every history call first reopens that receipt’s queue and only
then reads the selected journal, with the observer for this request. -/
public theorem mounted {jobs remote registry enroll forRun resources holds extra front} {s t : World}
    (opened : openScheduledGatewayFor jobs remote registry enroll forRun resources holds extra s = .ok front t) :
    ∃ (base : DurableService) (route : RemoteEvaluator), ∃ accounts recovery u,
      base.Uses registry ∧ validateScheduledGateway jobs remote s = .ok route u ∧
      let durable := enroll base
      @Hydra.Jobset.Service.trigger front = DurableService.trigger durable (fun _ => pure false) ∧
       @Hydra.Jobset.Service.lookupTrigger front = (fun p n k f => durable.lookupTrigger p n k f) ∧
       front.run = durable.readHistory jobs (fun r => do
         let (queue, observer) ← forRun r
         readScheduledRunAttempt (#[route] ++ extra) remote.reconstructionBytes queue observer accounts recovery none r) := by
  unfold openScheduledGatewayFor at opened
  peel_eio at opened
  obtain ⟨route, u, valid, _, _, _, base, _, openedBase, recovery, _, _, accounts, _, rfl⟩ := opened
  exact ⟨base, route, accounts, recovery, u, DurableService.opened openedBase, valid, rfl, rfl, rfl⟩

open Hydra.Jobset (EvaluationStatus)

variable {gateway : NamedQueue.Gateway} {observer : Option NamedPublication.Observer}
  {accounts : Std.Mutex (Std.HashMap Scope AccountingCache)} {recovery : Recovery}
  {observed : Option RunObservation} {shown : DurableService.Displayed run}

private theorem finalized {status : EvaluationStatus} {accounting pending}
    (ok : finalizePendingBuilds run status accounting observed pending observer s = .ok shown t) :
    shown.val = (displayRun run status shown.val.builds accounting (observed.bind (·.message))).val := by
  unfold finalizePendingBuilds at ok
  obtain ⟨_, _, _, next⟩ := EIO.bind_ok ok
  obtain ⟨_, _, _, done⟩ := EIO.bind_ok next
  cases observer <;> (obtain ⟨_, _, same⟩ := EIO.map_ok_iff.mp done; rw [← same]; rfl)

private theorem finished {grant evaluation marker selected pending}
    (single : run.binding.producer.shards = none)
    (ok : finishRun accounts recovery run grant evaluation marker observed selected pending observer s = .ok shown t) :
    shown.val.evaluation = evaluation ∧ (marker = none → shown.val.status = .pending) := by
  simp only [finishRun, single, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨accounting, _, read, done⟩ := EIO.bind_ok ok
  have eq := finalized (run := run) (status := evaluation) (accounting := accounting)
    (observed := observed) (pending := pending) (observer := observer) done
  rw [eq]; refine ⟨rfl, fun absent => ?_⟩
  subst marker; cases (EIO.pure_ok read).1; rfl

/-- A successful managed read first observes this exact receipt and prepares
its builds. Disposal overrides even a late seal. Only failure of the outer
journal action selects the ledger fallback; a negative reply, absent grant
or open journal is not a license to infer success from a completed child. -/
public theorem observation (single : run.binding.producer.shards = none)
    (ok : readScheduledRunAttempt routes reconstructionBytes gateway observer accounts recovery observed run s =
      .ok shown t) :
    ∃ found a started b pending c abandoned d,
      RemoteEvaluator.inspectAttempt routes gateway.evaluation gateway.evaluationAttempt run reconstructionBytes
        gateway.evaluationSource s = .ok found a ∧
      (liftM IO.monoMsNow : IO Nat) a = .ok started b ∧
      ((classifyScheduled found).2.1.mapM (fun (intent, key) => scheduledBuild gateway observer started intent key
        ((classifyScheduled found).1.map (run, ·))) : IO (Array NamedPublication.Pending)) b = .ok pending c ∧
      gateway.abandonedEvaluation run c = .ok abandoned d ∧
      match abandoned with
      | some status => shown.val.evaluation = status
      | none => match found with
        | some (_, _, .error _) => ∃ settled e, gateway.settledEvaluation run d = .ok settled e ∧
          shown.val.status = .pending ∧ shown.val.evaluation = settled.getD (classifyScheduled found).2.2.1 ∧
          (settled.isSome → shown.val.message = some "Evaluator journal offline; terminal status read from evaluator ledger")
        | _ => shown.val.evaluation = (classifyScheduled found).2.2.1 ∧
          ((classifyScheduled found).2.2.2 = none → shown.val.status = .pending) := by
  simp only [readScheduledRunAttempt, readScheduledRunWith, ↓reduceIte, pure_bind] at ok
  obtain ⟨found, a, inspected, step⟩ := EIO.bind_ok ok
  obtain ⟨started, b, clock, step⟩ := EIO.bind_ok step
  obtain ⟨pending, c, built, step⟩ := EIO.bind_ok step
  obtain ⟨abandoned, d, disposed, done⟩ := EIO.bind_ok step
  refine ⟨found, a, started, b, pending, c, abandoned, d, inspected, clock, built, disposed, ?_⟩
  cases abandoned with
  | some status => rw [finalized (status := status) (accounting := .accounted) (observed := observed)
      (pending := pending) (observer := observer) done]; rfl
  | none =>
    rcases found with _ | ⟨g, rows, result⟩
    · exact finished single done
    cases result with
    | ok => exact finished single done
    | error cause =>
      obtain ⟨settled, e, read, done⟩ := EIO.bind_ok done
      refine ⟨settled, e, read, ?_⟩
      cases settled with
      | some status =>
        rw [finalized (status := status) (accounting := .pending (some "Evaluator journal offline; terminal status read from evaluator ledger"))
          (observed := observed) (pending := pending) (observer := observer) done]
        exact ⟨rfl, rfl, fun _ => rfl⟩
      | none =>
        obtain ⟨ev, agg⟩ := finished single done
        exact ⟨agg rfl, ev, by simp⟩

/-- A substituted typed binding, attempt or force/restart request cannot pass the
managed registration check. The provider still owes the scope/token match. -/
public theorem verified_trigger {lookup raw registered missing invalid changed}
    (ok : run.verifyRegistration lookup missing invalid changed true s = .ok (registered, raw) t) :
    lookup (Lean.toJson run.scope).compress.toUTF8 run.triggerId.toUTF8 s = .ok (some registered) t ∧
    registered.attempt = run.attempt ∧ registered.request = run.request ∧
    Lean.fromJson? raw = .ok run.binding ∧ run.binding.producer.historyEpoch.isSome := by
  open Std.WP in
  apply Triple.of_ok ok; unfold DurableReceipt.verifyRegistration
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> simp_all [Bool.and_eq_true, beq_iff_eq]

/-- A successor may report at a different attempt, never at a different
invocation. Both logical origin and selected output survive the projection. -/
public theorem cited {attempt source item drv outputs}
    (ok : NamedQueue.citedReportAt run grant.authority grant.operation grant.assignment attempt source item =
      .ok (drv, outputs)) :
    item.origin.attempt = run.attempt ∧ attempt.invocation = run.attempt.invocation ∧
    ⟨item.origin.name, item.origin.selection⟩ ∈ run.binding.selections ∧
    ∃ path, (item.origin.selection, path) ∈ outputs := by
  unfold NamedQueue.citedReportAt NamedQueue.checkCitation at ok
  simp only [bind, Except.bind] at ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok <;> try cases ok
  split at ok <;> cases ok
  simp_all [Bool.and_eq_true, beq_iff_eq, Array.any_eq_true, Array.mem_iff_getElem]
  rename_i fields present; obtain ⟨i, hi, value⟩ := present
  exact ⟨by rw [← fields.1.2, ← fields.1.1.2]; exact fields.2,
    _, i, hi, by rw [← value]⟩

private theorem indexOfRank {xs : List Nat} {x : Nat} (s : xs.Pairwise (· ≤ ·)) (hx : x ∈ xs) :
    xs.findIdx? (· == x) = some (xs.filter (· < x)).length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp s
    by_cases eq : a = x
    · subst a
      have rest : xs.filter (· < x) = [] := List.filter_eq_nil_iff.mpr fun y hy => by
        simp [Nat.not_lt.mpr (first y hy)]
      simp [List.findIdx?_cons, rest]
    · have mem := (List.mem_cons.mp hx).resolve_left (Ne.symm eq)
      simp [List.findIdx?_cons, eq, ih tail mem, Nat.lt_of_le_of_ne (first x mem) eq]

/-- On a filtered page the rank of each visible proposal counts only strictly
smaller visible occurrences. In particular, ties do not disclose hidden rows. -/
public theorem rankIndex_eq (xs : Array Nat) {x : Nat} (hx : x ∈ xs) :
    ((NamedCatalog.rankIndex xs).get x).map Fin.val = some (xs.filter (· < x)).size := by
  rw [NamedCatalog.rankIndex, Array.positionsBy_eq, Array.mergeSort_eq_toArray_mergeSort_toList, List.findIdx?_toArray]
  have s := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; exact fun _ _ _ => Nat.le_trans) (by simp; exact Nat.le_total) xs.toList
  simp only [decide_eq_true_eq] at s
  simp only [id_eq]
  rw [indexOfRank s (List.mem_mergeSort.mpr (show x ∈ xs.toList by simpa using hx))]
  simpa only [← Array.toList_filter, Array.length_toList] using
    congrArg (some (α := Nat)) ((List.mergeSort_perm xs.toList (fun a b => decide (a ≤ b))).filter
      (fun n => decide (n < x))).length_eq

/-- The first retained origin determines the comparison. On takeover replace
only the attempt; never search past conflicting evidence for a later match. -/
public theorem registrationAt_eq (retained : Array (SelectedIntent × Key)) (parent : Option Journal.Attempt) (item : SelectedIntent) :
    registrationAt (retained.lookupByKey (·.1.origin) retained.size) parent item =
      retained.find? (fun row => match parent with
        | none => decide (row.1.origin = item.origin)
        | some attempt => row.1.origin.attempt == attempt && row.1.origin.name == item.origin.name &&
          row.1.origin.selection == item.origin.selection) := by
  rw [registrationAt, Array.lookupByKey_eq]
  apply congrArg (fun p => Array.find? p retained)
  funext row; apply Bool.eq_iff_iff.mpr
  rcases row with ⟨⟨⟨_, _, _⟩, _, _⟩, _⟩
  rcases item with ⟨⟨_, _, _⟩, _, _⟩
  cases parent <;> simp [and_assoc, Hydra.Realization.Registration.Origin.mk.injEq]

/-- A finished accounting check can only be reused for the entire same
receipt, grant, source, seal and ordered realization evidence. -/
public theorem accounting_exact (x y : AccountingSnapshot) : x.agrees y ↔ x = y := by
  rcases x with ⟨_, _, ⟨_⟩, _, _⟩; rcases y with ⟨_, _, ⟨_⟩, _, _⟩
  simp [AccountingSnapshot.agrees, and_assoc]

open Grpc.PageWire (ReadMethod)

/-- The first authority-qualified page RPC itself failed in transport.
Not a setup error, a rejected packet, a peer status or a later blob read. -/
public def FirstTransportFailure (endpoint : Grpc.Endpoint) (id : JournalAuthority.Id)
    (attempt : Journal.Attempt) (limit : Nat) (err : IO.Error) (s t : World) : Prop :=
  let method := ReadMethod.page
  let packet := hydra_evaluator_v1.PageRequest.encode
    ⟨toString attempt.invocation, toString attempt.number, toString (0 : Nat), (1 : Nat).toUInt32⟩
  let request := method.wrap id.val packet
  let budget := Grpc.maxPageBytes + method.allowance
  let rpc : Hydra.Transport.Grpc.UnaryEndpoint :=
    ⟨Grpc.PageWire.service, method.qualified, "journal", budget, budget + 65536⟩
  ∃ deadline u dial,
    (liftM endpoint.deadline : IO Nat) s = .ok deadline u ∧
    endpoint.route u = .ok dial u ∧
    rpc.callCheckedBefore dial deadline request endpoint.host Hydra.Transport.Grpc.systemResolve u = .error err t ∧
    Grpc.readUnary endpoint deadline method.qualified request budget u = .ok (.error (.transport err)) t ∧
    Grpc.callRead endpoint deadline method (some id) packet u = .ok (.error (.transport err)) t ∧
    Grpc.readPageAtAuthority endpoint id attempt 0 1 limit s = .ok (.error (.transport err)) t ∧
    (Grpc.readerAtAuthority endpoint id limit).reader.readPage attempt 0 1 s = .error err t

/-- The actual resolver opens the only matching route. Charge selection
precedes this interval; the read and failed transport end in the same world. -/
public def FailedPull (routes : Array RemoteEvaluator) (grant : NamedQueue.EvaluationGrant)
    (run : DurableReceipt) (target : Option Journal.Attempt) (source : Option ByteArray)
    (limit : Nat) (err : IO.Error) (s t : World) : Prop :=
  let resolve := fun route : RemoteEvaluator => IetsDurableEvaluator.observerAt route.authority route.endpoint
    grant.authority target source (grant.assignment > 0) (fun job _ => WorkEvidence.encode job.drvPath job.outputs) limit
  ∃ route id session u,
    routes.filter (fun r => r.authority == grant.authority) = #[route] ∧ validEvaluatorRoute route ∧
    id.val = route.authority ∧
    (DurableEvaluator.Resolver.combine (routes.map resolve)).openAt run source s = .ok session u ∧
    FirstTransportFailure route.endpoint id (target.getD run.attempt) limit err u t

private theorem session_failure {attempt : Journal.Attempt} {run : DurableReceipt} {s t : World} {err : IO.Error}
    {ev : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray}
    (failed : ev.reader.readPage attempt 0 1 s = .error err t) :
    (DurableEvaluator.sessionAt run attempt ev).observe s = .error err t := by
  unfold DurableEvaluator.sessionAt DurableEvaluator.observeAt
  dsimp only [ExceptT.run_bind, ExceptT.run_lift, EvaluationWork.observe, Remote.pollFresh]
  apply EIO.bind_of_error
  apply EIO.map_error_iff.mpr
  rw [ite_eq_right (by decide), bind_assoc, EIO.bind_of_error _ failed]

private theorem journal_failure {attempt : Journal.Attempt} {s t : World} {err : IO.Error}
    {raw : Journal.Reader ByteArray ByteArray ByteArray} (provider : String)
    (failed : raw.readPage attempt 0 1 s = .error err t) :
    (IetsDurableEvaluator.journal provider raw).readPage attempt 0 1 s = .error err t := by
  dsimp only [IetsDurableEvaluator.journal, IetsJournal.reader, IetsJournal.readWith, Remote.PayloadDecoder.reader]
  rw [bind_assoc, EIO.bind_of_error _ failed]

private theorem failed_observation {route : RemoteEvaluator} {run : DurableReceipt}
    {winner target source successor encode limit session} {s u t : World} {err : IO.Error}
    (id : JournalAuthority.Id) (same : id.val = route.authority)
    (connected : (IetsDurableEvaluator.observerAt route.authority route.endpoint winner target source
      successor encode limit).connect run s = .ok session u)
    (failed : FirstTransportFailure route.endpoint id (target.getD run.attempt) limit err u t) :
    session.observe u = .error err t := by
  obtain ⟨provider, _, _, ev, served, attached, _, reader⟩ := observerAt_connected connected
  have valid : JournalAuthority.valid route.authority := same ▸ id.property
  obtain ⟨_, _, _, _, _, _, _, _, _, raw⟩ := failed
  have read : ev.reader.readPage (target.getD run.attempt) 0 1 u = .error err t := by
    rw [reader, protected_reader valid served]; apply journal_failure
    obtain ⟨_, _⟩ := id; dsimp at same; subst_vars
    exact raw
  cases target <;> rw [attached] <;> exact session_failure read

variable {limit : Nat} {err : IO.Error} {a b c : World}
  {target : Option Journal.Attempt} {source : Option ByteArray}

/-- The exact resolver/observation failure suffices to reproduce the
inspection result, using the callback sequence of the mounted queue. -/
public theorem FailedPull.inspected {rows}
    (failure : FailedPull routes grant run target source limit err c t)
    (assigned : gateway.evaluation run s = .ok (some (grant, rows)) a)
    (attempted : gateway.evaluationAttempt run a = .ok target b)
    (selected : gateway.evaluationSource run b = .ok source c) :
    RemoteEvaluator.inspectAttempt routes gateway.evaluation gateway.evaluationAttempt run limit
      gateway.evaluationSource s = .ok (some (grant, rows, .error err)) t := by
  obtain ⟨route, id, session, u, only, _, sameId, opened, failed⟩ := failure
  obtain ⟨selectedRoute, matching, available, connected⟩ := unique_openAt opened
  have selectedMem := (Array.mem_filter.mp (by rw [matching]; simp : selectedRoute ∈ _)).1
  have winner := (observerAt_available_iff selectedRoute.authority selectedRoute.endpoint grant.authority
    target source (grant.assignment > 0) (fun job _ => WorkEvidence.encode job.drvPath job.outputs) run limit).mp available |>.2.1
  have hit : selectedRoute ∈ routes.filter (fun r => r.authority == grant.authority) :=
    Array.mem_filter.mpr ⟨selectedMem, beq_iff_eq.mpr winner.symm⟩
  rw [only] at hit; simp at hit; subst selectedRoute
  have observed := failed_observation (route := route) id sameId connected failed
  unfold RemoteEvaluator.inspectAttempt RemoteEvaluator.inspectAttemptWith
  rw [EIO.bind_of_ok _ assigned]; dsimp only
  rw [EIO.bind_of_ok _ attempted, EIO.bind_of_ok _ selected]
  rw [EIO.bind_eq, EIO.lift_BaseIO_eq, EIO.toBaseIO_eq]
  by_cases ordinary : target.isNone && source.isNone && grant.assignment == 0
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at ordinary
    obtain ⟨⟨rfl, rfl⟩, zero⟩ := ordinary
    rw [zero] at opened ⊢
    erw [EIO.bind_of_ok _ opened, EIO.bind_of_error _ observed]
    exact EIO.pure_eq _ _
  simp only [Bool.not_true, Bool.false_or, ordinary, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ opened, EIO.bind_of_error _ observed]
  exact EIO.pure_eq _ _

/-- A branch witness for one managed read. The ledger and authenticated
report marker are independent evidence, not classifications of HTTP text.
The failed pull and the live seal must concern the same assigned work. -/
public def JournalBranch (live : Bool) (snapshot : AccountingSnapshot)
    (ledger : World → Ledger) (routes : Array RemoteEvaluator) (limit : Nat)
    (gateway : NamedQueue.Gateway) (observer : Option NamedPublication.Observer) (s : World) : Prop :=
  let r := snapshot.receipt
  ∃ grant a target b source c d started e pending f g,
    snapshot.grant = some grant ∧ snapshot.marker.outcome = .succeeded ∧
    gateway.evaluation r s = .ok (some (grant, snapshot.retained)) a ∧
    gateway.evaluationAttempt r a = .ok target b ∧ gateway.evaluationSource r b = .ok source c ∧
    source.getD r.binding.producer.reportSource = snapshot.source ∧
    (liftM IO.monoMsNow : IO Nat) d = .ok started e ∧
    (snapshot.retained.mapM (fun (item, key) => scheduledBuild gateway observer started item key
      (some (r, grant))) : IO (Array NamedPublication.Pending)) e = .ok pending f ∧
    gateway.abandonedEvaluation r f = .ok none g ∧
    (ledger g).latest (attemptKey r) = some grant.operation ∧
    (ledger g).authority (attemptKey r) = .terminal grant.assignment .succeeded ∧
    (∃ request work, (ledger g).records (attemptKey r, grant.operation) = some ⟨request, .granted grant.assignment⟩ ∧
      RemoteEvaluationWork.NamedCapacity.interpret request.descriptor = .ok work ∧ work.requiresAuthority ∧
      work.authority = grant.authority ∧ work.attempt = target.getD r.attempt ∧ work.source = snapshot.source ∧
      work.profile = r.binding.producer.profile ∧ work.profileBinding.toUTF8 = r.binding.producer.journalSource ∧
      work.attempt.invocation = r.attempt.invocation ∧
      ((grant.assignment = 0 ∧ target = none ∧ source = none ∧ r.binding.producer.operation = some work.operation) ∨
       (grant.assignment = 1 ∧ r.attempt.number < work.attempt.number ∧ source = some snapshot.source))) ∧
    if live then ∃ session,
      RemoteEvaluator.inspectAttempt routes gateway.evaluation gateway.evaluationAttempt r limit
        gateway.evaluationSource s = .ok (some (grant, snapshot.retained, .ok (session, .ok (.sealed snapshot.marker)))) d ∧
      session.receipt = r ∧ session.source = snapshot.source ∧
      Served session routes grant.authority r snapshot.marker c d limit target source (grant.assignment > 0)
    else ∃ err status h, FailedPull routes grant r target source limit err c d ∧
      gateway.settledEvaluation r g = .ok (some status) h ∧
      status.status = .succeeded

/-- On the actual read the branch, not the presence or wording of a
message, determines evaluator success and offline aggregate uncertainty. -/
public theorem JournalBranch.status {live snapshot ledger}
    (branch : JournalBranch live snapshot ledger routes reconstructionBytes gateway observer s)
    (single : snapshot.receipt.binding.producer.shards = none)
    {display : DurableService.Displayed snapshot.receipt}
    (ok : readScheduledRunAttempt routes reconstructionBytes gateway observer accounts recovery none
      snapshot.receipt s = .ok display t) :
    display.val.evaluation.status = .succeeded ∧
    (live = false → display.val.status = .pending ∧ display.val.message =
      some "Evaluator journal offline; terminal status read from evaluator ledger") := by
  obtain ⟨grant, _, _, _, _, _, _, _, _, _, _, _, _, success, assigned, attempt, source, _, clock,
    built, disposed, _, _, _, mode⟩ := branch
  obtain ⟨_, _, _, _, _, _, _, _, call, tick, prepared, disposition, classify⟩ := observation single ok
  cases live with
  | true =>
    obtain ⟨_, inspected, _⟩ := mode
    cases inspected.symm.trans call; cases clock.symm.trans tick
    cases built.symm.trans prepared; cases disposed.symm.trans disposition
    simp only [classifyEvaluation, success] at classify
    exact ⟨congrArg EvaluationStatus.status classify.1, by simp⟩
  | false =>
    obtain ⟨_, _, _, failure, read, status⟩ := mode
    have inspected := failure.inspected assigned attempt source
    cases inspected.symm.trans call; cases clock.symm.trans tick
    cases built.symm.trans prepared; cases disposed.symm.trans disposition
    obtain ⟨_, _, settled, agg, ev, message⟩ := classify
    cases read.symm.trans settled
    exact ⟨(congrArg EvaluationStatus.status ev).trans status, fun _ => ⟨agg, message rfl⟩⟩

/-- A local failure is itself an outer error; even the empty roster can
trigger that path. No transport or observation is needed to produce it. -/
public theorem missing_route_error {rows}
    (assigned : gateway.evaluation run s = .ok (some (grant, rows)) a)
    (attempted : gateway.evaluationAttempt run a = .ok target b)
    (selected : gateway.evaluationSource run b = .ok source c) :
    RemoteEvaluator.inspectAttempt #[] gateway.evaluation gateway.evaluationAttempt run limit
      gateway.evaluationSource s = .ok (some (grant, rows,
        .error (IO.userError "The retained evaluator authority is unavailable"))) c := by
  unfold RemoteEvaluator.inspectAttempt RemoteEvaluator.inspectAttemptWith
  rw [EIO.bind_of_ok _ assigned]; dsimp only
  rw [EIO.bind_of_ok _ attempted, EIO.bind_of_ok _ selected]
  have unavailable : (DurableEvaluator.Resolver.combine (Evidence := ByteArray) #[]).openAt run source c =
      .error (IO.userError "The retained evaluator authority is unavailable") c := by
    unfold DurableEvaluator.Resolver.openAt
    rw [ite_eq_right (by intro h; cases h), EIO.bind_throw_eq]
  simp only [Array.map_empty]
  rw [EIO.bind_eq, EIO.lift_BaseIO_eq, EIO.toBaseIO_eq, EIO.bind_of_error _ unavailable]
  exact EIO.pure_eq _ _

/-- In contrast, both a missing and a multiply routed winner are excluded
from the historical outage control, independently of any fallback result. -/
public theorem JournalBranch.unique_route {snapshot ledger}
    (outage : JournalBranch false snapshot ledger routes limit gateway observer s)
    (winner : snapshot.grant = some grant) :
    (routes.filter (fun r => r.authority == grant.authority)).size = 1 := by
  obtain ⟨g, _, _, _, _, _, _, _, _, _, _, _, selected, _, _, _, _, _, _, _, _, _, _, _, mode⟩ := outage
  cases winner.symm.trans selected
  obtain ⟨_, _, _, ⟨route, _, _, _, only, _⟩, _⟩ := mode
  rw [only]; rfl

end Hydra.Web.Jobsets.ScheduledRead
