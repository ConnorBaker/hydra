module

public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraEvaluationLaws.Remote.Poll
public import HydraWebGatewayLaws.Jobsets.Remote
import HydraWebGatewayLaws.Jobsets.IOBridge
import HydraWebLocalLaws.Jobsets
import all HydraAdmission.EvaluationEnrollment.Selection
import all HydraAdmission.RemoteEvaluationWork
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraJobsetApi.Service.Types.Core
import all HydraRegistry.EvaluationWork
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.NamedQueue.Core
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
public inductive Scan (store : ReservedStore) (key : Key) :
    List GrantOffer → Token → List GrantRead → Token → Prop where
  | nil (s) : Scan store key [] s [] s
  | cons {a op request answer xs ys s u t}
      (read : store.lookupGrantReceipt key op request s = .ok answer u)
      (tail : Scan store key xs u ys t) :
      Scan store key ((a, op, request) :: xs) s ((a, op, answer) :: ys) t

variable {store : ReservedStore} {key : Key} {s t u : Token}
  {run : DurableReceipt} {cfg : NamedQueue.Config} {reg : Registry}
  {roster : Array GrantOffer} {routes : Array RemoteEvaluator} {reconstructionBytes : Nat}
  {rows : DurableReceipt → String → UInt64 → Nat → IO Rows}

private def ask (store : ReservedStore) (key : Key) (offer : GrantOffer) : IO GrantRead := do
  return (offer.1, offer.2.1, ← store.lookupGrantReceipt key offer.2.1 offer.2.2)

private theorem scan_iff {xs : List GrantOffer} {ys : List GrantRead} :
    xs.mapM (ask store key) s = .ok ys t ↔ Scan store key xs s ys t := by
  induction xs generalizing s ys with
  | nil => simp [List.mapM_nil, EIO.pure_ok_iff]; exact ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ .nil _, fun | .nil _ => ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨a, op, request⟩ := x; rw [List.mapM_cons]; simp only [ask, EIO.bind_ok_iff, EIO.pure_ok_iff]
    exact ⟨by rintro ⟨_, _, ⟨_, _, read, rfl, rfl⟩, _, _, tail, rfl, rfl⟩; exact .cons read (ih.mp tail),
      fun | .cons read tail => ⟨_, _, ⟨_, _, read, rfl, rfl⟩, _, _, ih.mpr tail, rfl, rfl⟩⟩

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
  simp only [pure_bind, EIO.bind_ok_iff, IO.ofExcept_ok_iff, scan_iff]
  exact ⟨fun ⟨a, _, hs, hp, rfl⟩ => ⟨a, hs, hp⟩, fun ⟨a, hs, hp⟩ => ⟨a, t, hs, hp, rfl⟩⟩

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
  obtain ⟨provider, _, _, _, served, hSess, src, reader⟩ := observerAt_connected call
  have markerPrefix := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  unfold EvaluationAdmission.endpointFor at served
  simp only [markerPrefix, ite_true, JournalAuthority.parse, valid, dite_true,
    EIO.bind_ok_iff, IO.ofExcept_ok_iff, EIO.pure_ok_iff] at served
  obtain ⟨_, _, ⟨⟨_⟩, rfl⟩, rfl, _⟩ := served
  have pull : Pull (IetsDurableEvaluator.journal provider
      (Grpc.readerAtAuthority route.endpoint ⟨route.authority, valid⟩ reconstructionBytes).reader)
      (attempt.getD run.attempt) (expectedSource.getD run.binding.producer.reportSource) marker u t := by
    cases attempt with
    | none =>
      subst hSess; have p := session_pull observed; rw [src, reader] at p
      simpa only [Option.getD_none, RemoteEvaluationWork.Endpoint.grpcProtected,
        RemoteEvaluationWork.Endpoint.reader, RemoteEvaluationWork.Protected.grpc,
        EvaluationAdmission.claimant] using p
    | some target =>
      subst hSess; have p := sessionAt_pull observed; rw [src, reader] at p
      simpa only [Option.getD_some, RemoteEvaluationWork.Endpoint.grpcProtected,
        RemoteEvaluationWork.Endpoint.reader, RemoteEvaluationWork.Protected.grpc,
        EvaluationAdmission.claimant] using p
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
  induction scan with
  | nil => cases member
  | cons call _ ih =>
    exact (List.mem_cons.mp member).elim (fun h => by cases h; exact ⟨_, .head _, _, _, call⟩)
      (fun tail => let ⟨r, inside, seen⟩ := ih tail; ⟨r, .tail _ inside, seen⟩)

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
    dsimp only at ok; obtain ⟨a, v, hAttempt, ok⟩ := EIO.bind_ok ok
    obtain ⟨targetSource, w, hSource, ok⟩ := EIO.bind_ok ok; obtain ⟨res, z, hBase, ok⟩ := EIO.bind_ok ok
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok ok; cases hEq; have ha := pinned u v a hAssign hAttempt; subst ha
    have hAction := EIO.lift_toBaseIO_ok hBase
    rw [succGrant] at hAction; simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hAction
    obtain ⟨sess, x, hOpen, hObs⟩ := EIO.bind_ok hAction; obtain ⟨obs, y, hRead, hRet⟩ := EIO.bind_ok hObs
    obtain ⟨hPair, rfl⟩ := EIO.pure_ok hRet; cases hPair
    have hs := servedAt (attempt := some succAttempt) (expectedSource := targetSource) (successor := true)
      (.inl rfl) hOpen hRead
    exact ⟨u, v, w, targetSource, hAssign, hAttempt, hSource, hs.1, hs.2.1, hs.2.2⟩

end Hydra.Web.Jobsets.ScheduledRead
