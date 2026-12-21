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
import all HydraJobsetApi.Service.Types
import all HydraRegistry.EvaluationWork
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.NamedQueue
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
  | nil => rw [List.mapM_nil, EIO.pure_ok_iff]; exact ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ .nil _, fun | .nil _ => ⟨rfl, rfl⟩⟩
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

private theorem session_pull {marker : Journal.Terminal EvaluationOutcome}
    {ev : DurableEvaluator Event Iets.Job Iets.Diagnostic Iets.Job ByteArray}
    (observed : (DurableEvaluator.session run ev).observe s = .ok (.ok (.sealed marker)) t) :
    Pull ev.reader run.attempt ev.source marker s t := by
  unfold DurableEvaluator.session DurableEvaluator.observe at observed
  obtain ⟨_, _, lifted, last⟩ := ExceptT.bind_ok observed
  obtain ⟨answer, _, pulled, done⟩ := EIO.bind_ok (ExceptT.lift_ok_iff.mp lifted)
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  cases answer with
  | error err => cases err <;> cases (EIO.pure_ok last).1
  | ok p =>
    cases retained : p.terminal <;> simp only [Except.map, retained] at last
    · cases (EIO.pure_ok last).1
    · obtain ⟨hseal, rfl⟩ := EIO.pure_ok last; cases hseal
      let cursor : EvaluationPages.Cursor ByteArray EvaluationOutcome := .initial run.attempt ev.source
      obtain ⟨_, page, call, accepted, rfl⟩ := Remote.Poll.fresh (before := cursor) pulled
      refine ⟨page, call, retained, accepted, ?_, EvaluationPages.exchange_trace cursor 1 (.page page)⟩
      by_cases drained : (cursor.advance page).Drained
      · exact ⟨_, .finish _ _ _ accepted drained, rfl⟩
      · exact ⟨_, .more _ _ _ accepted drained, rfl⟩

variable {session : DurableEvaluator.Session ByteArray} {marker : Journal.Terminal EvaluationOutcome}

private theorem unique {α : Type} {resolve : α → DurableEvaluator.Resolver ByteArray} {xs : Array α}
    (opened : (DurableEvaluator.Resolver.combine (xs.map resolve)).open run s = .ok session t) :
    ∃ x, xs.filter (fun x => (resolve x).available run) = #[x] ∧
      (resolve x).available run ∧ (resolve x).connect run s = .ok session t := by
  unfold DurableEvaluator.Resolver.open DurableEvaluator.Resolver.combine at opened; dsimp only at opened
  split at opened; case isFalse => exact (EIO.throw_bind_ok_absurd opened).elim
  rename_i count; have size := beq_iff_eq.mp count; rw [Array.filter_map, Array.size_map] at size
  obtain ⟨x, one⟩ := Array.size_eq_one_iff.mp size; rw [Array.filter_map, one] at opened
  obtain ⟨_, _, call, done⟩ := EIO.bind_ok opened
  split at done
  · obtain ⟨⟨_⟩, rfl⟩ := EIO.pure_ok done; simp only [Function.comp_def] at one
    rw [show #[x].map resolve = #[resolve x] by simp] at call
    exact ⟨x, one, (Array.mem_filter.mp (show x ∈ xs.filter (fun x => (resolve x).available run) by rw [one]; simp)).2, call⟩
  · exact (EIO.throw_bind_ok_absurd done).elim

/-- The connection starts in the report callback’s final state. The pull
uses the selected endpoint and retains the original attempt and source. -/
public def Served (session : DurableEvaluator.Session ByteArray) (routes : Array RemoteEvaluator) (authority : String)
    (run : DurableReceipt) (marker : Journal.Terminal EvaluationOutcome) (s t : Token)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) : Prop :=
  ∃ route, routes.filter (fun r => r.authority == authority) = #[route] ∧
    ∃ id : JournalAuthority.Id, id.val = authority ∧
    ∃ encode u, (IetsDurableEvaluator.observer route.authority route.endpoint authority encode
      reconstructionBytes).connect run s = .ok session u ∧
      session.observe u = .ok (.ok (.sealed marker)) t ∧
      ∃ provider, Pull (IetsDurableEvaluator.journal provider
      (Grpc.readerAtAuthority route.endpoint id reconstructionBytes).reader) run.attempt
      run.binding.producer.reportSource marker u t

private theorem served {winner encode}
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid winner)
    (opened : (DurableEvaluator.Resolver.combine (routes.map fun route =>
      IetsDurableEvaluator.observer route.authority route.endpoint winner encode reconstructionBytes)).open run s =
        .ok session u)
    (observed : session.observe u = .ok (.ok (.sealed marker)) t) :
    session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes winner run marker s t reconstructionBytes := by
  obtain ⟨route, one, available, call⟩ := unique opened
  obtain ⟨shards, rfl, allowed, op⟩ :=
    (IetsDurableEvaluator.observer_available route.authority route.endpoint winner encode run reconstructionBytes).mp available
  have valid : JournalAuthority.valid route.authority := by
    rcases eligible with openRoster | valid <;> [simpa [openRoster] using allowed; exact valid]
  obtain ⟨provider, _, _, _, served, rfl, src, reader⟩ := IetsDurableEvaluator.observer_connected call
  have marker := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  unfold EvaluationAdmission.endpointFor at served
  simp only [marker, ite_true, JournalAuthority.parse, valid, dite_true,
    EIO.bind_ok_iff, IO.ofExcept_ok_iff, EIO.pure_ok_iff] at served
  obtain ⟨_, _, ⟨⟨_⟩, rfl⟩, rfl, rfl⟩ := served
  have pull := session_pull observed; rw [src, reader] at pull
  refine ⟨rfl, src, route, ?_, ⟨_, valid⟩, rfl, encode, _, call, observed, provider, pull⟩
  convert one using 2; funext r; apply Bool.eq_iff_iff.mpr
  simp only [IetsDurableEvaluator.observer_available, shards, op, beq_iff_eq]; grind

variable {grant : NamedQueue.EvaluationGrant} {found : Rows}

local notation "Assignment" => DurableReceipt → IO (Option (NamedQueue.EvaluationGrant × Rows))
variable {assignment : Assignment}

/-- Even an open or failed journal observation retains exactly the
grant and ordered rows supplied by the assignment callback. -/
public theorem assigned {result : EvaluationRead}
    (ok : RemoteEvaluator.inspect routes assignment run reconstructionBytes s = .ok (some (grant, found, result)) t) :
    ∃ u, assignment run s = .ok (some (grant, found)) u := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok; unfold RemoteEvaluator.inspect
  set_option experimental.vcgen true in vcgen <;> subst_vars <;>
    first | cases ‹none = some _› | (cases ‹some _ = some (grant, found, result)›; exact ⟨_, ‹_›⟩)

/-- A sealed observation connects the original receipt and report source
to the sole matching route starting at the assignment callback's return. -/
public theorem assigned_seal
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid grant.authority)
    (ok : RemoteEvaluator.inspect routes assignment run reconstructionBytes s =
      .ok (some (grant, found, .ok (session, .ok (.sealed marker)))) t) :
    ∃ u, assignment run s = .ok (some (grant, found)) u ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes grant.authority run marker u t reconstructionBytes := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok; unfold RemoteEvaluator.inspect
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · cases ‹some _ = some (grant, found, _)›; exact ⟨_, ‹_›, served eligible ‹_› ‹_›⟩
  all_goals first | cases ‹none = some _› | cases ‹some _ = some (grant, found, _)›

open NamedEvaluationMaterialization.Checkpoint (Grant)
open Lean (toJson Json fromJson?)

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Lookup" => ByteArray → ByteArray → IO (Option Raw)
variable {Trigger : Type}
local notation "Inspect" => Trigger → IO (Option (Grant × Option (SelectedIntent × RemoteEvaluationWork.GrantCall)))

private def registration (lookup : Lookup) (trigger : String → ByteArray → Raw → Trigger) (receipt : DurableReceipt) :
    IO (Trigger × Json) := do
  let scope := (toJson receipt.scope).compress; let token := receipt.triggerId.toUTF8
  let some run ← lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let raw ← IO.ofExcept (Json.parse text); let binding : LaunchBinding ← IO.ofExcept (fromJson? raw)
  unless run.attempt == receipt.attempt && run.request == receipt.request &&
      binding == receipt.binding && binding.producer.historyEpoch.isSome do
    throw (IO.userError "changed scheduled registration")
  return (trigger scope token run, raw)

/-- The single-child callback, parameterized by the original registration
lookup and the inspection of its protected histories. The installed
adapter must supply these operations, including the full raw binding. -/
public def firstAssignment (lookup : Lookup) (trigger : String → ByteArray → Raw → Trigger)
    (inspect : Inspect) (receipt : DurableReceipt) :
    IO (Option (NamedQueue.EvaluationGrant × Array (RealizationHandoff.SelectedIntent × Key))) := do
  let (trigger, _) ← registration lookup trigger receipt
  let some (g, child) ← inspect trigger | return none
  let grant : NamedQueue.EvaluationGrant := ⟨g.authority, g.call.operation, g.assignment⟩
  let some (intent, call) := child | return some (grant, #[])
  let (drv, outputs) ← IO.ofExcept (NamedQueue.citedReport receipt grant.authority grant.operation grant.assignment intent)
  return some (grant, #[({intent with evidence := WorkEvidence.encode drv outputs}, call.key)])

/-- A sealed observation of a roster run or protected fixed journal follows the lookup sequence,
then calls the report reader for that grant and pulls from its sole route. -/
public theorem protected_sealed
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
    rcases List.mem_cons.mp member with head | tail
    · cases head; exact ⟨_, .head _, _, _, call⟩
    · obtain ⟨request, inside, seen⟩ := ih tail; exact ⟨request, .tail _ inside, seen⟩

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
    change selectGrant [(grant.authority, grant.operation, ledger.lookupGrantReceipt (attemptKey run)
      grant.operation request)] = _; rw [recorded]; rfl
  obtain ⟨req, work, listed, saved, _, decoded, route, protectedMode, attempt, profile, bytes, op, binding⟩ :=
    selected_work (profile := run.binding.producer.profile) (binding := run.binding.producer.journalSource)
      (token := token) _ (by simpa using compatible _ offered) selected
  obtain rfl : req = request := by simpa using listed
  rw [same, source, ProducerBinding.reportSource, original]
  exact ⟨req, work, offered, ⟨before, after, read⟩, ⟨ledger, valid, saved⟩,
    decoded, route, protectedMode, attempt, profile, bytes, op, binding⟩

end Hydra.Web.Jobsets.ScheduledRead
