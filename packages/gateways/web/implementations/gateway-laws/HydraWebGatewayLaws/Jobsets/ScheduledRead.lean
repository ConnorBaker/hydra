module

public import HydraRegistryLaws.Execution.RealizationRegistration
public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraWeb.Jobsets.Remote
public import HydraEvaluationLaws.Remote.Poll
public import HydraFoundationProof.WP
public import HydraWebGatewayLaws.Jobsets.Remote
import HydraWebLocalLaws.Jobsets.Inventory
import all HydraAdmission.EvaluationEnrollment.Selection
import all HydraAdmission.RemoteEvaluationWork
import all HydraEvaluationApi.JournalAuthority
import all HydraEvaluationApi.Remote
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraJobsetApi.Service.Types
import all HydraRegistry.EvaluationWork
import all HydraWeb.Jobsets.Durable
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.Verdict
import all HydraWeb.Jobsets.NamedQueue
import all HydraWeb.Jobsets.DurableEvaluator
import all HydraWeb.Jobsets.EvaluationAdmission

/-! Trace a scheduled seal from the original grant requests to the protected
journal reader. Registry and ledger truth are separate from the order of
the gateway calls. A marker can precede complete report accounting. -/

namespace Hydra.Web.Jobsets.ScheduledRead

open Hydra.Controller Hydra.Completion Hydra.Evaluator
open Hydra.Protocol
open EvaluationEnrollment
open RealizationHandoff (SelectedIntent)
open Hydra.WP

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
  | nil =>
    rw [List.mapM_nil, EIO.pure_ok_iff]
    exact ⟨fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ .nil _, fun | .nil _ => ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨a, op, request⟩ := x
    rw [List.mapM_cons]
    simp only [ask, EIO.bind_ok_iff, EIO.pure_ok_iff]
    constructor
    · rintro ⟨_, _, ⟨_, _, read, rfl, rfl⟩, _, _, tail, rfl, rfl⟩
      exact .cons read (ih.mp tail)
    · intro h
      cases h with
      | cons read tail => exact ⟨_, _, ⟨_, _, read, rfl, rfl⟩, _, _, ih.mpr tail, rfl, rfl⟩

public abbrev attemptKey (run : DurableReceipt) : Key :=
  ⟨run.attempt.invocation, run.attempt.number⟩

/-- A successful winner lookup is exactly a complete ordered scan followed
by selection. In particular a provider exception cannot be a missing row. -/
public theorem winner_iff {result : Option SelectedGrant}
    (registered : NamedQueue.registeredOffers reg cfg run s = .ok roster u) :
    NamedQueue.winner reg cfg store run s = .ok result t ↔
      ∃ answers, Scan store (attemptKey run) roster.toList u answers t ∧
        selectGrant answers = .ok result := by
  unfold NamedQueue.winner
  rw [EIO.bind_of_ok _ registered]
  change (roster.mapM (ask store (attemptKey run)) >>= fun answers =>
    IO.ofExcept (selectGrant answers.toList)) u = _ ↔ _
  rw [Array.mapM_eq_mapM_toList, ← bind_pure_comp, bind_assoc]
  simp only [pure_bind, EIO.bind_ok_iff, IO.ofExcept_ok_iff, scan_iff]
  exact ⟨fun ⟨a, _, hs, hp, rfl⟩ => ⟨a, hs, hp⟩, fun ⟨a, hs, hp⟩ => ⟨a, t, hs, hp, rfl⟩⟩

private theorem option_bind_none_iff {α γ : Type} {x : IO (Option α)}
    {f : Option α → IO (Option γ)} (hnone : f none = pure none)
    (hsome : ∀ a u, f (some a) u = .ok none t → False) :
    (x >>= f) s = .ok none t ↔ x s = .ok none t := by
  rw [EIO.bind_ok_iff]
  constructor
  · rintro ⟨_ | a, _, hx, tail⟩
    · rw [hnone] at tail; cases (EIO.pure_ok tail).2; exact hx
    · exact (hsome a _ tail).elim
  · intro h; exact ⟨none, t, h, hnone ▸ EIO.pure_eq _ _⟩

/-- On an unassigned scan no report lookup or observer is needed. The
answer uses the scan's final state even if a missed grant appeared meanwhile. -/
public theorem waiting_iff
    (registered : NamedQueue.registeredOffers reg cfg run s = .ok roster u) :
    RemoteEvaluator.inspect routes (NamedQueue.readAssignment reg cfg store rows) run reconstructionBytes s =
      .ok none t ↔
    ∃ answers, Scan store (attemptKey run) roster.toList u answers t ∧ Unassigned answers := by
  unfold RemoteEvaluator.inspect
  rw [option_bind_none_iff]
  · unfold NamedQueue.readAssignment
    rw [option_bind_none_iff, winner_iff registered]
    · simp [selectGrant_none]
    · rfl
    · intro _ _ h; obtain ⟨_, _, _, done⟩ := EIO.bind_ok h; cases (EIO.pure_ok done).1
  · rfl
  · intro _ _ h; obtain ⟨_, _, _, done⟩ := EIO.bind_ok h; cases (EIO.pure_ok done).1

local notation "Event" => Iets.Report × String
local notation "Reader" => Journal.Reader ByteArray Event EvaluationOutcome

open EvaluationPages (Payload endpointLts endpoints)

/-- The actual pull, validated page and the two endpoint messages for that page.
Seeing a seal does not imply the entire prefix was drained. -/
public def Pull (reader : Reader) (attempt : Journal.Attempt) (source : ByteArray)
    (marker : Journal.Terminal EvaluationOutcome) (s t : Token) : Prop :=
  ∃ page, reader.readPage attempt 0 1 s = .ok (.page page) t ∧
    page.terminal = some marker ∧
    let cursor := EvaluationPages.Cursor.initial attempt source
    EvaluationPages.Accepts cursor 1 page ∧
    (∃ next, ∃ reply : EvaluationPages.Message Event (.awaiting cursor 1) next,
      reply.response = some (.page page)) ∧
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
  obtain ⟨result, _, lifted, last⟩ := Hydra.WP.ExceptT.bind_ok observed
  obtain ⟨answer, _, pulled, done⟩ := EIO.bind_ok (Hydra.WP.ExceptT.lift_ok_iff.mp lifted)
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
  cases answer with
  | error err => cases err <;> cases (EIO.pure_ok last).1
  | ok p =>
    cases retained : p.terminal <;> simp only [Except.map, retained] at last
    · cases (EIO.pure_ok last).1
    · obtain ⟨hseal, rfl⟩ := EIO.pure_ok last
      cases hseal
      let cursor : EvaluationPages.Cursor ByteArray EvaluationOutcome := .initial run.attempt ev.source
      obtain ⟨_, page, call, accepted, rfl⟩ := Remote.Poll.fresh (before := cursor) pulled
      refine ⟨page, call, retained, accepted, ?_, EvaluationPages.exchange_trace cursor 1 (.page page)⟩
      by_cases drained : (cursor.advance page).Drained
      · exact ⟨_, .finish _ _ _ accepted drained, rfl⟩
      · exact ⟨_, .more _ _ _ accepted drained, rfl⟩

variable {session : DurableEvaluator.Session ByteArray}
  {marker : Journal.Terminal EvaluationOutcome}

private theorem unique {α : Type} {resolve : α → DurableEvaluator.Resolver ByteArray}
    {xs : Array α}
    (opened : (DurableEvaluator.Resolver.combine (xs.map resolve)).open run s = .ok session t) :
    ∃ x, xs.filter (fun x => (resolve x).available run) = #[x] ∧
      (resolve x).available run ∧ (resolve x).connect run s = .ok session t := by
  unfold DurableEvaluator.Resolver.open DurableEvaluator.Resolver.combine at opened
  dsimp only at opened
  split at opened
  case isFalse => exact (EIO.throw_bind_ok_absurd opened).elim
  rename_i count
  have size := beq_iff_eq.mp count
  rw [Array.filter_map, Array.size_map] at size
  obtain ⟨x, one⟩ := Array.size_eq_one_iff.mp size
  rw [Array.filter_map, one] at opened
  obtain ⟨_, _, call, done⟩ := EIO.bind_ok opened
  split at done
  · obtain ⟨⟨_⟩, rfl⟩ := EIO.pure_ok done
    simp only [Function.comp_def] at one
    rw [show #[x].map resolve = #[resolve x] by simp] at call
    have member : x ∈ xs.filter (fun x => (resolve x).available run) := by rw [one]; simp
    exact ⟨x, one, (Array.mem_filter.mp member).2, call⟩
  · exact (EIO.throw_bind_ok_absurd done).elim

/-- The connection starts in the report callback’s final state. The pull
uses the selected endpoint and retains the original attempt and source. -/
public def Served (session : DurableEvaluator.Session ByteArray) (routes : Array RemoteEvaluator) (authority : String) (run : DurableReceipt)
    (marker : Journal.Terminal EvaluationOutcome) (s t : Token)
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
    (IetsDurableEvaluator.observer_available route.authority route.endpoint winner encode run
      reconstructionBytes).mp available
  have valid : JournalAuthority.valid route.authority := by
    rcases eligible with openRoster | valid <;> [simpa [openRoster] using allowed; exact valid]
  obtain ⟨provider, route', v, ev, served, rfl, src, reader⟩ := IetsDurableEvaluator.observer_connected call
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

/-- At this invocation, replacing the assignment reader preserves the
whole inspection when both readers give the same answer (or error) and
the same state to the continuation. No equality at other inputs is needed. -/
public theorem inspect_substitution {other : Assignment}
    (same : assignment run s = other run s) :
    RemoteEvaluator.inspect routes assignment run reconstructionBytes s =
      RemoteEvaluator.inspect routes other run reconstructionBytes s := by
  unfold RemoteEvaluator.inspect
  cases h : assignment run s with
  | ok a u => rw [Hydra.WP.EIO.bind_of_ok _ h, Hydra.WP.EIO.bind_of_ok _ (same ▸ h)]
  | error e u => rw [Hydra.WP.EIO.bind_of_error _ h, Hydra.WP.EIO.bind_of_error _ (same ▸ h)]

/-- Even an open or failed journal observation retains exactly the
grant and ordered rows supplied by the assignment callback. -/
public theorem assigned {result : EvaluationRead}
    (ok : RemoteEvaluator.inspect routes assignment run reconstructionBytes s =
      .ok (some (grant, found, result)) t) :
    ∃ u, assignment run s = .ok (some (grant, found)) u := by
  unfold RemoteEvaluator.inspect at ok
  obtain ⟨_ | ⟨g, selected⟩, _, choice, seen⟩ := EIO.bind_ok ok
  · cases (EIO.pure_ok seen).1
  obtain ⟨_, _, _, done⟩ := EIO.bind_ok seen
  cases (EIO.pure_ok done).1
  exact ⟨_, choice⟩

/-- A sealed observation connects the original receipt and report source
to the sole matching route starting at the assignment callback's return. -/
public theorem assigned_seal
    (eligible : run.binding.producer.authority = none ∨ JournalAuthority.valid grant.authority)
    (ok : RemoteEvaluator.inspect routes assignment run reconstructionBytes s =
      .ok (some (grant, found, .ok (session, .ok (.sealed marker)))) t) :
    ∃ u, assignment run s = .ok (some (grant, found)) u ∧
      session.receipt = run ∧ session.source = run.binding.producer.reportSource ∧
      Served session routes grant.authority run marker u t reconstructionBytes := by
  unfold RemoteEvaluator.inspect at ok
  obtain ⟨_ | ⟨g, selected⟩, u, choice, seen⟩ := EIO.bind_ok ok
  · cases (EIO.pure_ok seen).1
  obtain ⟨_, _, observed, done⟩ := EIO.bind_ok seen
  obtain ⟨hres, rfl⟩ := EIO.pure_ok done
  cases hres
  obtain ⟨_, _, opened, rest⟩ := EIO.bind_ok (EIO.lift_toBaseIO_ok observed)
  obtain ⟨_, _, checked, done⟩ := EIO.bind_ok rest
  obtain ⟨hres, rfl⟩ := EIO.pure_ok done
  cases hres
  exact ⟨u, choice, served eligible opened checked⟩

open NamedEvaluationMaterialization.Checkpoint (Grant)
open Lean (toJson Json fromJson?)

local notation "Raw" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Lookup" => ByteArray → ByteArray → IO (Option Raw)
variable {Trigger : Type}
local notation "Inspect" => Trigger →
  IO (Option (Grant × Option (SelectedIntent × RemoteEvaluationWork.GrantCall)))

private def registration (lookup : Lookup) (trigger : String → ByteArray → Raw → Trigger) (receipt : DurableReceipt) : IO (Trigger × Json) := do
  let scope := (toJson receipt.scope).compress
  let token := receipt.triggerId.toUTF8
  let some run ← lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let raw ← IO.ofExcept (Json.parse text)
  let binding : LaunchBinding ← IO.ofExcept (fromJson? raw)
  unless run.attempt == receipt.attempt && run.request == receipt.request &&
      binding == receipt.binding && binding.producer.historyEpoch.isSome do
    throw (IO.userError "changed scheduled registration")
  return (trigger scope token run, raw)

/-- The single-child callback, parameterized by the original registration
lookup and the inspection of its protected histories. The installed
adapter must supply these operations, including the full raw binding. -/
public def firstAssignment (lookup : Lookup) (trigger : String → ByteArray → Raw → Trigger)
    (inspect : Inspect)
    (receipt : DurableReceipt) :
    IO (Option (NamedQueue.EvaluationGrant × Array (RealizationHandoff.SelectedIntent × Key))) := do
  let (trigger, _) ← registration lookup trigger receipt
  let some (g, child) ← inspect trigger | return none
  let grant : NamedQueue.EvaluationGrant := ⟨g.authority, g.call.operation, g.assignment⟩
  let some (intent, call) := child | return some (grant, #[])
  let (drv, outputs) ← IO.ofExcept (NamedQueue.citedReport receipt grant.authority
    grant.operation grant.assignment intent)
  return some (grant, #[({intent with evidence := WorkEvidence.encode drv outputs}, call.key)])

/-- A visible child requires the original trigger lookup, inspection and
successful citation check. Preserve the full intent before replacing its
evidence with the display fields. No producer seal is required. -/
public theorem first_child {lookup : Lookup} {trigger : String → ByteArray → Raw → Trigger}
    {inspect : Inspect} {result : EvaluationRead}
    {row : SelectedIntent × Key} {index : Nat}
    (installed : assignment run = firstAssignment lookup trigger inspect run)
    (ok : RemoteEvaluator.inspect routes assignment run reconstructionBytes s =
      .ok (some (grant, found, result)) t)
    (selected : found[index]? = some row) :
    let scope := (toJson run.scope).compress
    let token := run.triggerId.toUTF8
    ∃ raw u text, ∃ binding : LaunchBinding, ∃ producer intent call v drv outputs,
      lookup scope.toUTF8 token s = .ok (some raw) u ∧
      String.fromUTF8? raw.binding = some text ∧
      (Json.parse text >>= fromJson?) = .ok binding ∧
      (raw.attempt == run.attempt && raw.request == run.request &&
        binding == run.binding && binding.producer.historyEpoch.isSome) = true ∧
      inspect (trigger scope token raw) u = .ok (some (producer, some (intent, call))) v ∧
      assignment run s = .ok (some (grant, found)) v ∧
      grant = ⟨producer.authority, producer.call.operation, producer.assignment⟩ ∧
      NamedQueue.citedReport run grant.authority grant.operation grant.assignment intent =
        .ok (drv, outputs) ∧
      row = ({intent with evidence := WorkEvidence.encode drv outputs}, call.key) ∧
      index = 0 ∧ found = #[row] := by
  obtain ⟨v, choice⟩ := assigned ok; have original := choice
  rw [installed] at choice; unfold firstAssignment at choice
  obtain ⟨_, _, start, rest⟩ := EIO.bind_ok choice
  unfold registration at start
  obtain ⟨_ | raw, u, hit, reg⟩ := EIO.bind_ok start
  · exact (EIO.throw_ok_absurd reg).elim
  cases txt : String.fromUTF8? raw.binding <;> simp only [txt] at reg
  case none => exact (EIO.throw_ok_absurd reg).elim
  simp only [EIO.bind_ok_iff, IO.ofExcept_ok_iff] at reg
  obtain ⟨_, _, ⟨json, rfl⟩, binding, _, ⟨decode, rfl⟩, checked⟩ := reg
  split at checked
  case isFalse => exact (EIO.throw_bind_ok_absurd checked).elim
  rename_i guard
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok checked
  obtain ⟨_ | ⟨producer, child⟩, _, inspected, rest⟩ := EIO.bind_ok rest
  · cases (EIO.pure_ok rest).1
  rcases child with _ | ⟨intent, call⟩
  · cases (EIO.pure_ok rest).1; simp at selected
  simp only [EIO.bind_ok_iff, IO.ofExcept_ok_iff, EIO.pure_ok_iff] at rest
  obtain ⟨⟨drv, outputs⟩, _, ⟨citation, rfl⟩, ⟨_⟩, rfl⟩ := rest
  cases index with
  | zero =>
    simp at selected; subst row
    exact ⟨raw, _, _, binding, producer, intent, call, _, drv, outputs, hit, txt,
      by rw [json]; exact decode, guard, inspected, original, rfl, citation, rfl, rfl, rfl⟩
  | succ => simp at selected

/-- Even the same child call and displayed row cannot stand in for the
original citation when replaying a registration. -/
public theorem crossed_citation
    (registry : Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray)
    (upper : Nat) (intent : SelectedIntent) (call : RemoteEvaluationWork.GrantCall)
    (other : ByteArray) (drv : String) (outputs : Array (String × Option String))
    (saved : registry.bindings intent.origin = some ⟨intent.ordinal, intent.evidence, call.key⟩)
    (changed : intent.evidence ≠ other) :
    let crossed := {intent with evidence := other}
    let display := fun item : SelectedIntent => ({item with evidence := WorkEvidence.encode drv outputs}, call.key)
    display intent = display crossed ∧
      registry.ensure upper intent = (.registered call.key, registry) ∧
      registry.ensure upper crossed = (.conflict, registry) :=
  ⟨rfl, registry.ensure_replay _ _ _ saved, registry.ensure_conflict _ _ _ saved (fun h => changed h.2)⟩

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
  unfold NamedQueue.readAssignment at choice
  obtain ⟨_ | ⟨a, op, n⟩, _, picked, read⟩ := EIO.bind_ok choice
  · cases (EIO.pure_ok read).1
  obtain ⟨_, _, reports, done⟩ := EIO.bind_ok read
  obtain ⟨⟨_⟩, rfl⟩ := EIO.pure_ok done
  obtain ⟨answers, scanned, selection⟩ := (winner_iff registered).mp picked
  exact ⟨answers, _, _, scanned, selection, reports, pulled⟩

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
  ∀ op request n s t, store.lookupGrantReceipt key op request s =
      .ok (some (.recorded (.granted n))) t →
    ∃ ledger : Ledger, admitted ledger ∧
      ledger.lookupGrantReceipt key op request = some (.recorded (.granted n))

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
  obtain ⟨answers, _, _, scan, picked, _, same, source, _⟩ := sealed rosterRun registered ok
  obtain ⟨l, r, split, _, _⟩ := (selectGrant_some ..).mp picked
  obtain ⟨request, offered, before, after, read⟩ :=
    scan.positive (a := grant.authority) (op := grant.operation) (n := grant.assignment)
      (by rw [split]; simp)
  obtain ⟨ledger, valid, recorded⟩ := faithful _ _ _ _ _ read
  have selected : selectGrant ([(grant.authority, grant.operation, request)].map
      (readAt (fun _ => ledger) run.attempt)) =
      .ok (some (grant.authority, grant.operation, grant.assignment)) := by
    change selectGrant [(grant.authority, grant.operation, ledger.lookupGrantReceipt (attemptKey run)
      grant.operation request)] = _
    rw [recorded]; rfl
  obtain ⟨req, work, listed, saved, _, decoded, route, protectedMode, attempt, profile, bytes, op, binding⟩ :=
    selected_work (profile := run.binding.producer.profile) (binding := run.binding.producer.journalSource)
      (token := token) _ (by simpa using compatible _ offered) selected
  obtain rfl : req = request := by simpa using listed
  rw [same, source, ProducerBinding.reportSource, original]
  exact ⟨req, work, offered, ⟨before, after, read⟩, ⟨ledger, valid, saved⟩,
    decoded, route, protectedMode, attempt, profile, bytes, op, binding⟩

/-- Without a positive worker observation, a successful decision covers one
selected output after successful evaluation and accounting. It supplies no realized
path or retention evidence. Duplicating it cannot cover another selection. -/
public theorem repeated_selection (q : NamedResult.Query) (other : Hydra.Jobset.Selection)
    (different : other ≠ q.selection) :
    let row := q.build none
    let status := fun targets builds => (verdict targets ⟨.succeeded, none⟩ builds .accounted).1
    status #[q.selection] #[row] = .succeeded ∧ row.outputPath = none ∧ row.publication = none ∧
      status #[q.selection, other] #[row, row] = .pending := by
  intro row status
  have two : ¬ exactSelections #[q.selection, other] #[row, row] = true := by
    rw [exactSelections_iff]; intro aligned
    have member : other ∈ [q.selection, q.selection] :=
      aligned.symm.subset (show other ∈ #[q.selection, other].toList by simp)
    simp [different] at member
  have one : exactSelections #[q.selection] #[row] = true := (exactSelections_iff _ _).mpr (List.Perm.refl _)
  have success : row.status = .succeeded := rfl
  refine ⟨by simp [status, verdict, one, success], rfl, rfl, ?_⟩
  simp [status, verdict, two]; intro _ x hx; rcases x with _ | _ | _ <;> [simp [success]; simp [success]; omega]

end Hydra.Web.Jobsets.ScheduledRead
