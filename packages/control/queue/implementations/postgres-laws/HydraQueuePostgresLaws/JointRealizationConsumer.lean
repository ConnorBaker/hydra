module

public import HydraWorkerSession.Protocol.WorkerControl.Joint
public import HydraFoundationProof.WP
public import HydraQueue.JointRealizationConsumer
public import HydraWorkerServer.Grpc.Joint
public import HydraSessions.JointObservation
import HydraWorkerServerLaws.Grpc
public import HydraWorkerServerLaws.Grpc.Joint
public import HydraQueueLaws.JointRealizationConsumer
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraQueuePostgres.HeldRound
public import HydraQueuePostgres.HeldRound.Cursor
public import HydraQueuePostgres.Cursor
public import HydraQueue.DurableQueue.HeldRound
public import HydraCompletionPostgres.ResourceReserved.HeldPage
public import HydraSqlApi.Identifier
import all HydraCompletionPostgres.ResourceReserved
import all HydraQueuePostgres.HeldRound
import all HydraQueuePostgres.HeldRound.Cursor
public import HydraQueueLaws.DurableQueue.HeldRound
public import HydraQueuePostgresLaws.Cursor
import all HydraQueue.JointRealizationConsumer
import all HydraWorkerServer.Grpc.Joint
import all HydraNixExecution.NixExecutionBoundary.NamedExecution
import all HydraWorkerSession.Protocol.WorkerControl.Joint
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorkerServerLaws.Grpc.Joint
import all HydraQueueLaws.JointRealizationConsumer

/-! Attribute each successful scheduler call to a separate serving invocation.
The caller and handler need not run in the same process. Request and reply
validation alone do not supply that attribution. -/

namespace Hydra.Controller.JointRealizationConsumer.Projection

open Hydra.Protocol Hydra.Protocol.WorkerControl.Joint
open Hydra.Agent.Grpc.Joint (Installed)
open Hydra.Agent.Control (DispatchHandle)
open Hydra.Controller.WorkerDispatch (Grant)
open AuthorityCall (Value initial serviceLts)
open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Scheduler" => Client ByteArray ByteArray
local notation "Proposal" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Question" => Request ByteArray
local notation "Answer" => Reply ByteArray ByteArray
local notation "Action" => Command ByteArray

/-- Pair the caller interval and the exact request with an independently
identified service and handler interval. This is a transport premise. -/
public abbrev Link := World → World → Question → Installed → World → World → Prop

public def Paired (c : Scheduler) (link : Link) : Prop :=
  ∀ g cmd reply s t, c.call g cmd s = .ok (some reply) t →
    ∃ w a b, link s t ⟨c.route, g.handle, cmd⟩ w a b ∧
      w.perform ⟨c.route, g.handle, cmd⟩ a = .ok reply b

/-- One checked exchange. The service can reply only by its actual
interpreter at the paired tokens. The caller checks the full request. -/
public def Exchange (c : Scheduler) (link : Link) (g : Grant) (cmd : Action) (reply : Answer)
    (s t : World) : Prop :=
  let q : Question := ⟨c.route, g.handle, cmd⟩
  c.call g cmd s = .ok (some reply) t ∧
  ∃ w a b, link s t q w a b ∧ ∀ old : Value Question Answer,
    (∃ final, (serviceLts (Request := Question) (Reply := Answer)).MTr
      (initial (fun request answer => w.perform request a = .ok answer b) q old)
      [.com .client .service (.request q : Value Question Answer),
       .com .service .client (.response q reply : Value Question Answer)] final ∧
      (∀ role, final.net role = .nil) ∧ final.store .client () = .response q reply) ∧
    (RequestReply.caller q (JointObservation.Accepts (accepts c.valid c.retained))).MTr
      .ready [.request q, .response (q, reply)] (.accepted (q, reply))

variable {c : Scheduler} {link : Link} {g : Grant} {s t : World} {r successor : ByteArray}

/-- Successful application-level attribution projects both roles. -/
public theorem Paired.exchange (pair : Paired c link) {cmd reply}
    (ok : c.call g cmd s = .ok (some reply) t) : Exchange c link g cmd reply s t := by
  obtain ⟨w, a, b, delivered, served⟩ := pair _ _ _ _ _ ok
  exact ⟨ok, w, a, b, delivered, fun _ =>
    JointObservation.exchange_iff.mpr ⟨rfl, rfl, rfl, served, Client.correlated ok⟩⟩

/-- The service relation used in the projected trace recovers the actual
interpreter invocation, with its own state interval. -/
public theorem Exchange.served {cmd reply}
    (exchange : Exchange c link g cmd reply s t) :
    ∃ w a b, link s t ⟨c.route, g.handle, cmd⟩ w a b ∧
      w.perform ⟨c.route, g.handle, cmd⟩ a = .ok reply b := by
  obtain ⟨_, w, a, b, paired, both⟩ := exchange
  exact ⟨w, a, b, paired, (JointObservation.exchange_iff.mp (both (.request ⟨c.route, g.handle, cmd⟩))).2.2.2.1⟩

/-- A projected read reaches the worker's own committed-history check.
The caller has a separate ledger read. Equal returned bytes alone cannot
identify the histories or establish continuing availability. -/
public theorem Exchange.readback
    (exchange : Exchange c link g .read (.historical r) s t) :
    ∃ w a b d e terminal,
      link s t ⟨c.route, g.handle, .read⟩ w a b ∧ c.route = w.route ∧
      w.verify a = .ok () d ∧ w.session.retained g.handle d = .ok (some terminal) e ∧
      terminal.reference = r ∧ w.session.ledger.read g.handle.key e =
        .ok (.terminal (.succeeded r)) b := by
  obtain ⟨w, a, b, paired, served⟩ := exchange.served
  apply Triple.of_ok served; unfold Installed.perform Hydra.Agent.NixExecutionBoundary.NamedDemand.Session.committed
  vcgen <;> grind

/-- The lookup reconstructs the original handle, including the assignment
returned by this grant receipt. A historical lookup need not be runnable. -/
public def Winner (c : Scheduler) (call : Proposal) (g : Grant) (s t : World) : Prop :=
  ∃ a assignment, c.verify s = .ok () a ∧
    c.authority.lookupGrantReceipt call.key call.operation call.request a =
      .ok (some (.recorded (.granted assignment))) t ∧
    g.handle = ⟨call.key, call.operation, call.request.claimant, assignment, call.request.descriptor⟩

/-- A terminal ledger skips the proposal. Otherwise the
proposal carries exactly the ready reference on the same recovered grant. -/
public def Commit (c : Scheduler) (link : Link) (g : Grant) (r : ByteArray) (s t : World) : Prop :=
  c.authority.read g.handle.key s = .ok (.terminal (.succeeded r)) t ∨
  ∃ a b d e,
    c.authority.read g.handle.key s = .ok .pending a ∧
    c.held g a = .ok true b ∧
    c.authority.dispatch g.handle.key b = .ok (some g.handle.dispatch) d ∧
    Exchange c link g .advance (.ready r) d e ∧
    Exchange c link g (.commit r) (.accepted r) e t

public theorem Paired.commit (pair : Paired c link) (done : c.Committed g r s t) :
    Commit c link g r s t := by
  rcases done with terminal | ⟨a, b, d, e, pending, held, visible, ready, accepted⟩ <;>
    [exact .inl terminal; exact .inr ⟨a, b, d, e, pending, held, visible, pair.exchange ready, pair.exchange accepted⟩]

/-- The final call and the local release observation are distinct. The
saved successor is checked before the worker is asked to settle. -/
public theorem settled {call : Proposal} (pair : Paired c link)
    (ok : c.visit call s = .ok (.settled r successor) t) :
    ∃ g u v a b d e f i j k l released,
      Winner c call g s u ∧ Commit c link g r u v ∧
      c.authority.read g.handle.key v = .ok (.terminal (.succeeded r)) a ∧
      Exchange c link g .read (.historical r) a b ∧
      c.held g b = .ok true d ∧
      Exchange c link g (.retain r) (.retained r successor) d e ∧
      c.save g.handle r successor e = .ok () f ∧ c.saved g.handle r f = .ok (some successor) i ∧
      c.authority.read g.handle.key i = .ok (.terminal (.succeeded r)) j ∧
      Exchange c link g (.settle r) (.settlement r (.settled released)) j k ∧
      c.authority.read g.handle.key k = .ok (.terminal (.succeeded r)) l ∧
      c.held g l = .ok false t := by
  obtain ⟨g, _, _, _, verified, recovered, committed, a, b, d, e, read, history, held, retained,
    f, i, j, k, l, released, save, saved, before, reply, after, absent⟩ := Client.visit_settled ok
  obtain ⟨assignment, lookup, same⟩ := (WorkerDispatch.recover_iff ..).mp recovered
  exact ⟨g, _, _, a, b, d, e, f, i, j, k, l, released, ⟨_, assignment, verified, lookup, same⟩, pair.commit committed,
    read, pair.exchange history, held, pair.exchange retained, save, saved, before, pair.exchange reply, after, absent⟩

/-- Historical success projects a read after either commit prefix. There
is no subsequent retain or settle exchange in this visit. -/
public theorem historical {call : Proposal} (pair : Paired c link)
    (ok : c.visit call s = .ok (.historical r successor) t) :
    ∃ g u v a b d,
      Winner c call g s u ∧ Commit c link g r u v ∧
      c.authority.read g.handle.key v = .ok (.terminal (.succeeded r)) a ∧
      Exchange c link g .read (.historical r) a b ∧ c.held g b = .ok false d ∧
      c.saved g.handle r d = .ok (some successor) t ∧
      c.retained ⟨c.route, g.handle, .retain r⟩ r successor = true := by
  obtain ⟨g, _, _, _, verified, recovered, committed, a, b, d, read, history, _, absent, saved, valid⟩ :=
    Client.visit_historical ok
  obtain ⟨assignment, lookup, same⟩ := (WorkerDispatch.recover_iff ..).mp recovered
  exact ⟨g, _, _, a, b, d, ⟨_, assignment, verified, lookup, same⟩, pair.commit committed, read,
    pair.exchange history, absent, saved, valid⟩

/-- Use the actual serving operation as the private transition, including
its errors. No caller-side reply is needed for this transition. -/
public def serve (w : Installed) (s : World) (q : Question) : Except IO.Error Answer × World :=
  let action := (w.perform q).toBaseIO s
  (action.val, action.state)

/-- A connection may lose an attempted command before or after the hidden
service effect. Both traces project to the same caller labels. -/
public def Cut (w : Installed) (q : Question) (s t : World) : Prop :=
  let events : List (AuthorityCall.Event Question (Except IO.Error Answer)) := [.call q, .cut q]
  (∃ labels, labels.filterMap id = events ∧
    (AuthorityCall.network (serve w) q Eq).MTr (s, .ready) labels (t, .uncertain)) ∧
  (AuthorityCall.caller q (AuthorityCall.Supports (serve w) q)).MTr .ready events .uncertain

public theorem cuts {w : Installed} {q : Question} {reply : Answer}
    (served : w.perform q s = .ok reply t) :
    Cut w q s s ∧ Cut w q s t := by
  have applied : serve w s q = (.ok reply, t) := by simp [serve, EIO.toBaseIO_eq_ok.mpr served]
  obtain ⟨⟨xs, left, before⟩, ⟨ys, right, after⟩⟩ := AuthorityCall.cut_hides_application (advance := Eq) s t _ applied
  exact ⟨⟨⟨xs, left, before⟩, left ▸ AuthorityCall.trace_projection before⟩,
    ⟨⟨ys, right, after⟩, right ▸ AuthorityCall.trace_projection after⟩⟩

/-- The concrete pending prefix ends in an unobserved visit if the
controller has no usable answer to its exact commitment. -/
public theorem visit_missing {call : Proposal} {u a b d e : World}
    (original : Winner c call g s u)
    (first : call.request.expected = none)
    (claimant : call.request.claimant = c.route.claimant)
    (pending : c.authority.read g.handle.key u = .ok .pending a)
    (held : c.held g a = .ok true b)
    (dispatch : c.authority.dispatch g.handle.key b = .ok (some g.handle.dispatch) d)
    (ready : c.call g .advance d = .ok (some (.ready r)) e)
    (missing : c.call g (.commit r) e = .ok none t) :
    c.visit call s = .ok .unobserved t := by
  obtain ⟨_, assignment, _, receipt, same⟩ := original
  have granted := (WorkerDispatch.recover_iff c.authority call g).mpr ⟨assignment, receipt, same⟩
  apply Triple.ok_of; unfold Client.visit Client.advance; vcgen <;> grind

/-- A missing observation alone need not be a transport cut. Supply the
actual accepted worker invocation separately. Its completion may already
be recorded. Both projections give the same caller labels. -/
public theorem hidden_commit {call : Proposal} {u a b d e : World}
    (original : Winner c call g s u)
    (first : call.request.expected = none)
    (claimant : call.request.claimant = c.route.claimant)
    (pending : c.authority.read g.handle.key u = .ok .pending a)
    (held : c.held g a = .ok true b)
    (dispatch : c.authority.dispatch g.handle.key b = .ok (some g.handle.dispatch) d)
    (ready : c.call g .advance d = .ok (some (.ready r)) e)
    (missing : c.call g (.commit r) e = .ok none t)
    (pair : Paired c link)
    (applied : ∃ w x y, link e t ⟨c.route, g.handle, .commit r⟩ w x y ∧
      w.perform ⟨c.route, g.handle, .commit r⟩ x = .ok (.accepted r) y) :
    let q : Question := ⟨c.route, g.handle, .commit r⟩
    c.visit call s = .ok .unobserved t ∧ Exchange c link g .advance (.ready r) d e ∧
    ∃ w x y, link e t q w x y ∧ Cut w q x x ∧ Cut w q x y ∧ c.route = w.route ∧
      ∃ z terminal, w.session.complete g.handle r z = .ok (some terminal) y ∧
        r = terminal.reference := by
  obtain ⟨w, x, y, linked, served⟩ := applied; obtain ⟨before, after⟩ := cuts served
  obtain ⟨same, _, _, _, _, z, _, terminal, _, _, _, _, complete, exact⟩ := Installed.accepted served
  exact ⟨visit_missing original first claimant pending held dispatch ready missing,
    pair.exchange ready, w, x, y, linked, before, after, same, z, terminal, complete, exact⟩

/-- Either kind of successful visit may follow a lost reply. If the
original receipt and terminal decision are still visible, its prefix
has no worker proposal. The next call is a separate read. -/
public theorem recovered {call : Proposal} {u : World} {next : Scheduler} {a d e : World}
    {h : Grant} {actual : ByteArray}
    (first : Winner c call g s u) (second : Winner next call h a d)
    (branch : Commit next link h actual d e)
    (assignment : h.handle.dispatch.assignment = g.handle.dispatch.assignment)
    (recorded : ∃ k, next.authority.read call.key d = .ok (.terminal (.succeeded r)) k) :
    h.handle = g.handle ∧ actual = r ∧
    next.authority.read call.key d = .ok (.terminal (.succeeded r)) e := by
  obtain ⟨_, _, _, _, prior⟩ := first; obtain ⟨_, _, _, _, current⟩ := second
  have same : h.handle = g.handle := by rw [current, prior] at assignment ⊢; simp_all
  obtain ⟨k, recorded⟩ := recorded; have key : h.handle.key = call.key := by rw [current]
  rcases branch with known | ⟨_, _, _, _, pending, _⟩ <;> rw [key, recorded] at *
  · cases known; exact ⟨same, rfl, recorded⟩
  · cases pending

private theorem replay_prefix {call : Proposal} {u : World} {next : Scheduler} {a d e : World}
    {h : Grant} {actual : ByteArray}
    (first : Winner c call g s u) (winner : Winner next call h a d)
    (branch : Commit next link h actual d e)
    (kept : ∀ h d, Winner next call h a d →
      h.handle.dispatch.assignment = g.handle.dispatch.assignment ∧
      ∃ e, next.authority.read call.key d = .ok (.terminal (.succeeded r)) e) :
    h.handle = g.handle ∧ actual = r ∧
    next.authority.read call.key d = .ok (.terminal (.succeeded r)) e ∧ h.handle.key = call.key := by
  obtain ⟨assignment, rec⟩ := kept h d winner
  obtain ⟨same, rfl, known⟩ := recovered first winner branch assignment rec
  obtain ⟨_, _, _, _, current⟩ := winner
  exact ⟨same, rfl, known, by rw [current]⟩

/-- A retry can use a replacement client. Keep the original winning
assignment and exact decision at its first authority read. The later
read begins a new exchange on the same dispatch. -/
public theorem replay {call : Proposal} {u : World} {next : Scheduler} {a b : World} {actual : ByteArray}
    (first : Winner c call g s u) (scope : next.route = c.route)
    (pair : Paired next link)
    (kept : ∀ h d, Winner next call h a d →
      h.handle.dispatch.assignment = g.handle.dispatch.assignment ∧
      ∃ e, next.authority.read call.key d = .ok (.terminal (.succeeded r)) e)
    (ok : next.visit call a = .ok (.historical actual successor) b) :
    actual = r ∧ ∃ h d e f i j,
      Winner next call h a d ∧ h.handle = g.handle ∧
      next.authority.read call.key d = .ok (.terminal (.succeeded r)) e ∧
      next.authority.read call.key e = .ok (.terminal (.succeeded r)) f ∧
      Exchange next link h .read (.historical r) f i ∧
      (⟨next.route, h.handle, .read⟩ : Question) = ⟨c.route, g.handle, .read⟩ ∧
      next.held h i = .ok false j ∧ next.saved h.handle r j = .ok (some successor) b ∧
      next.retained ⟨next.route, h.handle, .retain r⟩ r successor = true := by
  obtain ⟨h, d, e, f, i, j, winner, branch, read, exchange, absent, saved, valid⟩ := historical pair ok
  obtain ⟨same, rfl, known, key⟩ := replay_prefix first winner branch kept
  rw [key] at read
  exact ⟨rfl, h, d, e, f, i, j, winner, same, known, read, exchange, by rw [scope, same], absent, saved, valid⟩

/-- A held retry reaches the same historical read and then conducts
fresh handoff and settlement exchanges. The identity of any earlier
successor requires the registry's persistence independently. -/
public theorem held_replay {call : Proposal} {u : World} {next : Scheduler} {a b : World} {actual : ByteArray}
    (first : Winner c call g s u) (scope : next.route = c.route)
    (pair : Paired next link)
    (kept : ∀ h d, Winner next call h a d →
      h.handle.dispatch.assignment = g.handle.dispatch.assignment ∧
      ∃ e, next.authority.read call.key d = .ok (.terminal (.succeeded r)) e)
    (ok : next.visit call a = .ok (.settled actual successor) b) :
    actual = r ∧ ∃ h d e f i j k l m n o p released,
      Winner next call h a d ∧ h.handle = g.handle ∧
      next.authority.read call.key d = .ok (.terminal (.succeeded r)) e ∧
      next.authority.read call.key e = .ok (.terminal (.succeeded r)) f ∧
      Exchange next link h .read (.historical r) f i ∧
      (⟨next.route, h.handle, .read⟩ : Question) = ⟨c.route, g.handle, .read⟩ ∧
      next.held h i = .ok true j ∧
      Exchange next link h (.retain r) (.retained r successor) j k ∧
      next.save h.handle r successor k = .ok () l ∧ next.saved h.handle r l = .ok (some successor) m ∧
      next.authority.read call.key m = .ok (.terminal (.succeeded r)) n ∧
      Exchange next link h (.settle r) (.settlement r (.settled released)) n o ∧
      next.authority.read call.key o = .ok (.terminal (.succeeded r)) p ∧ next.held h p = .ok false b := by
  obtain ⟨h, d, e, f, i, j, k, l, m, n, o, p, released, winner, branch, read, exchange, held,
    retained, save, saved, before, reply, after, absent⟩ := settled pair ok
  obtain ⟨same, rfl, known, key⟩ := replay_prefix first winner branch kept; rw [key] at read before after
  exact ⟨rfl, h, d, e, f, i, j, k, l, m, n, o, p, released, winner, same, known, read, exchange,
    by rw [scope, same], held, retained, save, saved, before, reply, after, absent⟩

/-- A response citing another logical request cannot complete this session.
Transport freshness on an identical retry is an independent check. -/
public theorem crossed {q other : Question} {reply : Answer} (different : other ≠ q) :
    ¬ (RequestReply.caller q (JointObservation.Accepts (accepts c.valid c.retained))).MTr .ready
      [.request q, .response (other, reply)] (.accepted (other, reply)) :=
  fun trace => different (JointObservation.caller_iff.mp trace).2.1

/-- Reply checks need not determine the winning reference. Two such replies
can each pass, but the same ledger read cannot return both. -/
public theorem distinct_read {other : ByteArray} (different : r ≠ other)
    (claimant : g.handle.dispatch.claimant = c.route.claimant)
    (one : c.valid ⟨c.route, g.handle, .read⟩ r = true)
    (two : c.valid ⟨c.route, g.handle, .read⟩ other = true) (s : World) :
    let q : Question := ⟨c.route, g.handle, .read⟩
    JointObservation.Delivered (accepts c.valid c.retained) q (.historical r) ∧
    JointObservation.Delivered (accepts c.valid c.retained) q (.historical other) ∧
    ¬ ∃ a b, c.authority.read g.handle.key s = .ok (.terminal (.succeeded r)) a ∧
      c.authority.read g.handle.key s = .ok (.terminal (.succeeded other)) b := by
  refine ⟨JointObservation.delivered_iff.mpr (by simp [accepts, claimant, one]),
    JointObservation.delivered_iff.mpr (by simp [accepts, claimant, two]), ?_⟩
  rintro ⟨_, _, read, changed⟩; rw [read] at changed; cases changed; exact different rfl

end Hydra.Controller.JointRealizationConsumer.Projection

namespace Hydra.Controller.DurableQueue.HeldRound.Postgres

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.WP Std.WP

/-- A page has the provider's exact order, comparison inputs, assignments
and continuation, even if its final grant has since settled. -/
public theorem read_ok (tx : Hydra.Sql.Postgres.Transaction) (role : Role) (pin : LedgerLineage)
    (pool : String) (limits : Array Limit) (after : Option HeldPage.Cursor) (batch : Nat)
    {s t rows cursor} (ok : read tx role pin pool limits after batch s = .ok (rows, cursor) t) :
    ∃ originals, HeldPage.read tx pin pool limits role.first role.last after batch .ordinary s =
      .ok (originals, cursor) t ∧ rows = originals.toArray.map (grant role pin) := by
  apply Triple.of_ok ok; unfold read; set_option experimental.vcgen true in vcgen; grind

namespace Cursor

local notation "Tx" => Hydra.Sql.Postgres.Transaction

variable {tx : Tx} {s : Scope} {u v : World}

/-- The returned action compares exactly the read revision and marker. -/
public theorem observed {cursor : WindowCursor} (ok : observe tx s u = .ok cursor v) :
    ∃ sql reply revision, statement s = .ok sql ∧ tx sql true u = .ok reply v ∧
      snapshot s reply = .ok (revision, cursor.after) ∧
      cursor.advance = advance tx s revision cursor.after :=
  PostgresCursor.observed (s := s.cursor) ok

/-- Each returned Boolean requires its corresponding transaction reply. -/
public theorem advanced {revision before next won}
    (ok : advance tx s revision before next u = .ok won v) :
    ∃ sql, update s revision before next = .ok sql ∧
      tx sql false u = .ok (if won then "advanced" else "lost") v :=
  PostgresCursor.advanced (s := s.cursor) ok

/-- A dropped transaction reply is an error, including after commit. -/
public theorem interrupted {revision before next sql err}
    (formed : update s revision before next = .ok sql)
    (failed : tx sql false u = .error err v) :
    advance tx s revision before next u = .error err v :=
  PostgresCursor.interrupted (s := s.cursor) formed failed

section
set_option experimental.vcgen true

/-- The selected page uses the mode-pinned reader and the same bound
on the last returned position. -/
public theorem page_ok {high after batch rows marker}
    (ok : page tx s high after batch u = .ok (rows, marker) v) :
    high ≤ s.role.last ∧ ∃ original cursor,
      HeldPage.read tx s.pin s.pool s.limits s.role.first high after batch s.mode u =
        .ok (original, cursor) v ∧
      rows = original.toArray.map (grant s.role s.pin) ∧
      marker = cursor.map (fun c => token s c.position high) := by
  apply Triple.of_ok ok; unfold page; vcgen
  · grind
  · rename_i hread heq hv; cases heq; cases hv; exact ⟨_, _, hread, rfl, rfl⟩

/-- A nonempty resumed suffix returns directly, without reading a fresh
maximum, including after the previous position ceases to be held. -/
public theorem retained {batch text cursor rows marker}
    (size : 0 < batch ∧ batch ≤ 1024) (saved : decode s text = .ok cursor)
    (suffix : page tx s cursor.window.maximum (some cursor) batch u = .ok (rows, marker) v)
    (present : rows.isEmpty = false) :
    read tx s batch (some text) u = .ok (rows, marker) v := by
  apply Triple.ok_of; unfold read
  simp only [size.1, size.2, decide_true, Bool.true_and, ↓reduceIte]; vcgen <;> grind

/-- A failed suffix cannot initiate a new round. -/
public theorem failed_suffix {batch text cursor err}
    (size : 0 < batch ∧ batch ≤ 1024) (saved : decode s text = .ok cursor)
    (suffix : page tx s cursor.window.maximum (some cursor) batch u = .error err v) :
    read tx s batch (some text) u = .error err v := by
  unfold read; simp only [size.1, size.2, decide_true, Bool.true_and, ↓reduceIte]
  erw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨saved, rfl⟩), EIO.bind_of_error _ suffix]

/-- Reopening retains this observer and the scoped suffix reader. -/
public theorem opened {batch source}
    (ok : openSource tx s batch u = .ok source v) :
    source.observe = observe tx s ∧ source.read = read tx s batch ∧
      ∃ initial, observe tx s u = .ok initial v := by
  apply Triple.of_ok ok; unfold openSource; vcgen
  all_goals subst_vars; first | rfl | exact ⟨_, by assumption⟩

end

/-- A marker-bearing consideration uses the observed predecessor in its
acknowledged comparison. The read and write can be separated by visits
and competing transactions. An empty round does not call the writer. -/
public theorem considered {batch source visit verify once start stop}
    (installed : openSource tx s batch u = .ok source v)
    (ok : run source visit verify once start = .ok () stop) :
    ∃ query reply revision before a rows marker b failed c d,
      statement s = .ok query ∧ tx query true start = .ok reply a ∧
      snapshot s reply = .ok (revision, before) ∧
      read tx s batch before a = .ok (rows, marker) b ∧
      consider visit rows b = .ok failed c ∧ verify c = .ok () d ∧
      match marker with
      | none => d = stop
      | some next => ∃ (sql : String) (won : Bool), update s revision before next = .ok sql ∧
          tx sql false d = .ok (if won then "advanced" else "lost") stop := by
  obtain ⟨observer, reader, _⟩ := opened installed
  obtain ⟨cursor, a, rows, marker, b, failed, c, d, seen, got, joined, checked, _, moved⟩ := run_ok source visit verify once ok
  rw [observer] at seen; rw [reader] at got
  obtain ⟨query, reply, revision, formed, sent, parsed, callback⟩ := observed seen
  refine ⟨query, reply, revision, cursor.after, a, rows, marker, b, failed, c, d, formed, sent, parsed, got, joined, checked, ?_⟩
  cases marker with
  | none => exact moved
  | some next => obtain ⟨won, result⟩ := moved; rw [callback] at result; obtain ⟨sql, h, ack⟩ := advanced result; exact ⟨sql, won, h, ack⟩

end Cursor

end Hydra.Controller.DurableQueue.HeldRound.Postgres
