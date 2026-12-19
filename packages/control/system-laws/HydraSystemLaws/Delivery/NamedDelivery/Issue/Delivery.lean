module

import HydraDeliveryNix.ManagedPublication
public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryFiles.NamedDelivery.Direct.Command
public import HydraDelivery.NamedDelivery.Issue
public import HydraDeliverySQLite.NamedDelivery.Worker
public import HydraSystemLaws.Delivery.NamedReceipt.Receiver
public import HydraSystemLaws.Store.PublicationRefinement.Joint.Retention
public import HydraSystemLaws.Store.NamedReceipt.Guard
public import HydraDeliverySession.Protocol.NamedDelivery
public import HydraDeliveryLaws.Protocol.NamedDelivery
import all HydraDeliveryFiles.NamedDelivery.Acknowledgement
import all HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryApi.NamedDelivery.Core
import all HydraDelivery.NamedDelivery.Direct
import all HydraDeliveryFiles.NamedDelivery.Direct.Command
import all HydraDeliveryFiles.NamedDelivery.Files
import all HydraDelivery.NamedDelivery.Issue
import all HydraDelivery.NamedDelivery
import all HydraStoreApi.NamedReceipt.Report
import all HydraStoreNixLaws.Runtime.NamedReceipt.Handoff
import all HydraStore.NamedReceipt
import Std.Data.TreeMap.Lemmas
public import HydraDeliveryFilesLaws.NamedDelivery.Command
public import HydraDeliverySQLiteLaws.NamedDelivery.Worker
import HydraFoundationProof.WP
import all Init.System.IO

/-! Follow one issued selection through a successful delivery. The reported
closure can be checked against the worker observation at issue time even
when that observation carries a different tag from the original receipt. -/

section

open Hydra.WP Std.WP

local notation "WorldToken" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : WorldToken} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : WorldToken}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : WorldToken}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_eq {ε α : Type} (e : ε) (s : WorldToken) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {b : α} {s t : WorldToken}
    (h : IO.ofExcept x s = .ok b t) : x = .ok b ∧ s = t := by
  cases x with
  | error e =>
    exfalso
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    contradiction
  | ok a =>
    have ⟨h1, h2⟩ : a = b ∧ s = t := by
      apply Triple.of_ok h
      set_option experimental.vcgen true in vcgen
      · rename_i _ heq _ _; cases heq; assumption
      · assumption
    exact ⟨congrArg Except.ok h1, h2⟩

private theorem io_ofExcept_eq {ε α : Type} [ToString ε] (a : α) (s : WorldToken) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · rename_i _ heq; cases heq; rfl
  · rename_i _ heq; cases heq

private theorem finally_ok {α : Type} {x : IO α} {cleanup : IO Unit} {a : α} {s t : WorldToken}
    (ok : tryFinally x cleanup s = .ok a t) : ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := by
  apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen
  subst_vars
  exact ⟨_, by assumption, by assumption⟩

end

namespace Hydra.Controller.NamedDelivery.Issue

open Lean Store.NamedReceipt Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem fields {claim : Claim} {directory ref : String} {json : Json}
    (ok : Receiver.checkReport claim directory json = .ok ref) :
    json.getObjValAs? String "reference" = .ok ref ∧
    ∃ tag, json.getObjValAs? String "tag" = .ok tag ∧
      Handoff.matchesReport claim json ref tag = true := by
  simp only [Receiver.checkReport, Handoff.checkBound, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at ok
  grind

variable {job : List String} {output source : String} {c : Citation}
  {w : Winner} {target : Target} {receipt : Json} {o : Order}

/-- The actual delivery report carries the resolved selected path and
complete held closure. Its decoded reference is the one accepted for
the issued order, including any prior pin. This statement concerns
checked evidence. The receiver must establish its own live observation. -/
public theorem delivered_report {expected : Option String} {call : Call} {publish : Publish}
    {s t : ST.Internal.Void IO.RealWorld} {json : Json}
    (issued : assemble job output c w target source receipt = .ok o)
    (done : deliver o expected call publish s = .ok json t) :
    ∃ held ref tag, decode w.retained source = .ok held ∧ held.root.path = w.path ∧
      (c.path = none ∨ c.path = some held.root.path) ∧
      o.checkReport json = .ok ref ∧ (∀ r, expected = some r → r = ref) ∧
      json.getObjValAs? String "reference" = .ok ref ∧
      json.getObjValAs? String "tag" = .ok tag ∧
      Handoff.matchesReport held json ref tag = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, _, _, cited, checked,
    observed, _, _, path, root, rows⟩ := attributed issued
  obtain ⟨session, a, prepared, rfl, _⟩ := Protocol.NamedDelivery.delivered done
  obtain ⟨rfl, _, claim, pinned, _⟩ := confirmed prepared a
  rw [claim] at checked
  cases checked
  obtain ⟨reference, tag, label, wire⟩ := fields a.valid
  have entries := (Std.TreeMap.Equiv.of_forall_constGet?_eq rows).toList_eq
  refine ⟨held, a.reference, tag, observed, by rw [root, path], by rw [root, path]; exact cited,
    ?_, pinned, reference, label, ?_⟩
  · simpa only [Order.checkReport, claim, bind, Except.bind] using a.valid
  · simpa only [Handoff.matchesReport, report, root, entries] using wire

/-- A pending retry of an issued order commits a report matching the
retained closure. The same report permits a later local skip. Persistence
of the callback's input is an independent filesystem obligation. -/
public theorem reconciled_report {call : Call} {publish : Publish} {commit : Json → IO Unit}
    {s t : ST.Internal.Void IO.RealWorld}
    (issued : assemble job output c w target source receipt = .ok o)
    (done : Command.retry o none call publish commit s = .ok .confirmed t) :
    ∃ held json ref tag u, decode w.retained source = .ok held ∧ held.root.path = w.path ∧
      Handoff.matchesReport held json ref tag = true ∧ commit json u = .ok () t ∧
      ∀ later stage write, Command.retry o (some json) later stage write = pure .skipped := by
  obtain ⟨_, report, u, returned, committed⟩ := Command.retry_pending done
  obtain ⟨held, ref, tag, read, path, _, checked, _, _, _, agrees⟩ := delivered_report issued returned
  exact ⟨held, report, ref, tag, u, read, path, agrees, committed,
    fun later stage write => Command.retry_saved o later stage write checked⟩

/-- Rechecking the first report supplies the pin used in recovery.
Even with different callbacks, both successful reports describe the
same held closure under one reference. The tags can differ. -/
public theorem pinned_retry {call call' : Call} {publish publish' : Publish}
    {s t u v : ST.Internal.Void IO.RealWorld} {first later : Json}
    (issued : assemble job output c w target source receipt = .ok o)
    (start : deliver o none call publish s = .ok first t)
    (retry : deliver o (o.checkReport first).toOption call' publish' u = .ok later v) :
    ∃ held ref a b, decode w.retained source = .ok held ∧
      first.getObjValAs? String "reference" = .ok ref ∧
      later.getObjValAs? String "reference" = .ok ref ∧
      Handoff.matchesReport held first ref a = true ∧
      Handoff.matchesReport held later ref b = true := by
  obtain ⟨held, ref, a, read, _, _, saved, _, before, _, old⟩ := delivered_report issued start
  rw [saved] at retry
  obtain ⟨other, next, b, check, _, _, _, pin, after, _, new⟩ := delivered_report issued retry
  have same := pin ref rfl
  rw [read] at check
  cases check
  subst next
  exact ⟨held, ref, a, b, read, before, after, old, new⟩

/-- The assembly check compares job names, but a substituted name on
both sides produces the same order. Preserve the trusted citation. -/
public theorem substitute_job (replacement : List String)
    (issued : assemble job output c w target source receipt = .ok o) :
    assemble replacement output {c with job := replacement} w target source receipt = .ok o := by
  have h := (attributed issued).1
  simpa only [assemble, h, true_and, eq_self] using issued

open Protocol.NamedDelivery in
/-- The terminal confirmation came from the phase permitted by the
existing pin, or from Probe or Install on an unconfirmed delivery. -/
public theorem confirmed_call {expected : Option String} {call : Call} {publish : Publish}
    {s t : World} {json : Json}
    (done : deliver o expected call publish s = .ok json t) :
    ∃ action nonce echo u, call ⟨o, nonce, action⟩ u = .ok ⟨echo, .confirmed json⟩ t ∧
      ∃ phase, Routed expected phase action := by
  obtain ⟨session, ack, _, rfl, order, pin, history⟩ := delivered done
  have last : ∃ phase u, Exchange phase (session.send call phase) (.confirmed ack) u t := by
    unfold Conversation at history
    split at history
    · exact ⟨.observe, _, history⟩
    · rcases history with direct | ⟨_, v, _, _, installed⟩
      · exact ⟨.probe, _, direct⟩
      · exact ⟨.install, v, installed⟩
  obtain ⟨_, _, step⟩ := last
  obtain ⟨action, nonce, ⟨echo, outcome⟩, u, routed, actual, accepted, _⟩ := send_origin step
  change outcome = .confirmed ack.json at accepted
  subst outcome
  rw [order] at actual
  rw [pin] at routed
  exact ⟨action, nonce, echo, u, exchange_iff.mp actual, _, routed⟩

open Store.PublicationRefinement.Joint in
/-- With the actual worker reader and the locally provisioned receiver, the
issued order follows a successful dispatch and reaches a verified receiving
read. These two reads need not overlap. The citation and the provenance of
the databases and registries are supplied by the caller. -/
public theorem delivered_reads {id : NamedRealizationConsumer.Identity}
    {sqlite database : System.FilePath} {claimant : UInt64}
    {ledger : NamedRealizationConsumer.Ledger id}
    {boundary : Agent.ExecutionAuthority.ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {worker registry : Store.Retention.Registry} {transfer : Transfer}
    {expected : Option String} {call : Call} {publish : Publish}
    {p q a b s t : World} {json : Json}
    (winner : SQLite.Worker.read sqlite database claimant ledger boundary worker
      ⟨c.request, c.generation⟩ source p = .ok w q)
    (issued : assemble job output c w target source receipt = .ok o)
    (opened : Receiver.openCallWith o registry transfer a = .ok call b)
    (done : deliver o expected call publish s = .ok json t) :
    c.job = job ∧ c.output = output ∧
    c.history = id.history ∧ c.scope = id.scope ∧ w.offer ∈ c.offers ∧
    ∃ lineage dispatch identity built u v z,
      ledger.store.authority.lineage = some lineage ∧
      Completion.ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope
        ⟨c.request, c.generation⟩ u = .ok (some dispatch) v ∧
      NamedRetention.selection ledger boundary worker
          ⟨⟨c.request, c.generation⟩, dispatch.operation, ⟨claimant, none, dispatch.descriptor⟩⟩ v =
        .ok (identity, dispatch.assignment, built) z ∧
      dispatch.claimant = claimant ∧ built.outputName = output ∧ built.outputPath = w.path ∧
      o = ⟨target.receiver, target.directory, id.history, id.scope, toString c.request,
        toString c.generation, toString dispatch.operation, toString dispatch.assignment,
        toString claimant, dispatch.descriptor, source, receipt⟩ ∧
      ∃ (current : Store.Retention.Retained) (tag : String) (x : World) (held claim : Claim)
          (result : Confirmed claim) (y : World),
        current.handle.reference = source.toUTF8 ∧
        current.handle.key = NamedRetention.retentionKey id ⟨c.request, c.generation⟩ ∧
        current.observation.roots.map (·.path) = #[w.path] ∧
        VerifiedRead worker tag current x ∧ encode current = .ok w.retained ∧
        decode w.retained source = .ok held ∧ held.root.path = w.path ∧
        o.check = .ok claim ∧ registry.directory.toString = target.directory ∧
        registry.destination = claim.destination ∧ encode result.retained = .ok json ∧
        result.retained.observation.roots = #[held.root] ∧
        (∀ path : String, held.table[path]? = result.retained.observation.table[path]?) ∧
        VerifiedRead registry (Handoff.answer result).tag result.retained y := by
  obtain ⟨lineage, dispatch, identity, built, _, current, _, _, _, _, _, origin, _, success,
    selection, _, seen, _, owner, won, encoded, canonical, key, roots⟩ := SQLite.Worker.read_winner winner
  obtain ⟨_, _, x, first⟩ := Handoff.active_capture seen
  obtain ⟨name, out, history, scope, _, _, member, order, _, _, original, held, _, _, _, _, _, chosen, _, checked,
    observed, _, _, path, root, rows⟩ := attributed issued
  obtain ⟨_, _, _, _, accepted, _⟩ := confirmed_call done
  obtain ⟨_, _, _, claim, selected, dest, dir, result, report, _, _, _, y, cap⟩ :=
    Receiver.openCallWith_confirmed opened accepted
  have eq := Except.ok.inj (selected.symm.trans checked)
  subst claim
  rw [won] at history scope chosen
  refine ⟨name, out, history.symm, scope.symm, member, lineage, dispatch, identity, built, _, _, _,
    origin, success, selection, owner, chosen, by rw [won], ?_, current, _, x,
    held, original, result, y, canonical, key, ?_, retained_read first, encoded, observed,
    by rw [root, path], checked, ?_, dest, report, by rw [root, result.roots],
    fun address => (rows address).symm.trans (result.metadata_eq address), ?_⟩
  · rw [order, won]
  · rw [won]; exact roots
  · rw [dir, order]
  · apply retained_read
    rw [result.roots]
    exact cap

/-- The restarted sender read an order comparing equal to this one and a
specific prior report from the protected state. File provenance is external. -/
public def ReadConfirmation (o : Order) (route : Option Command.DirectRoute)
    (state : System.FilePath) (report : Json)
    (s t : World) : Prop :=
  ∃ prior : Command.Record, Command.readExact state s = .ok prior t ∧
    (prior.order == o) = true ∧ (prior.directRoute? == route) = true ∧ prior.report = some report

/-- Observing after restart uses exactly the previously confirmed reference.
There is no unpinned delivery on this path. -/
public theorem restart_pinned {route : Option Command.DirectRoute} {state : System.FilePath} {call : Call} {publish : Publish}
    {s t : World} {json : Json}
    (ok : Command.run o state true call publish route s = .ok json t) :
    ∃ prior reference a b, ReadConfirmation o route state prior a b ∧
      o.checkReport prior = .ok reference ∧
      deliver o (some reference) call publish b = .ok json t := by
  unfold Command.run at ok
  simp only [↓reduceIte] at ok
  split at ok
  · obtain ⟨present, _, _, ok⟩ := eio_bind_ok ok
    cases present
    · simp only [Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok
      exact (eio_throw_ok bad).elim
    obtain ⟨known, v, recovered, done⟩ := eio_bind_ok ok
    cases known with
    | none =>
      dsimp only at done
      obtain ⟨_, _, bad, _⟩ := eio_bind_ok done
      exact (eio_throw_ok bad).elim
    | some reference =>
      unfold Command.recover at recovered
      obtain ⟨prior, b, read, check⟩ := eio_bind_ok recovered
      dsimp +zetaHave only at check
      split at check
      · rename_i equal
        split at check
        case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok check; exact (eio_throw_ok bad).elim
        rename_i sameRoute
        cases report : prior.report with
        | none => rw [report] at check; cases (eio_pure_ok check).1
        | some json =>
          rw [report] at check
          obtain ⟨ref, _, decoded, returned⟩ := eio_bind_ok check
          obtain ⟨heq, rfl⟩ := eio_pure_ok returned
          cases heq
          obtain ⟨hDec, rfl⟩ := io_ofExcept_ok decoded
          cases valid : o.checkReport json with
          | error => rw [valid] at hDec; cases hDec
          | ok token =>
            rw [valid] at hDec
            cases hDec
            dsimp only at done
            exact ⟨json, _, _, _, ⟨prior, read, equal, sameRoute, report⟩, valid, done⟩
      · obtain ⟨_, _, bad, _⟩ := eio_bind_ok check
        exact (eio_throw_ok bad).elim
  · obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok
    exact (eio_throw_ok bad).elim

open Command in
private theorem withLock_ok {path : System.FilePath} {α : Type} {x : IO α} {a : α} {s t : World}
    (ok : withLock path x s = .ok a t) : ∃ u v, x u = .ok a v := by
  unfold withLock IO.FS.withFile at ok
  obtain ⟨_, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨handle, _, _, ok⟩ := eio_bind_ok ok
  obtain ⟨locked, u, _, ok⟩ := eio_bind_ok ok
  dsimp +zetaHave only at ok
  cases locked
  · simp only [Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨_, _, bad, _⟩ := eio_bind_ok ok
    exact (eio_throw_ok bad).elim
  obtain ⟨v, hx, _⟩ := finally_ok ok
  exact ⟨u, v, hx⟩

open Command in
/-- The companion was compared under the lock or first saved before an
ACK existed. JSON comparison is the command’s actual test. -/
public def Companion (state : System.FilePath) (event : Issuance.Stored) : Prop :=
  (∃ prior : Issuance.Stored, ∃ u v, readExact (publicationPath state) u = .ok prior v ∧
    (toJson prior == toJson event) = true) ∨
  ∃ u v, save (publicationPath state) event u = .ok () v

open Command in
/-- A pending or absent ACK receives its first confirmation. An existing
confirmation pins a reference and the sender leaves that report in place. -/
public def Confirmation (o : Order) (state : System.FilePath) (route : Option DirectRoute)
    (expected : Option String) (first report : Json) (u v w : World) : Prop :=
  (expected = none ∧ first = report ∧ save state (Record.mk o (some report) route) v = .ok () w) ∨
  (∃ reference a, expected = some reference ∧ ReadConfirmation o route state first a u ∧
    o.checkReport first = .ok reference ∧ v = w)

open Command in
private theorem started {state : System.FilePath} {route : Option DirectRoute}
    {event : Option Issuance.Stored} {call : Call} {stage : Publish} {s t : World} {report : Json}
    (done : start o state event route call stage s = .ok report t) :
    (∀ saved, event = some saved → Companion state saved) ∧
    ∃ first expected u v w, deliver o expected call stage u = .ok report v ∧
      Confirmation o state route expected first report u v w := by
  unfold start at done
  obtain ⟨_, w, body⟩ := withLock_ok done
  obtain ⟨existsAck, _, _, rest⟩ := eio_bind_ok body
  obtain ⟨existsEvent, _, _, rest⟩ := eio_bind_ok rest
  have proceed (companion : ∀ saved, event = some saved → Companion state saved)
      (expected : Option String) (u : World)
      (prior : ∀ reference, expected = some reference → ∃ first a,
        ReadConfirmation o route state first a u ∧ o.checkReport first = .ok reference)
      (ok : (do
        let answer ← deliver o expected call stage
        if expected.isNone then save state (Record.mk o (some answer) route)
        return answer : IO Json) u = .ok report w) :
      (∀ saved, event = some saved → Companion state saved) ∧
      ∃ first expected u v w, deliver o expected call stage u = .ok report v ∧
        Confirmation o state route expected first report u v w := by
    obtain ⟨answer, v, sent, finish⟩ := eio_bind_ok ok
    refine ⟨companion, ?_⟩
    cases expected with
    | none =>
      obtain ⟨_, _, written, ret⟩ := eio_bind_ok finish
      obtain ⟨rfl, rfl⟩ := eio_pure_ok ret
      exact ⟨_, _, _, _, _, sent, .inl ⟨rfl, rfl, written⟩⟩
    | some ref =>
      obtain ⟨rfl, rfl⟩ := eio_pure_ok finish
      obtain ⟨first, a, read, checked⟩ := prior ref rfl
      exact ⟨_, _, _, _, _, sent, .inr ⟨_, _, rfl, read, checked, rfl⟩⟩
  have next (companion : ∀ saved, event = some saved → Companion state saved)
      (a : World)
      (ok : (do
        let expected ← if existsAck then recover o state route else do
          save state (Record.mk o none route)
          pure none
        let answer ← deliver o expected call stage
        if expected.isNone then save state (Record.mk o (some answer) route)
        return answer : IO Json) a = .ok report w) :
      (∀ saved, event = some saved → Companion state saved) ∧
      ∃ first expected u v w, deliver o expected call stage u = .ok report v ∧
        Confirmation o state route expected first report u v w := by
    cases existsAck
    · simp only [Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨_, u, _, rest⟩ := eio_bind_ok ok
      obtain ⟨_, v, hnone, rest⟩ := eio_bind_ok rest
      obtain ⟨rfl, rfl⟩ := eio_pure_ok hnone
      exact proceed companion none u (by simp) rest
    obtain ⟨expected, u, read, done⟩ := eio_bind_ok ok
    refine proceed companion expected u ?_ done
    rintro reference rfl
    unfold recover at read
    obtain ⟨prior, b, found, check⟩ := eio_bind_ok read
    dsimp +zetaHave only at check
    split at check
    · rename_i equal
      split at check
      case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok check; exact (eio_throw_ok bad).elim
      rename_i same
      cases report : prior.report with
      | none =>
        rw [report] at check
        obtain ⟨heq, _⟩ := eio_pure_ok check
        cases heq
      | some json =>
        rw [report] at check
        obtain ⟨ref, _, decoded, ret⟩ := eio_bind_ok check
        obtain ⟨heq, rfl⟩ := eio_pure_ok ret
        cases heq
        obtain ⟨hDec, rfl⟩ := io_ofExcept_ok decoded
        cases valid : o.checkReport json with
        | error => rw [valid] at hDec; cases hDec
        | ok token =>
          rw [valid] at hDec
          cases hDec
          exact ⟨_, _, ⟨prior, found, equal, same, report⟩, valid⟩
    · obtain ⟨_, _, bad, _⟩ := eio_bind_ok check
      exact (eio_throw_ok bad).elim
  cases existsEvent
  · cases event with
    | none => exact next (by simp) _ rest
    | some event =>
      cases existsAck
      · obtain ⟨_, _, saved, more⟩ := eio_bind_ok rest
        exact next (by intros _ h; cases h; exact .inr ⟨_, _, saved⟩) _ more
      · obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
  cases event with
  | none => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
  | some event =>
    obtain ⟨prior, _, read, more⟩ := eio_bind_ok rest
    split at more
    · rename_i eq
      exact next (by intros _ h; cases h; exact .inl ⟨_, _, _, read, eq⟩) _ more
    · obtain ⟨_, _, bad, _⟩ := eio_bind_ok more; exact (eio_throw_ok bad).elim

/-- A pinned replay uses the reference checked in the first report. -/
public theorem Confirmation.reference {state route expected first report u v w ref}
    (ack : Confirmation o state route expected first report u v w)
    (stored : o.checkReport first = .ok ref) :
    (expected = none ∧ first = report) ∨ expected = some ref := by
  rcases ack with ⟨fresh, eq, _⟩ | ⟨r, _, pinned, _, valid, _⟩
  · exact .inl ⟨fresh, eq⟩
  rw [stored] at valid
  cases valid
  exact .inr pinned

/-- Recover the first checked reference from the returned confirmation
and the session’s requirement to respect an existing pin. -/
public theorem Confirmation.first_reference {state route expected first report u v w ref}
    (ack : Confirmation o state route expected first report u v w)
    (checked : o.checkReport report = .ok ref) (pinned : ∀ r, expected = some r → r = ref) :
    o.checkReport first = .ok ref := by
  rcases ack with ⟨_, rfl, _⟩ | ⟨r, _, known, _, valid, _⟩
  · exact checked
  exact (pinned r known) ▸ valid

open Command in
/-- Select the exact issuance companion or establish why the command
took the ordinary path. Missing and legacy files confer no authority. -/
public def LoadedIssuance (file : System.FilePath) (event : Option Issuance.Stored) : Prop :=
  let input : System.FilePath := file.toString ++ ".issuance"
  match event with
  | some saved => (∃ a b, readExact input a = .ok saved b) ∧
      saved.registration?.isSome = true ∧ ∃ winner, saved.winner? = some winner
  | none => (∃ a b, regular input a = .ok false b) ∨
      ∃ saved : Issuance.Stored, ∃ a b, readExact input a = .ok saved b ∧
        (saved.winner?.isSome || saved.registration?.isSome) = false

open Command in
/-- A non-observation sender can also complete an ordinary delivery with
no publication event. If it selected one, it read the companion of the
loaded order and checked or installed that event at the ACK path. -/
public theorem sent {file orderFile state : System.FilePath}
    {call : Sender → Call} {stage : Sender → Publish} {s t : World} {report : Json}
    (done : runSender file orderFile state false call stage s = .ok report t) :
    ∃ a b cfg o x y route event first expected u v w,
      sender a b x = .ok (cfg, o) y ∧
      LoadedIssuance b event ∧ (∀ saved, event = some saved → Companion state saved) ∧
      deliver o expected (call cfg) (stage cfg) u = .ok report v ∧
      Confirmation o state route expected first report u v w := by
  unfold runSender at done
  obtain ⟨a, _, _, rest⟩ := eio_bind_ok done
  obtain ⟨b, _, _, rest⟩ := eio_bind_ok rest
  obtain ⟨_, _, _, rest⟩ := eio_bind_ok rest
  dsimp +zetaHave only at rest
  split at rest
  case isFalse => obtain ⟨_, _, error, _⟩ := eio_bind_ok rest; exact (eio_throw_ok error).elim
  obtain ⟨⟨cfg, o⟩, _, picked, rest⟩ := eio_bind_ok rest
  obtain ⟨route, _, _, rest⟩ := eio_bind_ok rest
  simp only [Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨regular, _, existsFile, rest⟩ := eio_bind_ok rest
  have selected : ∃ event i, start o state event route (call cfg) (stage cfg) i = .ok report t ∧
      LoadedIssuance b event := by
    cases regular
    · simp only [Bool.false_eq_true, ↓reduceIte] at rest
      obtain ⟨_, _, hnone, rest⟩ := eio_bind_ok rest
      obtain ⟨rfl, rfl⟩ := eio_pure_ok hnone
      exact ⟨none, _, rest, .inl ⟨_, _, existsFile⟩⟩
    obtain ⟨saved, _, read, more⟩ := eio_bind_ok rest
    split at more
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok more; exact (eio_throw_ok bad).elim
    split at more
    · obtain ⟨_, _, validated, run⟩ := eio_bind_ok more
      obtain ⟨_, _, hev, run⟩ := eio_bind_ok run
      obtain ⟨rfl, rfl⟩ := eio_pure_ok hev
      refine ⟨some saved, _, run, ⟨_, _, read⟩, ?_⟩
      unfold discard at validated
      obtain ⟨_, _, valid, _⟩ := eio_bind_ok validated
      unfold validateEvent at valid
      split at valid
      case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok valid; exact (eio_throw_ok bad).elim
      split at valid
      · exact ⟨by assumption, _, by assumption⟩
      exact (eio_throw_ok valid).elim
    rename_i legacy
    obtain ⟨_, _, hev, more⟩ := eio_bind_ok more
    obtain ⟨rfl, rfl⟩ := eio_pure_ok hev
    exact ⟨none, _, more, .inr ⟨_, _, _, read, Bool.eq_false_iff.mpr legacy⟩⟩
  obtain ⟨event, _, run, input⟩ := selected
  obtain ⟨index, first, expected, u, v, w, delivered, ack⟩ := started run
  exact ⟨_, _, _, _, _, _, route, event, _, _, _, _, _, picked,
    input, index, delivered, ack⟩

/-- Recover a concrete publication entry in the indexed case. The
command supplies the first report from its ACK transition. -/
public theorem LoadedIssuance.entry {file event} (input : LoadedIssuance file event)
    (indexed : event ≠ none) (first : Json) :
    ∃ e : Publication.Entry, event = some ⟨e.issued, some e.winner, e.registration?⟩ ∧
      e.first = first ∧ e.registration?.isSome = true := by
  cases event with
  | none => contradiction
  | some saved =>
    obtain ⟨_, registered, winner, found⟩ := input
    exact ⟨⟨saved.toRecord, winner, first, saved.registration?⟩, by rw [← found], rfl, registered⟩

open Store.Retention Store.PublicationRefinement.Joint in
/-- For the issued claim, replaying the protected confirmation and rechecking
its answer under the local receiver pins the original receiving reference.
Source release inside the guard matches the worker handle and the provisioned
store selector. A positive reply can repeat an earlier release. This does
not grant permission to release. -/
public theorem restart_release {route : Option Command.DirectRoute} {state : System.FilePath} {call : Call} {publish : Publish}
    {claim : Claim} {registry : Registry} {nix : System.FilePath} {client : Store.Nix.Client}
    {s v : World} {json : Json} {missing : IO.Error}
    (issued : assemble job output c w target source receipt = .ok o)
    (selected : o.check = .ok claim)
    (done : (do
      let report ← Command.run o state true call publish route
      let (_, authority) ← openLocal nix client claim.source.directory "local" "/nix/store"
      let result ← Handoff.recheck claim registry report
      registry.withRetained claim.key result.retained do
        unless ← authority.release claim.source do throw missing
      return report : IO Json) s = .ok json v) :
    claim.source.reference = source.toUTF8 ∧
    ∃ prior reference a b t u worker authority held result x y,
      ReadConfirmation o route state prior a b ∧
      o.checkReport prior = .ok reference ∧ o.checkReport json = .ok reference ∧
      deliver o (some reference) call publish b = .ok json t ∧
      openLocal nix client claim.source.directory "local" "/nix/store" t = .ok (worker, authority) u ∧
      authority.Provisioned worker client "/nix/store" "local" ∧
      Handoff.recheck claim registry json u = .ok result x ∧
      (Handoff.answer result).reference = reference.toUTF8 ∧
      decode w.retained source = .ok held ∧ held.root.path = w.path ∧
      result.retained.observation.roots = #[held.root] ∧
      (∀ path : String, held.table[path]? = result.retained.observation.table[path]?) ∧
      VerifiedRead registry (Handoff.answer result).tag result.retained y ∧
      GuardedBy registry claim.key result.retained (RecordedRelease authority claim.source) x v := by
  obtain ⟨report, t, restarted, done⟩ := eio_bind_ok done
  obtain ⟨⟨worker, authority⟩, u, opened, done⟩ := eio_bind_ok done
  obtain ⟨live, x, fresh, done⟩ := eio_bind_ok done
  obtain ⟨_, _, guarded, final⟩ := eio_bind_ok done
  obtain ⟨hJson, hV⟩ := eio_pure_ok final
  subst report
  rw [hV] at guarded
  obtain ⟨prior, reference, a, b, read, before, returned⟩ := restart_pinned restarted
  obtain ⟨_, ref, _, _, _, _, checked, pin, field, _⟩ := delivered_report issued returned
  have same := pin reference rfl
  subst ref
  obtain ⟨saved, result, x, valid, observed, binding, ⟨_, y, capture⟩, guard⟩ :=
    Handoff.recheck_release (claim := claim) (registry := registry) (authority := authority)
      (json := json) (missing := missing) (s := u) (t := v)
      (by rw [EIO.bind_of_ok _ fresh]; exact guarded)
  have savedField : json.getObjValAs? String "reference" = .ok saved.reference := by
    simp only [Handoff.checkSaved, Handoff.checkBound, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at valid
    grind
  have eq := Except.ok.inj (savedField.symm.trans field)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, original, held, _, _, _, _, _, _, _, order,
    decoded, canonical, _, path, root, rows⟩ := attributed issued
  have selectedEq := Except.ok.inj (order.symm.trans selected)
  subst original
  refine ⟨claim.canonical.trans (congrArg String.toUTF8 canonical), prior, reference, a, b,
    t, u, worker, authority, held, result, x, y, read, before, checked, returned, opened,
    openLocal_release opened, observed, ?_, decoded, by rw [root, path],
    by rw [root, result.roots], fun p => (rows p).symm.trans (result.metadata_eq p), ?_, guard⟩
  · rw [binding, ← eq]
    exact saved.canonical
  · apply retained_read
    rw [result.roots]
    exact capture

end Hydra.Controller.NamedDelivery.Issue

namespace Hydra.Controller.NamedDelivery.Direct

open Lean Hydra.WP Std.WP
local notation "World" => ST.Internal.Void IO.RealWorld

/-- Save the complete private direct binding, including the original
registration evidence and worker read, at this order’s companion path. -/
public def Saved (destination : System.FilePath) (request : Request)
    (registration : Json) (winner : Issue.Winner) (order : Order) (u v : World) : Prop :=
  Command.save (destination.toString ++ ".direct")
    (Record.mk request registration winner order) u = .ok () v

/-- The ordered registration and worker calls and the two successful writes
for one first export. Keep the writer and its files protected through use. -/
@[expose] public def Export (destination : System.FilePath) (request : Request) (receipt : Json)
    (readers : Readers) (q : BuildIngress.CheckedExpectation) (offers : Array Issue.Offer)
    (registration : Json) (winner : Issue.Winner) (order : Order) (a : World) : Prop :=
  let id : BuildIngress.Identity :=
    ⟨⟨request.authority, request.history, request.scope⟩, request.token⟩
  let key : Completion.Key := ⟨request.request, request.generation⟩
  let target : Issue.Target := ⟨request.receiver, request.directory⟩
  ∃ b c d e,
    readers.registration request a = .ok (q, offers, registration) b ∧
    readers.worker request b = .ok winner c ∧
    q.identity = id ∧ q.key = key ∧ q.grant.operation = request.operation ∧
    toString q.grant.assignment = request.assignment ∧
    issue q target ⟨id, key, q.build, offers, winner, target, request.source, receipt⟩ = .ok order ∧
    Saved destination request registration winner order c d ∧
    Command.save destination order d = .ok () e

/-- Separate the initial write from a retry against a prior binding. -/
public theorem first_export {destination request receipt readers} {s t : World}
    (issued : run destination request receipt readers s = .ok () t) :
    ∃ a b present, Command.regular (destination.toString ++ ".direct") a = .ok present b ∧
      (present = false → ∃ q offers registration winner order,
        Export destination request receipt readers q offers registration winner order b) := by
  unfold run at issued
  split at issued
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok issued; exact (eio_throw_ok bad).elim
  obtain ⟨_, _, locked⟩ := Issue.withLock_ok issued
  obtain ⟨scheduled, _, _, rest⟩ := eio_bind_ok locked
  dsimp +zetaHave only at rest
  cases scheduled
  case true => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
  obtain ⟨exported, _, _, rest⟩ := eio_bind_ok rest
  obtain ⟨present, _, checked, rest⟩ := eio_bind_ok rest
  refine ⟨_, _, present, checked, ?_⟩
  rintro rfl
  cases exported
  case true => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
  simp only [Bool.false_eq_true, ↓reduceIte] at rest
  obtain ⟨prior?, _, empty, rest⟩ := eio_bind_ok rest
  obtain ⟨rfl, rfl⟩ := eio_pure_ok empty
  obtain ⟨⟨q, offers, registration⟩, _, approved, rest⟩ := eio_bind_ok rest
  dsimp only at rest
  split at rest
  case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
  rename_i allowed
  obtain ⟨winner, _, worker, rest⟩ := eio_bind_ok rest
  obtain ⟨order, _, checked, rest⟩ := eio_bind_ok rest
  obtain ⟨⟨⟩, _, bound, saved⟩ := eio_bind_ok rest
  let id : BuildIngress.Identity :=
    ⟨⟨request.authority, request.history, request.scope⟩, request.token⟩
  let key : Completion.Key := ⟨request.request, request.generation⟩
  let target : Issue.Target := ⟨request.receiver, request.directory⟩
  let selection : Selection := ⟨id, key, q.build, offers, winner, target, request.source, receipt⟩
  change IO.ofExcept (issue q target selection) _ = _ at checked
  obtain ⟨hValid, rfl⟩ := io_ofExcept_ok checked
  cases valid : issue q target selection <;> rw [valid] at hValid <;> cases hValid
  obtain ⟨identity, requestKey, _⟩ := issue_matches valid
  simp only [Bool.and_eq_true] at allowed
  exact ⟨q, offers, registration, winner, _, _, _, _, _, approved, worker, identity, requestKey,
    eq_of_beq allowed.1.2, eq_of_beq allowed.2, valid, bound, saved⟩

/-- Recover the scoped direct citation and frozen offer from the exported order. -/
public theorem Export.assembled {destination request receipt readers q offers registration winner order a}
    (issued : Export destination request receipt readers q offers registration winner order a) :
    q.grant.operation = winner.offer.operation ∧ q.grant.assignment = winner.assignment ∧
    q.build.expectedPath = some q.expectedPath ∧ winner.offer ∈ offers ∧
    winner.path = q.expectedPath ∧ order.receiver = request.receiver ∧
    order.directory = request.directory ∧ order.source = request.source ∧ order.receipt = receipt ∧
    ∃ citation : Issue.Citation,
      citation.job = ["hydra.adhoc.v1", request.authority, request.history, request.scope, request.token] ∧
      citation.derivation = q.build.derivationPath ∧
      Issue.assemble citation.job q.build.outputName citation winner
        ⟨request.receiver, request.directory⟩ request.source receipt = .ok order := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, built, _⟩ := issued
  obtain ⟨_, _, _, _, expected, op, assignment, _⟩ := issue_matches built
  unfold issue at built
  dsimp only at built
  split at built <;> try contradiction
  split at built <;> try contradiction
  split at built <;> try contradiction
  obtain ⟨_, _, _, _, _, _, offer, exported, _, _, _, _, _, _, _, _, _, _, path, _⟩ :=
    Issue.attributed built
  refine ⟨op, assignment, expected, offer, ?_, by rw [exported], by rw [exported],
    by rw [exported], by rw [exported], _, rfl, rfl, built⟩
  change q.build.expectedPath = none ∨ q.build.expectedPath = some winner.path at path
  rw [expected] at path
  exact (Option.some.inj (path.resolve_left (by simp))).symm

end Hydra.Controller.NamedDelivery.Direct

namespace Hydra.Controller.NamedDelivery.Command

open Store Hydra.WP Std.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The local source check and process result for one selected order.
A direct copy runs under the registry lock. A cache publisher holds
only the exact source key after a lock-protected handoff. -/
public def Attempted (config : Sender) (nix : System.FilePath) (client : Nix.Client)
    (order : Order) (exit : PublicationExit)
    (s t : Token) : Prop :=
  ∃ claim name work registry authority current u v,
    order.check = .ok claim ∧
    Agent.LaunchDescriptor.NamedCapacity.interpret order.descriptor = .ok (name, work) ∧
    work.targetStore = some "local" ∧ work.storeDir = some "/nix/store" ∧
    claim.source.directory = config.directory ∧
    order.receiver = config.receiver ∧
    (System.FilePath.mk config.directory).isAbsolute = true ∧
    config.directory.contains '\x00' = false ∧
    Retention.openLocal nix client ⟨config.directory⟩ "local" "/nix/store" s =
      .ok (registry, authority) u ∧
    registry.observeReference order.source.toUTF8 "publish" u = .ok (.retained current) v ∧
    current.handle.reference = order.source.toUTF8 ∧
    current.observation.roots = #[claim.root] ∧
    (∀ path : String, current.observation.table[path]? = claim.table[path]?) ∧
    (∃ y, PublicationRefinement.Joint.VerifiedRead registry "publish" current y) ∧
    ((∃ socket, exit = .direct ∧ config.directSocket? = some socket ∧ config.publisher? = none ∧
      validSocket socket = true ∧ current.handle.key = claim.source.key ∧
      Retention.Guarded registry claim.source.key current
        (Nix.Client.copyTo client nix ⟨client.executable, "unix://" ++ socket⟩ claim.root.path) v t) ∨
    (∃ publisher bin, config.directSocket? = none ∧ config.publisher? = some publisher ∧
    (System.FilePath.mk publisher).isAbsolute = true ∧ publisher.contains '\x00' = false ∧
    nix.parent = some bin ∧ current.handle.key = claim.source.key ∧
    Retention.UsedBy registry claim.source.key current (fun a b => ∃ pushed,
    (IO.Process.output {
      cmd := publisher, args := #["push", claim.root.path]
      env := #[("NIX_REMOTE", some client.store), ("PATH", some bin.toString)] } : IO IO.Process.Output)
        a = .ok pushed b ∧ exit = .cache pushed.exitCode) v t))

variable {config : Sender} {nix nixStore : System.FilePath} {order : Order} {s t : Token}

public theorem publishAttempt_checked {client : Nix.Client} {exit : PublicationExit}
    (ok : publishAttempt config nix client order s = .ok exit t) :
    Attempted config nix client order exit s t := by
  unfold publishAttempt at ok
  obtain ⟨claim, start, localOk, rest⟩ := eio_bind_ok ok
  unfold localClaim at localOk
  obtain ⟨selected, _, decoded, localOk⟩ := eio_bind_ok localOk
  obtain ⟨hDec, rfl⟩ := io_ofExcept_ok decoded
  cases checked : order.check with
  | error => rw [checked] at hDec; cases hDec
  | ok =>
    rw [checked] at hDec
    cases hDec
    obtain ⟨_, _, descriptor, localOk⟩ := eio_bind_ok localOk
    obtain ⟨hDesc, rfl⟩ := io_ofExcept_ok descriptor
    cases interpreted : Agent.LaunchDescriptor.NamedCapacity.interpret order.descriptor <;>
      rw [interpreted] at hDesc <;> cases hDesc
    dsimp only at localOk
    split at localOk
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok localOk; exact (eio_throw_ok bad).elim
    rename_i localStore
    simp only [Bool.and_eq_true, beq_iff_eq] at localStore
    obtain ⟨rfl, rfl⟩ := eio_pure_ok localOk
    dsimp only at rest
    split at rest
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
    rename_i valid
    obtain ⟨⟨registry, authority⟩, u, opened, rest⟩ := eio_bind_ok rest
    obtain ⟨observation, v, observed, rest⟩ := eio_bind_ok rest
    cases observation <;> try exact (eio_throw_ok rest).elim
    rename_i current
    dsimp only at rest
    split at rest
    case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
    rename_i matched
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at valid matched
    obtain ⟨_, _, y, capture⟩ := NamedReceipt.Handoff.active_capture observed
    refine ⟨_, _, _, _, _, _, u, v, checked, interpreted, localStore.1,
      localStore.2, valid.1.2, valid.2, valid.1.1.1, valid.1.1.2, opened, observed,
      matched.1.1, matched.1.2, fun _ => PublicationEvidence.sameMetadata_lookup matched.2,
      ⟨y, PublicationRefinement.Joint.retained_read capture⟩, ?_⟩
    cases socket : config.directSocket? with
    | some path =>
      rw [socket] at rest
      dsimp only at rest
      split at rest
      case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
      rename_i direct
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at direct
      obtain ⟨_, _, guarded, done⟩ := eio_bind_ok rest
      obtain ⟨rfl, rfl⟩ := eio_pure_ok done
      exact .inl ⟨path, rfl, rfl, direct.1, direct.2, Retention.Registry.withRetained_guarded guarded⟩
    | none =>
      rw [socket] at rest
      cases tool : config.publisher? with
      | none => rw [tool] at rest; exact (eio_throw_ok rest).elim
      | some publisher =>
        rw [tool] at rest
        dsimp only at rest
        split at rest
        case isFalse => obtain ⟨_, _, bad, _⟩ := eio_bind_ok rest; exact (eio_throw_ok bad).elim
        rename_i executable
        cases parent : nix.parent with
        | none => rw [parent] at rest; exact (eio_throw_ok rest).elim
        | some bin =>
          rw [parent] at rest
          obtain ⟨pushed, _, guarded, done⟩ := eio_bind_ok rest
          obtain ⟨rfl, rfl⟩ := eio_pure_ok done
          obtain ⟨key, used⟩ := Retention.Registry.withUse_checked guarded
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at executable
          refine .inr ⟨publisher, bin, rfl, rfl, executable.1, executable.2, rfl, key, used.map ?_⟩
          exact fun _ _ act => ⟨pushed, act, rfl⟩

/-- A nonzero child status still records the protected use. It fails
the sender stage even if the child happened to copy every path. -/
public theorem cache_failure {client : Nix.Client} {code : UInt32}
    (ran : publishAttempt config nix client order s = .ok (.cache code) t)
    (failed : code ≠ 0) :
    Attempted config nix client order (.cache code) s t ∧
    publishFrom config nix client order s =
      .error (IO.userError "named delivery cache publication failed") t := by
  refine ⟨publishAttempt_checked ran, ?_⟩
  unfold publishFrom
  rw [EIO.bind_of_ok _ ran]
  simp only [beq_iff_eq, failed, ↓reduceIte]
  exact eio_throw_eq _ t

/-- Successful publication in the production worker's local store. -/
public def Pushed (config : Sender) (nix nixStore : System.FilePath) (order : Order)
    (s t : Token) : Prop :=
  ∃ exit, Attempted config nix ⟨nixStore, "local"⟩ order exit s t ∧
    (exit = .direct ∨ exit = .cache 0)

public theorem publish_checked (ok : publish config nix nixStore order s = .ok () t) :
    Pushed config nix nixStore order s t := by
  unfold publish publishFrom at ok
  obtain ⟨exit, _, ran, done⟩ := eio_bind_ok ok
  cases exit with
  | direct =>
    obtain ⟨_, rfl⟩ := eio_pure_ok done
    exact ⟨_, publishAttempt_checked ran, .inl rfl⟩
  | cache code =>
    dsimp only at done
    split at done
    case isFalse => exact (eio_throw_ok done).elim
    rename_i zero
    obtain ⟨_, rfl⟩ := eio_pure_ok done
    exact ⟨_, publishAttempt_checked ran, .inr (congrArg _ (beq_iff_eq.mp zero))⟩

/-- A cold probe followed by a nonzero cache exit ends the delivery at
the publisher's return state, before the installation branch. -/
public theorem delivery_cache_failure {call : Call} {session : Session}
    {getNix getStore : IO System.FilePath} {u a b : Token} {code : UInt32}
    (ready : prepare order none = .ok session)
    (need : session.send call .probe s = .ok .need u)
    (first : getNix u = .ok nix a) (second : getStore a = .ok nixStore b)
    (ran : publishAttempt config nix ⟨nixStore, "local"⟩ order b = .ok (.cache code) t)
    (failed : code ≠ 0) :
    deliver order none call (fun selected => do
        let nix ← getNix
        let nixStore ← getStore
        publish config nix nixStore selected) s =
      .error (IO.userError "named delivery cache publication failed") t := by
  have shape : session.order = order ∧ session.expected = none := by
    unfold prepare at ready
    split at ready <;> cases ready
    exact ⟨rfl, rfl⟩
  unfold deliver
  rw [ready]
  refine (EIO.bind_of_ok _ (io_ofExcept_eq session s)).trans ?_
  unfold Session.run
  rw [shape.1, shape.2]
  simp only [perform, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  refine (EIO.bind_of_ok _ need).trans ?_
  dsimp only
  simp only [bind_assoc, publish]
  exact (EIO.bind_of_ok _ first).trans <|
    (EIO.bind_of_ok _ second).trans <|
    EIO.bind_of_error _ (cache_failure ran failed).2

open Protocol.NamedDelivery in
/-- With no saved reference, the worker resolves the tool paths and
publishes only on the installation branch of a successful session. -/
public theorem delivered_with_push {call : Call} {json : Lean.Json}
    {getNix getStore : IO System.FilePath}
    (done : deliver order none call (fun selected => do
        let nix ← getNix
        let nixStore ← getStore
        publish config nix nixStore selected) s = .ok json t) :
    ∃ (session : Session) (ack : Ack session),
      prepare order none = .ok session ∧ ack.json = json ∧
      (session.send call .probe s = .ok (.confirmed ack) t ∨
        ∃ u v a b nix nixStore, session.send call .probe s = .ok .need u ∧
          getNix u = .ok nix a ∧ getStore a = .ok nixStore b ∧
          Pushed config nix nixStore order b v ∧
          session.send call .install v = .ok (.confirmed ack) t) := by
  obtain ⟨session, ack, prepared, report, selected, pending, conversation⟩ := delivered done
  simp only [Conversation, selected, pending, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, exchange_iff, terminal] at conversation
  refine ⟨session, ack, prepared, report, ?_⟩
  rcases conversation with hit | ⟨u, v, need, staged, installed⟩
  · exact .inl hit
  · obtain ⟨nix, a, first, rest⟩ := eio_bind_ok staged
    obtain ⟨nixStore, b, second, pushed⟩ := eio_bind_ok rest
    exact .inr ⟨u, v, a, b, nix, nixStore, need, first, second, publish_checked pushed, installed⟩

end Hydra.Controller.NamedDelivery.Command
