module

import HydraElasticitySchedulerPostgres.WarmPool.PostgresHost
import HydraElasticityLaws.WarmPool.Host
import HydraElasticitySystemdLaws.WarmPool
import HydraElasticityPostgresLaws.Managed.Intake.Lease
import HydraFoundationProof.WP
import HydraFoundation.Config
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all HydraElasticitySchedulerPostgres.WarmPool.PostgresHost
import all HydraElasticityPostgresLaws.Managed.Intake.Lease
import all HydraElasticityPostgres.Managed.Intake.Lease

namespace Hydra.Controller.SchedulerPostgresHost

open Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Lean (FromJson Json fromJson?)
open Hydra.WP Std.WP

set_option experimental.vcgen true

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β}
    {s t : ST.Internal.Void IO.RealWorld}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

private theorem withdrawn_disabled {id r gate snapshot}
    (gone : snapshot.lookup (.realization r.claimant) = none)
    (changed : snapshot.revision (.realization r.claimant) ≠ 0) :
    routeState id r gate snapshot = .disabled := by
  simp [routeState, gone, changed]

private theorem draining_disabled {id r gate snapshot entry}
    (present : snapshot.lookup (.realization r.claimant) = some entry)
    (draining : entry.draining = true) :
    routeState id r gate snapshot = .disabled := by
  unfold routeState
  split_ifs <;> simp_all

private theorem serving_iff {id r gate snapshot} :
    routeState id r gate snapshot = .serving ↔
      snapshot.identity = id ∧ ∃ entry, snapshot.lookup (.realization r.claimant) = some entry ∧
        entry.draining = false ∧ entry.route = ⟨r.host, r.port⟩ ∧ gate = some entry.worker := by
  cases h : snapshot.lookup (.realization r.claimant) <;> cases gate <;>
    simp [routeState, h] <;> split_ifs <;> simp_all <;> grind

private theorem runBoth_admission_error {admit : IO Unit} {visit : Bool → IO Unit}
    {s u t cause} (failed : admit s = .error cause u) (visited : visit true u = .ok () t) :
    runBoth admit visit s = .error cause t := by
  have h1 : (liftM admit.toBaseIO : IO (Except IO.Error Unit)) s = .ok (.error cause) u := by
    apply Triple.ok_of
    vcgen
    · rename_i h; rw [failed] at h; cases h
    · rename_i h; rw [failed] at h; cases h
    · rename_i h; rw [failed] at h; cases h; rfl
    · rename_i h; rw [failed] at h; cases h; rfl
  have h2 : (liftM (visit true).toBaseIO : IO (Except IO.Error Unit)) u = .ok (.ok ()) t := by
    apply Triple.ok_of
    vcgen
    · rfl
    · rename_i h; rw [visited] at h; exact (EST.Out.ok.inj h).2.symm
    · rename_i h; rw [visited] at h; cases h
    · rename_i h; rw [visited] at h; cases h
  rw [runBoth, EIO.bind_of_ok _ h1]
  dsimp only
  rw [EIO.bind_of_ok _ h2]
  apply Triple.error_of
  vcgen

private theorem hostReply_stopped {o desired actor s t decision effect}
    (run : WarmPool.Host.decide o desired actor s = .ok decision t)
    (reply : hostReply decision = (effect, "stopped")) :
    desired = false ∧ WarmPool.Host.Stopped o actor s t ∧
    effect = if actor.isSome then some false else none := by
  cases decision <;> simp [hostReply] at reply
  · obtain ⟨rfl, rfl, stopped⟩ := WarmPool.Host.absent run
    exact ⟨rfl, stopped, reply.symm⟩
  · obtain ⟨rfl, _, rfl, stopped⟩ := WarmPool.Host.stop run
    exact ⟨rfl, stopped, reply.symm⟩

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem parsed {x : Except String α} {s t : Token} {value : α}
    (ok : IO.ofExcept x s = .ok value t) : x = .ok value ∧ s = t := by
  apply Triple.of_ok ok
  vcgen
  · rename_i a h ha ht; subst ha ht; exact h
  · assumption

open WarmPool.Postgres.Managed.Intake.Lease in
private theorem sameTerm {a b : Term} (ok : (a == b) = true) : a = b := by
  cases a; cases b
  simpa [BEq.beq, instBEqTerm.beq] using ok

private theorem decoded_pair {α β : Type} [FromJson α] [FromJson β]
    {doc : Json} {k1 k2 : String} {v1 : α} {v2 : β}
    (ok : Hydra.Config.decodeObj doc (fun fields =>
      Prod.mk <$> Hydra.Config.field fields k1 <*> Hydra.Config.field fields k2) = .ok (v1, v2)) :
    doc.getObjValAs? α k1 = .ok v1 ∧ doc.getObjValAs? β k2 = .ok v2 := by
  unfold Hydra.Config.decodeObj at ok
  cases doc with
  | null | bool _ | num _ | str _ | arr _ =>
    simp [Json.getObj?, Bind.bind, Except.bind] at ok
  | obj fields =>
    simp only [Json.getObj?, pure, Except.pure, Bind.bind, Except.bind,
      Hydra.Config.Validate.toExceptString,
      Hydra.Config.Validate.toExcept, Hydra.Config.field, Hydra.Config.fieldWith,
      Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.mapErrors,
      Functor.map, Hydra.Config.Validate.map, Seq.seq, Hydra.Config.Validate.seq,
      Hydra.Config.Validate.fail] at ok
    cases h1 : fields[k1]? with
    | none =>
      cases h2 : fields[k2]? with
      | none => simp [h1, h2] at ok
      | some r2 => cases jf2 : fromJson? (α := β) r2 <;> simp [h1, h2, jf2] at ok
    | some r1 =>
      cases h2 : fields[k2]? with
      | none =>
        cases jf1 : fromJson? (α := α) r1 <;> simp [h1, h2, jf1] at ok
      | some r2 =>
        cases jf1 : fromJson? (α := α) r1 with
        | error =>
          cases jf2 : fromJson? (α := β) r2 <;> simp [h1, h2, jf1, jf2] at ok
        | ok a1 =>
          cases jf2 : fromJson? (α := β) r2 with
          | error => simp [h1, h2, jf1, jf2] at ok
          | ok a2 =>
            simp [h1, h2, jf1, jf2] at ok
            obtain ⟨rfl, rfl⟩ := ok
            simp [Json.getObjValAs?, Json.getObjValD, Json.getObjVal?, pure, Except.pure,
              Except.toOption, Option.getD, h1, h2, jf1, jf2]

-- Invert the exact result returned for stdout. The operator owns the
-- mounted files. Neither interrupted command nor negative readback
-- grants permission to restore an ordinary host intent.
open WarmPool WarmPool.Postgres.Managed.Intake in
private theorem handoff_ok {c : HostConfig} {psql expected holder confirm s t result}
    (installed : c.actuator.claimant = c.route.claimant)
    (ok : handoff c psql expected holder confirm s = .ok result t) :
    let tx := (c.postgres.connection psql).transaction
    ∃ h a b d v u prior text p intent q w e,
      Systemd.LockChecked c.actuator s a ∧
      IO.FS.Handle.mk (System.FilePath.mk (c.actuator.journal.toString ++ ".lock")) .append a =
        .ok h b ∧ h.tryLock true b = .ok true d ∧
      Systemd.Comparison c.actuator expected v d u ∧ Systemd.encode v = expected ∧
      v.claimant = c.route.claimant ∧
      c.controllerTerm = some prior ∧ c.intent u = .ok text p ∧
      Json.parse text = .ok intent ∧
      intent.getObjValAs? Lease.Term "fromTerm" = .ok prior ∧
      intent.getObjValAs? String "toHolder" = .ok holder ∧
      (if confirm then p = q else Lease.Handoff tx c.fleet prior holder false p q) ∧
      Lease.Handoff tx c.fleet prior holder true q w ∧
      result = (Lean.toJson (prior.next holder)).compress ∧
      prior.number < (prior.next holder).number ∧
      Systemd.Applied c.actuator {v with owner := v.owner + 1} none w e ∧
      h.unlock e = .ok () t := by
  unfold handoff at ok
  obtain ⟨h, a, b, d, v, u, effect, w, e, checkedFile, file, lock, comparison, callback, applied, unlock⟩ :=
    Systemd.turn_ok ok
  cases mounted : c.controllerTerm with
  | none => rw [mounted] at callback; apply Triple.of_ok callback; vcgen
  | some prior =>
    rw [mounted] at callback
    obtain ⟨text, p, read, rest⟩ := eioBindOk callback
    obtain ⟨intent, i, json, rest⟩ := eioBindOk rest
    obtain ⟨⟨fromTerm, target⟩, j, fieldsOk, rest⟩ := eioBindOk rest
    obtain ⟨decoded, rfl⟩ := parsed json
    obtain ⟨decodedFields, rfl⟩ := parsed fieldsOk
    obtain ⟨predecessor, successor⟩ := decoded_pair decodedFields
    by_cases valid : (fromTerm == prior && target == holder) = true
    · simp only [valid, ↓reduceIte] at rest
      obtain ⟨same, target_eq⟩ := Bool.and_eq_true_iff.mp valid
      obtain rfl := sameTerm same
      obtain rfl := LawfulBEq.eq_of_beq target_eq
      let tx := (c.postgres.connection psql).transaction
      let check : IO (Option Bool × String) := do
        unless ← Lease.confirmed tx c.fleet fromTerm target do
          throw (IO.userError "unconfirmed managed handoff")
        return (none, (Lean.toJson (fromTerm.next target)).compress)
      have ordered : ∃ q, (if confirm then p = q else Lease.Handoff tx c.fleet fromTerm target false p q) ∧
          check q = .ok (effect, result) w := by
        cases confirm
        · obtain ⟨_, q', issued, confirmed⟩ := eioBindOk rest
          obtain ⟨_, q, sent, unit⟩ := eioBindOk issued
          obtain ⟨_, rfl⟩ := eioPureEq unit
          exact ⟨q, (Lease.transferred.mp sent).1, confirmed⟩
        · exact ⟨p, rfl, rest⟩
      obtain ⟨q, issued, confirmed⟩ := ordered
      unfold check at confirmed
      obtain ⟨yes, w, positive, reply⟩ := eioBindOk confirmed
      cases yes
      · apply Triple.of_ok reply; vcgen
      obtain ⟨eqPair, rfl⟩ := eioPureEq reply
      cases eqPair
      exact ⟨h, a, b, d, v, u, fromTerm, text, p, intent, q, w, e, checkedFile, file, lock,
        comparison, comparison.version.1, comparison.version.2.2.trans installed,
        rfl, read, decoded, predecessor, successor, issued, Lease.positive.mp positive, rfl,
        Nat.lt_succ_self _, applied, unlock⟩
    · simp only [valid, Bool.false_eq_true, ↓reduceIte] at rest
      apply Triple.of_ok rest; vcgen

-- The executable composes both provider laws. The ledger's retirement
-- trigger and exclusive custody of this installation remain separate premises.
open WarmPool in
private theorem hostTurn_stopped {c : HostConfig} {psql nixStore expected s t}
    (installed : c.actuator.claimant = c.route.claimant)
    (ok : hostTurn c psql nixStore expected s = .ok "stopped" t) :
    ∃ h a b d v u p owner q directory r effect w e,
      Systemd.LockChecked c.actuator s a ∧
      IO.FS.Handle.mk (System.FilePath.mk (c.actuator.journal.toString ++ ".lock")) .append a =
        .ok h b ∧ h.tryLock true b = .ok true d ∧
      Systemd.Comparison c.actuator expected v d u ∧ Systemd.encode v = expected ∧
      v.claimant = c.route.claimant ∧
      c.desired u = .ok false p ∧
      (match c.controllerTerm with
       | none => Postgres.Managed.Intake.acquire (c.postgres.connection psql).transaction c.fleet p =
          .ok owner q
       | some term => Postgres.Managed.Intake.Lease.Enrollment
          (c.postgres.connection psql).transaction c.fleet term owner p q) ∧
      ExecutorDirectory.Postgres.openWith owner.ordered c.directoryId q = .ok directory r ∧
      Host.Stopped (c.controls psql nixStore owner directory) v.actor r w ∧
      (match v.actor with
        | none => effect = none ∧
            Systemd.Applied c.actuator {v with owner := v.owner + 1} none w e
        | some _ => effect = some false ∧
            Systemd.Stopped c.actuator {v with owner := v.owner + 1} w e) ∧
      h.unlock e = .ok () t := by
  unfold hostTurn at ok
  obtain ⟨h, a, b, d, v, u, effect, w, e, checkedFile, file, lock, comparison, callback, applied, unlock⟩ :=
    Systemd.turn_ok ok
  obtain ⟨desired, p, intent, acquired⟩ := eioBindOk callback
  obtain ⟨owner, q, epoch, registered⟩ := eioBindOk acquired
  obtain ⟨directory, r, opened, decision⟩ := eioBindOk registered
  obtain ⟨outcome, token, run, reply⟩ := eioBindOk decision
  obtain ⟨eqReply, same⟩ := eioPureEq reply
  subst token
  obtain ⟨rfl, stopped, branch⟩ := hostReply_stopped run eqReply
  refine ⟨h, a, b, d, v, u, p, owner, q, directory, r, effect, w, e, checkedFile, file, lock, comparison,
    comparison.version.1, comparison.version.2.2.trans installed, intent, ?_, opened, stopped, ?_, unlock⟩
  · unfold HostConfig.acquire at epoch
    cases assigned : c.controllerTerm <;> rw [assigned] at epoch
    · exact epoch
    · exact Postgres.Managed.Intake.Lease.acquired epoch
  cases live : v.actor with
  | none =>
    have no : effect = none := by simpa [live] using branch
    rw [no, live] at applied
    exact ⟨no, applied⟩
  | some actor =>
    have stop : effect = some false := by simpa [live] using branch
    rw [stop, live] at applied
    exact ⟨stop, applied.stopped (live := actor) rfl⟩


end Hydra.Controller.SchedulerPostgresHost
