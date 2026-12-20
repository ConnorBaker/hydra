module

public import HydraDeliveryPostgres.NamedDelivery.Journal
public import HydraDeliveryFiles.NamedDelivery.Command
import all HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryPostgres.NamedDelivery.Journal.Read
import all HydraDeliveryPostgres.NamedDelivery.Journal.Read
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraFoundationProof.WP
import all HydraDeliveryPostgres.NamedDelivery.Journal
public import HydraDeliveryFilesLaws.NamedDelivery.Command
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Observation

namespace Hydra.Controller.NamedDelivery.Postgres

open Lean Sql Hydra.Controller.NamedDelivery.Publication

namespace Journal

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres
open Hydra.WP Std.WP

/-- Recovery uses the actual scheduled producer and the linked child's
initial assignment. Its scope contains exactly the resulting query and
the artifact decoded from that same terminal result. -/
public theorem scheduled_read {reader project jobset token placement target s selected t}
    (ok : scheduled reader project jobset token placement target s = .ok selected t) :
    ∃ a registry b run c text registration enrolled producer item call receipt u v,
      reader.verifyPolicy s = .ok () a ∧
      Scheduled.registry ⟨fun sql _ => reader.evaluator.source sql,
        fun sql _ => reader.evaluator.ledger sql, reader.evaluator.config⟩ a = .ok registry b ∧
      registry.lookup (toJson (project, jobset)).compress.toUTF8 token.toUTF8 b = .ok (some run) c ∧
      String.fromUTF8? run.binding = some text ∧ Json.parse text = .ok registration ∧
      EvaluationEnrollment.Schedule.decode registration = .ok (.single enrolled) ∧
      (toJson enrolled == toJson placement) = true ∧
      Successor.Observation.Associated reader
        ⟨(toJson (project, jobset)).compress, token.toUTF8, run⟩ producer item call u v ∧
      ManagedObservation.Recorded (fun h b => Agent.NativeResult.read h b .named)
        reader.results item call 0 v receipt t ∧
      Publication.Managed.query reader.evaluator.config.origin.evaluation project jobset token
        target.receiver reader.route registration item receipt = .ok selected.query ∧
      selected.directory = target.directory ∧ selected.artifact = receipt.result.artifact := by
  unfold scheduled at ok
  obtain ⟨⟨⟩, _, valid, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨run, registration⟩, _, looked, ok⟩ := EIO.bind_ok ok
  obtain ⟨registry, _, text, enrolled, hreg, hlook, hutf, hparse, hdec, heq⟩ :=
    Scheduled.lookedUpPlacement looked
  obtain ⟨_ | ⟨_, _ | ⟨item, call⟩⟩, _, seen, ok⟩ := EIO.bind_ok ok
  · exact (EIO.throw_ok_absurd ok).elim
  · exact (EIO.throw_ok_absurd ok).elim
  obtain ⟨_ | receipt, _, read, ok⟩ := EIO.bind_ok ok
  · exact (EIO.throw_ok_absurd ok).elim
  obtain ⟨q, _, got, ok⟩ := EIO.bind_ok ok
  obtain ⟨query, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp got
  obtain ⟨heq', rfl⟩ := EIO.pure_ok ok
  cases heq'
  exact ⟨_, registry, _, run, _, text, registration, enrolled, _, item, call, receipt, _, _,
    valid, hreg, hlook, hutf, hparse, hdec, heq, Successor.Observation.inspected seen,
    ManagedObservation.recorded read, query, rfl, rfl⟩

/-- The conditional insert and readback accepted this report. A concurrent
sender may have recorded the same reference under a different report tag. -/
public def Committed (j : Journal) (scope : Scope) (event : Issuance.Stored)
    (report : Json) (s t : World) : Prop :=
  j.commit scope event report s = .ok () t

/-- Newly confirmed delivery used the pending journal order and committed
the report returned by this delivery. A historical skip cannot witness it. -/
public theorem retry_confirmed {j : Journal} {scope : Scope} {call : Call} {stage : Publish}
    {s t : World} (ok : j.retry scope call stage s = .ok .confirmed t) :
    ∃ state u report v, j.load scope s = .ok (some state) u ∧ state.first = none ∧
      deliver state.event.order none call stage u = .ok report v ∧
      j.Committed scope state.event report v t := by
  unfold retry at ok
  obtain ⟨_ | state, u, read, rest⟩ := EIO.bind_ok ok
  · exact (EIO.throw_ok_absurd rest).elim
  change Command.retry _ state.first _ _ _ u = .ok .confirmed t at rest
  cases h : state.first with
  | none =>
    rw [h] at rest
    obtain ⟨_, report, v, delivered, saved⟩ := Command.retry_pending rest
    exact ⟨state, u, report, v, read, h, delivered, saved⟩
  | some report =>
    rw [h] at rest; simp only [Command.retry] at rest
    cases check : state.event.order.checkReport report <;> simp only [check] at rest
    · exact False.elim (EIO.throw_bind_ok_absurd rest)
    · cases (EIO.pure_ok rest).1

end Journal

end Hydra.Controller.NamedDelivery.Postgres
