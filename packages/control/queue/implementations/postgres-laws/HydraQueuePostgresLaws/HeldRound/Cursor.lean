module

public import HydraQueuePostgres.HeldRound.Cursor
public import HydraQueuePostgres.HeldRound
public import HydraQueuePostgres.Cursor
import all HydraCompletionPostgres.ResourceReserved
public import HydraSqlApi.Identifier
import HydraFoundationProof.WP
import all HydraQueuePostgres.HeldRound.Cursor
public import HydraQueuePostgresLaws.Cursor
public import HydraQueuePostgresLaws.HeldRound

namespace Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres

open Hydra.Completion.ResourceReservation (Limit)

open Hydra.WP Std.WP

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {tx : Tx} {s : Scope} {u v : Token}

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
  apply Triple.of_ok ok
  unfold page
  vcgen
  · grind
  · rename_i hread heq hv
    cases heq
    cases hv
    exact ⟨_, _, hread, rfl, rfl⟩

/-- A nonempty resumed suffix returns directly, without reading a fresh
maximum, including after the previous position ceases to be held. -/
public theorem retained {batch text cursor rows marker}
    (size : 0 < batch ∧ batch ≤ 1024) (saved : decode s text = .ok cursor)
    (suffix : page tx s cursor.window.maximum (some cursor) batch u = .ok (rows, marker) v)
    (present : rows.isEmpty = false) :
    read tx s batch (some text) u = .ok (rows, marker) v := by
  apply Triple.ok_of
  unfold read
  simp only [size.1, size.2, decide_true, Bool.true_and, ↓reduceIte]
  vcgen <;> grind [PostgresCursor.ofExcept_ok]

/-- A failed suffix cannot initiate a new round. -/
public theorem failed_suffix {batch text cursor err}
    (size : 0 < batch ∧ batch ≤ 1024) (saved : decode s text = .ok cursor)
    (suffix : page tx s cursor.window.maximum (some cursor) batch u = .error err v) :
    read tx s batch (some text) u = .error err v := by
  unfold read
  simp only [size.1, size.2, decide_true, Bool.true_and, ↓reduceIte]
  erw [EIO.bind_of_ok _ (PostgresCursor.ofExcept_ok.mpr ⟨saved, rfl⟩), EIO.bind_of_error _ suffix]

/-- Reopening retains this observer and the scoped suffix reader. -/
public theorem opened {batch source}
    (ok : openSource tx s batch u = .ok source v) :
    source.observe = observe tx s ∧ source.read = read tx s batch ∧
      ∃ initial, observe tx s u = .ok initial v := by
  apply Triple.of_ok ok
  unfold openSource
  vcgen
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
  obtain ⟨cursor, a, rows, marker, b, failed, c, d, seen, got, joined, checked, _, moved⟩ :=
    run_ok source visit verify once ok
  rw [observer] at seen
  rw [reader] at got
  obtain ⟨query, reply, revision, formed, sent, parsed, callback⟩ := observed seen
  refine ⟨query, reply, revision, cursor.after, a, rows, marker, b, failed, c, d,
    formed, sent, parsed, got, joined, checked, ?_⟩
  cases marker with
  | none => exact moved
  | some next =>
    obtain ⟨won, result⟩ := moved
    rw [callback] at result
    obtain ⟨sql, h, ack⟩ := advanced result
    exact ⟨sql, won, h, ack⟩

end Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor
