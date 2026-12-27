module

/-! Generic Mealy-machine command logs with compositional replay and reply
traces. Zero external dependencies. -/

namespace Hydra.Semantics.MealyLog

universe u v w

/-- Fold a Mealy step function over a list of commands starting from `init`,
returning the final state. -/
@[expose] public def replayFrom {Cmd : Type u} {St : Type v} {Reply : Type w}
    (step : Cmd → St → Reply × St) (init : St) : List Cmd → St
  | [] => init
  | cmd :: rest => replayFrom step (step cmd init).2 rest

/-- Run a Mealy step function over a list of commands starting from `init`,
collecting the reply emitted by each command in order. -/
@[expose] public def repliesFrom {Cmd : Type u} {St : Type v} {Reply : Type w}
    (step : Cmd → St → Reply × St) (init : St) : List Cmd → List Reply
  | [] => []
  | cmd :: rest =>
    let out := step cmd init
    out.1 :: repliesFrom step out.2 rest

section Laws

variable {Cmd : Type u} {St : Type v} {Reply : Type w}
variable (step : Cmd → St → Reply × St)

@[simp]
public theorem replayFrom_nil (init : St) :
    replayFrom step init [] = init := rfl

@[simp]
public theorem replayFrom_cons (init : St) (cmd : Cmd) (rest : List Cmd) :
    replayFrom step init (cmd :: rest) = replayFrom step (step cmd init).2 rest := rfl

/-- Replaying a concatenated command log equals replaying the suffix from the
state reached after the prefix. -/
@[simp]
public theorem replayFrom_append (init : St) (xs ys : List Cmd) :
    replayFrom step init (xs ++ ys) = replayFrom step (replayFrom step init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons cmd rest ih => exact ih (step cmd init).2

@[simp]
public theorem repliesFrom_nil (init : St) :
    repliesFrom step init [] = [] := rfl

@[simp]
public theorem repliesFrom_cons (init : St) (cmd : Cmd) (rest : List Cmd) :
    repliesFrom step init (cmd :: rest) =
      (step cmd init).1 :: repliesFrom step (step cmd init).2 rest := rfl

/-- Collecting replies across a concatenated command log appends the suffix
replies emitted from the state reached after the prefix. -/
@[simp]
public theorem repliesFrom_append (init : St) (xs ys : List Cmd) :
    repliesFrom step init (xs ++ ys) =
      repliesFrom step init xs ++ repliesFrom step (replayFrom step init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [List.cons_append, repliesFrom_cons, replayFrom_cons, ih]

/-- `repliesFrom` emits exactly one reply per command. -/
@[simp]
public theorem repliesFrom_length (init : St) (xs : List Cmd) :
    (repliesFrom step init xs).length = xs.length := by
  induction xs generalizing init with
  | nil => rfl
  | cons cmd rest ih => simp [repliesFrom_cons, ih]

end Laws

/-- Fold a partial transition function (`Cmd → St → Option St`) over a list of
commands starting from `init`, stopping at the first `none`. -/
@[expose] public def replayOption {Cmd : Type u} {St : Type v}
    (step : Cmd → St → Option St) (init : St) : List Cmd → Option St
  | [] => some init
  | cmd :: rest =>
    match step cmd init with
    | some next => replayOption step next rest
    | none => none

section OptionLaws

variable {Cmd : Type u} {St : Type v}
variable (step : Cmd → St → Option St)

@[simp]
public theorem replayOption_nil (init : St) :
    replayOption step init [] = some init := rfl

@[simp]
public theorem replayOption_cons (init : St) (cmd : Cmd) (rest : List Cmd) :
    replayOption step init (cmd :: rest) =
      match step cmd init with
      | some next => replayOption step next rest
      | none => none := rfl

/-- Replaying a concatenated command log with `replayOption` equals replaying
the suffix from the state reached after the prefix, propagating failure. -/
@[simp]
public theorem replayOption_append (init : St) (xs ys : List Cmd) :
    replayOption step init (xs ++ ys) =
      match replayOption step init xs with
      | some mid => replayOption step mid ys
      | none => none := by
  induction xs generalizing init with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [List.cons_append, replayOption_cons]
    cases step cmd init with
    | none => rfl
    | some next => exact ih next

end OptionLaws

/-- A deterministic Mealy machine bundled with its initial state. -/
public structure Machine (Cmd : Type u) (St : Type v) (Reply : Type w) where
  /-- Initial state before any command is applied. -/
  init : St
  /-- Single command transition producing a reply and next state. -/
  step : Cmd → St → Reply × St

namespace Machine

variable {Cmd : Type u} {St : Type v} {Reply : Type w} (m : Machine Cmd St Reply)

/-- Final state after replaying `cmds` from `m.init`. -/
@[expose] public def replay (cmds : List Cmd) : St :=
  replayFrom m.step m.init cmds

/-- Replies emitted when running `cmds` from `m.init`. -/
@[expose] public def replies (cmds : List Cmd) : List Reply :=
  repliesFrom m.step m.init cmds

/-- Replay after extending a log with `ys`. -/
public theorem replay_append (xs ys : List Cmd) :
    m.replay (xs ++ ys) = replayFrom m.step (m.replay xs) ys :=
  replayFrom_append m.step m.init xs ys

/-- Replies after extending a log with `ys`. -/
public theorem replies_append (xs ys : List Cmd) :
    m.replies (xs ++ ys) = m.replies xs ++ repliesFrom m.step (m.replay xs) ys :=
  repliesFrom_append m.step m.init xs ys

/-- Model a committed append of `cmd` to `log` and its reply. -/
@[expose] public def commit (log : List Cmd) (cmd : Cmd) : Reply × List Cmd :=
  ((m.step cmd (m.replay log)).1, log ++ [cmd])

/-- Interpreting a log append gives the same reply and next state as executing
`cmd` on the replayed state. -/
public theorem commit_refines (log : List Cmd) (cmd : Cmd) :
    (m.commit log cmd).map id m.replay = m.step cmd (m.replay log) :=
  Prod.ext rfl (m.replay_append log [cmd])

end Machine

end Hydra.Semantics.MealyLog