module

public import HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryMemory.ExecutorDirectory.Memory
import all HydraDirectoryMemory.ExecutorDirectory.Memory
import all HydraDirectorySession.Protocol.ExecutorRegistration
import all Init.System.IO
import all Init.System.ST
import all Init.Control.StateRef
import all Std.Sync.Mutex

namespace Hydra.Controller.ExecutorDirectory

open Hydra.Protocol.ExecutorRegistration
open Hydra.Protocol.AuthorityCall (Projected Value)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Route : Type} {initial : Snapshot Route} {provider : Provider Route}
  {init ready start finish : Token} {q : Request Route} {reply : Bool}
  {allowed : Request Route → Bool}

/-- The comparison reads and sets the same reference under the mutex allocated
by this provider. The initial snapshot need not be the one read here. -/
public def Provider.LocalComparison (initial : Snapshot Route) (init start finish : Token)
    (before after : Snapshot Route) : Prop :=
  let m := (Std.Mutex.new initial init).val
  ∃ u v, (m.ref.get : BaseIO _) (m.mutex.lock start).state = ⟨before, u⟩ ∧
    (m.ref.set after : BaseIO _) u = ⟨(), v⟩ ∧ (m.mutex.unlock v).state = finish

private theorem update_run
    (opened : Provider.localMemory initial init = .ok provider ready)
    (q : Request Route) (start : Token) :
    let m := (Std.Mutex.new initial init).val
    let read := (m.ref.get : BaseIO _) (m.mutex.lock start).state
    let result := read.val.update q.identity q.role q.expected q.change
    let write := (m.ref.set result.2 : BaseIO _) read.state
    provider.update q.identity q.role q.expected q.change start =
      .ok result.1 (m.mutex.unlock write.state).state := by
  cases opened
  rfl

/-- An authorized in-process comparison explains the caller's answer and the
snapshot passed to the setter, including when the comparison was rejected. -/
public theorem Provider.localMemory_projected (old : Value (Request Route) Bool)
    (opened : Provider.localMemory initial init = .ok provider ready)
    (auth : allowed q = true)
    (returned : submit allowed provider q start = .ok reply finish) :
    ∃ before after, Provider.LocalComparison initial init start finish before after ∧
      perform allowed before q = (reply, after) ∧
      AtomicAt provider q start finish before after ∧
      Projected (fun req r => (perform allowed before req).1 = r) q old
        [.request q, .response reply] := by
  let m := (Std.Mutex.new initial init).val
  let read := (m.ref.get : BaseIO _) (m.mutex.lock start).state
  let result := read.val.update q.identity q.role q.expected q.change
  let write := (m.ref.set result.2 : BaseIO _) read.state
  have run := update_run opened q start
  have updated := returned
  rw [submit, ite_eq_left auth, run] at updated
  cases updated
  refine ⟨read.val, result.2, ⟨read.state, write.state, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [perform, ite_eq_left auth]
  · intro answer actual
    rw [run] at actual
    cases actual
    exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact submit_projected old returned (fun _ _ => rfl)

end Hydra.Controller.ExecutorDirectory
