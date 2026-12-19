module

public import HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraDirectoryMemory.ExecutorDirectory.Memory
import all HydraDirectoryMemory.ExecutorDirectory.Memory
import all HydraDirectorySession.Protocol.ExecutorRegistration
public import HydraFoundationProof.Mutex
import all Init.System.ST
public import HydraDirectoryLaws.Protocol.ExecutorRegistration

namespace Hydra.Controller.ExecutorDirectory

open Hydra.Protocol.ExecutorRegistration
open Hydra.Protocol.AuthorityCall (Projected Value)
open Hydra.WP Std.WP

local notation "Token" => World

variable {Route : Type} {initial : Snapshot Route} {provider : Provider Route}
  {init ready start finish : Token} {q : Request Route} {reply : Bool}
  {allowed : Request Route → Bool}

/-- The comparison reads and sets the same reference under the mutex allocated
by this provider. The initial snapshot need not be the one read here. -/
public def Provider.LocalComparison (initial : Snapshot Route) (init start finish : Token)
    (before after : Snapshot Route) : Prop :=
  let m := (Std.Mutex.new initial init).val
  ∃ u v, ((Mutex.ref m).get : BaseIO _) (m.mutex.lock start).state = ⟨before, u⟩ ∧
    ((Mutex.ref m).set after : BaseIO _) u = ⟨(), v⟩ ∧ (m.mutex.unlock v).state = finish

section
set_option experimental.vcgen true

private theorem update_run
    (opened : Provider.localMemory initial init = .ok provider ready)
    (q : Request Route) (start : Token) :
    let m := (Std.Mutex.new initial init).val
    let read := ((Mutex.ref m).get : BaseIO _) (m.mutex.lock start).state
    let result := read.val.update q.identity q.role q.expected q.change
    let write := ((Mutex.ref m).set result.2 : BaseIO _) read.state
    provider.update q.identity q.role q.expected q.change start =
      .ok result.1 (m.mutex.unlock write.state).state := by
  apply Triple.of_ok opened
  unfold Provider.localMemory
  vcgen
  subst_vars
  rename_i state _ hnew
  have hm : state = (Std.Mutex.new initial init).val := by
    cases hst : Std.Mutex.new initial init
    rw [hst] at hnew
    exact (ST.Out.mk.inj hnew).1.symm
  subst hm
  dsimp only
  rw [Mutex.atomically_eq, AtomicT.modifyGet_apply]
  have hio : ((Mutex.ref m).modifyGet
      (fun current => current.update q.identity q.role q.expected q.change) : IO Bool)
      (m.mutex.lock start).state = .ok result.1 write.state := by
    apply Triple.ok_of
    dsimp only [ST.Ref.modifyGet]
    vcgen
    all_goals (
      rename_i h
      dsimp only [ST.Prim.Ref.modifyGet, Bind.bind, Pure.pure, ST.bind, ST.pure,
        MonadLift.monadLift, monadLift] at h
      cases h
      rfl)
  rw [hio]

end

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
  let read := ((Mutex.ref m).get : BaseIO _) (m.mutex.lock start).state
  let result := read.val.update q.identity q.role q.expected q.change
  let write := ((Mutex.ref m).set result.2 : BaseIO _) read.state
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
