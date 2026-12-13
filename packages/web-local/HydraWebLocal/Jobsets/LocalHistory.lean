module

public import HydraJobsetApi.Service
public import Std.Data.TreeMap

namespace Hydra.Web.Jobsets
open Hydra.Jobset

/-- Observations retained for one jobset in one local service lifetime. -/
public structure LocalHistory where
  /-- Earlier invocations, indexed by their service-assigned number. -/
  previous : Std.TreeMap Nat Run := {}
  /-- The only invocation still eligible for progress updates. -/
  latest : Option Run := none

namespace LocalHistory

/-- Read an invocation within this history. -/
public def lookup (h : LocalHistory) (id : Nat) : Option Run :=
  h.latest.filter (·.id == id) <|> h.previous[id]?

/-- The progress exposed in a local listing. -/
public def summary (h : LocalHistory) (epoch : String) : Option Latest :=
  h.latest.map fun run => .observed run.id epoch run.summary

/-- Return an immediate trigger reply, or proceed to a fresh launch. -/
public def reply (h : LocalHistory) (enabled force : Bool) : Option TriggerResult :=
  if enabled || force then
    h.latest.bind fun run =>
      if run.status == .running then some (.accepted run.id true) else none
  else some .disabled

/-- Retain the preceding observation when installing the new invocation. -/
public def start (h : LocalHistory) (run : Run) : LocalHistory :=
  ⟨h.latest.elim h.previous fun old => h.previous.insert old.id old, some run⟩

/-- Progress and finalization change only the latest observation and keep
its assigned identity. -/
public def update (h : LocalHistory) (f : Run → Run) : LocalHistory :=
  { h with latest := h.latest.map fun run => { f run with id := run.id } }

end LocalHistory
end Hydra.Web.Jobsets
