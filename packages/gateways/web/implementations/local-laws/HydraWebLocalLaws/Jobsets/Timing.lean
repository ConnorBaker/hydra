module

public import HydraWebLocal.Jobsets.Timing
import all HydraWebLocal.Jobsets.Timing

namespace Hydra.Web.Jobsets

open Hydra.Jobset

/-- A reported duration accounts exactly for the two monotonic samples.
This holds even when the wall clock moves backwards. -/
public theorem Stamp.elapsed_iff (s e : Stamp) (a b : Int) (ms : Nat) :
    s.finish e = some (.finished a b (some ms)) ↔
      s.wall = some a ∧ e.wall = some b ∧ s.tick + ms = e.tick := by
  cases hs : s.wall <;> cases he : e.wall <;> simp [finish, start, hs, he]
  omega

end Hydra.Web.Jobsets
