import Hydra.Scheduler.Grpc.Upload.Table
import Hydra.Completion.Sql

/-! Random generation precedes the lock. Expiry, refusal or successful
mutation all take effect before response encoding and delivery. -/

namespace Hydra.Scheduler.Grpc.Upload

open Lifetime (Entries)
open _root_.Grpc (Status)

/-- Draw the opaque handle for a new upload. A collision with an active
entry is checked later under the table lock. -/
def Server.draw : IO String := do
  return Hydra.Completion.Sql.encodeBlob (← IO.getRandomBytes 32)

/-- Both success and failure retain the idle sweep. -/
def Edit.commit (op : Edit α) (policy : Policy) (now : Nat) (table : Entries) :
    Except Status α × Entries :=
  let swept := Lifetime.sweep table now policy.idleMs
  match op.run policy now swept with
  | .error cause => (.error cause, swept)
  | .ok (value, next) => (.ok value, next)

end Hydra.Scheduler.Grpc.Upload
