module

public import HydraNotifications.Notifications
public import Lean.Data.Json

/-! The receipt for an inbox deposit is the exact occurrence. Both journal
adapters persist the same nested tuple. Other receipt types keep their own
codecs. -/

namespace Hydra.Controller.Notifications.OccurrenceJson

open Lean (FromJson ToJson fromJson? toJson)

variable {Id Destination Payload : Type}
  [ToJson Id] [FromJson Id] [ToJson Destination] [FromJson Destination]
  [ToJson Payload] [FromJson Payload]

public scoped instance : ToJson (Occurrence Id Destination Payload) where
  toJson row := toJson (row.id, row.binding.destination, row.binding.payload)

public scoped instance : FromJson (Occurrence Id Destination Payload) where
  fromJson? json := do
    let (id, dest, payload) ← fromJson? (α := Id × Destination × Payload) json
    return ⟨id, dest, payload⟩

end Hydra.Controller.Notifications.OccurrenceJson
