module

public import HydraCompletionApi.Reserved

/-! The evidence-bearing reservation interface uses
`ReservedStore (Decision := Evidenced.Decision Reference)`. A successful
resolution records the exact validated reference. Projecting a read to
`Observation.status` does not authorize an unreferenced success.

Resolution leaves the slot held. Only settlement of that exact physical
attempt after quiescence releases its hold, even after takeover. An I/O
failure can hide either commit. -/
