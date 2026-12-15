module

public import HydraRegistryStorageLaws.RealizationInventory.Projection
public import HydraRegistryStorageLaws.RealizationInventory.Postgres
public import HydraRegistryStorageLaws.RealizationInventory.SQLite

/-! Invert the actual SQL observers before using their storage premises.
A returned query does not show which committed history supplied its bytes.
The caller establishes the selected authority, field encodings and
linearization of registrations. -/
