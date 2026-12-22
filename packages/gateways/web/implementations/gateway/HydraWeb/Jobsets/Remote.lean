module

public import HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.Remote.Destination
public import HydraWeb.Jobsets.Remote.Journal
public import HydraWeb.Jobsets.Remote.Scheduled
public import HydraWeb.Jobsets.Remote.Catalog
public import HydraWeb.Jobsets.Remote.Service

/-! Compose scoped jobset portfolios, independent registry routing, durable
store opening, remote evaluation, realization dispatch, inspection, and
gateway wiring. An optional shared reservation pool accounts for issued
realization calls across gateways that use one local SQLite registry. -/
