module

public import HydraWeb.Jobsets.Remote.Config
public import HydraWeb.Jobsets.Remote.Stores
public import HydraWeb.Jobsets.Remote.Service
public import HydraWeb.Jobsets.Remote.Execution
public import HydraWeb.Jobsets.Remote.Inspect
public import HydraWeb.Jobsets.Remote.Gateway

/-! Compose the configured remote evaluator and the durable realization path.
An optional shared reservation pool accounts for issued realization calls
across gateways that use one local SQLite registry. -/
