module

public import HydraNotificationsJson.BuildDecisions
public import HydraWeb.Jobsets.Notifications
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraWeb.Jobsets.PostgresMode
public import HydraCompletionPostgres.Store
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration

/-! Publisher and policy checks for an ordinary fixed PostgreSQL registry. -/

public section

namespace Hydra.Web.Jobsets.BuildNotifications

open Hydra.Controller Hydra.Controller.Notifications

/-- Observe only the ordinary completion authority selected at startup.
The publisher checks identity and roster in every transaction. Hold both
mode rows while reading the source facts, including the high water mark. -/
def postgresSource (publisher : Postgres.Publisher)
    (policy : EvaluationAdmission.PostgresPolicy) : Source :=
  let binding := PostgresMode.bindingHex none none policy.poolBinding
  let read := fun (statement : String) => publisher.transaction s!"
    DO $policy$
    BEGIN
      PERFORM FROM hydra_web_gateway.completion_mode
        WHERE singleton AND mode = 'ordinary' AND binding = decode('{binding}', 'hex') FOR SHARE;
      IF NOT FOUND THEN RAISE EXCEPTION 'PostgreSQL notification authority changed'; END IF;
      {policy.checkMode}
    END;
    $policy$;
    {statement}" true
  ⟨publisher.identity, PostgresRealizationRegistration.lastRequestUsing read,
    PostgresRealizationRegistration.pageUsing read, Hydra.Completion.Postgres.readGuardedUsing read,
    decodeRegistration (PostgresJobsetRunRegistry.byInvocationUsing read)⟩

/-- One fixed writer and the exact roster provisioned on that writer. -/
structure PostgresAccess where
  private mk ::
  publisher : Postgres.Publisher
  private sender : JournalAccess
  private subscribers : Array Subscription
  private wakeOnChange : Bool

private def roster (sender : JournalAccess) (routes : Array Subscription) : IO ByteArray :=
  IO.ofExcept <| BuildDecisions.V1.rosterBinding none sender.pin
    (routes.map fun route => (route.subscriber, route.inbox.pin))

/-- Provision the publisher before any gateway opens the registry. -/
def Config.provision (config : Config) (service : Hydra.Sql.Postgres.Service) : IO String := do
  if config.sourceIdentity.isSome then throw (IO.userError "omit sourceIdentity for provisioning")
  let (sender, subscribers) ← config.journals none
  Postgres.Publisher.provision service (← roster sender subscribers)

/-- Obtain the transaction used for bootstrap and every subsequent operation. -/
def Config.postgres (config : Config) (service : Hydra.Sql.Postgres.Service) : IO PostgresAccess := do
  let some identity := config.sourceIdentity
    | throw (IO.userError "fixed PostgreSQL notifications require sourceIdentity")
  let (sender, subscribers) ← config.journals none
  let publisher ← Postgres.Publisher.resume service identity (← roster sender subscribers)
  return ⟨publisher, sender, subscribers, config.wakeOnChange⟩

def PostgresAccess.withPolling (access : PostgresAccess)
    (policy : EvaluationAdmission.PostgresPolicy) (scopes : Array Scope) (use : IO α) : IO α :=
  runPolling (postgresSource access.publisher policy) none scopes
    access.sender access.subscribers access.wakeOnChange use

end Hydra.Web.Jobsets.BuildNotifications
