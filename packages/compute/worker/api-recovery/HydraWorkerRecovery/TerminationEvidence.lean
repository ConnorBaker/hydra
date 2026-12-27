module

public import HydraWorkerRecovery.WorkerInstance

/-! Typed worker termination evidence required before retiring or rebinding an
unanswered execution attempt. Healthchecks, timeouts, and unreachable probes are
explicitly rejected so liveness failures cannot be laundered into termination. -/

namespace Hydra.Agent

/-- Accept a nonempty, bounded identifier without colons, whitespace, or control characters. -/
@[expose] public def validToken (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 128 &&
    s.toList.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-')

/-- Check whether `needle` appears as a contiguous sublist of `haystack`. -/
@[expose] public def TerminationEvidence.hasSublist (haystack needle : List Char) : Bool :=
  needle.isPrefixOf haystack ||
    match haystack with
    | [] => false
    | _ :: rest => TerminationEvidence.hasSublist rest needle

/-- Lowercase substrings representing liveness, healthcheck, or timeout signals
rather than positive termination evidence. -/
@[expose] public def TerminationEvidence.nonTerminationTokens : List String :=
  [ "timeout"
  , "timed-out"
  , "timed_out"
  , "timedout"
  , "healthcheck"
  , "health-check"
  , "health_check"
  , "unreachable"
  , "probe-failed"
  , "probe_failed"
  , "heartbeat-timeout"
  , "heartbeat_timeout"
  , "heartbeat"
  , "liveness"
  , "readiness"
  ]

/-- Reject liveness, healthcheck, and timeout tokens case-insensitively. -/
@[expose] public def isNonTerminationToken (s : String) : Bool :=
  let lower := s.toLower.toList
  TerminationEvidence.nonTerminationTokens.any fun pat =>
    TerminationEvidence.hasSublist lower pat.toList

/-- Accept a valid provider name that is not a liveness or timeout token. -/
@[expose] public def validProvider (s : String) : Bool :=
  validToken s && !isNonTerminationToken s

/-- Accept a valid host instance identifier that is not a liveness or timeout token. -/
@[expose] public def validInstanceId (s : String) : Bool :=
  validToken s && !isNonTerminationToken s

/-- Accept a valid termination proof token that is not a liveness or timeout token. -/
@[expose] public def validProof (s : String) : Bool :=
  validToken s && !isNonTerminationToken s

/-- Positive evidence that a worker pod or execution host has terminated,
distinct from timeouts, unreachable probes, or failed health checks. -/
public inductive TerminationEvidence where
  /-- Pod-level termination bound to `actor`. -/
  | podTerminated (actor : WorkerInstance)
  /-- Host-level termination from `provider` on `instanceId` bound to `actor` with `proof`. -/
  | hostTerminated (provider instanceId : String) (actor : WorkerInstance) (proof : String)
    (providerValid : validProvider provider = true)
    (instanceValid : validInstanceId instanceId = true)
    (proofValid : validProof proof = true)
  deriving DecidableEq, Repr

/-- Serialize termination evidence into its canonical colon-delimited token representation. -/
@[expose] public def TerminationEvidence.render : TerminationEvidence → String
  | .podTerminated actor => s!"pod-terminated:{actor.text}"
  | .hostTerminated provider instanceId actor proof _ _ _ =>
      s!"host-terminated:{provider}:{instanceId}:{actor.text}:{proof}"

/-- The worker instance attested by this termination evidence. -/
@[expose] public def TerminationEvidence.boundActor : TerminationEvidence → WorkerInstance
  | .podTerminated actor => actor
  | .hostTerminated _ _ actor _ _ _ _ => actor

/-- Parse canonical termination evidence, rejecting empty, malformed, and liveness-only tokens. -/
@[expose] public def TerminationEvidence.parse (raw : String) : Except String TerminationEvidence :=
  if raw.isEmpty then
    .error "empty termination evidence"
  else
    match (raw.split ':').toList.map String.Slice.copy with
    | ["pod-terminated", actorText] =>
        match WorkerInstance.parse actorText with
        | .ok actor => .ok (.podTerminated actor)
        | .error err => .error err
    | ["host-terminated", provider, instanceId, actorText, proof] =>
        if hp : validProvider provider then
          if hi : validInstanceId instanceId then
            match WorkerInstance.parse actorText with
            | .ok actor =>
                if hpr : validProof proof then
                  .ok (.hostTerminated provider instanceId actor proof hp hi hpr)
                else
                  .error "invalid termination proof"
            | .error err => .error err
          else
            .error "invalid termination instance id"
        else
          .error "invalid termination provider"
    | head :: _ =>
        if isNonTerminationToken head then
          .error s!"non-termination evidence rejected: {head}"
        else
          .error "invalid termination evidence"
    | [] =>
        .error "invalid termination evidence"

/-- Parse termination evidence and verify that its bound actor equals `expected`. -/
@[expose] public def TerminationEvidence.parseFor (expected : WorkerInstance) (raw : String) :
    Except String TerminationEvidence :=
  match TerminationEvidence.parse raw with
  | .ok ev =>
      if ev.boundActor == expected then .ok ev
      else .error "termination evidence actor mismatch"
  | .error err => .error err

/-- Shared CLI/config specification for worker termination evidence (host-level
proof or raw serialized evidence). Callers carry domain-specific defaults
(e.g. `journalQuiescent` vs `podDefault`) via `Option TerminationEvidence.Spec`. -/
public inductive TerminationEvidence.Spec where
  /-- Construct `host-terminated:<provider>:<instanceId>:<actor>:<proof>`. -/
  | host (provider instanceId proof : String)
  /-- Parse a raw serialized termination evidence string. -/
  | raw (evidence : String)
  deriving DecidableEq, Repr

/-- Resolve a `Spec` into positive `TerminationEvidence` bound to `actor`. -/
@[expose] public def TerminationEvidence.Spec.resolveFor (actor : WorkerInstance) :
    TerminationEvidence.Spec → Except String TerminationEvidence
  | .host provider instanceId proof =>
      TerminationEvidence.parseFor actor
        s!"host-terminated:{provider}:{instanceId}:{actor.text}:{proof}"
  | .raw rawEvidence =>
      TerminationEvidence.parseFor actor rawEvidence

/-- Parse a `Spec`, using `actorText` when constructing `.host` evidence. -/
@[expose] public def TerminationEvidence.Spec.resolveWithActor (actorText : String) :
    TerminationEvidence.Spec → Except String TerminationEvidence
  | .host provider instanceId proof =>
      TerminationEvidence.parse s!"host-terminated:{provider}:{instanceId}:{actorText}:{proof}"
  | .raw rawEvidence =>
      TerminationEvidence.parse rawEvidence

end Hydra.Agent
