# Physical journal identities are also the database and credential slots.
# Shared routing may add source profiles but never adds physical journals.
{
  lib,
  spec,
  sharedEvaluation,
}:
let
  slots = (lib.importJSON ./roster-plan.json).lanes;
  primary = builtins.head slots;
  recovery = lib.last slots;
  profiles = spec.laneOrder or null;
  # Equality of the sorted keys rejects duplicates, missing and extra IDs.
  exact =
    ids: attrs:
    builtins.isAttrs attrs && builtins.attrNames attrs == builtins.sort builtins.lessThan ids;
in
assert builtins.isBool sharedEvaluation;
assert lib.assertMsg (
  builtins.isList profiles
  && lib.all builtins.isString profiles
  && (if sharedEvaluation then lib.take 2 profiles else profiles) == slots
  && exact profiles (spec.lanes or null)
) "Expected ordered lanes a, b and an exact set of source profiles";
{
  inherit slots exact;
  shared = sharedEvaluation;
  binding = lib.optionalAttrs sharedEvaluation { evaluationRouting = "shared-v1"; };
  primary = lane: if sharedEvaluation then primary else lane;
  successors = lib.mapAttrs (_: l: if sharedEvaluation then recovery else l.successor) spec.lanes;
  validAuthorities =
    ids:
    builtins.isList ids
    && lib.length ids == lib.length slots
    && lib.allUnique ids
    && lib.all (
      id: builtins.isString id && builtins.match "hydra-journal-v1:[0-9a-f]{64}" id != null
    ) ids;
}
