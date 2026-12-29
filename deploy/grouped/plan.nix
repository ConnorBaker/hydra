# Only the trusted, packaged expression is evaluated. The non-secret plan,
# independently observed database bindings and receipts are data, not code.
{ lib, model }:
{ request }:
let
  inherit (builtins.fromJSON request)
    phase
    plan
    live
    boot
    ;
  inherit (plan) sources bindings;
  fleet = model.mkFleet (plan.settings // { inherit lib; });
  prefix = {
    inherit
      sources
      bindings
      live
      boot
      ;
  };
  record = fleet.installation prefix;
  configs = fleet.fleetConfigs {
    inherit sources;
    inherit (record) authorities;
    receipts = {
      a = record.receipt_a;
      b = record.receipt_b;
    };
  };
  shared = plan.settings.sharedEvaluation or false;
in
assert
  fleet.profiles == [
    "a"
    "b"
  ];
assert builtins.isAttrs bindings;
assert
  builtins.isString plan.settings.spec.project && lib.strings.trim plan.settings.spec.project != "";
assert
  builtins.isList plan.settings.spec.selection.name && plan.settings.spec.selection.name != [ ];
if phase == "first" then
  fleet.bootstrapConfig { inherit sources; }
else if phase == "attach" then
  assert fleet.firstSetup (
    prefix
    // {
      live = live // {
        lanes = live.lanes // {
          b = { inherit (live.lanes.b) journal; };
        };
      };
    }
  );
  fleet.setup {
    lane = "b";
    authority = builtins.elemAt boot.authorities (if shared then 0 else 1);
    firstReceipt = boot.receipt_a;
  }
else
  assert phase == "roster";
  builtins.deepSeq record {
    inherit record;
    rosters = {
      a = configs."reconcile-a.json";
      b = configs."reconcile-b.json";
    };
  }
