# K3s checks the installed resources. The offline chart check still packages
# the complete chart and compares a render with this fixture.
let
  chart = ../../deploy/helm/hydra;
in
builtins.path {
  path = chart;
  filter = path: type: type != "regular" || path != toString (chart + "/README.md");
}
