{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Systemd evaluator capture and cgroup v2 resource observations";
}
