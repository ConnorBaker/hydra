{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Linux cgroup v2 counters and systemd service telemetry";
}
