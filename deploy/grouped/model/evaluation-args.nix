# Iets' process pool adds volatile wallMs to each report. The pinned
# successor checks the original JSON lines byte-for-byte. Use the
# single-process path for these small, fixed demo sources. This disables
# the worker recycling threshold, not a container memory limit.
[
  "--impure"
  "--workers"
  "1"
  "--force-recurse"
  "--eval-store"
  "daemon"
  "--max-memory-size"
  "0"
]
