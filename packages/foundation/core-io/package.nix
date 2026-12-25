{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Zero-Mathlib, JSON-free runtime filesystem, subprocess, time, async, and concurrency helpers";
}
