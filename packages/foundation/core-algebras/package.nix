{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Zero-Mathlib runtime state-machine algebras (fenced cells, receipts, two-stage ledgers)";
}
