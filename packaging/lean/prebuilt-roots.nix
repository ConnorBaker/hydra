# Explicit external build-cache roots. Deriving them from the number of
# Hydra services importing a module would let an edit to one service
# rebuild other services. Choose cache roots independently of that graph.
# The isolation check rejects unused roots in the direct gateway's Mathlib
# cache. Review the base if that import set shrinks.
{
  base = [
    "Batteries.Data.Except"
    "Mathlib.Data.Set.Operations"
    "Mathlib.Logic.Function.Basic"
  ];
  shared = [
    "Cslib.Foundations.Semantics.LTS.Basic"
    "Cslib.Foundations.Semantics.LTS.MapHom"
    "Cslib.Foundations.Semantics.LTS.Simulation"
    "Cslib.Languages.Mech.Choreography.Basic"
    "Cslib.Languages.StatefulProcesses.Network"
    "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
    "Mathlib.Algebra.Group.Support"
    "Mathlib.Algebra.Order.Group.Unbundled.Basic"
    "Mathlib.Algebra.Order.Monoid.Canonical.Defs"
    "Mathlib.Algebra.Order.Ring.Int"
    "Mathlib.Basic.Rel"
    "Mathlib.Data.Finset.Card"
    "Mathlib.Data.Fintype.Basic"
    "Mathlib.Data.Set.Basic"
    "Mathlib.Data.Set.Finite.Basic"
    "Mathlib.Data.Set.Functor"
    "Mathlib.Data.Set.Insert"
    "Mathlib.Data.Set.Lattice.Disjoint"
    "Mathlib.Data.Set.Lattice.Indexed"
    "Mathlib.Data.Set.Pairwise.Lattice"
    "Mathlib.Logic.Relation"
    "Mathlib.Order.Fin.Basic"
    "Mathlib.Order.Interval.Set.Defs"
    "Mathlib.Tactic.Tauto"
    "Grpc"
    "Grpc.Client"
    "Grpc.Health"
    "Grpc.Server"
    "Proto"
    "Vir.Hash"
  ];
}
