module

/-! What a caller can observe for one role between directory reads.
The deployment chooses the identities, role keys and entry type. -/

namespace Hydra.Controller.ExecutorDirectory

/-- Absence carries a revision too. Interpret comparisons within one
retained history of the same role. -/
public structure Observation (Scope Value : Type) where
  /-- The history in which the comparison is meaningful. -/
  identity : Scope
  /-- A comparison number local to this role. -/
  revision : Nat
  /-- The advertised value, if the role is registered. -/
  entry : Option Value

namespace Observation

variable {Scope Value Role Call : Type}

/-- A later observation in the same history can skip changes. At one
revision the entire entry must be stable, including its absence. -/
@[expose] public def Advances (s t : Observation Scope Value) : Prop :=
  s.identity = t.identity ∧
    ((t.revision = s.revision ∧ t.entry = s.entry) ∨ s.revision < t.revision)

/-- Intermediate reads need not be exposed to later callers. -/
public theorem Advances.trans {s t u : Observation Scope Value}
    (st : s.Advances t) (tu : t.Advances u) : s.Advances u := by
  refine ⟨st.1.trans tu.1, ?_⟩
  rcases st.2 with ⟨rev, same⟩ | lt
  · rw [← rev, ← same]
    exact tu.2
  · right
    rcases tu.2 with ⟨rev, _⟩ | later
    · rwa [rev]
    · exact Nat.lt_trans lt later

variable [DecidableEq Scope]

/-- Resolve a proposed call to its role. Policy decides which advertised
entries can receive work. No observation acquires capacity. -/
public def routes (view : Role → Observation Scope Value) (id : Scope)
    (resolve : Call → Option Role) (approve : Role → Value → Bool) (call : Call) : Bool :=
  (resolve call).any fun role =>
    decide ((view role).identity = id) && (view role).entry.any (approve role)

/-- The identity and approved entry must come from the resolved role. -/
public theorem routes_iff (view : Role → Observation Scope Value) (id : Scope)
    (resolve : Call → Option Role) (approve : Role → Value → Bool) (call : Call) :
    routes view id resolve approve call = true ↔
      ∃ role entry, resolve call = some role ∧ (view role).identity = id ∧
        (view role).entry = some entry ∧ approve role entry = true := by
  cases h : resolve call <;> simp [routes, h, Option.any_eq_true]

/-- Under unchanged policy, only the relevant role needs a stable revision. -/
public theorem routes_eq {before after : Role → Observation Scope Value} (id : Scope)
    {resolve : Call → Option Role} (approve : Role → Value → Bool) {call : Call} {role : Role}
    (resolved : resolve call = some role)
    (later : (before role).Advances (after role))
    (same : (after role).revision = (before role).revision) :
    routes after id resolve approve call = routes before id resolve approve call := by
  have entry := (later.2.resolve_right (Nat.not_lt_of_ge (Nat.le_of_eq same))).2
  simp [routes, resolved, entry, later.1]

end Observation
end Hydra.Controller.ExecutorDirectory
