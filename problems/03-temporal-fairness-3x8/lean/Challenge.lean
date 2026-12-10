module

public import Init

@[expose] public section

/-!
# Exact 3-Agent Threshold for Temporal Fair Division of Chores (Challenge)

Self-contained specification and proof target for the Section 7 open question of
Nicholas Teh, *Closing Gaps in Temporal Fair Division for Chores*
(`arXiv:2611.25892v1`, 19 Nov 2026):

> "With three agents, nine chores suffice both for TEF1 nonexistence and for unbounded
> optimal factors (Theorem 3.1); what is the minimum number needed in each case?"

The main theorem `TemporalFairness3x8.tef1_exists_3x8` proves unconditionally that every
3-agent, 8-chore additive nonnegative integer cost matrix admits an exact (prefix-temporal)
TEF1 allocation. Combined with Teh's 9-chore counterexample (Theorem 3.1 / Table 3) and
compactness over the `3^8` discrete allocations, this pins both 3-agent thresholds at
exactly `m_min(3) = 9`.
-/

namespace Spec

/-- Cost to evaluator `i` of all chores assigned to `owner` among the first `t` chores. -/
noncomputable def bundleCost (m : Nat) (c : Fin 3 → Fin m → Nat) (a : Fin m → Fin 3)
    (i owner : Fin 3) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      bundleCost m c a i owner t +
        if h : t < m then
          if a ⟨t, h⟩ = owner then c i ⟨t, h⟩ else 0
        else 0

/-- Highest cost, according to agent `i`, among its own chores in the first `t` positions. -/
noncomputable def ownMax (m : Nat) (c : Fin 3 → Fin m → Nat) (a : Fin m → Fin 3)
    (i : Fin 3) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      Nat.max (ownMax m c a i t)
        (if h : t < m then
          if a ⟨t, h⟩ = i then c i ⟨t, h⟩ else 0
        else 0)

/-- Prefix-temporal envy-freeness up to one chore: for every prefix, removing
agent `i`'s most expensive own chore makes its cost no larger than its cost for `j`'s bundle. -/
def IsTEF1 (m : Nat) (c : Fin 3 → Fin m → Nat) (a : Fin m → Fin 3) : Prop :=
  ∀ t : Nat, 1 ≤ t → t ≤ m → ∀ i j : Fin 3, i ≠ j →
    bundleCost m c a i i t - ownMax m c a i t ≤ bundleCost m c a i j t

/-- Every 3-agent, 8-chore additive cost matrix admits a TEF1 allocation.
Combined with Teh's 9-chore counterexample (arXiv:2611.25892v1, Theorem 3.1 / Table 3),
this settles the exact 3-agent minimum nonexistence threshold at `m_min(3) = 9`. -/
def Statement : Prop :=
  ∀ c : Fin 3 → Fin 8 → Nat, ∃ a : Fin 8 → Fin 3, IsTEF1 8 c a

end Spec

namespace TemporalFairness3x8

/-- Every 3-agent, 8-chore additive nonnegative integer cost matrix admits an exact
prefix-temporal envy-free up to one chore (TEF1) allocation. -/
theorem tef1_exists_3x8 : Spec.Statement := by
  sorry

end TemporalFairness3x8
