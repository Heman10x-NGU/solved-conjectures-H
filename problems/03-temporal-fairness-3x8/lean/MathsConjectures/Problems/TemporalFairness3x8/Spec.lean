module

public import Init

@[expose] public section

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

def unitCost8 : Fin 3 → Fin 8 → Nat := fun _ _ => 1

def cyclicAlloc8 : Fin 8 → Fin 3 := fun i => [0, 1, 2, 0, 1, 2, 0, 1][i.val]!

example : IsTEF1 8 unitCost8 cyclicAlloc8 := by
  intro t ht1 htm i j hij
  have tc : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases tc with e | e | e | e | e | e | e | e <;> subst t
  all_goals {
    have ic : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have jc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases ic with ei | ei | ei <;> subst i <;>
    rcases jc with ej | ej | ej <;> subst j <;>
      simp [bundleCost, ownMax, unitCost8, cyclicAlloc8] at hij ⊢ <;> omega
  }

/-- The nine-chore matrix of Table 3 of arXiv:2611.25892v1, used as a negative control. -/
def table3Cost9 : Fin 3 → Fin 9 → Nat := fun i k =>
  [[2, 1, 2, 2, 8, 8, 4, 8, 8],
   [2, 3, 1, 3, 3, 5, 5, 5, 5],
   [5, 2, 1, 2, 10, 5, 10, 10, 10]][i.val]![k.val]!

def sampleAlloc9 : Fin 9 → Fin 3 := fun i => [0, 1, 2, 0, 1, 2, 0, 1, 2][i.val]!

example : ¬ IsTEF1 9 table3Cost9 sampleAlloc9 := by
  intro h
  have x := h 4 (by decide) (by decide) 0 1 (by decide)
  simp [bundleCost, ownMax, table3Cost9, sampleAlloc9] at x

end Spec
