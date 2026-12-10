module

public import Init
public import MathsConjectures.Problems.LiangQuaternary41.Game

@[expose] public section

namespace Proof
open Spec Liang

private theorem quadrant (u d : Nat) (hu : 3 ≤ u) :
    val 2 2 u d = keyValue (type98 u (u+d)) ∧
    val 2 2 u d = keyValue (type98 (u+d) u) := by
  have small : 3 ≤ fold 17 u := by rcases fold_small u with h|h <;> omega
  have res (n : Nat) : fold 17 n % 7 = n % 7 := by unfold fold; split <;> omega
  have sum : (fold 17 u + fold 17 d)%7 = (u+d)%7 := by
    rw [Nat.add_mod, res, res, ← Nat.add_mod]
  have gap : decide (fold 17 d ≤ 4) = decide (d ≤ 4) := by
    rcases fold_small d with h|h
    · rw [← h]
    · simp [show ¬ fold 17 d ≤ 4 by omega, show ¬ d ≤ 4 by omega]
  have h := keys ⟨_,fold_lt u⟩ ⟨_,fold_lt d⟩ small
  rw [val_congr (folded u) (folded d)]
  simpa [type98, res, sum, gap] using h

private theorem slice_value (x y : Nat) (hx : 3 ≤ x) (hy : 3 ≤ y) :
    slice x y = keyValue (type98 x y) := by
  unfold slice
  rw [correct 2 2 x y _ (by decide) (by decide) (by omega)]
  by_cases h : x ≤ y
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (ordered 2 2 x d).trans (quadrant x d hx).1
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show y ≤ x by omega)
    rw [pred_swap, ordered]
    exact (quadrant y d hy).2

theorem classifiedThree : ClassifiedFrom 3 := by
  intro x y u v hx hy hu hv same
  rw [slice_value x y hx hy, slice_value u v hu hv, same]

theorem failsTwo : ¬ ClassifiedFrom 2 := by
  intro h
  have eqn := h 2 7 2 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have diff : slice 2 7 ≠ slice 2 14 := by
    unfold slice
    rw [correct 2 2 2 7 _ (by decide) (by decide) (by decide),
        correct 2 2 2 14 _ (by decide) (by decide) (by decide)]
    decide +kernel
  exact diff eqn

theorem mono {k n : Nat} (le : k ≤ n) (h : ClassifiedFrom k) : ClassifiedFrom n := by
  intro x y u v hx hy hu hv
  exact h x y u v (Nat.le_trans le hx) (Nat.le_trans le hy) (Nat.le_trans le hu) (Nat.le_trans le hv)

theorem resolution : Spec.Statement := by
  refine ⟨fun h => failsTwo (mono (by decide : 0 ≤ 2) h), ?_⟩
  intro k
  constructor
  · intro h
    by_cases hk : 3 ≤ k
    · exact hk
    · exact False.elim (failsTwo (mono (by omega : k ≤ 2) h))
  · intro hk
    exact mono hk classifiedThree

end Proof
