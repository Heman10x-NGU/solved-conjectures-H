module

public import Init
public import MathsConjectures.Problems.LiangQuaternary41.Transfer

@[expose] public section

namespace Liang
open Spec
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def checks (a b : Nat) : Prop :=
  ∀ u d : Fin 24, val a b u d = step a b u d
instance (a b : Nat) : Decidable (checks a b) := by unfold checks; infer_instance

theorem certificate (a b : Fin 3) : checks a b := by
  rcases a with ⟨a,ha⟩
  rcases b with ⟨b,hb⟩
  change checks a b
  have A : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have B : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases A with rfl|rfl|rfl <;> rcases B with rfl|rfl|rfl <;> decide +kernel

theorem fold_lt (t : Nat) : fold 17 t < 24 := by unfold fold; split <;> omega
theorem recurrence (a b u d : Nat) (ha : a < 3) (hb : b < 3) :
    val a b u d = step a b u d := by
  rw [step_fold, val_congr (folded u) (folded d)]
  exact certificate ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,fold_lt u⟩ ⟨_,fold_lt d⟩

theorem keys : ∀ u d : Fin 24, 3 ≤ u.val →
    val 2 2 u d = keyValue (type98 u (u.val+d.val)) ∧
    val 2 2 u d = keyValue (type98 (u.val+d.val) u) := by decide +kernel

end Liang
