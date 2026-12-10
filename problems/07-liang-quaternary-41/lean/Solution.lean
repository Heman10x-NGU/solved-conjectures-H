module

public import Init
public import MathsConjectures.Problems.LiangQuaternary41.Spec
public import MathsConjectures.Problems.LiangQuaternary41.Proof

@[expose] public section

/-!
# Disproof and Sharp Threshold Repair for Kai Liang Conjecture 4.1 (Solution)

Supplies a complete pure-`Init` Lean 4.35.0 proof of `LiangQuaternary41.disproof_and_sharp_cutoff`
using only the three standard axioms `[propext, Quot.sound, Classical.choice]`.
-/

namespace LiangQuaternary41

theorem disproof_and_sharp_cutoff : Spec.Statement :=
  Proof.resolution

end LiangQuaternary41
