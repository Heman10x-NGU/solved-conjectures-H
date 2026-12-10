module

public import Init
public import MathsConjectures.Problems.LiuMdsEvenAll.Spec
public import MathsConjectures.Problems.LiuMdsEvenAll.Proof

@[expose] public section

/-!
# Complete Even-q Classification of Self-Orthogonal `[q + 2, 3, q]` MDS Codes (Solution)

Supplies a complete pure-`Init` Lean 4.35.0 proof of `LiuMdsEvenAll.even_q_classification`
using only the three standard axioms `[propext, Quot.sound, Classical.choice]`.
-/

namespace LiuMdsEvenAll

theorem even_q_classification : Spec.Statement :=
  Proof.resolution

end LiuMdsEvenAll
