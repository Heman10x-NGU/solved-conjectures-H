module

public import Std
public import MathsConjectures.Problems.BlakeQuaternion5_2.Spec
public import MathsConjectures.Problems.BlakeQuaternion5_2.Proof

@[expose] public section

/-!
# Proof of Sam Blake's Conjecture 5.2 on Unit Quaternion Sequences (Solution)

Supplies a complete constructive Lean 4.35.0 proof of `BlakeQuaternion5_2.no_noncentral_twist`
using only `[propext, Quot.sound]` (zero `Classical.choice`, zero Mathlib).
-/

namespace BlakeQuaternion5_2

theorem no_noncentral_twist : Spec.Statement :=
  Proof.resolution

end BlakeQuaternion5_2
