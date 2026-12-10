module

public import Init
public import MathsConjectures.Problems.CoonsLiminf.Spec
public import MathsConjectures.Problems.CoonsLiminf.Proof

@[expose] public section

/-!
# Disproof of Universal Strict `lim inf` Separation in Coons's `ℓ`-ary Partition Problem (Solution)

Supplies a complete pure-`Init` Lean 4.35.0 proof of `CoonsLiminf.adjacent_liminf_separation_false`
using only the three standard axioms `[propext, Quot.sound, Classical.choice]`.
-/

namespace CoonsLiminf

theorem adjacent_liminf_separation_false : ¬ Spec.Statement :=
  Proof.resolution

end CoonsLiminf
