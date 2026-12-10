module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.Spec
public import MathsConjectures.Problems.BoardGameParking52.Proof

@[expose] public section

/-!
# Universal Motzkin Formula for Backgammon Parking Functions (Solution)

Supplies a complete pure-`Init` Lean 4.35.0 proof of `BoardGameParking52.universal_motzkin_formula`
using only the three standard axioms `[propext, Quot.sound, Classical.choice]`.
-/

namespace BoardGameParking52

theorem universal_motzkin_formula : Spec.Statement :=
  Proof.resolution

end BoardGameParking52
