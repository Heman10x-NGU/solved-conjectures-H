module

public import Init
public import MathsConjectures.Problems.TemporalFairness3x8.Spec
public import MathsConjectures.Problems.TemporalFairness3x8.Proof

@[expose] public section

/-!
# Exact 3-Agent Threshold for Temporal Fair Division of Chores (Solution)

Supplies a complete pure-`Init` Lean 4.35.0 proof of `TemporalFairness3x8.tef1_exists_3x8`
using only the three standard axioms `[propext, Quot.sound, Classical.choice]`.
-/

namespace TemporalFairness3x8

theorem tef1_exists_3x8 : Spec.Statement :=
  Proof.resolution

end TemporalFairness3x8
