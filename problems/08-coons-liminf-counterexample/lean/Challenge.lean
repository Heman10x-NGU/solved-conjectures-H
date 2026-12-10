module

public import Init

@[expose] public section

/-!
# Disproof of Universal Strict `lim inf` Separation in Coons's `ℓ`-ary Partition Problem (Challenge)

Self-contained specification and disproof target for the Section 3 (*Further remarks*)
open question of Michael Coons, *The Calkin–Wilf problems on `ℓ`-ary partition functions*
(`arXiv:2611.08109v1`, 5 Nov 2026).

Immediately after establishing strict separation of adjacent upper logarithmic growth
exponents (`lim sup`), Coons asked what happens to the limit inferiors. The main theorem
`CoonsLiminf.adjacent_liminf_separation_false` proves `¬ Spec.Statement`: at radix `ℓ = 4`
with adjacent digit caps `k = 8` and `k + 1 = 9`, both `b_{4,8}` and `b_{4,9}` satisfy
`b_{4,8}(4^t - 1) = b_{4,9}(4^t - 1) = 2^(t - 1)` along every valley and
`n ≤ 16 · b_{4,8}(n)^2`, so both lower logarithmic growth exponents collapse to `1/2`.
-/

namespace Spec

/-- Auxiliary bounded-expansion counter. The first `Nat` argument is structural
recursion fuel; the second is the target sum. At a positive target, the least
significant digit `d` is forced to be congruent to the target modulo `ℓ`, and
the remaining digits are a bounded expansion of `(n - d) / ℓ`. The zero target
has exactly one finite-support expansion. -/
noncomputable def countAux (ℓ k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 1
  | fuel + 1, n + 1 =>
      ((List.range (k + 1)).map fun d =>
        if d ≤ n + 1 ∧ d % ℓ = (n + 1) % ℓ then
          countAux ℓ k fuel ((n + 1 - d) / ℓ)
        else
          0).sum

/-- `bCount ℓ k n` is the number of finite-support expansions
`n = Σᵢ dᵢ ℓⁱ` with every digit `0 ≤ dᵢ ≤ k`. The fuel `n + 1` exceeds
the depth of any such expansion for `ℓ ≥ 2`. -/
noncomputable def bCount (ℓ k n : Nat) : Nat :=
  countAux ℓ k (n + 1) n

/-- Universal strict separation of adjacent lower logarithmic growth exponents,
expressed without real numbers through rational separators `a/b < c/d`.
The first clause is the infinitely-often upper bound for the lower-capped
sequence, and the second clause is the eventual lower bound for the
higher-capped sequence. -/
def Statement : Prop :=
  ∀ ℓ k : Nat, 2 ≤ ℓ → ℓ - 1 ≤ k →
    ∃ a b c d : Nat,
      0 < b ∧ 0 < d ∧ a * d < c * b ∧
      (∀ N : Nat, ∃ n : Nat, N ≤ n ∧ (bCount ℓ k n) ^ b ≤ n ^ a) ∧
      (∃ N : Nat, ∀ n : Nat, N ≤ n → n ^ c ≤ (bCount ℓ (k + 1) n) ^ d)

end Spec

namespace CoonsLiminf

/-- Disproves universal strict separation of adjacent `lim inf` logarithmic growth exponents
in Coons's `ℓ`-ary partition problem (`arXiv:2611.08109v1`, Section 3) via `(ℓ, k) = (4, 8)`,
where both lower growth exponents equal `1/2`. -/
theorem adjacent_liminf_separation_false : ¬ Spec.Statement := by
  sorry

end CoonsLiminf
