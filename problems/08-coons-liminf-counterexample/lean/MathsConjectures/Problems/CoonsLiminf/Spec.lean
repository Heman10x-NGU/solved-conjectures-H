module

public import Init

@[expose] public section

namespace Spec

/-- Auxiliary bounded-expansion counter.  The first `Nat` argument is structural
recursion fuel; the second is the target sum.  At a positive target, the least
significant digit `d` is forced to be congruent to the target modulo `ℓ`, and
the remaining digits are a bounded expansion of `(n - d) / ℓ`.  The zero target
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
`n = Σᵢ dᵢ ℓⁱ` with every digit `0 ≤ dᵢ ≤ k`.  The fuel `n + 1` is more than
the depth of any such expansion for the radix uses in this problem; the proof
development establishes the corresponding fuel-independence recurrence rather
than relying on computation. -/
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

-- Positive compile-time controls: small values agree with direct enumeration.
example : bCount 2 2 2 = 2 := by decide
example : bCount 2 2 3 = 1 := by decide

-- Negative compile-time controls: the counter neither drops one of the two
-- small expansions nor counts an impossible extra expansion.
example : ¬ bCount 2 2 2 = 1 := by decide
example : ¬ bCount 2 2 3 = 2 := by decide

end Spec
