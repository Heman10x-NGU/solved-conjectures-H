module

public import Init

@[expose] public section

/-!
# Disproof and Sharp Threshold Repair for Kai Liang Conjecture 4.1 (Challenge)

Self-contained specification and resolution target for Conjecture 4.1 of Kai Liang,
*Quaternary games with infinite misère quotients* (`arXiv:2611.29198v1`, Nov 2026,
Section 4) on the misère quaternary subtraction game `0.3122`.

The conjecture asks whether the four-heap outcome slice `o(2, 2, x, y)` depends solely on
the 98-state key `(x mod 7, y mod 7, |x - y| ≤ 4)`. The main theorem
`LiangQuaternary41.disproof_and_sharp_cutoff` disproves the unrestricted statement (in fact
it already fails at `(2, 2, 2, 7)` vs `(2, 2, 2, 14)`) and establishes the exact sharp
threshold: the 98-state classification holds on `x, y ≥ k` if and only if `3 ≤ k`.
-/

namespace Spec

/-- Legal heap reductions from a single heap of size `h` in octal/quaternary game `0.3122`:
remove 1 (leaving 0 or positive), remove 2 (only leaving 0), remove 3 (leaving positive),
or remove 4 (leaving positive). -/
def smaller (h : Nat) : List Nat :=
  ([1, 2, 3, 4] : List Nat).filterMap fun s =>
    if (h == s && s <= 2) || (s < h && s != 2) then some (h-s) else none

/-- All legal single-move successor heap configurations in `0.3122`. -/
noncomputable def moves : List Nat → List (List Nat)
  | [] => []
  | h :: t => (smaller h).map (· :: t) ++ (moves t).map (h :: ·)

/-- Misère outcome evaluator (`true` = N-position / winning, `false` = P-position / losing).
Every legal move decreases the total by at least one; with fuel equal to the sum,
zero fuel is reachable only on a terminal position. -/
noncomputable def win : Nat → List Nat → Bool
  | 0, _ => true
  | k+1, p =>
    let options := moves p
    options.isEmpty || options.any (fun q => !(win k q))

/-- Misère outcome `o(2, 2, x, y)` of the four-heap position `[2, 2, x, y]` in `0.3122`. -/
noncomputable def slice (x y : Nat) : Bool := win (4+x+y) [2,2,x,y]

/-- The 98-state classification key `(x mod 7, y mod 7, |x - y| ≤ 4)`. -/
def type98 (x y : Nat) : Nat × Nat × Bool :=
  (x % 7, y % 7, decide (x-y + (y-x) ≤ 4))

/-- The 98-state key determines `o(2, 2, x, y)` across all `x, y ≥ k`. -/
def ClassifiedFrom (k : Nat) : Prop :=
  ∀ x y u v, k ≤ x → k ≤ y → k ≤ u → k ≤ v →
    type98 x y = type98 u v → slice x y = slice u v

/-- Unrestricted form of Kai Liang Conjecture 4.1 (`ClassifiedFrom 0`). -/
def OriginalConjecture : Prop := ClassifiedFrom 0

/-- Combined disproof of Kai Liang Conjecture 4.1 and exact sharp threshold repair:
`¬ ClassifiedFrom 0` and `∀ k, ClassifiedFrom k ↔ 3 ≤ k`. -/
def Statement : Prop := ¬ ClassifiedFrom 0 ∧ (∀ k, ClassifiedFrom k ↔ 3 ≤ k)

end Spec

namespace LiangQuaternary41

/-- Disproves Kai Liang Conjecture 4.1 (`arXiv:2611.29198v1`) and proves that the 98-state
rule determines `o(2, 2, x, y)` on `x, y ≥ k` if and only if `3 ≤ k`. -/
theorem disproof_and_sharp_cutoff : Spec.Statement := by
  sorry

end LiangQuaternary41
