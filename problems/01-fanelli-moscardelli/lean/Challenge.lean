module

public import Init

@[expose] public section

/-!
# Fanelli–Moscardelli Conjecture on Approximate Stable Roommates (Challenge)

Self-contained specification and disproof target for A. Fanelli and L. Moscardelli,
*Approximately Stable Matching*, ECAI 2025 / FAIA (`doi:10.3233/FAIA251234`,
`hal-05368668`), Section 5, matching `google-deepmind/formal-conjectures`
(`FormalConjectures/Paper/ApproximatelyStableMatching.lean`,
`FanelliMoscardelli.stability_threshold_tight`).
-/

namespace Spec

/-- A possibly partial matching on `Fin n` represented as an involution; fixed points are single.
    Bit-for-bit equivalent to `Roommates.Matching (Fin n)` in `FormalConjecturesForMathlib`. -/
structure Matching (n : Nat) where
  val : Fin n → Fin n
  involutive : ∀ i : Fin n, val (val i) = i

/-- Complete strict preference profile on `Fin n`, with zero-based bijective ranks
    and each agent ranking itself last (`rank i i = n - 1`).
    Bit-for-bit equivalent to `Roommates.CompleteProfile n` in `FormalConjecturesForMathlib`. -/
structure CompleteProfile (n : Nat) where
  rank : Fin n → Fin n → Fin n
  bijective : ∀ i : Fin n,
    (∀ j₁ j₂ : Fin n, rank i j₁ = rank i j₂ → j₁ = j₂) ∧
    (∀ r : Fin n, ∃ j : Fin n, rank i j = r)
  self_last : ∀ i : Fin n, (rank i i).val + 1 = n

/-- One-based ranks (`1..n`), assigning rank `n` to being single.
    Identical to `CompleteProfile.partnerRank`. -/
def partnerRank {n : Nat} (p : CompleteProfile n) (i j : Fin n) : Nat :=
  (p.rank i j).val + 1

/-- Two distinct agents `i ≠ j` not matched to each other form a `k`-blocking pair for `μ`
    if both gain at least `k` rank positions over their current assignment.
    Identical to `Roommates.IsKBlockingPair ⊤ p.partnerRank k μ i j`. -/
def IsKBlockingPair {n : Nat} (p : CompleteProfile n) (k : Nat)
    (μ : Matching n) (i j : Fin n) : Prop :=
  i ≠ j ∧ μ.val i ≠ j ∧
  partnerRank p i j + k ≤ partnerRank p i (μ.val i) ∧
  partnerRank p j i + k ≤ partnerRank p j (μ.val j)

/-- A matching `μ` is `k`-stable for `p` if it admits no `k`-blocking pair.
    Identical to `Roommates.IsKStable ⊤ p.partnerRank k μ` (every matching is acceptable on `⊤`). -/
def IsKStable {n : Nat} (p : CompleteProfile n) (k : Nat) (μ : Matching n) : Prop :=
  ∀ i j : Fin n, ¬ IsKBlockingPair p k μ i j

/-- `k` is a universal `k`-stability bound on `n` agents: `0 < k` and every complete profile
    admits a `k`-stable matching. -/
def IsUniversalBound (n k : Nat) : Prop :=
  0 < k ∧ ∀ p : CompleteProfile n, ∃ μ : Matching n, IsKStable p k μ

/-- `k` is the exact stability threshold `K(n)` (`Roommates.stabilityThreshold n = k`):
    the least positive integer `k` that guarantees a `k`-stable matching for every complete profile. -/
def IsStabilityThreshold (n k : Nat) : Prop :=
  IsUniversalBound n k ∧ ∀ j : Nat, IsUniversalBound n j → k ≤ j

/-- **Fanelli–Moscardelli Conjecture (`FanelliMoscardelli.stability_threshold_tight`):**
    There exists `N₀ ≥ 3` such that for every `N ≥ N₀`, the universal rank-improvement
    stability threshold satisfies `K(N) = ⌈N / 2⌉ = (N + 1) / 2`.
    (We will **DISPROVE** this statement by proving `¬ Statement`, via `∀ m ≥ 3, K(2m + 1) ≤ m`.) -/
def Statement : Prop :=
  ∃ N₀ : Nat, 3 ≤ N₀ ∧ ∀ N : Nat, N₀ ≤ N → IsStabilityThreshold N ((N + 1) / 2)

end Spec

namespace FanelliMoscardelli

theorem exists_m_stable_odd (m : Nat) (hm : 3 ≤ m)
    (p : Spec.CompleteProfile (2 * m + 1)) :
    ∃ μ : Spec.Matching (2 * m + 1), Spec.IsKStable p m μ := by
  sorry

theorem stability_threshold_tight_false : ¬ Spec.Statement := by
  sorry

end FanelliMoscardelli
