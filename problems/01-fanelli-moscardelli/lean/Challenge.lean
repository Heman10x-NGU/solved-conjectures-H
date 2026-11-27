module

public import Init
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Spec

@[expose] public section

/-!
# Fanelli–Moscardelli Conjecture on Approximate Stable Roommates (Challenge)

Target conjecture from A. Fanelli and L. Moscardelli, *Approximately Stable Matching*,
ECAI 2025 / FAIA (`doi:10.3233/FAIA251234`, `hal-05368668`), Section 5, and
`google-deepmind/formal-conjectures` (`FormalConjectures/Paper/ApproximatelyStableMatching.lean`,
`FanelliMoscardelli.stability_threshold_tight`).

Disproof endpoint:
1. `FanelliMoscardelli.exists_m_stable_odd`: for every `m ≥ 3`, every complete strict
   preference profile on `2 * m + 1` agents admits an `m`-stable matching.
2. `FanelliMoscardelli.stability_threshold_tight_false`: `¬ Spec.Statement`, refuting
   `∃ N₀ ≥ 3, ∀ N ≥ N₀, K(N) = (N + 1) / 2`.
-/

namespace FanelliMoscardelli

theorem exists_m_stable_odd (m : Nat) (hm : 3 ≤ m)
    (p : Spec.CompleteProfile (2 * m + 1)) :
    ∃ μ : Spec.Matching (2 * m + 1), Spec.IsKStable p m μ := by
  sorry

theorem stability_threshold_tight_false : ¬ Spec.Statement := by
  sorry

end FanelliMoscardelli
