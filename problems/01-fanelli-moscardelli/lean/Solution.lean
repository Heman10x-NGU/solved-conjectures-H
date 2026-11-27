module

public import Init
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Spec
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Proof

@[expose] public section

/-!
# Fanelli–Moscardelli Conjecture — Verified Disproof (Solution)

Supplies complete pure-`Init` Lean 4.35.0 proofs of `FanelliMoscardelli.exists_m_stable_odd`
and `FanelliMoscardelli.stability_threshold_tight_false` using only the three standard axioms
`[propext, Quot.sound, Classical.choice]`.
-/

namespace FanelliMoscardelli

theorem exists_m_stable_odd (m : Nat) (hm : 3 ≤ m)
    (p : Spec.CompleteProfile (2 * m + 1)) :
    ∃ μ : Spec.Matching (2 * m + 1), Spec.IsKStable p m μ :=
  FanelliMoscardelliDisproof.exists_m_stable_odd m hm p

theorem stability_threshold_tight_false : ¬ Spec.Statement :=
  Proof.resolution

end FanelliMoscardelli
