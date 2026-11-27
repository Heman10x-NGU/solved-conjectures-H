module

public import Init
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Spec
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Bridges

@[expose] public section

namespace FanelliMoscardelliDisproof

theorem isUniversalBound_odd (m : Nat) (hm : 3 ≤ m) :
    Spec.IsUniversalBound (2 * m + 1) m :=
  ⟨by omega, fun p => exists_m_stable_odd m hm p⟩

end FanelliMoscardelliDisproof

namespace Proof

theorem resolution : ¬ Spec.Statement := by
  rintro ⟨N₀, _, hAll⟩
  let m := max N₀ 3
  have hm3 : 3 ≤ m := Nat.le_max_right N₀ 3
  have hN0 : N₀ ≤ 2 * m + 1 := by
    have : N₀ ≤ m := Nat.le_max_left N₀ 3
    omega
  have hthresh : Spec.IsStabilityThreshold (2 * m + 1) ((2 * m + 1 + 1) / 2) :=
    hAll (2 * m + 1) hN0
  have hle : (2 * m + 1 + 1) / 2 ≤ m :=
    hthresh.2 m (FanelliMoscardelliDisproof.isUniversalBound_odd m hm3)
  omega

end Proof
