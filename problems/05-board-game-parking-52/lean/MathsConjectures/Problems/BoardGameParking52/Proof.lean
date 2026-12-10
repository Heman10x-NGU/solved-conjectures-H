module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.Spec
public import MathsConjectures.Problems.BoardGameParking52.MotzkinRec
public import MathsConjectures.Problems.BoardGameParking52.BackgammonRev

@[expose] public section

namespace Proof

theorem resolution : Spec.Statement := by
  intro k
  refine ⟨BGP52.polyTerms k, BGP52.polyTerms_shift_bound k, ?_⟩
  have hbase : ∀ n, 0 < n → Spec.outcomeCount n (Spec.targetPerm n 0) = Spec.motzkin n :=
    BGP52.motzkin_eq_of_rec
      (fun n => Spec.outcomeCount n (Spec.targetPerm n 0))
      BGP52.revCount
      BGP52.outcomeCount_zero_eq_sum_revCount
      BGP52.revCount_1_1
      BGP52.revCount_2_1
      BGP52.revCount_2_2
      BGP52.revCount_rec_one
      BGP52.revCount_rec_ge2
  have hmain := BGP52.evalMotzkinSum_of_recurrence
    (fun m n => Spec.outcomeCount n (Spec.targetPerm n m))
    hbase
    BGP52.outcomeCount_recurrence
  intro n hkn
  exact hmain k n hkn

end Proof
