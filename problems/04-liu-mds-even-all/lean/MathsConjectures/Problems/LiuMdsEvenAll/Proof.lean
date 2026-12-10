module

public import Init
public import MathsConjectures.Problems.LiuMdsEvenAll.Spec
public import MathsConjectures.Problems.LiuMdsEvenAll.TranslationBranch
public import MathsConjectures.Problems.LiuMdsEvenAll.SmallCerts
public import MathsConjectures.Problems.LiuMdsEvenAll.SmallImpossibility

@[expose] public section

namespace Proof
open Spec

theorem resolution : Spec.Statement := by
  intro m hm K
  constructor
  · intro hhas
    apply Classical.byContradiction
    intro hlt
    have hm23 : m = 2 ∨ m = 3 := by omega
    rcases hm23 with rfl | rfl
    · exact LiuMdsEvenAll.SmallImpossibility.noCode_4 K hhas
    · exact LiuMdsEvenAll.SmallImpossibility.noCode_8 K hhas
  · intro hm4
    match m with
    | 0 | 1 | 2 | 3 => omega
    | 4 => exact LiuMdsEvenAll.SmallCerts.hasCode_16 K
    | 5 => exact LiuMdsEvenAll.TranslationBranch.translation_hasCode 5 (Or.inl ⟨by decide, by decide⟩) K
    | 6 => exact LiuMdsEvenAll.SmallCerts.hasCode_64 K
    | n + 7 =>
      have hpar : (n + 7) % 2 = 1 ∨ (n + 7) % 2 = 0 := by omega
      rcases hpar with hodd | heven
      · exact LiuMdsEvenAll.TranslationBranch.translation_hasCode (n + 7) (Or.inl ⟨by omega, hodd⟩) K
      · have h8 : 8 ≤ n + 7 := by omega
        exact LiuMdsEvenAll.TranslationBranch.translation_hasCode (n + 7) (Or.inr ⟨h8, heven⟩) K

end Proof
