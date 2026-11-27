module

public import Init
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Common

@[expose] public section

namespace FanelliMoscardelliDisproof

open Classical

/-! ### Setup: Counterexample profile and maximum `H_m`-matching -/

def BadProfile {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) : Prop :=
  ∀ μ : Spec.Matching (2 * m + 1), ¬ Spec.IsKStable p m μ

theorem exists_blocking_pair {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    (hbad : BadProfile p) (μ : Spec.Matching (2 * m + 1)) :
    ∃ i j : Fin (2 * m + 1), Spec.IsKBlockingPair p m μ i j :=
  Classical.byContradiction (fun hno =>
    hbad μ (fun i j hblk => hno ⟨i, j, hblk⟩))

/-- Matched vertices `W = V(M)` and unmatched vertices `U = V \ V(M)`. -/
def W {m : Nat} (M : Spec.Matching (2 * m + 1)) (i : Fin (2 * m + 1)) : Prop :=
  M.val i ≠ i

def U {m : Nat} (M : Spec.Matching (2 * m + 1)) (i : Fin (2 * m + 1)) : Prop :=
  M.val i = i

theorem W_iff_not_U {m : Nat} (M : Spec.Matching (2 * m + 1)) (i : Fin (2 * m + 1)) :
    W M i ↔ ¬ U M i := Iff.rfl

theorem U_iff_not_W {m : Nat} (M : Spec.Matching (2 * m + 1)) (i : Fin (2 * m + 1)) :
    U M i ↔ ¬ W M i := by
  unfold U W
  exact ⟨fun h hn => hn h, fun hn => Classical.byContradiction hn⟩

theorem W_M_val {m : Nat} {M : Spec.Matching (2 * m + 1)} {i : Fin (2 * m + 1)}
    (hi : W M i) : W M (M.val i) := by
  intro heq
  rw [M.involutive] at heq
  exact hi heq.symm

theorem cardP_W_even {m : Nat} (M : Spec.Matching (2 * m + 1)) :
    cardP (W M) % 2 = 0 :=
  cardP_matched_even M

theorem cardP_U_add_W {m : Nat} (M : Spec.Matching (2 * m + 1)) :
    cardP (U M) + cardP (W M) = 2 * m + 1 := by
  have h := cardP_compl (W M)
  have heq : cardP (fun i => ¬ W M i) = cardP (U M) :=
    cardP_congr (fun i => (U_iff_not_W M i).symm)
  omega

theorem cardP_U_odd {m : Nat} (M : Spec.Matching (2 * m + 1)) :
    cardP (U M) % 2 = 1 := by
  have h1 := cardP_W_even M
  have h2 := cardP_U_add_W M
  omega

/-! ### Lemma 1: Rigidity of `U` -/

theorem lemma1_U_ge_three {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M) :
    3 ≤ cardP (U M) := by
  have hodd := cardP_U_odd M
  exact Classical.byContradiction (fun hlt => by
    have h1 : cardP (U M) = 1 := by omega
    rcases exists_blocking_pair hbad M with ⟨i, j, hblk⟩
    by_cases hi : W M i
    · exact immune_no_block_left (hM.1 i hi).2.1 hblk
    · by_cases hj : W M j
      · exact immune_no_block_right (hM.1 j hj).2.1 hblk
      · have hui : U M i := (U_iff_not_W M i).mpr hi
        have huj : U M j := (U_iff_not_W M j).mpr hj
        have hne : i ≠ j := hblk.1
        have h2 : cardP (fun x => U M x ∧ x ≠ i) + 1 = cardP (U M) := cardP_erase hui
        have hpos : 0 < cardP (fun x => U M x ∧ x ≠ i) :=
          cardP_pos_iff.mpr ⟨j, huj, hne.symm⟩
        omega)

theorem lemma1_U_indep {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hM : IsMaxHmMatching p M) {a b : Fin (2 * m + 1)}
    (ha : U M a) (hb : U M b) : ¬ Hm p a b := by
  intro hab
  let P2 : Fin (2 * m + 1) → Prop := fun i => i = a ∨ i = b
  have h1 : ∀ i, P2 i → P2 ((swapMatching a b).val i) := by
    rintro i (rfl | rfl)
    · rw [swapMatching_left]; exact Or.inr rfl
    · rw [swapMatching_right]; exact Or.inl rfl
  have h2 : ∀ i, ¬ P2 i → ¬ P2 (M.val i) := by
    intro i hi hmem
    rcases hmem with heq | heq
    · have := congrArg M.val heq
      rw [M.involutive, ha] at this
      exact hi (Or.inl this)
    · have := congrArg M.val heq
      rw [M.involutive, hb] at this
      exact hi (Or.inr this)
  let M' := combineMatching P2 (swapMatching a b) M h1 h2
  have hM' : IsHmMatching p M' := by
    intro i hi
    by_cases hp : P2 i
    · rw [combineMatching_pos hp]
      rcases hp with rfl | rfl
      · rw [swapMatching_left]; exact hab
      · rw [swapMatching_right]; exact Hm_symm hab
    · rw [combineMatching_neg hp]
      rw [combineMatching_neg hp] at hi
      exact hM.1 i hi
  have hcard : matchedCard M' = matchedCard M + 2 := by
    unfold matchedCard
    have heq : cardP (fun i => M'.val i ≠ i) = cardP (fun i => W M i ∨ P2 i) := by
      apply cardP_congr
      intro i
      by_cases hp : P2 i
      · rw [combineMatching_pos hp]
        constructor
        · intro _; exact Or.inr hp
        · intro _
          rcases hp with rfl | rfl
          · rw [swapMatching_left]; exact hab.1.symm
          · rw [swapMatching_right]; exact hab.1
      · rw [combineMatching_neg hp]
        exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => False.elim (hp h'))⟩
    have hdisj : ∀ i, W M i → ¬ P2 i := by
      rintro i hw (rfl | rfl)
      · exact hw ha
      · exact hw hb
    have hp2_card : cardP P2 = 2 := by
      have h1' : cardP P2 = cardP (fun i => i = a ∨ i = b) := rfl
      rw [h1', cardP_disj_union (fun i hia hib => hab.1 (hia.symm.trans hib)),
          cardP_singleton, cardP_singleton]
    rw [heq, cardP_disj_union hdisj, hp2_card]
    rfl
  have hmax := hM.2 M' hM'
  omega

/-- Any matching extending `M` on `W` and leaving a single `s ∈ U` unmatched must block at `(s, f s)`. -/
theorem lemma1_single_U_ext_blocks {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {s : Fin (2 * m + 1)} (hs : U M s)
    (μU : Spec.Matching (2 * m + 1))
    (hμU_in : ∀ i, U M i ∧ i ≠ s → (U M (μU.val i) ∧ μU.val i ≠ s) ∧ μU.val i ≠ i)
    (hμU_out : ∀ i, ¬ (U M i ∧ i ≠ s) → μU.val i = i) :
    U M (f p s) ∧ f p s ≠ s ∧
    Spec.partnerRank p (f p s) s + m ≤ Spec.partnerRank p (f p s) (μU.val (f p s)) := by
  have h1 : ∀ i, W M i → W M (M.val i) := fun _ hi => W_M_val hi
  have h2 : ∀ i, ¬ W M i → ¬ W M (μU.val i) := by
    intro i hi
    have hui : U M i := (U_iff_not_W M i).mpr hi
    by_cases his : i = s
    · subst his
      rw [hμU_out i (fun h => h.2 rfl)]
      exact hi
    · exact (U_iff_not_W M (μU.val i)).mp (hμU_in i ⟨hui, his⟩).1.1
  let μ := combineMatching (W M) M μU h1 h2
  have hμs : μ.val s = s := by
    rw [combineMatching_neg ((U_iff_not_W M s).mp hs), hμU_out s (fun h => h.2 rfl)]
  have hμ_match : ∀ i, i ≠ s → μ.val i ≠ i := by
    intro i his
    by_cases hw : W M i
    · rw [combineMatching_pos hw]; exact hw
    · rw [combineMatching_neg hw]
      exact (hμU_in i ⟨(U_iff_not_W M i).mpr hw, his⟩).2
  rcases exists_blocking_pair hbad μ with ⟨i, j, hblk⟩
  have hnoW : ∀ x y, W M x → ¬ Spec.IsKBlockingPair p m μ x y := by
    intro x y hwx hb
    have himm : Spec.partnerRank p x (μ.val x) ≤ m := by
      rw [combineMatching_pos hwx]
      exact (hM.1 x hwx).2.1
    exact immune_no_block_left himm hb
  have hui : U M i := (U_iff_not_W M i).mpr (fun h => hnoW i j h hblk)
  have huj : U M j := (U_iff_not_W M j).mpr (fun h => hnoW j i h (isKBlockingPair_symm hblk))
  have hnoHm : ¬ Hm p i j := lemma1_U_indep hM hui huj
  have hcase : i = s ∨ j = s :=
    Classical.byContradiction (fun hboth => by
      have hi : i ≠ s := fun h => hboth (Or.inl h)
      have hj : j ≠ s := fun h => hboth (Or.inr h)
      exact hnoHm (matched_block_imp_Hm (hμ_match i hi) (hμ_match j hj) hblk))
  rcases hcase with rfl | rfl
  · have hblk' := isKBlockingPair_symm hblk
    have hjne : j ≠ i := hblk'.1
    have ⟨hf, hgain⟩ := not_Hm_single_matched_block_imp_f (hμ_match j hjne) hμs
      (fun h => hnoHm (Hm_symm h)) hblk'
    rw [combineMatching_neg ((U_iff_not_W M j).mp huj)] at hgain
    rw [← hf]
    exact ⟨huj, hjne, hgain⟩
  · have hine : i ≠ j := hblk.1
    have ⟨hf, hgain⟩ := not_Hm_single_matched_block_imp_f (hμ_match i hine) hμs hnoHm hblk
    rw [combineMatching_neg ((U_iff_not_W M i).mp hui)] at hgain
    rw [← hf]
    exact ⟨hui, hine, hgain⟩

theorem lemma1_f_mem_U {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {s : Fin (2 * m + 1)} (hs : U M s) :
    U M (f p s) ∧ f p s ≠ s ∧ Spec.partnerRank p (f p s) s ≤ m := by
  have hcard : cardP (fun i => U M i ∧ i ≠ s) + 1 = cardP (U M) := cardP_erase hs
  have hodd := cardP_U_odd M
  have heven : cardP (fun i => U M i ∧ i ≠ s) % 2 = 0 := by omega
  rcases exists_perfect_matching_on (fun i => U M i ∧ i ≠ s) heven with ⟨μU, hin, hout⟩
  have ⟨hfu, hfne, hgain⟩ := lemma1_single_U_ext_blocks hbad hM hs μU hin hout
  have hne : μU.val (f p s) ≠ f p s := (hin (f p s) ⟨hfu, hfne⟩).2
  have hle : Spec.partnerRank p (f p s) (μU.val (f p s)) ≤ 2 * m := partnerRank_ne_le p hne
  exact ⟨hfu, hfne, by omega⟩

theorem lemma1_f_rank_gap {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {s y : Fin (2 * m + 1)} (hs : U M s) (hy : U M y) (hys : y ≠ s) (hyf : y ≠ f p s) :
    Spec.partnerRank p (f p s) s + m ≤ Spec.partnerRank p (f p s) y := by
  have ⟨hfu, hfs, _⟩ := lemma1_f_mem_U hbad hM hs
  let S1 : Fin (2 * m + 1) → Prop := fun i => U M i ∧ i ≠ s
  let S2 : Fin (2 * m + 1) → Prop := fun i => S1 i ∧ i ≠ f p s
  let S3 : Fin (2 * m + 1) → Prop := fun i => S2 i ∧ i ≠ y
  have hc1 : cardP S1 + 1 = cardP (U M) := cardP_erase hs
  have hc2 : cardP S2 + 1 = cardP S1 := cardP_erase (P := S1) ⟨hfu, hfs⟩
  have hc3 : cardP S3 + 1 = cardP S2 := cardP_erase (P := S2) ⟨⟨hy, hys⟩, hyf⟩
  have hodd := cardP_U_odd M
  have heven : cardP S3 % 2 = 0 := by omega
  rcases exists_perfect_matching_on S3 heven with ⟨μ3, h3in, h3out⟩
  let P2 : Fin (2 * m + 1) → Prop := fun i => i = f p s ∨ i = y
  have hp1 : ∀ i, P2 i → P2 ((swapMatching (f p s) y).val i) := by
    rintro i (rfl | rfl)
    · rw [swapMatching_left]; exact Or.inr rfl
    · rw [swapMatching_right]; exact Or.inl rfl
  have hp2 : ∀ i, ¬ P2 i → ¬ P2 (μ3.val i) := by
    intro i hi hmem
    by_cases h3 : S3 i
    · have h3' := (h3in i h3).1
      rcases hmem with heq | heq
      · exact h3'.1.2 heq
      · exact h3'.2 heq
    · rw [h3out i h3] at hmem
      exact hi hmem
  let μU := combineMatching P2 (swapMatching (f p s) y) μ3 hp1 hp2
  have hμU_in : ∀ i, S1 i → S1 (μU.val i) ∧ μU.val i ≠ i := by
    intro i hi
    by_cases hp : P2 i
    · rw [combineMatching_pos hp]
      rcases hp with rfl | rfl
      · rw [swapMatching_left]; exact ⟨⟨hy, hys⟩, hyf⟩
      · rw [swapMatching_right]; exact ⟨⟨hfu, hfs⟩, hyf.symm⟩
    · rw [combineMatching_neg hp]
      have h3 : S3 i := ⟨⟨hi, fun h => hp (Or.inl h)⟩, fun h => hp (Or.inr h)⟩
      have ⟨ha, hb⟩ := h3in i h3
      exact ⟨ha.1.1, hb⟩
  have hμU_out : ∀ i, ¬ S1 i → μU.val i = i := by
    intro i hns
    have hnp : ¬ P2 i := by
      rintro (rfl | rfl)
      · exact hns ⟨hfu, hfs⟩
      · exact hns ⟨hy, hys⟩
    have hn3 : ¬ S3 i := fun h => hns h.1.1
    rw [combineMatching_neg hnp, h3out i hn3]
  have ⟨_, _, hgain⟩ := lemma1_single_U_ext_blocks hbad hM hs μU hμU_in hμU_out
  have hval : μU.val (f p s) = y := by
    rw [combineMatching_pos (Or.inl rfl), swapMatching_left]
  rw [hval] at hgain
  exact hgain

theorem lemma1_f_inj_on_U {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {s₁ s₂ : Fin (2 * m + 1)} (h₁ : U M s₁) (h₂ : U M s₂)
    (heq : f p s₁ = f p s₂) : s₁ = s₂ :=
  Classical.byContradiction (fun hne => by
    have ⟨_, _, hr1⟩ := lemma1_f_mem_U hbad hM h₁
    have ⟨_, hfs2, hr2⟩ := lemma1_f_mem_U hbad hM h₂
    rw [← heq] at hr2 hfs2
    have hgap := lemma1_f_rank_gap hbad hM h₁ h₂ (fun h => hne h.symm) hfs2.symm
    have hpos := partnerRank_pos p (f p s₁) s₁
    omega)

theorem lemma1_f_surj_on_U {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {x : Fin (2 * m + 1)} (hx : U M x) :
    ∃ s : Fin (2 * m + 1), U M s ∧ f p s = x := by
  let Im : Fin (2 * m + 1) → Prop := fun y => ∃ s, U M s ∧ f p s = y
  have hsub : ∀ y, Im y → U M y := by
    rintro y ⟨s, hs, rfl⟩
    exact (lemma1_f_mem_U hbad hM hs).1
  have hle1 : cardP Im ≤ cardP (U M) := cardP_mono hsub
  have hle2 : cardP (U M) ≤ cardP Im :=
    cardP_le_of_inj (f p) (fun s hs => ⟨s, hs, rfl⟩)
      (fun s₁ s₂ h₁ h₂ heq => lemma1_f_inj_on_U hbad hM h₁ h₂ heq)
  exact cardP_sub_eq_of_eq hsub (by omega) x hx

theorem lemma1_f_no_two_cycle {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {x : Fin (2 * m + 1)} (hx : U M x) :
    f p (f p x) ≠ x := by
  intro heq
  have ⟨hfx, _, _⟩ := lemma1_f_mem_U hbad hM hx
  have ⟨_, _, hr⟩ := lemma1_f_mem_U hbad hM hfx
  rw [heq, partnerRank_f] at hr
  omega

theorem lemma1_rank_pred {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {s : Fin (2 * m + 1)} (hs : U M s) :
    Spec.partnerRank p (f p s) s = 1 := by
  have ⟨hfu, _, _⟩ := lemma1_f_mem_U hbad hM hs
  have ⟨hffu, hffne, _⟩ := lemma1_f_mem_U hbad hM hfu
  have hne_s : f p (f p s) ≠ s := lemma1_f_no_two_cycle hbad hM hs
  have hgap := lemma1_f_rank_gap hbad hM hs hffu hne_s hffne
  rw [partnerRank_f] at hgap
  have hpos := partnerRank_pos p (f p s) s
  omega

theorem lemma1_rank_other_U {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {s z : Fin (2 * m + 1)} (hs : U M s) (hz : U M z)
    (hzs : z ≠ s) (hzx : z ≠ f p s) (hzfx : z ≠ f p (f p s)) :
    m + 2 ≤ Spec.partnerRank p (f p s) z := by
  have hgap := lemma1_f_rank_gap hbad hM hs hz hzs hzx
  rw [lemma1_rank_pred hbad hM hs] at hgap
  have hne : Spec.partnerRank p (f p s) z ≠ m + 1 := fun h =>
    hzfx ((f_eq_iff p (f p s) z).mpr h)
  omega

theorem lemma1_U_top_m_in_W {m : Nat} (hm : 1 ≤ m) {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {x : Fin (2 * m + 1)} (hx : U M x) :
    cardP (fun w => W M w ∧ Spec.partnerRank p x w ≤ m) = m - 1 := by
  rcases lemma1_f_surj_on_U hbad hM hx with ⟨s, hs, rfl⟩
  have hpred : Spec.partnerRank p (f p s) s = 1 := lemma1_rank_pred hbad hM hs
  have hno_other_U : ∀ z, U M z → Spec.partnerRank p (f p s) z ≤ m → z = s := by
    intro z hz hrz
    exact Classical.byContradiction (fun hzs => by
      by_cases hzx : z = f p s
      · rw [hzx, partnerRank_self] at hrz; omega
      · by_cases hzfx : z = f p (f p s)
        · rw [hzfx, partnerRank_f] at hrz; omega
        · have hge := lemma1_rank_other_U hbad hM hs hz hzs hzx hzfx
          omega)
  have htot := cardP_partnerRank_le p (f p s) m (by omega)
  have hsplit := cardP_split (fun z => Spec.partnerRank p (f p s) z ≤ m) (W M)
  have hU_part : cardP (fun z => Spec.partnerRank p (f p s) z ≤ m ∧ ¬ W M z) = 1 := by
    have h1 : cardP (fun z => Spec.partnerRank p (f p s) z ≤ m ∧ ¬ W M z) =
        cardP (fun z => z = s) := by
      apply cardP_congr
      intro z
      constructor
      · rintro ⟨hrz, hnw⟩
        exact hno_other_U z ((U_iff_not_W M z).mpr hnw) hrz
      · intro heq
        rw [heq]
        exact ⟨by omega, (U_iff_not_W M s).mp hs⟩
    rw [h1, cardP_singleton]
  have hW_part : cardP (fun z => Spec.partnerRank p (f p s) z ≤ m ∧ W M z) =
      cardP (fun w => W M w ∧ Spec.partnerRank p (f p s) w ≤ m) :=
    cardP_congr (fun _ => And.comm)
  omega

/-! ### Lemma 2: Global `H_m`-isolation of `U` and size bounds -/

theorem lemma2_U_Hm_isolated {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {u z : Fin (2 * m + 1)} (hu : U M u) : ¬ Hm p u z := by
  intro huz
  by_cases hzu : U M z
  · exact lemma1_U_indep hM hu hzu huz
  · have hzw : W M z := (W_iff_not_U M z).mpr hzu
    let z' := M.val z
    have hz'w : W M z' := W_M_val hzw
    have huz' : u ≠ z' := fun h => hz'w (h ▸ hu)
    have hzz' : z ≠ z' := fun h => hzw h.symm
    let Q : Fin (2 * m + 1) → Prop := fun i => i = u ∨ i = z ∨ i = z'
    have hswap_in : ∀ i, Q i → Q ((swapMatching u z).val i) := by
      rintro i (rfl | rfl | rfl)
      · rw [swapMatching_left]; exact Or.inr (Or.inl rfl)
      · rw [swapMatching_right]; exact Or.inl rfl
      · rw [swapMatching_other huz'.symm hzz'.symm]; exact Or.inr (Or.inr rfl)
    have hM_out : ∀ i, ¬ Q i → ¬ Q (M.val i) := by
      intro i hnq hmem
      rcases hmem with heq | heq | heq
      · have := congrArg M.val heq
        rw [M.involutive, hu] at this
        exact hnq (Or.inl this)
      · have := congrArg M.val heq
        rw [M.involutive] at this
        exact hnq (Or.inr (Or.inr this))
      · have := congrArg M.val heq
        rw [M.involutive] at this
        have hmz' : M.val z' = z := M.involutive z
        rw [hmz'] at this
        exact hnq (Or.inr (Or.inl this))
    let M' := combineMatching Q (swapMatching u z) M hswap_in hM_out
    have hM'_hm : IsHmMatching p M' := by
      intro i hi
      by_cases hq : Q i
      · rw [combineMatching_pos hq]
        rw [combineMatching_pos hq] at hi
        rcases hq with rfl | rfl | rfl
        · rw [swapMatching_left]; exact huz
        · rw [swapMatching_right]; exact Hm_symm huz
        · rw [swapMatching_other huz'.symm hzz'.symm] at hi
          exact False.elim (hi rfl)
      · rw [combineMatching_neg hq]
        rw [combineMatching_neg hq] at hi
        exact hM.1 i hi
    have hU'_iff : ∀ i, U M' i ↔ (U M i ∧ i ≠ u) ∨ i = z' := by
      intro i
      unfold U
      by_cases hq : Q i
      · rw [combineMatching_pos hq]
        rcases hq with rfl | rfl | rfl
        · rw [swapMatching_left]
          exact ⟨fun h => False.elim (huz.1 h.symm), fun h => h.elim (fun h1 => False.elim (h1.2 rfl)) (fun h2 => False.elim (huz' h2))⟩
        · rw [swapMatching_right]
          exact ⟨fun h => False.elim (huz.1 h), fun h => h.elim (fun h1 => False.elim (hzu h1.1)) (fun h2 => False.elim (hzz' h2))⟩
        · rw [swapMatching_other huz'.symm hzz'.symm]
          exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
      · rw [combineMatching_neg hq]
        have hiu : i ≠ u := fun h => hq (Or.inl h)
        have hiz' : i ≠ z' := fun h => hq (Or.inr (Or.inr h))
        exact ⟨fun h => Or.inl ⟨h, hiu⟩, fun h => h.elim (fun h1 => h1.1) (fun h2 => False.elim (hiz' h2))⟩
    have hcardU' : cardP (U M') = cardP (U M) := by
      rw [cardP_congr hU'_iff]
      have hnot : ¬ (U M z' ∧ z' ≠ u) := fun h => hz'w h.1
      rw [cardP_insert hnot, cardP_erase hu]
    have hcardW' : matchedCard M' = matchedCard M := by
      have h1 := cardP_U_add_W M'
      have h2 := cardP_U_add_W M
      unfold matchedCard W at *
      omega
    have hM'_max : IsMaxHmMatching p M' :=
      ⟨hM'_hm, fun M'' hM'' => hcardW'.symm ▸ hM.2 M'' hM''⟩
    rcases lemma1_f_surj_on_U hbad hM hu with ⟨v, hv, hfv⟩
    have hvu : v ≠ u := by
      intro heq
      rw [heq] at hfv
      exact (lemma1_f_mem_U hbad hM hu).2.1 hfv
    have hv' : U M' v := (hU'_iff v).mpr (Or.inl ⟨hv, hvu⟩)
    have hfu' : U M' u := hfv ▸ (lemma1_f_mem_U hbad hM'_max hv').1
    rcases (hU'_iff u).mp hfu' with ⟨_, hne⟩ | heq
    · exact hne rfl
    · exact huz' heq

theorem lemma2_L_le {m : Nat} (hm : 3 ≤ m) {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M) :
    cardP (U M) ≤ m + 1 := by
  have hdc := double_count (U M) (W M) (fun u w => Spec.partnerRank p u w ≤ m)
  have hlhs : sumP (U M) (fun u => cardP (fun w => W M w ∧ Spec.partnerRank p u w ≤ m)) =
      cardP (U M) * (m - 1) := by
    rw [sumP_congr (fun u hu => lemma1_U_top_m_in_W (by omega) hbad hM hu), sumP_const]
  have hrhs : sumP (W M) (fun w => cardP (fun u => U M u ∧ Spec.partnerRank p u w ≤ m)) ≤
      cardP (W M) * m := by
    rw [← sumP_const (W M) m]
    apply sumP_le
    intro w hw
    have hsub : ∀ u, (U M u ∧ Spec.partnerRank p u w ≤ m) →
        (m + 1 ≤ Spec.partnerRank p w u ∧ Spec.partnerRank p w u ≤ 2 * m) := by
      rintro u ⟨hu, hruw⟩
      have hne : u ≠ w := fun h => hw (h ▸ hu)
      have hno : ¬ Hm p u w := lemma2_U_Hm_isolated hbad hM hu
      have hge : m + 1 ≤ Spec.partnerRank p w u :=
        Classical.byContradiction (fun hlt => hno ⟨hne, hruw, by omega⟩)
      have hle : Spec.partnerRank p w u ≤ 2 * m := partnerRank_ne_le p hne
      exact ⟨hge, hle⟩
    have h1 := cardP_mono hsub
    have h2 := cardP_partnerRank_range p w (m + 1) (2 * m) (by omega) (by omega) (by omega)
    omega
  have hsum := cardP_U_add_W M
  have hineq : cardP (U M) * (m - 1) ≤ cardP (W M) * m := by omega
  have h1 : cardP (U M) * (m - 1) + cardP (U M) * m ≤ (cardP (W M) + cardP (U M)) * m := by
    rw [Nat.add_mul]
    omega
  have h2 : cardP (U M) * (m - 1) + cardP (U M) * m = cardP (U M) * (2 * m - 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have h3 : (cardP (W M) + cardP (U M)) * m = (2 * m + 1) * m := by
    have : cardP (W M) + cardP (U M) = 2 * m + 1 := by omega
    rw [this]
  have h4 : cardP (U M) * (2 * m - 1) ≤ (2 * m + 1) * m := by omega
  exact Classical.byContradiction (fun hgt => by
    have hge : m + 2 ≤ cardP (U M) := by omega
    have h5 : (m + 2) * (2 * m - 1) ≤ cardP (U M) * (2 * m - 1) := Nat.mul_le_mul_right _ hge
    have h6 : (m + 2) * (2 * m - 1) ≤ (2 * m + 1) * m := Nat.le_trans h5 h4
    have h7 : (m + 2) * (2 * m - 1) + (m + 2) = (m + 2) * (2 * m) := by
      rw [← Nat.mul_succ]; congr 1; omega
    have h8 : (m + 2) * (2 * m) = 2 * (m * m) + 4 * m := by
      rw [Nat.add_mul]
      have ha : m * (2 * m) = 2 * (m * m) := by rw [Nat.mul_left_comm]
      have hb : 2 * (2 * m) = 4 * m := by omega
      omega
    have h9 : (2 * m + 1) * m = 2 * (m * m) + m := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega)

theorem lemma2_cardW_ge_four {m : Nat} (hm : 3 ≤ m) {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M) :
    4 ≤ cardP (W M) := by
  have hL := lemma2_L_le hm hbad hM
  have hsum := cardP_U_add_W M
  have heven := cardP_W_even M
  omega

/-! ### Lemma 3: Block-free pairing of `U \ {u}` against any single `s ∈ W` -/

theorem lemma3_block_free_U {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {u s : Fin (2 * m + 1)} (hu : U M u) (hs : W M s) :
    ∃ μU : Spec.Matching (2 * m + 1),
      (∀ i, U M i ∧ i ≠ u → (U M (μU.val i) ∧ μU.val i ≠ u) ∧ μU.val i ≠ i) ∧
      (∀ i, ¬ (U M i ∧ i ≠ u) → μU.val i = i) ∧
      (∀ μ : Spec.Matching (2 * m + 1),
        (∀ i, U M i ∧ i ≠ u → μ.val i = μU.val i) →
        μ.val s = s →
        (∀ i, i ≠ s → μ.val i ≠ i) →
        ∀ a z, U M a → a ≠ u → ¬ Spec.IsKBlockingPair p m μ a z) := by
  let S : Fin (2 * m + 1) → Prop := fun i => U M i ∧ i ≠ u
  have hcardS : cardP S + 1 = cardP (U M) := cardP_erase hu
  have hodd := cardP_U_odd M
  have hevenS : cardP S % 2 = 0 := by omega
  have hnot_fs_safe : ∀ (μ : Spec.Matching (2 * m + 1)),
      μ.val s = s → (∀ i, i ≠ s → μ.val i ≠ i) →
      ∀ a z, U M a → a ≠ f p s → ¬ Spec.IsKBlockingPair p m μ a z := by
    intro μ hμs hμm a z hau hafs hblk
    have has : a ≠ s := fun h => hs (h ▸ hau)
    have hma : μ.val a ≠ a := hμm a has
    by_cases hzs : z = s
    · subst hzs
      have ⟨hfa, _⟩ := not_Hm_single_matched_block_imp_f hma hμs
        (lemma2_U_Hm_isolated hbad hM hau) hblk
      exact hafs hfa
    · exact lemma2_U_Hm_isolated hbad hM hau
        (matched_block_imp_Hm hma (hμm z hzs) hblk)
  by_cases hfs : S (f p s)
  · -- Case 1: `v := f p s ∈ U \ {u}`. Match `v` to one of `{f v, f⁻¹ v} \ {u}`.
    let v := f p s
    have hvu : U M v := hfs.1
    rcases lemma1_f_surj_on_U hbad hM hvu with ⟨vp, hvpu, hfvp⟩
    have ⟨hfvu, hfvne, _⟩ := lemma1_f_mem_U hbad hM hvu
    have hvp_ne_v : vp ≠ v := by
      intro h; rw [h] at hfvp; exact hfvne hfvp
    have hfv_ne_vp : f p v ≠ vp := by
      intro h
      have h2 := lemma1_f_no_two_cycle hbad hM hvpu
      rw [hfvp, h] at h2
      exact h2 rfl
    have hex_v' : ∃ v', S v' ∧ v' ≠ v ∧ (v' = vp ∨ v' = f p v) := by
      by_cases h1 : vp = u
      · have h2 : f p v ≠ u := fun h => hfv_ne_vp (h.trans h1.symm)
        exact ⟨f p v, ⟨hfvu, h2⟩, hfvne, Or.inr rfl⟩
      · exact ⟨vp, ⟨hvpu, h1⟩, hvp_ne_v, Or.inl rfl⟩
    rcases hex_v' with ⟨v', hv'S, hv'ne, hv'eq⟩
    let S1 : Fin (2 * m + 1) → Prop := fun i => S i ∧ i ≠ v
    let S2 : Fin (2 * m + 1) → Prop := fun i => S1 i ∧ i ≠ v'
    have hc1 : cardP S1 + 1 = cardP S := cardP_erase (P := S) hfs
    have hc2 : cardP S2 + 1 = cardP S1 := cardP_erase (P := S1) ⟨hv'S, hv'ne⟩
    have heven2 : cardP S2 % 2 = 0 := by omega
    rcases exists_perfect_matching_on S2 heven2 with ⟨μ2, h2in, h2out⟩
    let P2 : Fin (2 * m + 1) → Prop := fun i => i = v ∨ i = v'
    have hp1 : ∀ i, P2 i → P2 ((swapMatching v v').val i) := by
      rintro i (rfl | rfl)
      · rw [swapMatching_left]; exact Or.inr rfl
      · rw [swapMatching_right]; exact Or.inl rfl
    have hp2 : ∀ i, ¬ P2 i → ¬ P2 (μ2.val i) := by
      intro i hi hmem
      by_cases h2 : S2 i
      · have h2' := (h2in i h2).1
        rcases hmem with heq | heq
        · exact h2'.1.2 heq
        · exact h2'.2 heq
      · rw [h2out i h2] at hmem
        exact hi hmem
    let μU := combineMatching P2 (swapMatching v v') μ2 hp1 hp2
    refine ⟨μU, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hp : P2 i
      · rw [combineMatching_pos hp]
        rcases hp with rfl | rfl
        · rw [swapMatching_left]; exact ⟨hv'S, hv'ne⟩
        · rw [swapMatching_right]; exact ⟨hfs, hv'ne.symm⟩
      · rw [combineMatching_neg hp]
        have h2 : S2 i := ⟨⟨hi, fun h => hp (Or.inl h)⟩, fun h => hp (Or.inr h)⟩
        have ⟨ha, hb⟩ := h2in i h2
        exact ⟨ha.1.1, hb⟩
    · intro i hns
      have hnp : ¬ P2 i := by
        rintro (rfl | rfl)
        · exact hns hfs
        · exact hns hv'S
      have hn2 : ¬ S2 i := fun h => hns h.1.1
      rw [combineMatching_neg hnp, h2out i hn2]
    · intro μ hμeq hμs hμm a z hau hanu hblk
      by_cases hav : a = v
      · subst hav
        have hμa : μ.val v = v' := by
          rw [hμeq v ⟨hau, hanu⟩, combineMatching_pos (Or.inl rfl), swapMatching_left]
        rcases hv'eq with rfl | rfl
        · have hr1 : Spec.partnerRank p v (μ.val v) = 1 := by
            rw [hμa, ← hfvp]
            exact lemma1_rank_pred hbad hM hvpu
          have hpos := partnerRank_pos p v z
          have hgain := hblk.2.2.1
          omega
        · have hrm : Spec.partnerRank p v (μ.val v) = m + 1 := by
            rw [hμa]; exact partnerRank_f p v
          have hgain := hblk.2.2.1
          have hpos := partnerRank_pos p v z
          have hrz1 : Spec.partnerRank p v z = 1 := by omega
          have hrvp1 : Spec.partnerRank p v vp = 1 := by
            rw [← hfvp]; exact lemma1_rank_pred hbad hM hvpu
          have hzeq : z = vp := partnerRank_inj p v z vp (hrz1.trans hrvp1.symm)
          have hzs : z ≠ s := fun h => hs ((hzeq ▸ h) ▸ hvpu)
          have hmz := hμm z hzs
          have hle := partnerRank_ne_le p hmz
          have hrvp : Spec.partnerRank p z v = m + 1 := by
            rw [hzeq, ← hfvp]; exact partnerRank_f p vp
          have hgain2 := hblk.2.2.2
          omega
      · exact hnot_fs_safe μ hμs hμm a z hau hav hblk
  · -- Case 2: `f p s ∉ U \ {u}`. Any perfect matching on `U \ {u}` is block-free!
    rcases exists_perfect_matching_on S hevenS with ⟨μU, hin, hout⟩
    refine ⟨μU, hin, hout, ?_⟩
    intro μ _ hμs hμm a z hau hanu hblk
    have hafs : a ≠ f p s := fun h => hfs (h ▸ ⟨hau, hanu⟩)
    exact hnot_fs_safe μ hμs hμm a z hau hafs hblk

end FanelliMoscardelliDisproof
