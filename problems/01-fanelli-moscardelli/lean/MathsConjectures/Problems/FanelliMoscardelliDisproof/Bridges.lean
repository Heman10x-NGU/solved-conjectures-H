module

public import Init
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Components

@[expose] public section

namespace FanelliMoscardelliDisproof

open Classical

/-! ### Master 1-Bridge Blocking Lemma (powers Lemmas 6, 7, and 9) -/

theorem master_bridge_blocks {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {u w x y s : Fin (2 * m + 1)}
    (hu : U M u) (hw : W M w) (hx : W M x) (hy : W M y) (hs : W M s)
    (hwx : w ≠ x) (hwy : w ≠ y) (hws : w ≠ s)
    (hxy : x ≠ y) (hxs : x ≠ s) (hys : y ≠ s)
    (himm_x : Spec.partnerRank p x y ≤ m)
    (hpm : HasHmPM p (fun i => W M i ∧ i ≠ w ∧ i ≠ x ∧ i ≠ y ∧ i ≠ s)) :
    (u = f p s ∧ Spec.partnerRank p u s + m ≤ Spec.partnerRank p u w) ∨
    (Spec.partnerRank p w s + m ≤ Spec.partnerRank p w u ∧ Spec.partnerRank p s w ≤ m + 1 ∧
      (¬ Hm p w s → w = f p s)) ∨
    (Spec.partnerRank p y s + m ≤ Spec.partnerRank p y x ∧ Spec.partnerRank p s y ≤ m + 1 ∧
      (¬ Hm p y s → y = f p s)) ∨
    (Hm p w y ∧ Spec.partnerRank p w y + m ≤ Spec.partnerRank p w u ∧
      Spec.partnerRank p y w + m ≤ Spec.partnerRank p y x) := by
  rcases hpm with ⟨ν, hνin, hνout⟩
  rcases lemma3_block_free_U hbad hM hu hs with ⟨μU, hμU_in, hμU_out, hμU_safe⟩
  let SU : Fin (2 * m + 1) → Prop := fun i => U M i ∧ i ≠ u
  let SW : Fin (2 * m + 1) → Prop := fun i => W M i ∧ i ≠ w ∧ i ≠ x ∧ i ≠ y ∧ i ≠ s
  have huw : u ≠ w := fun h => hw (h ▸ hu)
  have hux : u ≠ x := fun h => hx (h ▸ hu)
  have huy : u ≠ y := fun h => hy (h ▸ hu)
  have hus : u ≠ s := fun h => hs (h ▸ hu)
  -- Step 1: combine `μU` on `SU` with `ν` on `SW`
  have hr1 : ∀ i, SU i → SU (μU.val i) := fun i hi => (hμU_in i hi).1
  have hr2 : ∀ i, ¬ SU i → ¬ SU (ν.val i) := by
    intro i hi hmem
    by_cases hswi : SW i
    · exact (hνin i hswi).1.1 hmem.1
    · rw [hνout i hswi] at hmem; exact hi hmem
  let μ1 := combineMatching SU μU ν hr1 hr2
  have hμ1_SU : ∀ i, SU i → μ1.val i = μU.val i := fun _ h => combineMatching_pos h
  have hμ1_nSU : ∀ i, ¬ SU i → μ1.val i = ν.val i := fun _ h => combineMatching_neg h
  -- Step 2: add swap `(x, y)`
  let Pxy : Fin (2 * m + 1) → Prop := fun i => i = x ∨ i = y
  have hpxy1 : ∀ i, Pxy i → Pxy ((swapMatching x y).val i) := by
    rintro i (rfl | rfl)
    · rw [swapMatching_left]; exact Or.inr rfl
    · rw [swapMatching_right]; exact Or.inl rfl
  have hpxy2 : ∀ i, ¬ Pxy i → ¬ Pxy (μ1.val i) := by
    intro i hi hmem
    by_cases hsui : SU i
    · rw [hμ1_SU i hsui] at hmem
      have h1 := (hμU_in i hsui).1.1
      rcases hmem with h | h
      · exact hx (h ▸ h1)
      · exact hy (h ▸ h1)
    · rw [hμ1_nSU i hsui] at hmem
      by_cases hswi : SW i
      · have h1 := (hνin i hswi).1
        rcases hmem with h | h
        · exact h1.2.2.1 h
        · exact h1.2.2.2.1 h
      · rw [hνout i hswi] at hmem; exact hi hmem
  let μ2 := combineMatching Pxy (swapMatching x y) μ1 hpxy1 hpxy2
  have hμ2_Pxy : ∀ i, Pxy i → μ2.val i = (swapMatching x y).val i := fun _ h => combineMatching_pos h
  have hμ2_nPxy : ∀ i, ¬ Pxy i → μ2.val i = μ1.val i := fun _ h => combineMatching_neg h
  -- Step 3: add swap `(u, w)`
  let Puw : Fin (2 * m + 1) → Prop := fun i => i = u ∨ i = w
  have hpuw1 : ∀ i, Puw i → Puw ((swapMatching u w).val i) := by
    rintro i (rfl | rfl)
    · rw [swapMatching_left]; exact Or.inr rfl
    · rw [swapMatching_right]; exact Or.inl rfl
  have hpuw2 : ∀ i, ¬ Puw i → ¬ Puw (μ2.val i) := by
    intro i hi hmem
    by_cases hpxyi : Pxy i
    · rw [hμ2_Pxy i hpxyi] at hmem
      rcases hpxyi with rfl | rfl
      · rw [swapMatching_left] at hmem
        rcases hmem with h | h
        · exact huy h.symm
        · exact hwy h.symm
      · rw [swapMatching_right] at hmem
        rcases hmem with h | h
        · exact hux h.symm
        · exact hwx h.symm
    · rw [hμ2_nPxy i hpxyi] at hmem
      by_cases hsui : SU i
      · rw [hμ1_SU i hsui] at hmem
        have h1 := (hμU_in i hsui).1
        rcases hmem with h | h
        · exact h1.2 h
        · exact hw (h ▸ h1.1)
      · rw [hμ1_nSU i hsui] at hmem
        by_cases hswi : SW i
        · have h1 := (hνin i hswi).1
          rcases hmem with h | h
          · exact h1.1 (h ▸ hu)
          · exact h1.2.1 h
        · rw [hνout i hswi] at hmem; exact hi hmem
  let μ := combineMatching Puw (swapMatching u w) μ2 hpuw1 hpuw2
  have hμ_u : μ.val u = w := by rw [combineMatching_pos (Or.inl rfl), swapMatching_left]
  have hμ_w : μ.val w = u := by rw [combineMatching_pos (Or.inr rfl), swapMatching_right]
  have hμ_x : μ.val x = y := by
    have hnp : ¬ Puw x := by rintro (h | h); exact hux h.symm; exact hwx h.symm
    rw [combineMatching_neg hnp, hμ2_Pxy x (Or.inl rfl), swapMatching_left]
  have hμ_y : μ.val y = x := by
    have hnp : ¬ Puw y := by rintro (h | h); exact huy h.symm; exact hwy h.symm
    rw [combineMatching_neg hnp, hμ2_Pxy y (Or.inr rfl), swapMatching_right]
  have hμ_SU : ∀ i, SU i → μ.val i = μU.val i := by
    intro i hi
    have hnp1 : ¬ Puw i := by rintro (rfl | rfl); exact hi.2 rfl; exact hw hi.1
    have hnp2 : ¬ Pxy i := by rintro (rfl | rfl); exact hx hi.1; exact hy hi.1
    rw [combineMatching_neg hnp1, hμ2_nPxy i hnp2, hμ1_SU i hi]
  have hμ_SW : ∀ i, SW i → μ.val i = ν.val i := by
    intro i hi
    have hnp1 : ¬ Puw i := by rintro (rfl | rfl); exact hi.1 hu; exact hi.2.1 rfl
    have hnp2 : ¬ Pxy i := by rintro (rfl | rfl); exact hi.2.2.1 rfl; exact hi.2.2.2.1 rfl
    have hnsu : ¬ SU i := fun h => hi.1 h.1
    rw [combineMatching_neg hnp1, hμ2_nPxy i hnp2, hμ1_nSU i hnsu]
  have hμ_s : μ.val s = s := by
    have hnp1 : ¬ Puw s := by rintro (rfl | rfl); exact hus rfl; exact hws rfl
    have hnp2 : ¬ Pxy s := by rintro (rfl | rfl); exact hxs rfl; exact hys rfl
    have hnsu : ¬ SU s := fun h => hs h.1
    have hnsw : ¬ SW s := fun h => h.2.2.2.2 rfl
    rw [combineMatching_neg hnp1, hμ2_nPxy s hnp2, hμ1_nSU s hnsu, hνout s hnsw]
  have hμ_matched : ∀ i, i ≠ s → μ.val i ≠ i := by
    intro i his
    by_cases h1 : Puw i
    · rcases h1 with rfl | rfl
      · rw [hμ_u]; exact huw.symm
      · rw [hμ_w]; exact huw
    · by_cases h2 : Pxy i
      · rcases h2 with rfl | rfl
        · rw [hμ_x]; exact hxy.symm
        · rw [hμ_y]; exact hxy
      · by_cases hui : U M i
        · have hsui : SU i := ⟨hui, fun h => h1 (Or.inl h)⟩
          rw [hμ_SU i hsui]; exact (hμU_in i hsui).2
        · have hswi : SW i := ⟨(W_iff_not_U M i).mpr hui, fun h => h1 (Or.inr h),
            fun h => h2 (Or.inl h), fun h => h2 (Or.inr h), his⟩
          rw [hμ_SW i hswi]; exact (hνin i hswi).2.1.symm
  -- Eliminate all vertices outside `{u, w, y, s}`
  have honly : ∀ a b, Spec.IsKBlockingPair p m μ a b → a = u ∨ a = w ∨ a = y ∨ a = s := by
    intro a b hb
    by_cases hau : U M a
    · by_cases haeq : a = u
      · exact Or.inl haeq
      · exact False.elim (hμU_safe μ hμ_SU hμ_s hμ_matched a b hau haeq hb)
    · have haw : W M a := (W_iff_not_U M a).mpr hau
      by_cases haw' : a = w
      · exact Or.inr (Or.inl haw')
      by_cases hax' : a = x
      · rw [hax'] at hb
        exact False.elim (immune_no_block_left (by rw [hμ_x]; exact himm_x) hb)
      by_cases hay' : a = y
      · exact Or.inr (Or.inr (Or.inl hay'))
      by_cases has' : a = s
      · exact Or.inr (Or.inr (Or.inr has'))
      exact False.elim (immune_no_block_left
        (by rw [hμ_SW a ⟨haw, haw', hax', hay', has'⟩]; exact (hνin a ⟨haw, haw', hax', hay', has'⟩).2.2.1) hb)
  have hpair : ∀ a b, Spec.IsKBlockingPair p m μ a b →
      ((a = u ∧ b = s) ∨ (a = w ∧ b = s) ∨ (a = y ∧ b = s) ∨ (a = w ∧ b = y)) →
      (u = f p s ∧ Spec.partnerRank p u s + m ≤ Spec.partnerRank p u w) ∨
      (Spec.partnerRank p w s + m ≤ Spec.partnerRank p w u ∧ Spec.partnerRank p s w ≤ m + 1 ∧
        (¬ Hm p w s → w = f p s)) ∨
      (Spec.partnerRank p y s + m ≤ Spec.partnerRank p y x ∧ Spec.partnerRank p s y ≤ m + 1 ∧
        (¬ Hm p y s → y = f p s)) ∨
      (Hm p w y ∧ Spec.partnerRank p w y + m ≤ Spec.partnerRank p w u ∧
        Spec.partnerRank p y w + m ≤ Spec.partnerRank p y x) := by
    intro a b hb hcase
    rcases hcase with ⟨ha, hbe⟩ | ⟨ha, hbe⟩ | ⟨ha, hbe⟩ | ⟨ha, hbe⟩
    · rw [ha, hbe] at hb
      left
      have ⟨hf, hgain⟩ := not_Hm_single_matched_block_imp_f (hμ_matched u hus) hμ_s
        (lemma2_U_Hm_isolated hbad hM hu) hb
      rw [hμ_u] at hgain
      exact ⟨hf, hgain⟩
    · rw [ha, hbe] at hb
      right; left
      have h1 := hb.2.2.1; rw [hμ_w] at h1
      have ⟨_, h2⟩ := single_matched_block_ranks (hμ_matched w hws) hμ_s hb
      refine ⟨h1, h2, fun hno => (not_Hm_single_matched_block_imp_f (hμ_matched w hws) hμ_s hno hb).1⟩
    · rw [ha, hbe] at hb
      right; right; left
      have h1 := hb.2.2.1; rw [hμ_y] at h1
      have ⟨_, h2⟩ := single_matched_block_ranks (hμ_matched y hys) hμ_s hb
      refine ⟨h1, h2, fun hno => (not_Hm_single_matched_block_imp_f (hμ_matched y hys) hμ_s hno hb).1⟩
    · rw [ha, hbe] at hb
      right; right; right
      have he := matched_block_imp_Hm (hμ_matched w hws) (hμ_matched y hys) hb
      have h1 := hb.2.2.1; rw [hμ_w] at h1
      have h2 := hb.2.2.2; rw [hμ_y] at h2
      exact ⟨he, h1, h2⟩
  rcases exists_blocking_pair hbad μ with ⟨i, j, hblk⟩
  have hi4 := honly i j hblk
  have hj4 := honly j i (isKBlockingPair_symm hblk)
  rcases hi4 with hi | hi | hi | hi <;> rcases hj4 with hj | hj | hj | hj
  · exact False.elim (hblk.1 (hi.trans hj.symm))
  · exact False.elim (hblk.2.1 (by rw [hi, hj, hμ_u]))
  · exact False.elim (lemma2_U_Hm_isolated hbad hM hu
      (matched_block_imp_Hm (hμ_matched u hus) (hμ_matched y hys) (by rw [hi, hj] at hblk; exact hblk)))
  · exact hpair i j hblk (Or.inl ⟨hi, hj⟩)
  · exact False.elim (hblk.2.1 (by rw [hi, hj, hμ_w]))
  · exact False.elim (hblk.1 (hi.trans hj.symm))
  · exact hpair i j hblk (Or.inr (Or.inr (Or.inr ⟨hi, hj⟩)))
  · exact hpair i j hblk (Or.inr (Or.inl ⟨hi, hj⟩))
  · exact False.elim (lemma2_U_Hm_isolated hbad hM hu
      (matched_block_imp_Hm (hμ_matched u hus) (hμ_matched y hys)
        (by rw [hi, hj] at hblk; exact isKBlockingPair_symm hblk)))
  · exact hpair j i (isKBlockingPair_symm hblk) (Or.inr (Or.inr (Or.inr ⟨hj, hi⟩)))
  · exact False.elim (hblk.1 (hi.trans hj.symm))
  · exact hpair i j hblk (Or.inr (Or.inr (Or.inl ⟨hi, hj⟩)))
  · exact hpair j i (isKBlockingPair_symm hblk) (Or.inl ⟨hj, hi⟩)
  · exact hpair j i (isKBlockingPair_symm hblk) (Or.inr (Or.inl ⟨hj, hi⟩))
  · exact hpair j i (isKBlockingPair_symm hblk) (Or.inr (Or.inr (Or.inl ⟨hj, hi⟩)))
  · exact False.elim (hblk.1 (hi.trans hj.symm))

/-! ### Helper: `H_m`-perfect matching on `W` minus 0, 1, or 2 disjoint pairs -/

/-- Build an `H_m`-perfect matching on `W \ {w, x, y, s}` when `w ∈ R(x)` and `s ∈ R(y)`
    lie in distinct components (`¬ CompRel x y`). -/
theorem hasHmPM_cross_comp {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {w x y s : Fin (2 * m + 1)}
    (hnc : ¬ CompRel p M x y) (hrwx : R p M w x) (hrys : R p M y s) :
    HasHmPM p (fun i => W M i ∧ i ≠ w ∧ i ≠ x ∧ i ≠ y ∧ i ≠ s) := by
  have hw := hrwx.2.1; have hx := hrwx.2.2.1
  have hy := hrys.2.1; have hs := hrys.2.2.1
  have hcw : CompRel p M x w := compRel_of_Hm hx hw (Hm_symm (lemma4_R_imp_Hm hbad hM hrwx))
  have hcs : CompRel p M y s := compRel_of_Hm hy hs (lemma4_R_imp_Hm hbad hM hrys)
  have hdisj_comp : ∀ a b, CompRel p M x a → CompRel p M y b → a ≠ b := by
    intro a b hca hcb heq
    rw [heq] at hca
    exact hnc (compRel_trans hbad hM hca (compRel_symm hbad hM hcb))
  -- Build `ν₁` on `{v | CompRel x v ∧ v ≠ w ∧ v ≠ x}` and `ν₂` on `{v | CompRel y v ∧ v ≠ y ∧ v ≠ s}`,
  -- and keep `M` on everything else.
  rcases hrwx.2.2.2 with ⟨ν₁, hν₁in, hν₁out⟩
  rcases hrys.2.2.2 with ⟨ν₂, hν₂in, hν₂out⟩
  have hν₁_comp : ∀ i, CompRel p M x i → i ≠ w → i ≠ x → CompRel p M x (ν₁.val i) := by
    intro i hci hiw hix
    have h1 := hν₁in i ⟨hci.2.1, hiw, hix⟩
    exact compRel_trans hbad hM hci (compRel_of_Hm hci.2.1 h1.1.1 h1.2)
  have hν₂_comp : ∀ i, CompRel p M y i → i ≠ y → i ≠ s → CompRel p M y (ν₂.val i) := by
    intro i hci hiy his
    have h1 := hν₂in i ⟨hci.2.1, hiy, his⟩
    exact compRel_trans hbad hM hci (compRel_of_Hm hci.2.1 h1.1.1 h1.2)
  let C1 : Fin (2 * m + 1) → Prop := fun i => CompRel p M x i ∧ i ≠ w ∧ i ≠ x
  let C2 : Fin (2 * m + 1) → Prop := fun i => CompRel p M y i ∧ i ≠ y ∧ i ≠ s
  let Rest : Fin (2 * m + 1) → Prop := fun i => W M i ∧ ¬ CompRel p M x i ∧ ¬ CompRel p M y i
  have hR_in : ∀ i, Rest i → Rest (M.val i) := by
    rintro i ⟨hiw, hn1, hn2⟩
    refine ⟨W_M_val hiw, ?_, ?_⟩
    · intro h; apply hn1; have := compRel_M_right hbad hM h; rw [M.involutive] at this; exact this
    · intro h; apply hn2; have := compRel_M_right hbad hM h; rw [M.involutive] at this; exact this
  let μM := combineMatching Rest M (idMatching (2 * m + 1)) hR_in (fun _ h => h)
  have hμM_pos : ∀ i, Rest i → μM.val i = M.val i := fun _ h => combineMatching_pos h
  have hμM_neg : ∀ i, ¬ Rest i → μM.val i = i := fun _ h => combineMatching_neg h
  have hC2_in : ∀ i, C2 i → C2 (ν₂.val i) := by
    rintro i ⟨hci, hiy, his⟩
    have h1 := hν₂in i ⟨hci.2.1, hiy, his⟩
    exact ⟨hν₂_comp i hci hiy his, h1.1.2.1, h1.1.2.2⟩
  have hC2_out : ∀ i, ¬ C2 i → ¬ C2 (μM.val i) := by
    intro i hi hmem
    by_cases hr : Rest i
    · rw [hμM_pos i hr] at hmem
      exact (hR_in i hr).2.2 hmem.1
    · rw [hμM_neg i hr] at hmem; exact hi hmem
  let μ2 := combineMatching C2 ν₂ μM hC2_in hC2_out
  have hμ2_pos : ∀ i, C2 i → μ2.val i = ν₂.val i := fun _ h => combineMatching_pos h
  have hμ2_neg : ∀ i, ¬ C2 i → μ2.val i = μM.val i := fun _ h => combineMatching_neg h
  have hC1_in : ∀ i, C1 i → C1 (ν₁.val i) := by
    rintro i ⟨hci, hiw, hix⟩
    have h1 := hν₁in i ⟨hci.2.1, hiw, hix⟩
    exact ⟨hν₁_comp i hci hiw hix, h1.1.2.1, h1.1.2.2⟩
  have hC1_out : ∀ i, ¬ C1 i → ¬ C1 (μ2.val i) := by
    intro i hi hmem
    by_cases h2 : C2 i
    · rw [hμ2_pos i h2] at hmem
      exact hdisj_comp _ _ hmem.1 (hC2_in i h2).1 rfl
    · rw [hμ2_neg i h2] at hmem
      by_cases hr : Rest i
      · rw [hμM_pos i hr] at hmem
        exact (hR_in i hr).2.1 hmem.1
      · rw [hμM_neg i hr] at hmem; exact hi hmem
  let ν := combineMatching C1 ν₁ μ2 hC1_in hC1_out
  refine ⟨ν, ?_, ?_⟩
  · intro i ⟨hiw, hiw', hix, hiy, his⟩
    by_cases hc1 : CompRel p M x i
    · have h1 : C1 i := ⟨hc1, hiw', hix⟩
      rw [combineMatching_pos h1]
      have hres := hC1_in i h1
      have hhm := (hν₁in i ⟨hiw, hiw', hix⟩).2
      exact ⟨⟨hres.1.2.1, hres.2.1, hres.2.2,
              hdisj_comp _ _ hres.1 (compRel_refl hy), hdisj_comp _ _ hres.1 hcs⟩, hhm⟩
    · have hnc1 : ¬ C1 i := fun h => hc1 h.1
      rw [combineMatching_neg hnc1]
      by_cases hc2 : CompRel p M y i
      · have h2 : C2 i := ⟨hc2, hiy, his⟩
        rw [hμ2_pos i h2]
        have hres := hC2_in i h2
        have hhm := (hν₂in i ⟨hiw, hiy, his⟩).2
        exact ⟨⟨hres.1.2.1, (hdisj_comp _ _ hcw hres.1).symm,
                (hdisj_comp _ _ (compRel_refl hx) hres.1).symm, hres.2.1, hres.2.2⟩, hhm⟩
      · have hnc2 : ¬ C2 i := fun h => hc2 h.1
        have hr : Rest i := ⟨hiw, hc1, hc2⟩
        rw [hμ2_neg i hnc2, hμM_pos i hr]
        have hr' := hR_in i hr
        refine ⟨⟨hr'.1, ?_, ?_, ?_, ?_⟩, hM.1 i hiw⟩
        · intro h; exact hr'.2.1 (h ▸ hcw)
        · intro h; rw [h] at hr'; exact hr'.2.1 (compRel_refl hx)
        · intro h; rw [h] at hr'; exact hr'.2.2 (compRel_refl hy)
        · intro h; exact hr'.2.2 (h ▸ hcs)
  · intro i hns
    have hnc1 : ¬ C1 i := by
      rintro ⟨hc1, hiw', hix⟩
      exact hns ⟨hc1.2.1, hiw', hix, hdisj_comp _ _ hc1 (compRel_refl hy), hdisj_comp _ _ hc1 hcs⟩
    have hnc2 : ¬ C2 i := by
      rintro ⟨hc2, hiy, his⟩
      exact hns ⟨hc2.2.1, (hdisj_comp _ _ hcw hc2).symm, (hdisj_comp _ _ (compRel_refl hx) hc2).symm, hiy, his⟩
    have hnr : ¬ Rest i := by
      rintro ⟨hiw, hn1, hn2⟩
      refine hns ⟨hiw, ?_, ?_, ?_, ?_⟩
      · intro h; exact hn1 (h ▸ hcw)
      · intro h; rw [h] at hn1; exact hn1 (compRel_refl hx)
      · intro h; rw [h] at hn2; exact hn2 (compRel_refl hy)
      · intro h; exact hn2 (h ▸ hcs)
    rw [combineMatching_neg hnc1, hμ2_neg i hnc2, hμM_neg i hnr]

/-! ### Lemma 6: Cross-Component 1-Bridge Lemma -/

theorem lemma6_cross_bridge {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {x y w s u : Fin (2 * m + 1)}
    (hnc : ¬ CompRel p M x y) (hxy_r : Spec.partnerRank p x y ≤ m)
    (hrwx : R p M w x) (hrys : R p M y s) (hu : U M u) :
    (u = f p s ∧ Spec.partnerRank p u s + m ≤ Spec.partnerRank p u w) ∨
    (w = f p s ∧ Spec.partnerRank p w s + m ≤ Spec.partnerRank p w u) ∨
    Spec.partnerRank p y s + m ≤ Spec.partnerRank p y x := by
  have hw := hrwx.2.1; have hx := hrwx.2.2.1
  have hy := hrys.2.1; have hs := hrys.2.2.1
  have hcw : CompRel p M x w := compRel_of_Hm hx hw (Hm_symm (lemma4_R_imp_Hm hbad hM hrwx))
  have hcs : CompRel p M y s := compRel_of_Hm hy hs (lemma4_R_imp_Hm hbad hM hrys)
  have hdisj : ∀ a b, CompRel p M x a → CompRel p M y b → a ≠ b := by
    intro a b hca hcb heq; rw [heq] at hca
    exact hnc (compRel_trans hbad hM hca (compRel_symm hbad hM hcb))
  have hno_wy : ¬ Hm p w y := fun he =>
    hnc (compRel_trans hbad hM hcw (compRel_of_Hm hw hy he))
  have hno_ws : ¬ Hm p w s := fun he =>
    hnc (compRel_trans hbad hM hcw (compRel_trans hbad hM (compRel_of_Hm hw hs he) (compRel_symm hbad hM hcs)))
  have hpm := hasHmPM_cross_comp hbad hM hnc hrwx hrys
  rcases master_bridge_blocks hbad hM hu hw hx hy hs
    hrwx.1 (hdisj w y hcw (compRel_refl hy)) (hdisj w s hcw hcs)
    (hdisj x y (compRel_refl hx) (compRel_refl hy)) (hdisj x s (compRel_refl hx) hcs) hrys.1
    hxy_r hpm with h1 | ⟨h2a, _, h2c⟩ | ⟨h3, _, _⟩ | ⟨h4, _, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨h2c hno_ws, h2a⟩)
  · exact Or.inr (Or.inr h3)
  · exact False.elim (hno_wy h4)

/-- `IsK2B p M w`: `w ∈ B` and `w` lies in an isolated `K_2`-component (`R(w) = {M w}`). -/
def IsK2B {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (w : Fin (2 * m + 1)) : Prop :=
  InB p M w ∧ ∀ t, R p M w t → t = M.val w

/-- Lemma 6(2): Exception characterization for cross-component in-neighbors. -/
theorem lemma6_exception {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {x y s : Fin (2 * m + 1)}
    (hx : W M x) (hnc : ¬ CompRel p M x y) (hxy_r : Spec.partnerRank p x y ≤ m)
    (hrys : R p M y s)
    (hfail : ¬ (Spec.partnerRank p y s + m ≤ Spec.partnerRank p y x)) :
    IsK2B p M (f p s) ∧ x = M.val (f p s) := by
  -- Step 1: Every `w ∈ R(x)` must equal `f p s`.
  have hall : ∀ w, R p M x w → w = f p s := by
    intro w hrxw
    rcases exists_U_ne hbad hM (f p s) with ⟨u, hu, huf⟩
    rcases lemma6_cross_bridge hbad hM hnc hxy_r (R_symm hrxw) hrys hu with
      ⟨h1, _⟩ | ⟨h2, _⟩ | h3
    · exact False.elim (huf h1)
    · exact h2
    · exact False.elim (hfail h3)
  have hfs_eq : M.val x = f p s := hall (M.val x) (R_M_val hM hx)
  have hfw : W M (f p s) := hfs_eq ▸ W_M_val hx
  have hx_eq : x = M.val (f p s) := by rw [← hfs_eq, M.involutive]
  have hRx_only : ∀ t, R p M (f p s) t → t = M.val (f p s) := by
    intro t ht
    have hct : CompRel p M x t :=
      compRel_trans hbad hM (compRel_M_right hbad hM (compRel_refl hx))
        (hfs_eq ▸ compRel_of_Hm hfw ht.2.2.1 (lemma4_R_imp_Hm hbad hM ht))
    -- If `t ≠ x`, then `M.val t ∈ R(x)` (wait: `Hm p (M x) t → Hm p x (M t)` by Rule A!).
    have he := lemma4_R_imp_Hm hbad hM ht
    rw [← hfs_eq] at he
    have he' := lemma4_ruleA hbad hM hx ht.2.2.1 he
    have hmt : M.val t = f p s := hall (M.val t) (lemma4_Hm_imp_R hbad hM hx (W_M_val ht.2.2.1) he')
    have := congrArg M.val hmt
    rw [M.involutive] at this
    exact this
  -- Step 2: `f p s ∈ B` (if `f p s ∈ A`, pick `u ∈ U` making `f p s` immune!).
  have hB : InB p M (f p s) := by
    rcases W_split_A_B p M hfw with hA | hB
    · exfalso
      rcases hA.2 with ⟨u, hu, hru⟩
      have huf : u ≠ f p s := fun h => hfw (h ▸ hu)
      rcases lemma6_cross_bridge hbad hM hnc hxy_r (R_symm (hfs_eq ▸ R_M_val hM hx)) hrys hu with
        ⟨h1, _⟩ | ⟨_, h2⟩ | h3
      · exact huf h1
      · have hpos := partnerRank_pos p (f p s) s; omega
      · exact hfail h3
    · exact hB
  exact ⟨⟨hB, hRx_only⟩, hx_eq⟩

/-! ### Lemma 7: Intra-`K_{c, c}` 1-Bridge Lemma -/

/-- Explicit `H_m`-perfect matching on `W \ {w, x₁, x₂, s}` inside a bipartite component `K_{c, c}`. -/
theorem hasHmPM_intra_bip {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v x₁ x₂ w s : Fin (2 * m + 1)}
    (hbip : IsBipComp p M v)
    (hx₁ : SideA p M v x₁) (hx₂ : SideA p M v x₂) (hxne : x₁ ≠ x₂)
    (hw : SideB p M v w) (hs : SideB p M v s) (hwsne : w ≠ s) :
    HasHmPM p (fun i => W M i ∧ i ≠ w ∧ i ≠ x₁ ∧ i ≠ x₂ ∧ i ≠ s) := by
  have hv := hbip.1
  have hdisj := hbip.2.2.1
  have hcross := hbip.2.2.2.1
  have hmwA : SideA p M v (M.val w) := (sideA_iff_M_sideB hbad hM hv).mpr (by rw [M.involutive]; exact hw)
  have hmsA : SideA p M v (M.val s) := (sideA_iff_M_sideB hbad hM hv).mpr (by rw [M.involutive]; exact hs)
  have hmx₁B : SideB p M v (M.val x₁) := (sideA_iff_M_sideB hbad hM hv).mp hx₁
  have hmx₂B : SideB p M v (M.val x₂) := (sideA_iff_M_sideB hbad hM hv).mp hx₂
  have hmw_ne_ms : M.val w ≠ M.val s := fun h => hwsne (by
    have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
  have hmx₁_ne_mx₂ : M.val x₁ ≠ M.val x₂ := fun h => hxne (by
    have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
  -- Helper: given an explicit 0-, 1-, or 2-edge matching on `Leftover ⊆ {M w, M s, M x₁, M x₂}`,
  -- keep `M` on `Rest := W \ {w, M w, s, M s, x₁, M x₁, x₂, M x₂}`.
  let P8 : Fin (2 * m + 1) → Prop :=
    fun i => i = w ∨ i = M.val w ∨ i = s ∨ i = M.val s ∨
             i = x₁ ∨ i = M.val x₁ ∨ i = x₂ ∨ i = M.val x₂
  let Rest : Fin (2 * m + 1) → Prop := fun i => W M i ∧ ¬ P8 i
  have hR_in : ∀ i, Rest i → Rest (M.val i) := by
    rintro i ⟨hiw, hinp⟩
    refine ⟨W_M_val hiw, ?_⟩
    rintro (h | h | h | h | h | h | h | h)
    · apply hinp; right; left; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; left; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
    · apply hinp; right; right; right; left; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; right; right; left; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
    · apply hinp; right; right; right; right; right; left; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; right; right; right; right; left; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
    · apply hinp; right; right; right; right; right; right; right; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; right; right; right; right; right; right; left; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
  let μM := combineMatching Rest M (idMatching (2 * m + 1)) hR_in (fun _ h => h)
  have hμM_pos : ∀ i, Rest i → μM.val i = M.val i := fun _ h => combineMatching_pos h
  have hμM_neg : ∀ i, ¬ Rest i → μM.val i = i := fun _ h => combineMatching_neg h
  -- Helper for 1 extra edge `(a, b)` where `a ∈ SideA`, `b ∈ SideB`, `P8 a`, `P8 b`, and `a, b ∉ {w, x₁, x₂, s}`:
  have hbuild1 : ∀ (a b : Fin (2 * m + 1)),
      SideA p M v a → SideB p M v b → P8 a → P8 b →
      a ≠ w → a ≠ x₁ → a ≠ x₂ → a ≠ s →
      b ≠ w → b ≠ x₁ → b ≠ x₂ → b ≠ s →
      (∀ i, P8 i → i ≠ w → i ≠ x₁ → i ≠ x₂ → i ≠ s → i = a ∨ i = b) →
      HasHmPM p (fun i => W M i ∧ i ≠ w ∧ i ≠ x₁ ∧ i ≠ x₂ ∧ i ≠ s) := by
    intro a b haA hbB hpa hpb haw hax1 hax2 has hbw hbx1 hbx2 hbs hcov
    let E : Fin (2 * m + 1) → Prop := fun i => i = a ∨ i = b
    have he1 : ∀ i, E i → E ((swapMatching a b).val i) := by
      rintro i (rfl | rfl)
      · rw [swapMatching_left]; exact Or.inr rfl
      · rw [swapMatching_right]; exact Or.inl rfl
    have he2 : ∀ i, ¬ E i → ¬ E (μM.val i) := by
      intro i hi hmem
      by_cases hr : Rest i
      · rw [hμM_pos i hr] at hmem
        rcases hmem with h | h
        · exact (hR_in i hr).2 (h ▸ hpa)
        · exact (hR_in i hr).2 (h ▸ hpb)
      · rw [hμM_neg i hr] at hmem; exact hi hmem
    let ν := combineMatching E (swapMatching a b) μM he1 he2
    refine ⟨ν, ?_, ?_⟩
    · intro i ⟨hiw, h1, h2, h3, h4⟩
      by_cases hei : E i
      · rw [combineMatching_pos hei]
        rcases hei with ha_i | hb_i
        · rw [ha_i, swapMatching_left]; exact ⟨⟨hbB.1, hbw, hbx1, hbx2, hbs⟩, hcross a b haA hbB⟩
        · rw [hb_i, swapMatching_right]; exact ⟨⟨haA.1, haw, hax1, hax2, has⟩, Hm_symm (hcross a b haA hbB)⟩
      · have hnp8 : ¬ P8 i := fun hp => hei (hcov i hp h1 h2 h3 h4)
        have hri : Rest i := ⟨hiw, hnp8⟩
        rw [combineMatching_neg hei, hμM_pos i hri]
        have hr' := hR_in i hri
        exact ⟨⟨hr'.1, fun h => hr'.2 (Or.inl h), fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                fun h => hr'.2 (Or.inr (Or.inr (Or.inl h)))⟩, hM.1 i hiw⟩
    · intro i hns
      have hne : ¬ E i := by
        rintro (rfl | rfl)
        · exact hns ⟨haA.1, haw, hax1, hax2, has⟩
        · exact hns ⟨hbB.1, hbw, hbx1, hbx2, hbs⟩
      have hnr : ¬ Rest i := by
        rintro ⟨hiw, hinp⟩
        exact hns ⟨hiw, fun h => hinp (Or.inl h), fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                   fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                   fun h => hinp (Or.inr (Or.inr (Or.inl h)))⟩
      rw [combineMatching_neg hne, hμM_neg i hnr]
  -- Now split on whether `M w ∈ {x₁, x₂}` and `M s ∈ {x₁, x₂}`:
  have hne_AB : ∀ a b, SideA p M v a → SideB p M v b → a ≠ b :=
    fun a b ha hb heq => hdisj a ha (heq ▸ hb)
  by_cases hmw1 : M.val w = x₁
  · have hmx1 : M.val x₁ = w := by rw [← hmw1, M.involutive]
    by_cases hms2 : M.val s = x₂
    · -- 0 leftovers!
      have hmx2 : M.val x₂ = s := by rw [← hms2, M.involutive]
      refine ⟨μM, ?_, ?_⟩
      · intro i ⟨hiw, h1, h2, h3, h4⟩
        have hnp8 : ¬ P8 i := by
          rintro (rfl | h | rfl | h | rfl | h | rfl | h)
          · exact h1 rfl
          · exact h2 (h.trans hmw1)
          · exact h4 rfl
          · exact h3 (h.trans hms2)
          · exact h2 rfl
          · exact h1 (h.trans hmx1)
          · exact h3 rfl
          · exact h4 (h.trans hmx2)
        have hri : Rest i := ⟨hiw, hnp8⟩
        rw [hμM_pos i hri]
        have hr' := hR_in i hri
        exact ⟨⟨hr'.1, fun h => hr'.2 (Or.inl h), fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                fun h => hr'.2 (Or.inr (Or.inr (Or.inl h)))⟩, hM.1 i hiw⟩
      · intro i hns
        have hnr : ¬ Rest i := by
          rintro ⟨hiw, hinp⟩
          exact hns ⟨hiw, fun h => hinp (Or.inl h), fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                     fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                     fun h => hinp (Or.inr (Or.inr (Or.inl h)))⟩
        rw [hμM_neg i hnr]
    · -- 1 leftover edge `(M s, M x₂)`
      have hms1 : M.val s ≠ x₁ := fun h => hmw_ne_ms (hmw1.trans h.symm)
      have hmx2w : M.val x₂ ≠ w := fun h => hxne (by
        have := congrArg M.val h; rw [M.involutive, hmw1] at this; exact this.symm)
      have hmx2s : M.val x₂ ≠ s := fun h => hms2 (by
        have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
      apply hbuild1 (M.val s) (M.val x₂) hmsA hmx₂B
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        (hne_AB _ _ hmsA hw) hms1 hms2 (hne_AB _ _ hmsA hs)
        hmx2w (hne_AB _ _ hx₁ hmx₂B).symm (hne_AB _ _ hx₂ hmx₂B).symm hmx2s
      intro i hp h1 h2 h3 h4
      rcases hp with rfl | h | rfl | rfl | rfl | h | rfl | rfl
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 (h.trans hmw1))
      · exact False.elim (h4 rfl)
      · exact Or.inl rfl
      · exact False.elim (h2 rfl)
      · exact False.elim (h1 (h.trans hmx1))
      · exact False.elim (h3 rfl)
      · exact Or.inr rfl
  · by_cases hmw2 : M.val w = x₂
    · have hmx2 : M.val x₂ = w := by rw [← hmw2, M.involutive]
      by_cases hms1 : M.val s = x₁
      · -- 0 leftovers!
        have hmx1 : M.val x₁ = s := by rw [← hms1, M.involutive]
        refine ⟨μM, ?_, ?_⟩
        · intro i ⟨hiw, h1, h2, h3, h4⟩
          have hnp8 : ¬ P8 i := by
            rintro (rfl | h | rfl | h | rfl | h | rfl | h)
            · exact h1 rfl
            · exact h3 (h.trans hmw2)
            · exact h4 rfl
            · exact h2 (h.trans hms1)
            · exact h2 rfl
            · exact h4 (h.trans hmx1)
            · exact h3 rfl
            · exact h1 (h.trans hmx2)
          have hri : Rest i := ⟨hiw, hnp8⟩
          rw [hμM_pos i hri]
          have hr' := hR_in i hri
          exact ⟨⟨hr'.1, fun h => hr'.2 (Or.inl h), fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                  fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                  fun h => hr'.2 (Or.inr (Or.inr (Or.inl h)))⟩, hM.1 i hiw⟩
        · intro i hns
          have hnr : ¬ Rest i := by
            rintro ⟨hiw, hinp⟩
            exact hns ⟨hiw, fun h => hinp (Or.inl h), fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                       fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                       fun h => hinp (Or.inr (Or.inr (Or.inl h)))⟩
          rw [hμM_neg i hnr]
      · -- 1 leftover edge `(M s, M x₁)`
        have hms2 : M.val s ≠ x₂ := fun h => hmw_ne_ms (hmw2.trans h.symm)
        have hmx1w : M.val x₁ ≠ w := fun h => hxne (by
          have := congrArg M.val h; rw [M.involutive, hmw2] at this; exact this)
        have hmx1s : M.val x₁ ≠ s := fun h => hms1 (by
          have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
        apply hbuild1 (M.val s) (M.val x₁) hmsA hmx₁B
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          (hne_AB _ _ hmsA hw) hms1 hms2 (hne_AB _ _ hmsA hs)
          hmx1w (hne_AB _ _ hx₁ hmx₁B).symm (hne_AB _ _ hx₂ hmx₁B).symm hmx1s
        intro i hp h1 h2 h3 h4
        rcases hp with rfl | h | rfl | rfl | rfl | rfl | rfl | h
        · exact False.elim (h1 rfl)
        · exact False.elim (h3 (h.trans hmw2))
        · exact False.elim (h4 rfl)
        · exact Or.inl rfl
        · exact False.elim (h2 rfl)
        · exact Or.inr rfl
        · exact False.elim (h3 rfl)
        · exact False.elim (h1 (h.trans hmx2))
    · -- `M w ∉ {x₁, x₂}`. Check `M s`:
      have hmx1w : M.val x₁ ≠ w := fun h => hmw1 (by
        have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
      have hmx2w : M.val x₂ ≠ w := fun h => hmw2 (by
        have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
      by_cases hms1 : M.val s = x₁
      · -- 1 leftover edge `(M w, M x₂)`
        have hmx1 : M.val x₁ = s := by rw [← hms1, M.involutive]
        have hmx2s : M.val x₂ ≠ s := fun h => hxne (by
          have := congrArg M.val h; rw [M.involutive, hms1] at this; exact this.symm)
        apply hbuild1 (M.val w) (M.val x₂) hmwA hmx₂B
          (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
          (hne_AB _ _ hmwA hw) hmw1 hmw2 (hne_AB _ _ hmwA hs)
          hmx2w (hne_AB _ _ hx₁ hmx₂B).symm (hne_AB _ _ hx₂ hmx₂B).symm hmx2s
        intro i hp h1 h2 h3 h4
        rcases hp with rfl | rfl | rfl | h | rfl | h | rfl | rfl
        · exact False.elim (h1 rfl)
        · exact Or.inl rfl
        · exact False.elim (h4 rfl)
        · exact False.elim (h2 (h.trans hms1))
        · exact False.elim (h2 rfl)
        · exact False.elim (h4 (h.trans hmx1))
        · exact False.elim (h3 rfl)
        · exact Or.inr rfl
      · by_cases hms2 : M.val s = x₂
        · -- 1 leftover edge `(M w, M x₁)`
          have hmx2 : M.val x₂ = s := by rw [← hms2, M.involutive]
          have hmx1s : M.val x₁ ≠ s := fun h => hxne (by
            have := congrArg M.val h; rw [M.involutive, hms2] at this; exact this)
          apply hbuild1 (M.val w) (M.val x₁) hmwA hmx₁B
            (Or.inr (Or.inl rfl))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            (hne_AB _ _ hmwA hw) hmw1 hmw2 (hne_AB _ _ hmwA hs)
            hmx1w (hne_AB _ _ hx₁ hmx₁B).symm (hne_AB _ _ hx₂ hmx₁B).symm hmx1s
          intro i hp h1 h2 h3 h4
          rcases hp with rfl | rfl | rfl | h | rfl | rfl | rfl | h
          · exact False.elim (h1 rfl)
          · exact Or.inl rfl
          · exact False.elim (h4 rfl)
          · exact False.elim (h3 (h.trans hms2))
          · exact False.elim (h2 rfl)
          · exact Or.inr rfl
          · exact False.elim (h3 rfl)
          · exact False.elim (h4 (h.trans hmx2))
        · -- 2 leftover edges: `(M w, M x₁)` and `(M s, M x₂)`!
          have hmx1s : M.val x₁ ≠ s := fun h => hms1 (by
            have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
          have hmx2s : M.val x₂ ≠ s := fun h => hms2 (by
            have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
          let E2 : Fin (2 * m + 1) → Prop := fun i => i = M.val s ∨ i = M.val x₂
          have he2_1 : ∀ i, E2 i → E2 ((swapMatching (M.val s) (M.val x₂)).val i) := by
            rintro i (rfl | rfl)
            · rw [swapMatching_left]; exact Or.inr rfl
            · rw [swapMatching_right]; exact Or.inl rfl
          have he2_2 : ∀ i, ¬ E2 i → ¬ E2 (μM.val i) := by
            intro i hi hmem
            by_cases hr : Rest i
            · rw [hμM_pos i hr] at hmem
              rcases hmem with h | h
              · exact (hR_in i hr).2 (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact (hR_in i hr).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
            · rw [hμM_neg i hr] at hmem; exact hi hmem
          let μ2 := combineMatching E2 (swapMatching (M.val s) (M.val x₂)) μM he2_1 he2_2
          have hμ2_pos : ∀ i, E2 i → μ2.val i = (swapMatching (M.val s) (M.val x₂)).val i :=
            fun _ h => combineMatching_pos h
          have hμ2_neg : ∀ i, ¬ E2 i → μ2.val i = μM.val i := fun _ h => combineMatching_neg h
          let E1 : Fin (2 * m + 1) → Prop := fun i => i = M.val w ∨ i = M.val x₁
          have he1_1 : ∀ i, E1 i → E1 ((swapMatching (M.val w) (M.val x₁)).val i) := by
            rintro i (rfl | rfl)
            · rw [swapMatching_left]; exact Or.inr rfl
            · rw [swapMatching_right]; exact Or.inl rfl
          have he1_2 : ∀ i, ¬ E1 i → ¬ E1 (μ2.val i) := by
            intro i hi hmem
            by_cases h2i : E2 i
            · rw [hμ2_pos i h2i] at hmem
              rcases h2i with rfl | rfl
              · rw [swapMatching_left] at hmem
                rcases hmem with h | h
                · exact hne_AB _ _ hmwA hmx₂B h.symm
                · exact hmx₁_ne_mx₂ h.symm
              · rw [swapMatching_right] at hmem
                rcases hmem with h | h
                · exact hmw_ne_ms h.symm
                · exact hne_AB _ _ hmsA hmx₁B h
            · rw [hμ2_neg i h2i] at hmem
              by_cases hr : Rest i
              · rw [hμM_pos i hr] at hmem
                rcases hmem with h | h
                · exact (hR_in i hr).2 (Or.inr (Or.inl h))
                · exact (hR_in i hr).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · rw [hμM_neg i hr] at hmem; exact hi hmem
          let ν := combineMatching E1 (swapMatching (M.val w) (M.val x₁)) μ2 he1_1 he1_2
          refine ⟨ν, ?_, ?_⟩
          · intro i ⟨hiw, h1, h2, h3, h4⟩
            by_cases h1i : E1 i
            · rw [combineMatching_pos h1i]
              rcases h1i with rfl | rfl
              · rw [swapMatching_left]
                exact ⟨⟨hmx₁B.1, hmx1w, (hne_AB _ _ hx₁ hmx₁B).symm, (hne_AB _ _ hx₂ hmx₁B).symm, hmx1s⟩,
                       hcross _ _ hmwA hmx₁B⟩
              · rw [swapMatching_right]
                exact ⟨⟨hmwA.1, hne_AB _ _ hmwA hw, hmw1, hmw2, hne_AB _ _ hmwA hs⟩,
                       Hm_symm (hcross _ _ hmwA hmx₁B)⟩
            · rw [combineMatching_neg h1i]
              by_cases h2i : E2 i
              · rw [hμ2_pos i h2i]
                rcases h2i with rfl | rfl
                · rw [swapMatching_left]
                  exact ⟨⟨hmx₂B.1, hmx2w, (hne_AB _ _ hx₁ hmx₂B).symm, (hne_AB _ _ hx₂ hmx₂B).symm, hmx2s⟩,
                         hcross _ _ hmsA hmx₂B⟩
                · rw [swapMatching_right]
                  exact ⟨⟨hmsA.1, hne_AB _ _ hmsA hw, hms1, hms2, hne_AB _ _ hmsA hs⟩,
                         Hm_symm (hcross _ _ hmsA hmx₂B)⟩
              · have hnp8 : ¬ P8 i := by
                  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
                  · exact h1 rfl
                  · exact h1i (Or.inl rfl)
                  · exact h4 rfl
                  · exact h2i (Or.inl rfl)
                  · exact h2 rfl
                  · exact h1i (Or.inr rfl)
                  · exact h3 rfl
                  · exact h2i (Or.inr rfl)
                have hri : Rest i := ⟨hiw, hnp8⟩
                rw [hμ2_neg i h2i, hμM_pos i hri]
                have hr' := hR_in i hri
                exact ⟨⟨hr'.1, fun h => hr'.2 (Or.inl h),
                        fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                        fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                        fun h => hr'.2 (Or.inr (Or.inr (Or.inl h)))⟩, hM.1 i hiw⟩
          · intro i hns
            have hn1 : ¬ E1 i := by
              rintro (rfl | rfl)
              · exact hns ⟨hmwA.1, hne_AB _ _ hmwA hw, hmw1, hmw2, hne_AB _ _ hmwA hs⟩
              · exact hns ⟨hmx₁B.1, hmx1w, (hne_AB _ _ hx₁ hmx₁B).symm, (hne_AB _ _ hx₂ hmx₁B).symm, hmx1s⟩
            have hn2 : ¬ E2 i := by
              rintro (rfl | rfl)
              · exact hns ⟨hmsA.1, hne_AB _ _ hmsA hw, hms1, hms2, hne_AB _ _ hmsA hs⟩
              · exact hns ⟨hmx₂B.1, hmx2w, (hne_AB _ _ hx₁ hmx₂B).symm, (hne_AB _ _ hx₂ hmx₂B).symm, hmx2s⟩
            have hnr : ¬ Rest i := by
              rintro ⟨hiw, hinp⟩
              exact hns ⟨hiw, fun h => hinp (Or.inl h),
                         fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                         fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
                         fun h => hinp (Or.inr (Or.inr (Or.inl h)))⟩
            rw [combineMatching_neg hn1, hμ2_neg i hn2, hμM_neg i hnr]

/-- Lemma 7: For distinct `x₁, x₂ ∈ SideA(x₂)` in a bipartite component `K_{c, c}` (`c ≥ 2`),
    if `r(x₁, x₂) ≤ m` then `r(x₂, x₁) ≥ (c - 1) + m`. -/
theorem lemma7_intra_bip {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {x₁ x₂ : Fin (2 * m + 1)}
    (hbip : IsBipComp p M x₂) (hx₁ : SideA p M x₂ x₁) (hxne : x₁ ≠ x₂)
    (hr : Spec.partnerRank p x₁ x₂ ≤ m) :
    (cardP (SideA p M x₂) - 1) + m ≤ Spec.partnerRank p x₂ x₁ := by
  have hx₂ : SideA p M x₂ x₂ := ⟨hbip.1, Or.inl rfl⟩
  have hcardB : cardP (SideB p M x₂) = cardP (SideA p M x₂) :=
    (cardP_sideA_eq_sideB hbad hM hbip.1).symm
  have hge2 : 2 ≤ cardP (SideB p M x₂) := by have := hbip.2.2.2.2.2.2; omega
  have hposB : ∃ y, SideB p M x₂ y := cardP_pos_iff.mp (by omega)
  rcases exists_max_on (SideB p M x₂) (Spec.partnerRank p x₂) hposB with ⟨y₁, hy₁B, hy₁max⟩
  have hcardB1 : cardP (fun y => SideB p M x₂ y ∧ y ≠ y₁) + 1 = cardP (SideB p M x₂) :=
    cardP_erase (P := SideB p M x₂) hy₁B
  have hposB1 : ∃ y, SideB p M x₂ y ∧ y ≠ y₁ := cardP_pos_iff.mp (by omega)
  rcases exists_max_on (fun y => SideB p M x₂ y ∧ y ≠ y₁) (Spec.partnerRank p x₂) hposB1 with
    ⟨y₂, ⟨hy₂B, hy₂ne⟩, hy₂max⟩
  -- `cardP (SideB \ {y₁}) ≤ r(x₂, y₂) ≤ r(x₂, y₁)`
  have hle_y₂ : cardP (SideA p M x₂) - 1 ≤ Spec.partnerRank p x₂ y₂ := by
    have hsub : ∀ y, (SideB p M x₂ y ∧ y ≠ y₁) → Spec.partnerRank p x₂ y ≤ Spec.partnerRank p x₂ y₂ :=
      fun y hy => hy₂max y hy
    have h1 := cardP_mono hsub
    have h2 := cardP_partnerRank_le p x₂ (Spec.partnerRank p x₂ y₂) (partnerRank_le p x₂ y₂)
    omega
  have hy₂_le_y₁ : Spec.partnerRank p x₂ y₂ ≤ Spec.partnerRank p x₂ y₁ := hy₁max y₂ hy₂B
  -- Since `SideB` is independent, `¬ Hm p y₁ y₂`, so some orientation `(w, s)` has `r(w, s) ≥ m + 1`.
  have hno_edge : ¬ Hm p y₁ y₂ := hbip.2.2.2.2.2.1 y₁ y₂ hy₁B hy₂B
  have horient : ∃ w s, ((w = y₁ ∧ s = y₂) ∨ (w = y₂ ∧ s = y₁)) ∧ m + 1 ≤ Spec.partnerRank p w s := by
    by_cases h1 : m + 1 ≤ Spec.partnerRank p y₁ y₂
    · exact ⟨y₁, y₂, Or.inl ⟨rfl, rfl⟩, h1⟩
    · refine ⟨y₂, y₁, Or.inr ⟨rfl, rfl⟩, Classical.byContradiction (fun h2 => hno_edge ⟨hy₂ne.symm, by omega, by omega⟩)⟩
  rcases horient with ⟨w, s, hws_eq, hrws⟩
  have hwB : SideB p M x₂ w := hws_eq.elim (fun h => h.1 ▸ hy₁B) (fun h => h.1 ▸ hy₂B)
  have hsB : SideB p M x₂ s := hws_eq.elim (fun h => h.2 ▸ hy₂B) (fun h => h.2 ▸ hy₁B)
  have hwsne : w ≠ s := hws_eq.elim (fun h => h.1 ▸ h.2 ▸ hy₂ne.symm) (fun h => h.1 ▸ h.2 ▸ hy₂ne)
  have hmin_w : Spec.partnerRank p x₂ y₂ ≤ Spec.partnerRank p x₂ w :=
    hws_eq.elim (fun h => h.1 ▸ hy₂_le_y₁) (fun h => h.1 ▸ Nat.le_refl _)
  have hmin_s : Spec.partnerRank p x₂ y₂ ≤ Spec.partnerRank p x₂ s :=
    hws_eq.elim (fun h => h.2 ▸ Nat.le_refl _) (fun h => h.2 ▸ hy₂_le_y₁)
  have hne_AB : ∀ a b, SideA p M x₂ a → SideB p M x₂ b → a ≠ b :=
    fun a b ha hb heq => hbip.2.2.1 a ha (heq ▸ hb)
  have hpm := hasHmPM_intra_bip hbad hM hbip hx₁ hx₂ hxne hwB hsB hwsne
  have hU_ge := lemma1_U_ge_three hbad hM
  rcases cardP_pos_iff.mp (by omega : 0 < cardP (U M)) with ⟨u, hu⟩
  rcases master_bridge_blocks hbad hM hu hwB.1 hx₁.1 hx₂.1 hsB.1
    (hne_AB _ _ hx₁ hwB).symm (hne_AB _ _ hx₂ hwB).symm hwsne
    hxne (hne_AB _ _ hx₁ hsB) (hne_AB _ _ hx₂ hsB) hr hpm with
    ⟨h1a, h1b⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩ | ⟨_, _, h4⟩
  · -- Impossible: `(u, s)`-blocking implies `R(s) = {M s}`, contradicting `x₁, x₂ ∈ R(s)`!
    exfalso
    have hne_uw : w ≠ u := fun h => hwB.1 (h ▸ hu)
    have hle_uw := partnerRank_ne_le p hne_uw
    have hru : Spec.partnerRank p (f p s) s ≤ m := by rw [← h1a]; omega
    have hfu : U M (f p s) := h1a ▸ hu
    have ⟨honlyR, _, _⟩ := lemma5_no_us_block hbad hM hsB.1 hfu hru
    have hr1 : R p M s x₁ := lemma4_Hm_imp_R hbad hM hsB.1 hx₁.1 (Hm_symm (hbip.2.2.2.1 x₁ s hx₁ hsB))
    have hr2 : R p M s x₂ := lemma4_Hm_imp_R hbad hM hsB.1 hx₂.1 (Hm_symm (hbip.2.2.2.1 x₂ s hx₂ hsB))
    exact hxne ((honlyR x₁ hr1).trans (honlyR x₂ hr2).symm)
  · -- Impossible: `r(w, s) ≥ m + 1` gives `2m + 1 ≤ r(w, u) ≤ 2m`!
    exfalso
    have hne_wu : u ≠ w := fun h => hwB.1 (h ▸ hu)
    have hle_wu := partnerRank_ne_le p hne_wu
    omega
  · omega
  · omega

/-! ### Lemma 8: Global Handshaking Collapse (`L = 3`, `A = W`, all components `K_2`) -/

def Oall {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (v z : Fin (2 * m + 1)) : Prop :=
  W M z ∧ z ≠ v ∧ ¬ R p M v z ∧ Spec.partnerRank p v z ≤ m

def Iall {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (y x : Fin (2 * m + 1)) : Prop :=
  W M x ∧ x ≠ y ∧ ¬ R p M y x ∧ Spec.partnerRank p x y ≤ m

theorem lemma8_out_degree {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v : Fin (2 * m + 1)} (hv : W M v) :
    cardP (fun z => R p M v z) + cardP (Oall p M v) +
      cardP (fun u => U M u ∧ Spec.partnerRank p v u ≤ m) = m := by
  have htot := cardP_partnerRank_le p v m (by omega)
  have hsplit1 := cardP_split (fun z => Spec.partnerRank p v z ≤ m) (W M)
  have hU_eq : cardP (fun z => Spec.partnerRank p v z ≤ m ∧ ¬ W M z) =
      cardP (fun u => U M u ∧ Spec.partnerRank p v u ≤ m) :=
    cardP_congr (fun z => by
      constructor
      · rintro ⟨hr, hnw⟩; exact ⟨(U_iff_not_W M z).mpr hnw, hr⟩
      · rintro ⟨hu, hr⟩; exact ⟨hr, (U_iff_not_W M z).mp hu⟩)
  have hsplit2 := cardP_split (fun z => Spec.partnerRank p v z ≤ m ∧ W M z) (fun z => R p M v z)
  have hR_eq : cardP (fun z => (Spec.partnerRank p v z ≤ m ∧ W M z) ∧ R p M v z) =
      cardP (fun z => R p M v z) :=
    cardP_congr (fun z => ⟨fun h => h.2, fun hr => ⟨⟨(lemma4_R_imp_Hm hbad hM hr).2.1, hr.2.2.1⟩, hr⟩⟩)
  have hO_eq : cardP (fun z => (Spec.partnerRank p v z ≤ m ∧ W M z) ∧ ¬ R p M v z) =
      cardP (Oall p M v) :=
    cardP_congr (fun z => by
      constructor
      · rintro ⟨⟨hr, hwz⟩, hnr⟩
        have hne : z ≠ v := by
          intro h; subst h; rw [partnerRank_self] at hr; omega
        exact ⟨hwz, hne, hnr, hr⟩
      · rintro ⟨hwz, _, hnr, hr⟩
        exact ⟨⟨hr, hwz⟩, hnr⟩)
  omega

theorem lemma8_handshaking {m : Nat} (p : Spec.CompleteProfile (2 * m + 1))
    (M : Spec.Matching (2 * m + 1)) :
    sumP (W M) (fun v => cardP (fun z => R p M v z) + cardP (Oall p M v)) =
    sumP (W M) (fun y => cardP (fun z => R p M y z) + cardP (Iall p M y)) := by
  rw [sumP_add, sumP_add]
  have hOI : sumP (W M) (fun v => cardP (Oall p M v)) =
      sumP (W M) (fun y => cardP (Iall p M y)) := by
    have h1 : sumP (W M) (fun v => cardP (Oall p M v)) =
        sumP (W M) (fun v => cardP (fun z => W M z ∧ (z ≠ v ∧ ¬ R p M v z ∧ Spec.partnerRank p v z ≤ m))) :=
      sumP_congr (fun _ _ => cardP_congr (fun _ => by unfold Oall; exact Iff.rfl))
    have h2 : sumP (W M) (fun y => cardP (Iall p M y)) =
        sumP (W M) (fun y => cardP (fun x => W M x ∧ (y ≠ x ∧ ¬ R p M x y ∧ Spec.partnerRank p x y ≤ m))) :=
      sumP_congr (fun _ _ => cardP_congr (fun x => by
        unfold Iall
        constructor
        · rintro ⟨hx, hxy, hnr, hr⟩; exact ⟨hx, hxy.symm, fun h => hnr (R_symm h), hr⟩
        · rintro ⟨hx, hyx, hnr, hr⟩; exact ⟨hx, hyx.symm, fun h => hnr (R_symm h), hr⟩))
    rw [h1, h2]
    exact double_count (W M) (W M) (fun v z => z ≠ v ∧ ¬ R p M v z ∧ Spec.partnerRank p v z ≤ m)
  omega

theorem lemma8_bound_clique {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {y : Fin (2 * m + 1)} (hcl : IsCliqueComp p M y) :
    cardP (fun z => R p M y z) + cardP (Iall p M y) + cardP (U M) ≤ m + 2 := by
  have hy := hcl.1
  have hposR : ∃ s, R p M y s := ⟨M.val y, R_M_val hM hy⟩
  rcases exists_max_on (fun s => R p M y s) (Spec.partnerRank p y) hposR with ⟨sStar, hsStar, hmaxR⟩
  have hcardR_le : cardP (fun s => R p M y s) ≤ Spec.partnerRank p y sStar := by
    have h1 := cardP_mono (P := fun s => R p M y s) (fun s hs => hmaxR s hs)
    have h2 := cardP_partnerRank_le p y (Spec.partnerRank p y sStar) (partnerRank_le p y sStar)
    omega
  have hR_le_m : cardP (fun s => R p M y s) ≤ m := by
    have h1 := cardP_mono (P := fun s => R p M y s) (fun s hs => (lemma4_R_imp_Hm hbad hM hs).2.1)
    have h2 := cardP_partnerRank_le p y m (by omega)
    omega
  have hR_pos : 1 ≤ cardP (fun s => R p M y s) :=
    cardP_pos_iff.mpr hposR
  let z₀ : Fin (2 * m + 1) := if U M (f p sStar) then f p sStar else M.val (f p sStar)
  let T : Fin (2 * m + 1) → Prop := fun z => U M z ∨ Iall p M y z
  have hT_card : cardP T = cardP (U M) + cardP (Iall p M y) :=
    cardP_disj_union (fun z hzu hzi => hzi.1 hzu)
  have hT_bound : ∀ z, T z → z ≠ z₀ →
      cardP (fun s => R p M y s) + m ≤ Spec.partnerRank p y z ∧ Spec.partnerRank p y z ≤ 2 * m := by
    intro z hz hne
    have hzy : z ≠ y := by
      rcases hz with hzu | hzi
      · exact fun h => hy (h ▸ hzu)
      · exact hzi.2.1
    refine ⟨?_, partnerRank_ne_le p hzy⟩
    rcases hz with hzu | hzi
    · have hzf : z ≠ f p sStar := by
        intro heq
        have hfu : U M (f p sStar) := heq ▸ hzu
        have hz₀ : z₀ = f p sStar := by simp [z₀, hfu]
        exact hne (heq.trans hz₀.symm)
      rcases lemma4_universal_R_blocking hbad hM hsStar hzu with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact False.elim (hzf h1)
      · omega
    · have hnc : ¬ CompRel p M z y := by
        intro hc
        have hc' := compRel_symm hbad hM hc
        have hhm := hcl.2 y z (compRel_refl hy) hc' hzi.2.1.symm
        exact hzi.2.2.1 (lemma4_Hm_imp_R hbad hM hy hzi.1 hhm)
      have hge : Spec.partnerRank p y sStar + m ≤ Spec.partnerRank p y z :=
        Classical.byContradiction (fun hfail => by
          have ⟨hK2B, hz_eq⟩ := lemma6_exception hbad hM hzi.1 hnc hzi.2.2.2 hsStar hfail
          have hnf : ¬ U M (f p sStar) := fun h => hK2B.1.1 h
          have hz₀ : z₀ = M.val (f p sStar) := by simp [z₀, hnf]
          exact hne (hz_eq.trans hz₀.symm))
      omega
  have hcard_T_minus : cardP T - 1 ≤ cardP (fun z => T z ∧ z ≠ z₀) := by
    by_cases hz0 : T z₀
    · have := cardP_erase (P := T) hz0; omega
    · have heq : cardP (fun z => T z ∧ z ≠ z₀) = cardP T :=
        cardP_congr (fun z => ⟨fun h => h.1, fun hz => ⟨hz, fun h => hz0 (h ▸ hz)⟩⟩)
      omega
  have h1 := cardP_mono (fun z (h : T z ∧ z ≠ z₀) => hT_bound z h.1 h.2)
  have h2 := cardP_partnerRank_range p y (cardP (fun s => R p M y s) + m) (2 * m)
    (by omega) (by omega) (by omega)
  omega

theorem lemma8_bound_bip {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {y : Fin (2 * m + 1)} (hbip : IsBipComp p M y) :
    cardP (fun z => R p M y z) + cardP (Iall p M y) + cardP (U M) ≤ m + 3 ∧
    ((∀ w, ¬ IsK2B p M w) → cardP (fun z => R p M y z) + cardP (Iall p M y) + cardP (U M) ≤ m + 2) := by
  have hy := hbip.1
  have hposR : ∃ s, R p M y s := ⟨M.val y, R_M_val hM hy⟩
  rcases exists_max_on (fun s => R p M y s) (Spec.partnerRank p y) hposR with ⟨sStar, hsStar, hmaxR⟩
  have hcardR_le : cardP (fun s => R p M y s) ≤ Spec.partnerRank p y sStar := by
    have h1 := cardP_mono (P := fun s => R p M y s) (fun s hs => hmaxR s hs)
    have h2 := cardP_partnerRank_le p y (Spec.partnerRank p y sStar) (partnerRank_le p y sStar)
    omega
  have hcardR_eq : cardP (fun s => R p M y s) = cardP (SideA p M y) :=
    bipComp_cardR_eq_sideA hbad hM hbip
  have hR_ge2 : 2 ≤ cardP (fun s => R p M y s) := by have := hbip.2.2.2.2.2.2; omega
  have hR_le_m : cardP (fun s => R p M y s) ≤ m := by
    have h1 := cardP_mono (P := fun s => R p M y s) (fun s hs => (lemma4_R_imp_Hm hbad hM hs).2.1)
    have h2 := cardP_partnerRank_le p y m (by omega)
    omega
  let T : Fin (2 * m + 1) → Prop := fun z => U M z ∨ Iall p M y z
  have hT_card : cardP T = cardP (U M) + cardP (Iall p M y) :=
    cardP_disj_union (fun z hzu hzi => hzi.1 hzu)
  -- `s* ∈ SideB y` has `≥ 2` neighbors in `SideA y`, so `(u, s*)`-blocking is impossible!
  have hsStarB : SideB p M y sStar := (bipComp_R_eq_sideB hbad hM hbip sStar).mp hsStar
  have hU_bound : ∀ u, U M u → Spec.partnerRank p y sStar + m ≤ Spec.partnerRank p y u := by
    intro u hu
    rcases lemma4_universal_R_blocking hbad hM hsStar hu with ⟨h1a, h1b⟩ | ⟨h2, _⟩
    · exfalso
      have hne_uy : y ≠ u := fun h => hy (h ▸ hu)
      have hle_uy := partnerRank_ne_le p hne_uy
      have hru : Spec.partnerRank p (f p sStar) sStar ≤ m := by rw [← h1a]; omega
      have hfu : U M (f p sStar) := h1a ▸ hu
      have ⟨honlyR, _, _⟩ := lemma5_no_us_block hbad hM hsStar.2.2.1 hfu hru
      have hyA : SideA p M y y := ⟨hy, Or.inl rfl⟩
      have hc := cardP_erase (P := SideA p M y) hyA
      have hpos : 0 < cardP (fun i => SideA p M y i ∧ i ≠ y) := by omega
      rcases cardP_pos_iff.mp hpos with ⟨x', hx'A, hx'y⟩
      have hr1 : R p M sStar y := R_symm hsStar
      have hr2 : R p M sStar x' :=
        lemma4_Hm_imp_R hbad hM hsStarB.1 hx'A.1 (Hm_symm (hbip.2.2.2.1 x' sStar hx'A hsStarB))
      exact hx'y ((honlyR x' hr2).trans (honlyR y hr1).symm)
    · exact h2
  have hlo : ∀ z, T z → z ≠ M.val (f p sStar) →
      cardP (fun s => R p M y s) - 1 + m ≤ Spec.partnerRank p y z ∧ Spec.partnerRank p y z ≤ 2 * m := by
    intro z hz hne
    have hzy : z ≠ y := hz.elim (fun hzu h => hy (h ▸ hzu)) (fun hzi => hzi.2.1)
    refine ⟨?_, partnerRank_ne_le p hzy⟩
    rcases hz with hzu | hzi
    · have := hU_bound z hzu; omega
    · by_cases hcz : CompRel p M z y
      · have hcyz := compRel_symm hbad hM hcz
        rcases (hbip.2.1 z).mp hcyz with hzA | hzB
        · have h7 := lemma7_intra_bip hbad hM hbip hzA hzi.2.1 hzi.2.2.2
          omega
        · exact False.elim (hzi.2.2.1 ((bipComp_R_eq_sideB hbad hM hbip z).mpr hzB))
      · have hge : Spec.partnerRank p y sStar + m ≤ Spec.partnerRank p y z :=
          Classical.byContradiction (fun hfail => by
            have ⟨_, hz_eq⟩ := lemma6_exception hbad hM hzi.1 hcz hzi.2.2.2 hsStar hfail
            exact hne hz_eq)
        omega
  have hrange := cardP_partnerRank_range p y (cardP (fun s => R p M y s) - 1 + m) (2 * m)
    (by omega) (by omega) (by omega)
  constructor
  · have hcard_minus : cardP T - 1 ≤ cardP (fun z => T z ∧ z ≠ M.val (f p sStar)) := by
      by_cases hmem : T (M.val (f p sStar))
      · have := cardP_erase (P := T) hmem; omega
      · have heq : cardP (fun z => T z ∧ z ≠ M.val (f p sStar)) = cardP T :=
          cardP_congr (fun z => ⟨fun h => h.1, fun hz => ⟨hz, fun h => hmem (h ▸ hz)⟩⟩)
        omega
    have h1 := cardP_mono (fun z (h : T z ∧ z ≠ M.val (f p sStar)) => hlo z h.1 h.2)
    omega
  · intro hnoK2B
    have hall : ∀ z, T z →
        cardP (fun s => R p M y s) - 1 + m ≤ Spec.partnerRank p y z ∧ Spec.partnerRank p y z ≤ 2 * m := by
      intro z hz
      have hzy : z ≠ y := hz.elim (fun hzu h => hy (h ▸ hzu)) (fun hzi => hzi.2.1)
      refine ⟨?_, partnerRank_ne_le p hzy⟩
      rcases hz with hzu | hzi
      · have := hU_bound z hzu; omega
      · by_cases hcz : CompRel p M z y
        · have hcyz := compRel_symm hbad hM hcz
          rcases (hbip.2.1 z).mp hcyz with hzA | hzB
          · have h7 := lemma7_intra_bip hbad hM hbip hzA hzi.2.1 hzi.2.2.2; omega
          · exact False.elim (hzi.2.2.1 ((bipComp_R_eq_sideB hbad hM hbip z).mpr hzB))
        · have hge : Spec.partnerRank p y sStar + m ≤ Spec.partnerRank p y z :=
            Classical.byContradiction (fun hfail => by
              have ⟨hK2B, _⟩ := lemma6_exception hbad hM hzi.1 hcz hzi.2.2.2 hsStar hfail
              exact hnoK2B (f p sStar) hK2B)
          omega
    have h1 := cardP_mono hall
    omega

/-- Helper: every vertex `v ∈ A` has `IsCliqueComp p M v`. -/
theorem inA_isCliqueComp {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v : Fin (2 * m + 1)} (hA : InA p M v) : IsCliqueComp p M v := by
  have hcomp := (lemma5_A_structure hbad hM hA).2.2.1
  refine ⟨hA.1, fun x y hcx hcy hxy => ?_⟩
  rcases (hcomp x).mp hcx with hx | hx <;> rcases (hcomp y).mp hcy with hy | hy
  · exact False.elim (hxy (hx.trans hy.symm))
  · rw [hx, hy]; exact hM.1 v hA.1
  · rw [hx, hy]; exact Hm_symm (hM.1 v hA.1)
  · exact False.elim (hxy (hx.trans hy.symm))

/-- Lemma 8 (Global Handshaking Collapse): Forces `L = 3`, `A = W`, and every component `K_2`. -/
theorem lemma8_collapse {m : Nat} (hm : 3 ≤ m) {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M) :
    cardP (U M) = 3 ∧
    (∀ v, W M v → InA p M v) ∧
    (∀ v, W M v → ∀ t, R p M v t → t = M.val v) := by
  have hL3 : 3 ≤ cardP (U M) := lemma1_U_ge_three hbad hM
  have hW4 : 4 ≤ cardP (W M) := lemma2_cardW_ge_four hm hbad hM
  have hshake := lemma8_handshaking p M
  have hsum_eq :
      sumP (W M) (fun v => cardP (fun z => R p M v z) + cardP (Iall p M v) + cardP (U M)) =
      sumP (W M) (fun v => cardP (fun z => R p M v z) + cardP (Oall p M v) + cardP (U M)) := by
    rw [sumP_add (W M) (fun v => cardP (fun z => R p M v z) + cardP (Iall p M v)) (fun _ => cardP (U M)),
        sumP_add (W M) (fun v => cardP (fun z => R p M v z) + cardP (Oall p M v)) (fun _ => cardP (U M)),
        hshake]
  have houtA : ∀ v, InA p M v →
      cardP (fun z => R p M v z) + cardP (Oall p M v) = m - 1 := by
    intro v hA
    have h1 := lemma8_out_degree hbad hM hA.1
    have h2 := inA_card_top_U hbad hM hA
    omega
  have houtB : ∀ v, InB p M v →
      cardP (fun z => R p M v z) + cardP (Oall p M v) = m := by
    intro v hB
    have h1 := lemma8_out_degree hbad hM hB.1
    have h2 := inB_card_top_U hB
    omega
  -- Pass 1: pointwise `|R| + |Iall| + L ≤ |R| + |Oall| + L` for all `v ∈ W`.
  have hpass1_le : ∀ v, W M v →
      cardP (fun z => R p M v z) + cardP (Iall p M v) + cardP (U M) ≤
      cardP (fun z => R p M v z) + cardP (Oall p M v) + cardP (U M) := by
    intro v hv
    rcases W_split_A_B p M hv with hA | hB
    · have ho := houtA v hA
      have hb := lemma8_bound_clique hbad hM (inA_isCliqueComp hbad hM hA)
      omega
    · have ho := houtB v hB
      rcases lemma4_comp_dichotomy hbad hM hv with hcl | hbip
      · have hb := lemma8_bound_clique hbad hM hcl; omega
      · have hb := (lemma8_bound_bip hbad hM hbip).1; omega
  -- From Pass 1, `L = 3`:
  have hL_eq : cardP (U M) = 3 :=
    Classical.byContradiction (fun hne => by
      have hge4 : 4 ≤ cardP (U M) := by omega
      rcases cardP_pos_iff.mp (by omega : 0 < cardP (W M)) with ⟨v₀, hv₀⟩
      have hlt : cardP (fun z => R p M v₀ z) + cardP (Iall p M v₀) + cardP (U M) <
          cardP (fun z => R p M v₀ z) + cardP (Oall p M v₀) + cardP (U M) := by
        rcases W_split_A_B p M hv₀ with hA | hB
        · have ho := houtA v₀ hA
          have hb := lemma8_bound_clique hbad hM (inA_isCliqueComp hbad hM hA)
          omega
        · have ho := houtB v₀ hB
          rcases lemma4_comp_dichotomy hbad hM hv₀ with hcl | hbip
          · have hb := lemma8_bound_clique hbad hM hcl; omega
          · have hb := (lemma8_bound_bip hbad hM hbip).1; omega
      have hstrict := sumP_lt_of_exists hpass1_le ⟨v₀, hv₀, hlt⟩
      omega)
  -- From Pass 1, no `v ∈ B` in any clique component (hence no `IsK2B` vertex!):
  have hno_B_clique : ∀ v, InB p M v → IsCliqueComp p M v → False := by
    intro v hB hcl
    have ho := houtB v hB
    have hb := lemma8_bound_clique hbad hM hcl
    have hlt : cardP (fun z => R p M v z) + cardP (Iall p M v) + cardP (U M) <
        cardP (fun z => R p M v z) + cardP (Oall p M v) + cardP (U M) := by omega
    have hstrict := sumP_lt_of_exists hpass1_le ⟨v, hB.1, hlt⟩
    omega
  have hno_K2B : ∀ w, ¬ IsK2B p M w := by
    intro w ⟨hB, honly⟩
    apply hno_B_clique w hB
    refine ⟨hB.1, fun x y hcx hcy hxy => ?_⟩
    have hmem : ∀ z, CompRel p M w z → z = w ∨ z = M.val w := by
      rintro z ⟨_, hz, rfl | he | he⟩
      · exact Or.inl rfl
      · exact Or.inr (honly z (lemma4_Hm_imp_R hbad hM hB.1 hz he))
      · have he' := lemma4_ruleA hbad hM hB.1 hz he
        have hmz := honly (M.val z) (lemma4_Hm_imp_R hbad hM hB.1 (W_M_val hz) he')
        have := congrArg M.val hmz; rw [M.involutive, M.involutive] at this
        exact Or.inl this
    rcases hmem x hcx with hx | hx <;> rcases hmem y hcy with hy | hy
    · exact False.elim (hxy (hx.trans hy.symm))
    · rw [hx, hy]; exact hM.1 w hB.1
    · rw [hx, hy]; exact Hm_symm (hM.1 w hB.1)
    · exact False.elim (hxy (hx.trans hy.symm))
  -- Pass 2: no `v ∈ B` in any bipartite component either!
  have hno_B_bip : ∀ v, InB p M v → IsBipComp p M v → False := by
    intro v hB hbip
    have ho := houtB v hB
    have hb := (lemma8_bound_bip hbad hM hbip).2 hno_K2B
    have hlt : cardP (fun z => R p M v z) + cardP (Iall p M v) + cardP (U M) <
        cardP (fun z => R p M v z) + cardP (Oall p M v) + cardP (U M) := by omega
    have hstrict := sumP_lt_of_exists hpass1_le ⟨v, hB.1, hlt⟩
    omega
  have hallA : ∀ v, W M v → InA p M v := by
    intro v hv
    rcases W_split_A_B p M hv with hA | hB
    · exact hA
    · rcases lemma4_comp_dichotomy hbad hM hv with hcl | hbip
      · exact False.elim (hno_B_clique v hB hcl)
      · exact False.elim (hno_B_bip v hB hbip)
  have hallK2 : ∀ v, W M v → ∀ t, R p M v t → t = M.val v :=
    fun v hv => (lemma5_A_structure hbad hM (hallA v hv)).1
  exact ⟨hL_eq, hallA, hallK2⟩

/-! ### Lemma 9: Final Kill of `A = W` for all `m ≥ 3` -/

theorem lemma9_kill_A_eq_W {m : Nat} (hm : 3 ≤ m) {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M) : False := by
  have ⟨hL3, hallA, hallK2⟩ := lemma8_collapse hm hbad hM
  have hW_card : cardP (W M) = 2 * m - 2 := by
    have := cardP_U_add_W M; omega
  have hOall_card : ∀ v, W M v → cardP (Oall p M v) = m - 2 := by
    intro v hv
    have h1 := lemma8_out_degree hbad hM hv
    have h2 := inA_card_top_U hbad hM (hallA v hv)
    have h3 : cardP (fun z => R p M v z) = 1 := by
      have heq : cardP (fun z => R p M v z) = cardP (fun z => z = M.val v) :=
        cardP_congr (fun z => ⟨hallK2 v hv z, fun h => h ▸ R_M_val hM hv⟩)
      rw [heq, cardP_singleton]
    omega
  -- Step 1 (`L6` color propagation): `∀ a w', W a → Oall a w' → f w' = f (M a)`.
  have hcolor_prop : ∀ a w', W M a → Oall p M a w' → f p w' = f p (M.val a) := by
    intro a w' ha ho
    let b := M.val a
    let w := M.val w'
    have hb : W M b := W_M_val ha
    have hw' : W M w' := ho.1
    have hw : W M w := W_M_val hw'
    have hab : a ≠ b := fun h => ha h.symm
    have hww' : w ≠ w' := fun h => hw' h
    have haw' : a ≠ w' := ho.2.1.symm
    have hbw' : b ≠ w' := fun h => ho.2.2.1 (h ▸ R_M_val hM ha)
    have haw : a ≠ w := fun h => hbw' (by have := congrArg M.val h; rw [M.involutive] at this; exact this)
    have hbw : b ≠ w := fun h => haw' (by have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
    have hAw := lemma5_A_structure hbad hM (hallA w hw)
    have hmw : M.val w = w' := M.involutive w'
    have hu : U M (f p w') := hmw ▸ hAw.2.2.2.1
    have hrwu : Spec.partnerRank p w (f p w') ≤ m := hmw ▸ hAw.2.2.2.2.1
    -- `M` restricted to `W \ {w, a, w', b}` is an `H_m`-perfect matching:
    let S : Fin (2 * m + 1) → Prop := fun i => W M i ∧ i ≠ w ∧ i ≠ a ∧ i ≠ w' ∧ i ≠ b
    have hS_in : ∀ i, S i → S (M.val i) := by
      rintro i ⟨hiw, h1, h2, h3, h4⟩
      refine ⟨W_M_val hiw, ?_, ?_, ?_, ?_⟩
      · intro h; apply h3; have := congrArg M.val h; rw [M.involutive, hmw] at this; exact this
      · intro h; apply h4; have := congrArg M.val h; rw [M.involutive] at this; exact this
      · intro h; apply h1; have := congrArg M.val h; rw [M.involutive] at this; exact this
      · intro h; apply h2; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
    have hS_id : ∀ i, ¬ S i → ¬ S ((idMatching (2 * m + 1)).val i) := fun _ h => h
    let νM := combineMatching S M (idMatching (2 * m + 1)) hS_in hS_id
    have hpm : HasHmPM p S := by
      refine ⟨νM, ?_, ?_⟩
      · intro i hi; rw [combineMatching_pos hi]; exact ⟨hS_in i hi, hM.1 i hi.1⟩
      · intro i hi; rw [combineMatching_neg hi]; rfl
    have hno_w'b : ¬ Hm p w' b := fun he => by
      have hr := lemma4_Hm_imp_R hbad hM hb hw' (Hm_symm he)
      have heq := hallK2 b hb w' hr
      rw [M.involutive] at heq
      exact haw' heq.symm
    rcases master_bridge_blocks hbad hM hu hw ha hw' hb
      haw.symm hww' hbw.symm haw' hab hbw'.symm ho.2.2.2 hpm with
      ⟨h1, _⟩ | ⟨h2, _, _⟩ | ⟨_, _, h3c⟩ | ⟨_, h4, _⟩
    · exact h1
    · exfalso; have hpos := partnerRank_pos p w b; omega
    · exfalso
      have hfb_eq : w' = f p b := h3c hno_w'b
      have hAb := lemma5_A_structure hbad hM (hallA a ha)
      have hfbU : U M (f p b) := hAb.2.2.2.1
      exact hw' (hfb_eq.symm ▸ hfbU)
    · exfalso; have hpos := partnerRank_pos p w w'; omega
  -- Step 2: 2-Color partition `V_u = {v ∈ W : f p v = u}` has size `0` or `m - 1`.
  let Vu : Fin (2 * m + 1) → Fin (2 * m + 1) → Prop := fun u v => W M v ∧ f p v = u
  have hVu_le : ∀ u, cardP (Vu u) ≤ m - 1 := by
    intro u
    have hle : cardP (Vu u) ≤ cardP (fun v => W M v ∧ ¬ Vu u v) := by
      apply cardP_le_of_inj M.val
      · intro v ⟨hvw, hfv⟩
        refine ⟨W_M_val hvw, fun ⟨_, hfmv⟩ => ?_⟩
        exact lemma5_A_edge_bichromatic (by omega) hbad hM (hallA v hvw) (hallA (M.val v) (W_M_val hvw))
          (hfv.trans hfmv.symm)
      · intro v₁ v₂ _ _ heq
        have := congrArg M.val heq; rw [M.involutive, M.involutive] at this; exact this
    have hsplit := cardP_split (W M) (Vu u)
    have heq1 : cardP (fun v => W M v ∧ Vu u v) = cardP (Vu u) :=
      cardP_congr (fun v => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩)
    omega
  have hVu_eq_and_Oall : ∀ u b, Vu u b →
      cardP (Vu u) = m - 1 ∧ ∀ y, Vu u y → y ≠ b → Oall p M (M.val b) y := by
    intro u b ⟨hbW, hfb⟩
    let a := M.val b
    have haW : W M a := W_M_val hbW
    have hma : M.val a = b := M.involutive b
    have hsub : ∀ y, Oall p M a y → (Vu u y ∧ y ≠ b) := by
      intro y hoy
      have hfy : f p y = u := by
        have := hcolor_prop a y haW hoy
        rw [hma, hfb] at this
        exact this
      have hyb : y ≠ b := fun h => hoy.2.2.1 (h ▸ (hma ▸ R_M_val hM haW))
      exact ⟨⟨hoy.1, hfy⟩, hyb⟩
    have h1 := cardP_mono hsub
    have h2 := cardP_erase (P := Vu u) ⟨hbW, hfb⟩
    have h3 := hOall_card a haW
    have h4 := hVu_le u
    have hcard_eq : cardP (Vu u) = m - 1 := by omega
    have hsub_eq := cardP_sub_eq_of_eq hsub (by omega)
    exact ⟨hcard_eq, fun y hy hyb => hsub_eq y ⟨hy, hyb⟩⟩
  -- Pick any `a ∈ W`, let `u₁ = f a`, `u₂ = f (M a)`.
  rcases cardP_pos_iff.mp (by omega : 0 < cardP (W M)) with ⟨a, haW⟩
  let u₁ := f p a
  let u₂ := f p (M.val a)
  have hu12 : u₁ ≠ u₂ :=
    lemma5_A_edge_bichromatic (by omega) hbad hM (hallA a haW) (hallA (M.val a) (W_M_val haW))
  have ⟨hc1, hO1⟩ := hVu_eq_and_Oall u₁ a ⟨haW, rfl⟩
  have ⟨hc2, hO2⟩ := hVu_eq_and_Oall u₂ (M.val a) ⟨W_M_val haW, rfl⟩
  -- Every `v ∈ W` belongs to `Vu u₁ ∨ Vu u₂`!
  have hall_two_colors : ∀ v, W M v → Vu u₁ v ∨ Vu u₂ v := by
    have hsub : ∀ v, (Vu u₁ v ∨ Vu u₂ v) → W M v :=
      fun _ h => h.elim (fun h1 => h1.1) (fun h2 => h2.1)
    have hunion : cardP (fun v => Vu u₁ v ∨ Vu u₂ v) = cardP (Vu u₁) + cardP (Vu u₂) :=
      cardP_disj_union (fun v h1 h2 => hu12 (h1.2.symm.trans h2.2))
    exact cardP_sub_eq_of_eq hsub (by omega)
  -- Since `m ≥ 3`, `|Vu u₂| = m - 1 ≥ 2`, so pick `y ∈ Vu u₂ \ {M a}`!
  have hcard_y : cardP (fun y => Vu u₂ y ∧ y ≠ M.val a) + 1 = cardP (Vu u₂) :=
    cardP_erase (P := Vu u₂) ⟨W_M_val haW, rfl⟩
  rcases cardP_pos_iff.mp (by omega : 0 < cardP (fun y => Vu u₂ y ∧ y ≠ M.val a)) with
    ⟨y, hyu2, hy_ne_ma⟩
  -- `r(a, y) ≤ m` from `Oall a y`:
  have ho_ay : Oall p M a y := by
    have := hO2 y hyu2 hy_ne_ma
    rw [M.involutive] at this
    exact this
  -- `M y ∈ Vu u₁` and `a ≠ M y`, so `Oall y a`, giving `r(y, a) ≤ m`!
  have hmy_u1 : Vu u₁ (M.val y) := by
    rcases hall_two_colors (M.val y) (W_M_val hyu2.1) with h1 | h2
    · exact h1
    · exact False.elim (lemma5_A_edge_bichromatic (by omega) hbad hM
        (hallA y hyu2.1) (hallA (M.val y) (W_M_val hyu2.1)) (hyu2.2.trans h2.2.symm))
  have ha_ne_my : a ≠ M.val y := fun h => hy_ne_ma (by
    have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
  have ho_ya : Oall p M y a := by
    have ⟨_, hOy⟩ := hVu_eq_and_Oall u₁ (M.val y) hmy_u1
    have := hOy a ⟨haW, rfl⟩ ha_ne_my
    rw [M.involutive] at this
    exact this
  have hay_ne : a ≠ y := fun h => hu12 (by rw [← h] at hyu2; exact hyu2.2)
  have hhm : Hm p a y := ⟨hay_ne, ho_ay.2.2.2, ho_ya.2.2.2⟩
  have hry : R p M a y := lemma4_Hm_imp_R hbad hM haW hyu2.1 hhm
  exact hy_ne_ma (hallK2 a haW y hry)

/-- Main Odd Existence Theorem: For every `m ≥ 3` and every complete preference profile on
    `2 * m + 1` agents, there exists an `m`-stable matching. -/
theorem exists_m_stable_odd (m : Nat) (hm : 3 ≤ m) (p : Spec.CompleteProfile (2 * m + 1)) :
    ∃ μ : Spec.Matching (2 * m + 1), Spec.IsKStable p m μ :=
  Classical.byContradiction (fun hno => by
    have hbad : BadProfile p := fun μ hst => hno ⟨μ, hst⟩
    rcases exists_max_HmMatching p with ⟨M, hM⟩
    exact lemma9_kill_A_eq_W hm hbad hM)

end FanelliMoscardelliDisproof
