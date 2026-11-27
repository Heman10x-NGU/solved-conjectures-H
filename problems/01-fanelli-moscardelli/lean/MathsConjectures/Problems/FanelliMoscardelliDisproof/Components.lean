module

public import Init
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Rigidity

@[expose] public section

namespace FanelliMoscardelliDisproof

open Classical

/-! ### Lemma 4: Universal `R`-rigidity and component decomposition of `H_m[W]` -/

/-- `H_m`-reachability inside `W`: `W \ {w, s}` has an `H_m`-perfect matching. -/
def R {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (w s : Fin (2 * m + 1)) : Prop :=
  w ≠ s ∧ W M w ∧ W M s ∧ HasHmPM p (fun i => W M i ∧ i ≠ w ∧ i ≠ s)

theorem R_symm {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)} {M : Spec.Matching (2 * m + 1)}
    {w s : Fin (2 * m + 1)} (h : R p M w s) : R p M s w := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_⟩
  exact HasHmPM_congr (fun i => by constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩) h.2.2.2

theorem R_M_val {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)} {M : Spec.Matching (2 * m + 1)}
    (hM : IsMaxHmMatching p M) {w : Fin (2 * m + 1)} (hw : W M w) :
    R p M w (M.val w) := by
  refine ⟨fun h => hw h.symm, hw, W_M_val hw, ?_⟩
  let S : Fin (2 * m + 1) → Prop := fun i => W M i ∧ i ≠ w ∧ i ≠ M.val w
  have h1 : ∀ i, S i → S (M.val i) := by
    rintro i ⟨hiw, hi1, hi2⟩
    refine ⟨W_M_val hiw, ?_, ?_⟩
    · intro h; apply hi2; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · intro h; apply hi1; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
  have h2 : ∀ i, ¬ S i → ¬ S ((idMatching (2 * m + 1)).val i) := fun _ h => h
  let ν := combineMatching S M (idMatching (2 * m + 1)) h1 h2
  refine ⟨ν, ?_, ?_⟩
  · intro i hi
    rw [combineMatching_pos hi]
    exact ⟨h1 i hi, hM.1 i hi.1⟩
  · intro i hi
    rw [combineMatching_neg hi]; rfl

/-- Lemma 4(1): Universal `R`-blocking. -/
theorem lemma4_universal_R_blocking {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {w s u : Fin (2 * m + 1)} (hr : R p M w s) (hu : U M u) :
    (u = f p s ∧ Spec.partnerRank p u s + m ≤ Spec.partnerRank p u w) ∨
    (Spec.partnerRank p w s + m ≤ Spec.partnerRank p w u ∧ Spec.partnerRank p s w ≤ m + 1) := by
  rcases hr with ⟨hws, hww, hsw, ν, hνin, hνout⟩
  rcases lemma3_block_free_U hbad hM hu hsw with ⟨μU, hμU_in, hμU_out, hμU_safe⟩
  let SU : Fin (2 * m + 1) → Prop := fun i => U M i ∧ i ≠ u
  let SW : Fin (2 * m + 1) → Prop := fun i => W M i ∧ i ≠ w ∧ i ≠ s
  have hrest1 : ∀ i, SU i → SU (μU.val i) := fun i hi => (hμU_in i hi).1
  have hrest2 : ∀ i, ¬ SU i → ¬ SU (ν.val i) := by
    intro i hi hmem
    by_cases hswi : SW i
    · have hw' := (hνin i hswi).1.1
      exact hw' hmem.1
    · rw [hνout i hswi] at hmem
      exact hi hmem
  let μRest := combineMatching SU μU ν hrest1 hrest2
  let Puw : Fin (2 * m + 1) → Prop := fun i => i = u ∨ i = w
  have huw_ne : u ≠ w := fun h => hww (h ▸ hu)
  have hus_ne : u ≠ s := fun h => hsw (h ▸ hu)
  have hpuw1 : ∀ i, Puw i → Puw ((swapMatching u w).val i) := by
    rintro i (rfl | rfl)
    · rw [swapMatching_left]; exact Or.inr rfl
    · rw [swapMatching_right]; exact Or.inl rfl
  have hpuw2 : ∀ i, ¬ Puw i → ¬ Puw (μRest.val i) := by
    intro i hi hmem
    by_cases hsui : SU i
    · rw [combineMatching_pos hsui] at hmem
      have h1 := (hμU_in i hsui).1
      rcases hmem with heq | heq
      · exact h1.2 heq
      · exact hww (heq ▸ h1.1)
    · rw [combineMatching_neg hsui] at hmem
      by_cases hswi : SW i
      · have h1 := (hνin i hswi).1
        rcases hmem with heq | heq
        · exact h1.1 (heq ▸ hu)
        · exact h1.2.1 heq
      · rw [hνout i hswi] at hmem
        exact hi hmem
  let μ := combineMatching Puw (swapMatching u w) μRest hpuw1 hpuw2
  have hμ_u : μ.val u = w := by rw [combineMatching_pos (Or.inl rfl), swapMatching_left]
  have hμ_w : μ.val w = u := by rw [combineMatching_pos (Or.inr rfl), swapMatching_right]
  have hμ_SU : ∀ i, SU i → μ.val i = μU.val i := by
    intro i hi
    have hnp : ¬ Puw i := by
      rintro (rfl | rfl)
      · exact hi.2 rfl
      · exact hww hi.1
    rw [combineMatching_neg hnp, combineMatching_pos hi]
  have hμ_SW : ∀ i, SW i → μ.val i = ν.val i := by
    intro i hi
    have hnp : ¬ Puw i := by
      rintro (rfl | rfl)
      · exact hi.1 hu
      · exact hi.2.1 rfl
    have hnsu : ¬ SU i := fun h => hi.1 h.1
    rw [combineMatching_neg hnp, combineMatching_neg hnsu]
  have hμ_s : μ.val s = s := by
    have hnp : ¬ Puw s := by
      rintro (rfl | rfl)
      · exact hus_ne rfl
      · exact hws rfl
    have hnsu : ¬ SU s := fun h => hsw h.1
    have hnsw : ¬ SW s := fun h => h.2.2 rfl
    rw [combineMatching_neg hnp, combineMatching_neg hnsu, hνout s hnsw]
  have hμ_matched : ∀ i, i ≠ s → μ.val i ≠ i := by
    intro i his
    by_cases hpi : Puw i
    · rcases hpi with rfl | rfl
      · rw [hμ_u]; exact huw_ne.symm
      · rw [hμ_w]; exact huw_ne
    · by_cases hui : U M i
      · have hsui : SU i := ⟨hui, fun h => hpi (Or.inl h)⟩
        rw [hμ_SU i hsui]
        exact (hμU_in i hsui).2
      · have hswi : SW i := ⟨(W_iff_not_U M i).mpr hui, fun h => hpi (Or.inr h), his⟩
        rw [hμ_SW i hswi]
        exact (hνin i hswi).2.1.symm
  have hno_SW : ∀ x y, SW x → ¬ Spec.IsKBlockingPair p m μ x y := by
    intro x y hswx hb
    have himm : Spec.partnerRank p x (μ.val x) ≤ m := by
      rw [hμ_SW x hswx]
      exact (hνin x hswx).2.2.1
    exact immune_no_block_left himm hb
  have honly : ∀ x y, Spec.IsKBlockingPair p m μ x y → (x = u ∨ x = w ∨ x = s) := by
    intro x y hb
    by_cases hxu : U M x
    · by_cases hxeq : x = u
      · exact Or.inl hxeq
      · exact False.elim (hμU_safe μ hμ_SU hμ_s hμ_matched x y hxu hxeq hb)
    · have hxw : W M x := (W_iff_not_U M x).mpr hxu
      by_cases hxw' : x = w
      · exact Or.inr (Or.inl hxw')
      · by_cases hxs : x = s
        · exact Or.inr (Or.inr hxs)
        · exact False.elim (hno_SW x y ⟨hxw, hxw', hxs⟩ hb)
  rcases exists_blocking_pair hbad μ with ⟨i, j, hblk⟩
  have hcheck : ∀ a b, Spec.IsKBlockingPair p m μ a b → (a = u ∨ a = w) → b = s →
      (u = f p s ∧ Spec.partnerRank p u s + m ≤ Spec.partnerRank p u w) ∨
      (Spec.partnerRank p w s + m ≤ Spec.partnerRank p w u ∧ Spec.partnerRank p s w ≤ m + 1) := by
    intro a b hb ha hbe
    rw [hbe] at hb
    rcases ha with hau | haw
    · rw [hau] at hb
      have ⟨hf, hgain⟩ := not_Hm_single_matched_block_imp_f (hμ_matched u hus_ne) hμ_s
        (lemma2_U_Hm_isolated hbad hM hu) hb
      rw [hμ_u] at hgain
      exact Or.inl ⟨hf, hgain⟩
    · rw [haw] at hb
      have h1 := hb.2.2.1
      rw [hμ_w] at h1
      have ⟨_, h2⟩ := single_matched_block_ranks (hμ_matched w hws) hμ_s hb
      exact Or.inr ⟨h1, h2⟩
  have hi3 := honly i j hblk
  have hj3 := honly j i (isKBlockingPair_symm hblk)
  rcases hi3 with hi | hi | hi <;> rcases hj3 with hj | hj | hj
  · exact False.elim (hblk.1 (hi.trans hj.symm))
  · exact False.elim (hblk.2.1 (by rw [hi, hj, hμ_u]))
  · exact hcheck i j hblk (Or.inl hi) hj
  · exact False.elim (hblk.2.1 (by rw [hi, hj, hμ_w]))
  · exact False.elim (hblk.1 (hi.trans hj.symm))
  · exact hcheck i j hblk (Or.inr hi) hj
  · exact hcheck j i (isKBlockingPair_symm hblk) (Or.inl hj) hi
  · exact hcheck j i (isKBlockingPair_symm hblk) (Or.inr hj) hi
  · exact False.elim (hblk.1 (hi.trans hj.symm))

/-- Helper: there is always a vertex `u ∈ U` distinct from a given `x`. -/
theorem exists_U_ne {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M) (x : Fin (2 * m + 1)) :
    ∃ u : Fin (2 * m + 1), U M u ∧ u ≠ x := by
  have hge := lemma1_U_ge_three hbad hM
  by_cases hxu : U M x
  · have hc := cardP_erase hxu
    have hpos : 0 < cardP (fun i => U M i ∧ i ≠ x) := by omega
    exact cardP_pos_iff.mp hpos
  · have hpos : 0 < cardP (U M) := by omega
    rcases cardP_pos_iff.mp hpos with ⟨u, hu⟩
    exact ⟨u, hu, fun h => hxu (h ▸ hu)⟩

/-- Lemma 4(2): `s ∈ R(w) ⇒ {w, s} ∈ E(H_m[W])`. -/
theorem lemma4_R_imp_Hm {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {w s : Fin (2 * m + 1)} (hr : R p M w s) : Hm p w s := by
  have hone : ∀ a b, R p M a b → Spec.partnerRank p a b ≤ m := by
    intro a b hab
    rcases exists_U_ne hbad hM (f p b) with ⟨u, hu, huf⟩
    rcases lemma4_universal_R_blocking hbad hM hab hu with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact False.elim (huf h1)
    · have hne : u ≠ a := fun h => hab.2.1 (h ▸ hu)
      have hle := partnerRank_ne_le p hne
      omega
  exact ⟨hr.1, hone w s hr, hone s w (R_symm hr)⟩

/-- Replacing two disjoint `M`-edges `{a, M a}` and `{c, M c}` by `{M a, c}` gives an
    `H_m`-perfect matching on `W \ {a, M c}`. -/
theorem hasHmPM_two_swap {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hM : IsMaxHmMatching p M)
    {a c : Fin (2 * m + 1)} (ha : W M a) (hc : W M c)
    (hac : a ≠ c) (hamc : a ≠ M.val c) (he : Hm p (M.val a) c) :
    R p M a (M.val c) := by
  let b := M.val a
  let d := M.val c
  have hbw : W M b := W_M_val ha
  have hdw : W M d := W_M_val hc
  have hbc : b ≠ c := he.1
  have had : a ≠ d := hamc
  have hab : a ≠ b := fun h => ha h.symm
  have hcd : c ≠ d := fun h => hc h.symm
  have hbd : b ≠ d := fun h => hac (by
    have := congrArg M.val h
    rw [M.involutive, M.involutive] at this
    exact this)
  refine ⟨had, ha, hdw, ?_⟩
  let S : Fin (2 * m + 1) → Prop := fun i => W M i ∧ i ≠ a ∧ i ≠ d
  let P4 : Fin (2 * m + 1) → Prop := fun i => i = a ∨ i = b ∨ i = c ∨ i = d
  let Rest : Fin (2 * m + 1) → Prop := fun i => W M i ∧ ¬ P4 i
  have hrest_in : ∀ i, Rest i → Rest (M.val i) := by
    rintro i ⟨hiw, hinp⟩
    refine ⟨W_M_val hiw, ?_⟩
    rintro (h | h | h | h)
    · apply hinp; right; left
      have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; left
      have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
    · apply hinp; right; right; right
      have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; right; right; left
      have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
  have hswap_in : ∀ i, (i = b ∨ i = c) → (swapMatching b c).val i = b ∨ (swapMatching b c).val i = c := by
    rintro i (rfl | rfl)
    · rw [swapMatching_left]; exact Or.inr rfl
    · rw [swapMatching_right]; exact Or.inl rfl
  let μM := combineMatching Rest M (idMatching (2 * m + 1)) hrest_in (fun _ h => h)
  have hμM_pos : ∀ i, Rest i → μM.val i = M.val i := fun _ hr => combineMatching_pos hr
  have hμM_neg : ∀ i, ¬ Rest i → μM.val i = i := fun _ hr => combineMatching_neg hr
  have hμM_out : ∀ i, ¬ (i = b ∨ i = c) → ¬ (μM.val i = b ∨ μM.val i = c) := by
    intro i hi hmem
    by_cases hr : Rest i
    · rw [hμM_pos i hr] at hmem
      have hr' := hrest_in i hr
      rcases hmem with h1 | h1
      · exact hr'.2 (Or.inr (Or.inl h1))
      · exact hr'.2 (Or.inr (Or.inr (Or.inl h1)))
    · rw [hμM_neg i hr] at hmem
      exact hi hmem
  let ν := combineMatching (fun i => i = b ∨ i = c) (swapMatching b c) μM hswap_in hμM_out
  refine ⟨ν, ?_, ?_⟩
  · intro i ⟨hiw, hia, hid⟩
    by_cases hbc_i : i = b ∨ i = c
    · rw [combineMatching_pos hbc_i]
      rcases hbc_i with rfl | rfl
      · rw [swapMatching_left]; exact ⟨⟨hc, hac.symm, hcd⟩, he⟩
      · rw [swapMatching_right]; exact ⟨⟨hbw, hab.symm, hbd⟩, Hm_symm he⟩
    · have hri : Rest i := ⟨hiw, fun h => by
        rcases h with rfl | rfl | rfl | rfl
        · exact hia rfl
        · exact hbc_i (Or.inl rfl)
        · exact hbc_i (Or.inr rfl)
        · exact hid rfl⟩
      rw [combineMatching_neg hbc_i, hμM_pos i hri]
      have hr' := hrest_in i hri
      exact ⟨⟨hr'.1, fun h => hr'.2 (Or.inl h), fun h => hr'.2 (Or.inr (Or.inr (Or.inr h)))⟩, hM.1 i hiw⟩
  · intro i hns
    have hnbc : ¬ (i = b ∨ i = c) := by
      rintro (rfl | rfl)
      · exact hns ⟨hbw, hab.symm, hbd⟩
      · exact hns ⟨hc, hac.symm, hcd⟩
    have hnri : ¬ Rest i := by
      rintro ⟨hiw, hinp⟩
      exact hns ⟨hiw, fun h => hinp (Or.inl h), fun h => hinp (Or.inr (Or.inr (Or.inr h)))⟩
    rw [combineMatching_neg hnbc, hμM_neg i hnri]

/-- Rule A (4-cycle closure): unconditionally for all `a, c ∈ W`, `Hm (M a) c → Hm a (M c)`. -/
theorem lemma4_ruleA {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {a c : Fin (2 * m + 1)} (ha : W M a) (hc : W M c)
    (he : Hm p (M.val a) c) : Hm p a (M.val c) := by
  by_cases hac : a = c
  · subst hac; exact hM.1 a ha
  · by_cases hamc : a = M.val c
    · have hma : M.val a = c := by rw [hamc, M.involutive]
      exact False.elim (he.1 hma)
    · exact lemma4_R_imp_Hm hbad hM (hasHmPM_two_swap hM ha hc hac hamc he)

/-- Converse of Lemma 4(2): `Hm p w s → R p M w s` for all `w, s ∈ W`. -/
theorem lemma4_Hm_imp_R {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {w s : Fin (2 * m + 1)} (hw : W M w) (hs : W M s) (he : Hm p w s) :
    R p M w s := by
  by_cases hsm : s = M.val w
  · subst hsm; exact R_M_val hM hw
  · have h1 : Hm p (M.val w) (M.val s) := by
      have hhe : Hm p (M.val (M.val w)) s := by rw [M.involutive]; exact he
      exact lemma4_ruleA hbad hM (W_M_val hw) hs hhe
    have hsw : w ≠ M.val s := fun h => hsm (by
      have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
    have hr := hasHmPM_two_swap hM hw (W_M_val hs) hsw (by rw [M.involutive]; exact he.1) h1
    rw [M.involutive] at hr
    exact hr

theorem lemma4_R_iff_Hm {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {w s : Fin (2 * m + 1)} (hw : W M w) (hs : W M s) :
    R p M w s ↔ Hm p w s :=
  ⟨lemma4_R_imp_Hm hbad hM, lemma4_Hm_imp_R hbad hM hw hs⟩

/-- Replacing three pairwise disjoint `M`-edges `{a₁, b₁}, {a₂, b₂}, {a₃, b₃}` by
    `{a₁, b₂}` and `{a₂, b₃}` gives `R (b₁, a₃)` and hence `Hm p b₁ a₃`. -/
theorem hasHmPM_three_swap {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {a₁ a₂ a₃ : Fin (2 * m + 1)}
    (h1 : W M a₁) (h2 : W M a₂) (h3 : W M a₃)
    (h12 : a₁ ≠ a₂) (h12m : a₁ ≠ M.val a₂)
    (h13 : a₁ ≠ a₃) (h13m : a₁ ≠ M.val a₃)
    (h23 : a₂ ≠ a₃) (h23m : a₂ ≠ M.val a₃)
    (he₁ : Hm p a₁ (M.val a₂)) (he₂ : Hm p a₂ (M.val a₃)) :
    Hm p (M.val a₁) a₃ := by
  let b₁ := M.val a₁
  let b₂ := M.val a₂
  let b₃ := M.val a₃
  have hb₁w : W M b₁ := W_M_val h1
  have hb₂w : W M b₂ := W_M_val h2
  have hb₃w : W M b₃ := W_M_val h3
  have ha₁b₁ : a₁ ≠ b₁ := fun h => h1 h.symm
  have ha₂b₂ : a₂ ≠ b₂ := fun h => h2 h.symm
  have ha₃b₃ : a₃ ≠ b₃ := fun h => h3 h.symm
  have hb₁a₂ : b₁ ≠ a₂ := fun h => h12m (by have := congrArg M.val h; rw [M.involutive] at this; exact this)
  have hb₁b₂ : b₁ ≠ b₂ := fun h => h12 (by have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
  have hb₁a₃ : b₁ ≠ a₃ := fun h => h13m (by have := congrArg M.val h; rw [M.involutive] at this; exact this)
  have hb₁b₃ : b₁ ≠ b₃ := fun h => h13 (by have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
  have hb₂a₃ : b₂ ≠ a₃ := fun h => h23m (by have := congrArg M.val h; rw [M.involutive] at this; exact this)
  have hb₂b₃ : b₂ ≠ b₃ := fun h => h23 (by have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
  apply lemma4_R_imp_Hm hbad hM
  refine ⟨hb₁a₃, hb₁w, h3, ?_⟩
  let P6 : Fin (2 * m + 1) → Prop :=
    fun i => i = a₁ ∨ i = b₁ ∨ i = a₂ ∨ i = b₂ ∨ i = a₃ ∨ i = b₃
  let Rest : Fin (2 * m + 1) → Prop := fun i => W M i ∧ ¬ P6 i
  have hrest_in : ∀ i, Rest i → Rest (M.val i) := by
    rintro i ⟨hiw, hinp⟩
    refine ⟨W_M_val hiw, ?_⟩
    rintro (h | h | h | h | h | h)
    · apply hinp; right; left; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; left; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
    · apply hinp; right; right; right; left; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; right; right; left; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
    · apply hinp; right; right; right; right; right; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · apply hinp; right; right; right; right; left; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
  let μM := combineMatching Rest M (idMatching (2 * m + 1)) hrest_in (fun _ h => h)
  have hμM_pos : ∀ i, Rest i → μM.val i = M.val i := fun _ hr => combineMatching_pos hr
  have hμM_neg : ∀ i, ¬ Rest i → μM.val i = i := fun _ hr => combineMatching_neg hr
  let E2 : Fin (2 * m + 1) → Prop := fun i => i = a₂ ∨ i = b₃
  have he2_in : ∀ i, E2 i → E2 ((swapMatching a₂ b₃).val i) := by
    rintro i (rfl | rfl)
    · rw [swapMatching_left]; exact Or.inr rfl
    · rw [swapMatching_right]; exact Or.inl rfl
  have he2_out : ∀ i, ¬ E2 i → ¬ E2 (μM.val i) := by
    intro i hi hmem
    by_cases hr : Rest i
    · rw [hμM_pos i hr] at hmem
      have hr' := hrest_in i hr
      rcases hmem with h | h
      · exact hr'.2 (Or.inr (Or.inr (Or.inl h)))
      · exact hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · rw [hμM_neg i hr] at hmem
      exact hi hmem
  let μ2 := combineMatching E2 (swapMatching a₂ b₃) μM he2_in he2_out
  let E1 : Fin (2 * m + 1) → Prop := fun i => i = a₁ ∨ i = b₂
  have he1_in : ∀ i, E1 i → E1 ((swapMatching a₁ b₂).val i) := by
    rintro i (rfl | rfl)
    · rw [swapMatching_left]; exact Or.inr rfl
    · rw [swapMatching_right]; exact Or.inl rfl
  have he1_out : ∀ i, ¬ E1 i → ¬ E1 (μ2.val i) := by
    intro i hi hmem
    by_cases h2i : E2 i
    · rw [combineMatching_pos h2i] at hmem
      rcases h2i with rfl | rfl
      · rw [swapMatching_left] at hmem
        rcases hmem with h | h
        · exact h13m h.symm
        · exact hb₂b₃ h.symm
      · rw [swapMatching_right] at hmem
        rcases hmem with h | h
        · exact h12 h.symm
        · exact ha₂b₂ h
    · rw [combineMatching_neg h2i] at hmem
      by_cases hr : Rest i
      · rw [hμM_pos i hr] at hmem
        have hr' := hrest_in i hr
        rcases hmem with h | h
        · exact hr'.2 (Or.inl h)
        · exact hr'.2 (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rw [hμM_neg i hr] at hmem
        exact hi hmem
  let ν := combineMatching E1 (swapMatching a₁ b₂) μ2 he1_in he1_out
  refine ⟨ν, ?_, ?_⟩
  · intro i ⟨hiw, hib₁, hia₃⟩
    by_cases h1i : E1 i
    · rw [combineMatching_pos h1i]
      rcases h1i with rfl | rfl
      · rw [swapMatching_left]; exact ⟨⟨hb₂w, hb₁b₂.symm, hb₂a₃⟩, he₁⟩
      · rw [swapMatching_right]; exact ⟨⟨h1, ha₁b₁, h13⟩, Hm_symm he₁⟩
    · rw [combineMatching_neg h1i]
      by_cases h2i : E2 i
      · rw [combineMatching_pos h2i]
        rcases h2i with rfl | rfl
        · rw [swapMatching_left]; exact ⟨⟨hb₃w, hb₁b₃.symm, ha₃b₃.symm⟩, he₂⟩
        · rw [swapMatching_right]; exact ⟨⟨h2, hb₁a₂.symm, h23⟩, Hm_symm he₂⟩
      · have hri : Rest i := ⟨hiw, fun h => by
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl
          · exact h1i (Or.inl rfl)
          · exact hib₁ rfl
          · exact h2i (Or.inl rfl)
          · exact h1i (Or.inr rfl)
          · exact hia₃ rfl
          · exact h2i (Or.inr rfl)⟩
        rw [combineMatching_neg h2i, hμM_pos i hri]
        have hr' := hrest_in i hri
        exact ⟨⟨hr'.1, fun h => hr'.2 (Or.inr (Or.inl h)),
                fun h => hr'.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩, hM.1 i hiw⟩
  · intro i hns
    have hn1 : ¬ E1 i := by
      rintro (rfl | rfl)
      · exact hns ⟨h1, ha₁b₁, h13⟩
      · exact hns ⟨hb₂w, hb₁b₂.symm, hb₂a₃⟩
    have hn2 : ¬ E2 i := by
      rintro (rfl | rfl)
      · exact hns ⟨h2, hb₁a₂.symm, h23⟩
      · exact hns ⟨hb₃w, hb₁b₃.symm, ha₃b₃.symm⟩
    have hnr : ¬ Rest i := by
      rintro ⟨hiw, hinp⟩
      exact hns ⟨hiw, fun h => hinp (Or.inr (Or.inl h)),
                 fun h => hinp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩
    rw [combineMatching_neg hn1, combineMatching_neg hn2, hμM_neg i hnr]

/-! ### Component equivalence relation and `K_{2c}` vs `K_{c, c}` classification -/

def CompRel {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (v w : Fin (2 * m + 1)) : Prop :=
  W M v ∧ W M w ∧ (v = w ∨ Hm p v w ∨ Hm p (M.val v) w)

theorem compRel_refl {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)} {v : Fin (2 * m + 1)} (hv : W M v) :
    CompRel p M v v :=
  ⟨hv, hv, Or.inl rfl⟩

theorem compRel_of_Hm {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)} {v w : Fin (2 * m + 1)}
    (hv : W M v) (hw : W M w) (he : Hm p v w) : CompRel p M v w :=
  ⟨hv, hw, Or.inr (Or.inl he)⟩

theorem compRel_M_left {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)} (hM : IsMaxHmMatching p M)
    {v w : Fin (2 * m + 1)} (h : CompRel p M v w) : CompRel p M (M.val v) w := by
  rcases h with ⟨hv, hw, h3⟩
  refine ⟨W_M_val hv, hw, ?_⟩
  rcases h3 with rfl | he | he
  · exact Or.inr (Or.inl (Hm_symm (hM.1 v hv)))
  · exact Or.inr (Or.inr (by rw [M.involutive]; exact he))
  · exact Or.inr (Or.inl he)

theorem compRel_symm {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v w : Fin (2 * m + 1)} (h : CompRel p M v w) : CompRel p M w v := by
  rcases h with ⟨hv, hw, h3⟩
  refine ⟨hw, hv, ?_⟩
  rcases h3 with rfl | he | he
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Hm_symm he))
  · exact Or.inr (Or.inr (Hm_symm (lemma4_ruleA hbad hM hv hw he)))

theorem compRel_M_right {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v w : Fin (2 * m + 1)} (h : CompRel p M v w) : CompRel p M v (M.val w) :=
  compRel_symm hbad hM (compRel_M_left hM (compRel_symm hbad hM h))

theorem compRel_trans {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {a b c : Fin (2 * m + 1)} (hab : CompRel p M a b) (hbc : CompRel p M b c) :
    CompRel p M a c := by
  have ha := hab.1; have hb := hab.2.1; have hc := hbc.2.1
  by_cases h1 : a = b
  · subst h1; exact hbc
  by_cases h2 : a = M.val b
  · rw [h2]; exact compRel_M_left hM hbc
  by_cases h3 : b = c
  · subst h3; exact hab
  by_cases h4 : b = M.val c
  · rw [h4] at hab; have := compRel_M_right hbad hM hab; rw [M.involutive] at this; exact this
  by_cases h5 : a = c
  · subst h5; exact compRel_refl ha
  by_cases h6 : a = M.val c
  · rw [h6]; exact compRel_M_left hM (compRel_refl hc)
  -- Now `{a, M a}`, `{b, M b}`, `{c, M c}` are three pairwise disjoint `M`-edges.
  have hpick1 : ∃ a', (a' = a ∨ a' = M.val a) ∧ Hm p a' (M.val b) := by
    rcases hab.2.2 with rfl | he | he
    · exact False.elim (h1 rfl)
    · exact ⟨M.val a, Or.inr rfl, lemma4_ruleA hbad hM (W_M_val ha) hb (by rw [M.involutive]; exact he)⟩
    · exact ⟨a, Or.inl rfl, lemma4_ruleA hbad hM ha hb he⟩
  have hpick2 : ∃ c', (c' = c ∨ c' = M.val c) ∧ Hm p b (M.val c') := by
    rcases hbc.2.2 with rfl | he | he
    · exact False.elim (h3 rfl)
    · exact ⟨M.val c, Or.inr rfl, by rw [M.involutive]; exact he⟩
    · exact ⟨c, Or.inl rfl, lemma4_ruleA hbad hM hb hc he⟩
  rcases hpick1 with ⟨a', ha'eq, he1⟩
  rcases hpick2 with ⟨c', hc'eq, he2⟩
  have ha'w : W M a' := ha'eq.elim (fun h => h ▸ ha) (fun h => h ▸ W_M_val ha)
  have hc'w : W M c' := hc'eq.elim (fun h => h ▸ hc) (fun h => h ▸ W_M_val hc)
  have ha'b : a' ≠ b := by
    rcases ha'eq with rfl | rfl
    · exact h1
    · intro h; apply h2; have := congrArg M.val h; rw [M.involutive] at this; exact this
  have ha'mb : a' ≠ M.val b := he1.1
  have ha'c' : a' ≠ c' := by
    rcases ha'eq with rfl | rfl <;> rcases hc'eq with rfl | rfl
    · exact h5
    · exact h6
    · intro h; apply h6; have := congrArg M.val h; rw [M.involutive] at this; exact this
    · intro h; apply h5; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
  have ha'mc' : a' ≠ M.val c' := by
    rcases ha'eq with rfl | rfl <;> rcases hc'eq with rfl | rfl
    · exact h6
    · rw [M.involutive]; exact h5
    · intro h; apply h5; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this
    · rw [M.involutive]; intro h; apply h6; have := congrArg M.val h; rw [M.involutive] at this; exact this
  have hbc' : b ≠ c' := by
    rcases hc'eq with rfl | rfl
    · exact h3
    · exact h4
  have hbmc' : b ≠ M.val c' := he2.1
  have hres : Hm p (M.val a') c' :=
    hasHmPM_three_swap hbad hM ha'w hb hc'w ha'b ha'mb ha'c' ha'mc' hbc' hbmc' he1 he2
  have hcr : CompRel p M (M.val a') c' := compRel_of_Hm (W_M_val ha'w) hc'w hres
  have hcr1 : CompRel p M a c' := by
    rcases ha'eq with rfl | rfl
    · have := compRel_M_left hM hcr; rw [M.involutive] at this; exact this
    · rw [M.involutive] at hcr; exact hcr
  rcases hc'eq with rfl | rfl
  · exact hcr1
  · have := compRel_M_right hbad hM hcr1; rw [M.involutive] at this; exact this

/-- Canonical bipartition sides of a component `C(v)` relative to base `v ∈ W`. -/
def SideA {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (v w : Fin (2 * m + 1)) : Prop :=
  W M w ∧ (w = v ∨ Hm p (M.val v) w)

def SideB {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (v w : Fin (2 * m + 1)) : Prop :=
  W M w ∧ (w = M.val v ∨ Hm p v w)

def IsCliqueComp {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (v : Fin (2 * m + 1)) : Prop :=
  W M v ∧ ∀ x y, CompRel p M v x → CompRel p M v y → x ≠ y → Hm p x y

def IsBipComp {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (v : Fin (2 * m + 1)) : Prop :=
  W M v ∧
  (∀ w, CompRel p M v w ↔ SideA p M v w ∨ SideB p M v w) ∧
  (∀ w, SideA p M v w → ¬ SideB p M v w) ∧
  (∀ x y, SideA p M v x → SideB p M v y → Hm p x y) ∧
  (∀ x y, SideA p M v x → SideA p M v y → ¬ Hm p x y) ∧
  (∀ x y, SideB p M v x → SideB p M v y → ¬ Hm p x y) ∧
  2 ≤ cardP (SideA p M v)

theorem sideA_iff_M_sideB {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v w : Fin (2 * m + 1)} (hv : W M v) :
    SideA p M v w ↔ SideB p M v (M.val w) := by
  constructor
  · rintro ⟨hw, rfl | he⟩
    · exact ⟨W_M_val hv, Or.inl rfl⟩
    · exact ⟨W_M_val hw, Or.inr (lemma4_ruleA hbad hM hv hw he)⟩
  · rintro ⟨hmw, heq | he⟩
    · have hw : w = v := by have := congrArg M.val heq; rw [M.involutive, M.involutive] at this; exact this
      subst hw; exact ⟨hv, Or.inl rfl⟩
    · have hw : W M w := by have := W_M_val hmw; rw [M.involutive] at this; exact this
      have he' : Hm p (M.val (M.val v)) (M.val w) := by rw [M.involutive]; exact he
      have hres := lemma4_ruleA hbad hM (W_M_val hv) hmw he'
      rw [M.involutive] at hres
      exact ⟨hw, Or.inr hres⟩

theorem cardP_sideA_eq_sideB {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v : Fin (2 * m + 1)} (hv : W M v) :
    cardP (SideA p M v) = cardP (SideB p M v) := by
  apply cardP_eq_of_bij M.val M.val
  · intro i hi; exact (sideA_iff_M_sideB hbad hM hv).mp hi
  · intro j hj; exact (sideA_iff_M_sideB hbad hM hv).mpr (by rw [M.involutive]; exact hj)
  · intro i _; exact M.involutive i
  · intro j _; exact M.involutive j

/-- Lemma 4(3): Every component `C(v)` of `H_m[W]` is either a clique `K_{2c}` (`c ≥ 1`)
    or a complete bipartite graph `K_{c, c}` (`c ≥ 2`). -/
theorem lemma4_comp_dichotomy {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v : Fin (2 * m + 1)} (hv : W M v) :
    IsCliqueComp p M v ∨ IsBipComp p M v := by
  have hmv : W M (M.val v) := W_M_val hv
  have hvmv : v ≠ M.val v := fun h => hv h.symm
  have hcover : ∀ w, CompRel p M v w ↔ SideA p M v w ∨ SideB p M v w := by
    intro w
    constructor
    · rintro ⟨_, hw, rfl | he | he⟩
      · exact Or.inl ⟨hw, Or.inl rfl⟩
      · exact Or.inr ⟨hw, Or.inr he⟩
      · exact Or.inl ⟨hw, Or.inr he⟩
    · rintro (⟨hw, rfl | he⟩ | ⟨hw, rfl | he⟩)
      · exact compRel_refl hv
      · exact ⟨hv, hw, Or.inr (Or.inr he)⟩
      · exact compRel_M_right hbad hM (compRel_refl hv)
      · exact compRel_of_Hm hv hw he
  by_cases htri : ∃ w₀, W M w₀ ∧ Hm p v w₀ ∧ Hm p (M.val v) w₀
  · -- Clique case `K_{2c}` (`c ≥ 2`)
    left
    rcases htri with ⟨w₀, hw₀, hv_w₀, hmv_w₀⟩
    have hw₀_ne_v : w₀ ≠ v := hv_w₀.1.symm
    have hw₀_ne_mv : w₀ ≠ M.val v := hmv_w₀.1.symm
    have hv_mw₀ : Hm p v (M.val w₀) := lemma4_ruleA hbad hM hv hw₀ hmv_w₀
    have hmv_mw₀ : Hm p (M.val v) (M.val w₀) :=
      lemma4_ruleA hbad hM hmv hw₀ (by rw [M.involutive]; exact hv_w₀)
    -- Step 1: every `z ∈ C(v) \ {v, M v}` is adjacent to both `v` and `M v`.
    have hboth : ∀ z, CompRel p M v z → z ≠ v → z ≠ M.val v → Hm p v z ∧ Hm p (M.val v) z := by
      intro z hcz hzv hzmv
      have hzw := hcz.2.1
      by_cases hzw₀ : z = w₀
      · subst hzw₀; exact ⟨hv_w₀, hmv_w₀⟩
      by_cases hzmw₀ : z = M.val w₀
      · subst hzmw₀; exact ⟨hv_mw₀, hmv_mw₀⟩
      have hpair : ∀ v', (v' = v ∨ v' = M.val v) → Hm p v' z → Hm p (M.val v') z := by
        intro v' hv'eq hv'z
        have hv'w : W M v' := hv'eq.elim (fun h => h ▸ hv) (fun h => h ▸ hmv)
        have hv'_w₀ : Hm p v' w₀ := hv'eq.elim (fun h => h ▸ hv_w₀) (fun h => h ▸ hmv_w₀)
        have hmv'_mw₀ : Hm p (M.val v') (M.val w₀) := hv'eq.elim
          (fun h => h ▸ hmv_mw₀) (fun h => by rw [h, M.involutive]; exact hv_mw₀)
        have hv'_mw₀ : Hm p v' (M.val w₀) := hv'eq.elim
          (fun h => h ▸ hv_mw₀) (fun h => h ▸ hmv_mw₀)
        have hmv'_mz : Hm p (M.val v') (M.val z) :=
          lemma4_ruleA hbad hM (W_M_val hv'w) hzw (by rw [M.involutive]; exact hv'z)
        -- First get `Hm p (M w₀) z` via 3-swap on `{w₀, M w₀}, {v', M v'}, {z, M z}`:
        have hv'ne_w₀ : v' ≠ w₀ := hv'_w₀.1
        have hv'ne_mw₀ : v' ≠ M.val w₀ := hv'_mw₀.1
        have hv'ne_z : v' ≠ z := hv'z.1
        have hv'ne_mz : v' ≠ M.val z := by
          rcases hv'eq with rfl | rfl
          · intro h; apply hzmv; have := congrArg M.val h; rw [M.involutive] at this; exact this.symm
          · intro h; apply hzv; have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this.symm
        have hw₀_mz : w₀ ≠ M.val z := fun h => hzmw₀ (by
          have := congrArg M.val h; rw [M.involutive] at this; exact this.symm)
        have hmw₀_z : Hm p (M.val w₀) z := by
          have he1 : Hm p w₀ (M.val (M.val v')) := by rw [M.involutive]; exact Hm_symm hv'_w₀
          have he2 : Hm p (M.val v') (M.val z) := hmv'_mz
          exact hasHmPM_three_swap hbad hM hw₀ (W_M_val hv'w) hzw
            (fun h => hv'ne_mw₀ (by have := congrArg M.val h; rw [M.involutive] at this; exact this.symm))
            (by rw [M.involutive]; exact hv'ne_w₀.symm)
            (fun h => hzw₀ h.symm) hw₀_mz
            (fun h => hv'ne_mz (by have := congrArg M.val h; rw [M.involutive] at this; exact this))
            he2.1 he1 he2
        have hw₀_mz_hm : Hm p w₀ (M.val z) := lemma4_ruleA hbad hM hw₀ hzw hmw₀_z
        -- Now 3-swap on `{v', M v'}, {w₀, M w₀}, {z, M z}` with `{v', M w₀}` and `{w₀, M z}`:
        exact hasHmPM_three_swap hbad hM hv'w hw₀ hzw
          hv'ne_w₀ hv'ne_mw₀ hv'ne_z hv'ne_mz (fun h => hzw₀ h.symm) hw₀_mz
          hv'_mw₀ hw₀_mz_hm
      rcases hcz.2.2 with rfl | he | he
      · exact False.elim (hzv rfl)
      · exact ⟨he, hpair v (Or.inl rfl) he⟩
      · have h1 := hpair (M.val v) (Or.inr rfl) he
        rw [M.involutive] at h1
        exact ⟨h1, he⟩
    -- Step 2: any distinct `x, y ∈ C(v)` satisfy `Hm p x y`.
    refine ⟨hv, fun x y hcx hcy hxy => ?_⟩
    by_cases hxv : x = v
    · rw [hxv]
      by_cases hymv : y = M.val v
      · rw [hymv]; exact hM.1 v hv
      · exact (hboth y hcy (fun h => hxy (hxv.trans h.symm)) hymv).1
    by_cases hxmv : x = M.val v
    · rw [hxmv]
      by_cases hyv : y = v
      · rw [hyv]; exact Hm_symm (hM.1 v hv)
      · exact (hboth y hcy hyv (fun h => hxy (hxmv.trans h.symm))).2
    by_cases hyv : y = v
    · rw [hyv]; exact Hm_symm (hboth x hcx hxv hxmv).1
    by_cases hymv : y = M.val v
    · rw [hymv]; exact Hm_symm (hboth x hcx hxv hxmv).2
    by_cases hymx : y = M.val x
    · rw [hymx]; exact hM.1 x hcx.2.1
    -- `{v, M v}`, `{x, M x}`, `{y, M y}` are 3 disjoint `M`-edges; use `{v, M x}` and `{M v, M y}`
    have hmx_ne_v : M.val x ≠ v := fun h => hxmv (by
      have := congrArg M.val h; rw [M.involutive] at this; exact this)
    have hmx_ne_mv : M.val x ≠ M.val v := fun h => hxv (by
      have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
    have hmy_ne_v : M.val y ≠ v := fun h => hymv (by
      have := congrArg M.val h; rw [M.involutive] at this; exact this)
    have hmy_ne_mv : M.val y ≠ M.val v := fun h => hyv (by
      have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
    have hcmx := compRel_M_right hbad hM hcx
    have hcmy := compRel_M_right hbad hM hcy
    have he1 : Hm p (M.val x) (M.val (M.val v)) := by
      rw [M.involutive]; exact Hm_symm (hboth (M.val x) hcmx hmx_ne_v hmx_ne_mv).1
    have he2 : Hm p (M.val v) (M.val y) := (hboth (M.val y) hcmy hmy_ne_v hmy_ne_mv).2
    have hres := hasHmPM_three_swap hbad hM (W_M_val hcx.2.1) hmv hcy.2.1
      hmx_ne_mv (by rw [M.involutive]; exact hmx_ne_v)
      (fun h => hymx h.symm)
      (fun h => hxy (by have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this))
      (fun h => hymv h.symm) (fun h => hmy_ne_mv h.symm) he1 he2
    rw [M.involutive] at hres
    exact hres
  · -- No triangle on `{v, M v}`: either `K_2` (clique) or `K_{c, c}` (`c ≥ 2`).
    have hdisj : ∀ w, SideA p M v w → ¬ SideB p M v w := by
      rintro w ⟨hw, hw1 | h1⟩ ⟨_, hw2 | h2⟩
      · exact hvmv (hw1.symm.trans hw2)
      · rw [hw1] at h2; exact Hm_irrefl v h2
      · rw [hw2] at h1; exact Hm_irrefl (M.val v) h1
      · exact htri ⟨w, hw, h2, h1⟩
    have hcross : ∀ x y, SideA p M v x → SideB p M v y → Hm p x y := by
      rintro x y ⟨hxw, hxv_or⟩ ⟨hyw, hymv_or⟩
      rcases hxv_or with hxv | hmvx
      · rw [hxv]
        rcases hymv_or with hymv | hvy
        · rw [hymv]; exact hM.1 v hv
        · exact hvy
      · rcases hymv_or with hymv | hvy
        · rw [hymv]; exact Hm_symm hmvx
        · by_cases hxmy : x = M.val y
          · rw [hxmy]; exact Hm_symm (hM.1 y hyw)
          by_cases hxv0 : x = v
          · rw [hxv0]; exact hvy
          by_cases hymv0 : y = M.val v
          · rw [hymv0]; exact Hm_symm hmvx
          have hxy : x ≠ y := fun h => hdisj x ⟨hxw, Or.inr hmvx⟩ (h ▸ ⟨hyw, Or.inr hvy⟩)
          have hx_ne_mv : x ≠ M.val v := hmvx.1.symm
          have hy_ne_v : y ≠ v := hvy.1.symm
          have he1 : Hm p (M.val x) (M.val (M.val v)) := by
            rw [M.involutive]; exact Hm_symm (lemma4_ruleA hbad hM hv hxw hmvx)
          have he2 : Hm p (M.val v) (M.val y) :=
            lemma4_ruleA hbad hM hmv hyw (by rw [M.involutive]; exact hvy)
          have hmx_mv : M.val x ≠ M.val v := fun h => hxv0 (by
            have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
          have hmx_v : M.val x ≠ v := fun h => hx_ne_mv (by
            have := congrArg M.val h; rw [M.involutive] at this; exact this)
          have hmv_ne_y : M.val v ≠ y := fun h => hymv0 h.symm
          have hmv_ne_my : M.val v ≠ M.val y := fun h => hy_ne_v (by
            have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this.symm)
          have hmx_my : M.val x ≠ M.val y := fun h => hxy (by
            have := congrArg M.val h; rw [M.involutive, M.involutive] at this; exact this)
          have hres := hasHmPM_three_swap hbad hM (W_M_val hxw) hmv hyw
            hmx_mv (by rw [M.involutive]; exact hmx_v)
            (fun h => hxmy (by have := congrArg M.val h; rw [M.involutive] at this; exact this))
            hmx_my hmv_ne_y hmv_ne_my he1 he2
          rw [M.involutive] at hres
          exact hres
    have hindA : ∀ x y, SideA p M v x → SideA p M v y → ¬ Hm p x y := by
      rintro x y ⟨hxw, hxv_or⟩ ⟨hyw, hyv_or⟩ hxy
      rcases hxv_or with hxv | hmvx
      · rw [hxv] at hxy
        rcases hyv_or with hyv | hmvy
        · rw [hyv] at hxy; exact Hm_irrefl v hxy
        · exact htri ⟨y, hyw, hxy, hmvy⟩
      · rcases hyv_or with hyv | hmvy
        · rw [hyv] at hxy; exact htri ⟨x, hxw, Hm_symm hxy, hmvx⟩
        · by_cases hxv0 : x = v
          · rw [hxv0] at hxy; exact htri ⟨y, hyw, hxy, hmvy⟩
          by_cases hyv0 : y = v
          · rw [hyv0] at hxy; exact htri ⟨x, hxw, Hm_symm hxy, hmvx⟩
          have hvx0 : v ≠ x := fun h => hxv0 h.symm
          have hvy0 : v ≠ y := fun h => hyv0 h.symm
          have hx_ne_mv : x ≠ M.val v := hmvx.1.symm
          have hy_ne_mv : y ≠ M.val v := hmvy.1.symm
          have hx_ne_my : x ≠ M.val y := fun h =>
            hdisj x ⟨hxw, Or.inr hmvx⟩ (h ▸ (sideA_iff_M_sideB hbad hM hv).mp ⟨hyw, Or.inr hmvy⟩)
          have hvmx : Hm p v (M.val x) := lemma4_ruleA hbad hM hv hxw hmvx
          have he2' : Hm p x (M.val (M.val y)) := by rw [M.involutive]; exact hxy
          have hmv_my : Hm p (M.val v) (M.val y) :=
            hasHmPM_three_swap hbad hM hv hxw (W_M_val hyw)
              hvx0 (fun h => hx_ne_mv (by have := congrArg M.val h; rw [M.involutive] at this; exact this.symm))
              (fun h => hy_ne_mv (by have := congrArg M.val h; rw [M.involutive] at this; exact this.symm))
              (by rw [M.involutive]; exact hvy0)
              hx_ne_my (by rw [M.involutive]; exact hxy.1)
              hvmx he2'
          have hvy : Hm p v y := by
            have := lemma4_ruleA hbad hM hv (W_M_val hyw) hmv_my
            rw [M.involutive] at this
            exact this
          exact htri ⟨y, hyw, hvy, hmvy⟩
    have hindB : ∀ x y, SideB p M v x → SideB p M v y → ¬ Hm p x y := by
      intro x y hx hy hxy
      have hmx : SideA p M v (M.val x) := (sideA_iff_M_sideB hbad hM hv).mpr (by rw [M.involutive]; exact hx)
      have hmy : SideA p M v (M.val y) := (sideA_iff_M_sideB hbad hM hv).mpr (by rw [M.involutive]; exact hy)
      have hmxy : Hm p (M.val x) (M.val y) :=
        lemma4_ruleA hbad hM (W_M_val hx.1) hy.1 (by rw [M.involutive]; exact hxy)
      exact hindA (M.val x) (M.val y) hmx hmy hmxy
    have hge1 : 1 ≤ cardP (SideA p M v) :=
      cardP_pos_iff.mpr ⟨v, hv, Or.inl rfl⟩
    by_cases hge2 : 2 ≤ cardP (SideA p M v)
    · right
      exact ⟨hv, hcover, hdisj, hcross, hindA, hindB, hge2⟩
    · left
      have hcard1 : cardP (SideA p M v) = 1 := by omega
      have honlyA : ∀ x, SideA p M v x → x = v := by
        intro x hx
        exact Classical.byContradiction (fun hne => by
          have hc := cardP_erase (P := SideA p M v) ⟨hv, Or.inl rfl⟩
          have hpos : 0 < cardP (fun i => SideA p M v i ∧ i ≠ v) :=
            cardP_pos_iff.mpr ⟨x, hx, hne⟩
          omega)
      have honlyB : ∀ y, SideB p M v y → y = M.val v := by
        intro y hy
        have hmy : SideA p M v (M.val y) := (sideA_iff_M_sideB hbad hM hv).mpr (by rw [M.involutive]; exact hy)
        have heq := honlyA (M.val y) hmy
        have := congrArg M.val heq
        rw [M.involutive] at this
        exact this
      refine ⟨hv, fun x y hcx hcy hxy => ?_⟩
      rcases (hcover x).mp hcx with hxA | hxB <;> rcases (hcover y).mp hcy with hyA | hyB
      · exact False.elim (hxy ((honlyA x hxA).trans (honlyA y hyA).symm))
      · exact hcross x y hxA hyB
      · exact Hm_symm (hcross y x hyA hxB)
      · exact False.elim (hxy ((honlyB x hxB).trans (honlyB y hyB).symm))

theorem lemma4_clique_not_bip {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)} {v : Fin (2 * m + 1)}
    (hcl : IsCliqueComp p M v) (hbip : IsBipComp p M v) : False := by
  rcases hbip with ⟨hv, hcov, _, _, hindA, _, hge2⟩
  have h1 : SideA p M v v := ⟨hv, Or.inl rfl⟩
  have hc := cardP_erase (P := SideA p M v) h1
  have hpos : 0 < cardP (fun i => SideA p M v i ∧ i ≠ v) := by omega
  rcases cardP_pos_iff.mp hpos with ⟨x, hxA, hxv⟩
  have hcx : CompRel p M v x := (hcov x).mpr (Or.inl hxA)
  exact hindA v x h1 hxA (hcl.2 v x (compRel_refl hv) hcx hxv.symm)

theorem bipComp_R_eq_sideB {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v : Fin (2 * m + 1)} (hbip : IsBipComp p M v) (s : Fin (2 * m + 1)) :
    R p M v s ↔ SideB p M v s := by
  rcases hbip with ⟨hv, hcov, hdisj, hcross, hindA, _, _⟩
  constructor
  · intro hr
    have he := lemma4_R_imp_Hm hbad hM hr
    have hcs : CompRel p M v s := compRel_of_Hm hv hr.2.2.1 he
    rcases (hcov s).mp hcs with hsA | hsB
    · exact False.elim (hindA v s ⟨hv, Or.inl rfl⟩ hsA he)
    · exact hsB
  · intro hsB
    exact lemma4_Hm_imp_R hbad hM hv hsB.1 (hcross v s ⟨hv, Or.inl rfl⟩ hsB)

theorem bipComp_cardR_eq_sideA {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v : Fin (2 * m + 1)} (hbip : IsBipComp p M v) :
    cardP (fun s => R p M v s) = cardP (SideA p M v) := by
  rw [cardP_congr (bipComp_R_eq_sideB hbad hM hbip), cardP_sideA_eq_sideB hbad hM hbip.1]

/-! ### Lemma 5: Collapse of `(u, s)`-blocking and structure of `A` vs `B` -/

def InA {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (w : Fin (2 * m + 1)) : Prop :=
  W M w ∧ ∃ u, U M u ∧ Spec.partnerRank p w u ≤ m

def InB {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    (w : Fin (2 * m + 1)) : Prop :=
  W M w ∧ ∀ u, U M u → m + 1 ≤ Spec.partnerRank p w u

theorem W_split_A_B {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (M : Spec.Matching (2 * m + 1))
    {w : Fin (2 * m + 1)} (hw : W M w) : InA p M w ∨ InB p M w := by
  by_cases ha : ∃ u, U M u ∧ Spec.partnerRank p w u ≤ m
  · exact Or.inl ⟨hw, ha⟩
  · right
    refine ⟨hw, fun u hu => Classical.byContradiction (fun hlt => ha ⟨u, hu, by omega⟩)⟩

theorem inA_not_inB {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)} {w : Fin (2 * m + 1)}
    (ha : InA p M w) (hb : InB p M w) : False := by
  rcases ha.2 with ⟨u, hu, hle⟩
  have hge := hb.2 u hu
  omega

/-- Lemma 5(1): If `f(s) ∈ U` and `r(f(s), s) ≤ m`, then `R(s) = {M(s)}` (`C(s) = K_2`)
    and `r(s, M(s)) = 1`. -/
theorem lemma5_no_us_block {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {s : Fin (2 * m + 1)} (hs : W M s) (hfu : U M (f p s))
    (hru : Spec.partnerRank p (f p s) s ≤ m) :
    (∀ t, R p M s t → t = M.val s) ∧
    (∀ w, CompRel p M s w ↔ w = s ∨ w = M.val s) ∧
    Spec.partnerRank p s (M.val s) = 1 := by
  have hrank1 : ∀ t, R p M s t → Spec.partnerRank p s t = 1 := by
    intro t hst
    rcases lemma4_universal_R_blocking hbad hM hst hfu with ⟨_, h1⟩ | ⟨h2, _⟩
    · have hpos := partnerRank_pos p (f p s) t
      omega
    · rw [partnerRank_f] at h2
      have hpos := partnerRank_pos p s t
      omega
  have hrM : Spec.partnerRank p s (M.val s) = 1 := hrank1 (M.val s) (R_M_val hM hs)
  have honlyR : ∀ t, R p M s t → t = M.val s := fun t hst =>
    partnerRank_inj p s t (M.val s) ((hrank1 t hst).trans hrM.symm)
  have hcomp : ∀ w, CompRel p M s w ↔ w = s ∨ w = M.val s := by
    intro w
    constructor
    · rintro ⟨_, hw, rfl | he | he⟩
      · exact Or.inl rfl
      · exact Or.inr (honlyR w (lemma4_Hm_imp_R hbad hM hs hw he))
      · have he' := lemma4_ruleA hbad hM hs hw he
        have hmw := honlyR (M.val w) (lemma4_Hm_imp_R hbad hM hs (W_M_val hw) he')
        have := congrArg M.val hmw
        rw [M.involutive, M.involutive] at this
        exact Or.inl this
    · rintro (rfl | rfl)
      · exact compRel_refl hs
      · exact compRel_M_right hbad hM (compRel_refl hs)
  exact ⟨honlyR, hcomp, hrM⟩

/-- Corollary: when `s ∈ W` lies in a bipartite component `K_{c, c}` (`c ≥ 2`),
    no `(u, s)`-blocking is possible (`¬ (U M (f p s) ∧ r(f p s, s) ≤ m)`). -/
theorem lemma5_bip_no_us_block {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {v : Fin (2 * m + 1)} (hbip : IsBipComp p M v) :
    ¬ (U M (f p v) ∧ Spec.partnerRank p (f p v) v ≤ m) := by
  rintro ⟨hfu, hru⟩
  have ⟨honlyR, _, _⟩ := lemma5_no_us_block hbad hM hbip.1 hfu hru
  have hcard1 : cardP (fun s => R p M v s) = 1 := by
    have heq : cardP (fun s => R p M v s) = cardP (fun s => s = M.val v) :=
      cardP_congr (fun s => ⟨honlyR s, fun h => h ▸ R_M_val hM hbip.1⟩)
    rw [heq, cardP_singleton]
  have hcardA := bipComp_cardR_eq_sideA hbad hM hbip
  have hge2 := hbip.2.2.2.2.2.2
  omega

/-- Lemma 5(2): Complete structure of every vertex `w ∈ A`. -/
theorem lemma5_A_structure {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {w : Fin (2 * m + 1)} (hA : InA p M w) :
    let w' := M.val w
    (∀ t, R p M w t → t = w') ∧
    (∀ t, R p M w' t → t = w) ∧
    (∀ z, CompRel p M w z ↔ z = w ∨ z = w') ∧
    U M (f p w') ∧
    Spec.partnerRank p w (f p w') ≤ m ∧
    (∀ u, U M u → Spec.partnerRank p w u ≤ m → u = f p w') ∧
    Spec.partnerRank p w' w = 1 ∧
    Spec.partnerRank p (f p w') w' + m ≤ Spec.partnerRank p (f p w') w := by
  rcases hA with ⟨hw, u₀, hu₀, hru₀⟩
  let w' := M.val w
  have hw' : W M w' := W_M_val hw
  have huniq : ∀ u, U M u → Spec.partnerRank p w u ≤ m →
      u = f p (M.val w) ∧ Spec.partnerRank p u (M.val w) + m ≤ Spec.partnerRank p u w := by
    intro u hu hru
    rcases lemma4_universal_R_blocking hbad hM (R_M_val hM hw) hu with h1 | ⟨h2, _⟩
    · exact h1
    · have hpos := partnerRank_pos p w (M.val w)
      omega
  have ⟨hu₀_eq, hgap⟩ := huniq u₀ hu₀ hru₀
  have hfu' : U M (f p (M.val w)) := hu₀_eq ▸ hu₀
  have hrwf : Spec.partnerRank p w (f p (M.val w)) ≤ m := hu₀_eq ▸ hru₀
  have hgap' : Spec.partnerRank p (f p (M.val w)) (M.val w) + m ≤
      Spec.partnerRank p (f p (M.val w)) w := hu₀_eq ▸ hgap
  have hne_uw : w ≠ f p (M.val w) := fun h => hw (h ▸ hfu')
  have hle_uw : Spec.partnerRank p (f p (M.val w)) w ≤ 2 * m := partnerRank_ne_le p hne_uw
  have hrfw' : Spec.partnerRank p (f p (M.val w)) (M.val w) ≤ m := by omega
  have ⟨honlyRw', hcompw', hr1⟩ := lemma5_no_us_block hbad hM hw' hfu' hrfw'
  rw [M.involutive] at honlyRw' hr1
  have hcompw : ∀ z, CompRel p M w z ↔ z = w ∨ z = M.val w := by
    intro z
    have h1 : CompRel p M w z ↔ CompRel p M (M.val w) z :=
      ⟨compRel_M_left hM, fun h => by have := compRel_M_left hM h; rw [M.involutive] at this; exact this⟩
    rw [h1, hcompw' z, M.involutive]
    exact ⟨Or.symm, Or.symm⟩
  have honlyRw : ∀ t, R p M w t → t = M.val w := by
    intro t hwt
    have hct := compRel_of_Hm hw hwt.2.2.1 (lemma4_R_imp_Hm hbad hM hwt)
    rcases (hcompw t).mp hct with rfl | h2
    · exact False.elim (hwt.1 rfl)
    · exact h2
  exact ⟨honlyRw, honlyRw', hcompw, hfu', hrwf, fun u hu hru => (huniq u hu hru).1, hr1, hgap'⟩

theorem inA_card_top_U {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {w : Fin (2 * m + 1)} (hA : InA p M w) :
    cardP (fun u => U M u ∧ Spec.partnerRank p w u ≤ m) = 1 := by
  have hs := lemma5_A_structure hbad hM hA
  have heq : cardP (fun u => U M u ∧ Spec.partnerRank p w u ≤ m) =
      cardP (fun u => u = f p (M.val w)) :=
    cardP_congr (fun u => ⟨fun ⟨hu, hr⟩ => hs.2.2.2.2.2.1 u hu hr,
      fun h => h ▸ ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩⟩)
  rw [heq, cardP_singleton]

theorem inB_card_top_U {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)}
    {w : Fin (2 * m + 1)} (hB : InB p M w) :
    cardP (fun u => U M u ∧ Spec.partnerRank p w u ≤ m) = 0 :=
  cardP_eq_zero_iff.mpr (fun u ⟨hu, hr⟩ => by have := hB.2 u hu; omega)

/-- Lemma 5(3): If both endpoints of `{w, M w}` lie in `A`, then `f(w) ≠ f(M w)`. -/
theorem lemma5_A_edge_bichromatic {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {M : Spec.Matching (2 * m + 1)} (hm : 1 ≤ m)
    (hbad : BadProfile p) (hM : IsMaxHmMatching p M)
    {w : Fin (2 * m + 1)} (hAw : InA p M w) (hAmw : InA p M (M.val w)) :
    f p w ≠ f p (M.val w) := by
  intro heq
  have h1 := (lemma5_A_structure hbad hM hAw).2.2.2.2.2.2.2
  have h2 := (lemma5_A_structure hbad hM hAmw).2.2.2.2.2.2.2
  rw [M.involutive] at h2
  rw [← heq] at h1
  omega

end FanelliMoscardelliDisproof
