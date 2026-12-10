module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.BallotCount

@[expose] public section

namespace BGP52

theorem nodup_filter {α : Type} {xs : List α} (p : α → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      rw [List.nodup_cons] at h
      simp only [List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih h.2
      · simp only [↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

theorem nodup_map_inj {α β : Type} {xs : List α} {f : α → β}
    (hinj : ∀ a1 a2, f a1 = f a2 → a1 = a2) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
      exact h.1 ((hinj x a hfx) ▸ hx)

/-- List bijection counting lemma: if `f : α → β` and `g : β → α` restrict to mutual inverses
between `xs.filter p` and `ys.filter q` (both `Nodup`), then the two filtered lists have equal length. -/
theorem nodup_filter_card_eq {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (p : α → Bool) (q : β → Bool)
    (f : α → β) (g : β → α)
    (hndx : xs.Nodup) (hndy : ys.Nodup)
    (hfg : ∀ x ∈ xs, p x = true → f x ∈ ys ∧ q (f x) = true ∧ g (f x) = x)
    (hgf : ∀ y ∈ ys, q y = true → g y ∈ xs ∧ p (g y) = true ∧ f (g y) = y) :
    (xs.filter p).length = (ys.filter q).length := by
  have hle : ∀ {γ δ : Type} [BEq γ] [LawfulBEq γ] (as : List γ) (bs : List δ) (h : γ → δ),
      as.Nodup → (∀ a ∈ as, h a ∈ bs) → (∀ a1 ∈ as, ∀ a2 ∈ as, h a1 = h a2 → a1 = a2) →
      as.length ≤ bs.length := by
    intro γ δ _ _ as bs h hnd hmem hinj
    induction as generalizing bs with
    | nil => exact Nat.zero_le _
    | cons a as ih =>
        rw [List.nodup_cons] at hnd
        have hha : h a ∈ bs := hmem a (by simp)
        rcases List.append_of_mem hha with ⟨bs1, bs2, rfl⟩
        have hsub := ih (bs1 ++ bs2) hnd.2 (by
          intro x hx
          have hxm := hmem x (by simp [hx])
          simp at hxm ⊢
          rcases hxm with h1 | h2 | h3
          · exact Or.inl h1
          · exfalso
            have hxa : x = a := hinj x (by simp [hx]) a (by simp) h2
            exact hnd.1 (hxa ▸ hx)
          · exact Or.inr h3) (fun a1 h1 a2 h2 heq => hinj a1 (by simp [h1]) a2 (by simp [h2]) heq)
        simp at hsub ⊢
        omega
  have h1 : (xs.filter p).length ≤ (ys.filter q).length := by
    apply hle (xs.filter p) (ys.filter q) f (nodup_filter p hndx)
    · intro x hx
      rw [List.mem_filter] at hx ⊢
      have h := hfg x hx.1 hx.2
      exact ⟨h.1, h.2.1⟩
    · intro x1 h1 x2 h2 heq
      rw [List.mem_filter] at h1 h2
      have g1 := (hfg x1 h1.1 h1.2).2.2
      have g2 := (hfg x2 h2.1 h2.2).2.2
      rw [← g1, ← g2, heq]
  have h2 : (ys.filter q).length ≤ (xs.filter p).length := by
    apply hle (ys.filter q) (xs.filter p) g (nodup_filter q hndy)
    · intro y hy
      rw [List.mem_filter] at hy ⊢
      have h := hgf y hy.1 hy.2
      exact ⟨h.1, h.2.1⟩
    · intro y1 h1 y2 h2 heq
      rw [List.mem_filter] at h1 h2
      have f1 := (hgf y1 h1.1 h1.2).2.2
      have f2 := (hgf y2 h2.1 h2.2).2.2
      rw [← f1, ← f2, heq]
  omega

/-- Weighted bijection sum lemma: if `f` and `g` are mutual inverses between `Nodup` lists `xs`
and `ys` preserving weight `w1 x = w2 (f x)`, then `(xs.map w1).sum = (ys.map w2).sum`. -/
theorem nodup_sum_bijection {α β : Type}
    (xs : List α) (ys : List β) (w1 : α → Nat) (w2 : β → Nat)
    (f : α → β) (g : β → α)
    (hndx : xs.Nodup) (hndy : ys.Nodup)
    (hfg : ∀ x ∈ xs, f x ∈ ys ∧ g (f x) = x ∧ w1 x = w2 (f x))
    (hgf : ∀ y ∈ ys, g y ∈ xs ∧ f (g y) = y) :
    (xs.map w1).sum = (ys.map w2).sum := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp
      | cons y ys' =>
          have h := (hgf y (by simp)).1
          simp at h
  | cons x xs ih =>
      rw [List.nodup_cons] at hndx
      have hx := hfg x (by simp)
      rcases List.append_of_mem hx.1 with ⟨ys1, ys2, rfl⟩
      have hndy' : (ys1 ++ ys2).Nodup := by
        rw [List.nodup_append] at hndy ⊢
        rcases hndy with ⟨h1, h2, hd⟩
        rw [List.nodup_cons] at h2
        refine ⟨h1, h2.2, ?_⟩
        intro a ha b hb
        exact hd a ha b (by simp [hb])
      have hnot : f x ∉ ys1 ++ ys2 := by
        rw [List.nodup_append] at hndy
        rcases hndy with ⟨_, h2, hd⟩
        rw [List.nodup_cons] at h2
        intro hm
        simp at hm
        rcases hm with h1 | h3
        · exact hd (f x) h1 (f x) (by simp) rfl
        · exact h2.1 h3
      have hsub := ih (ys1 ++ ys2) hndx.2 hndy' (by
        intro a ha
        have ha' := hfg a (by simp [ha])
        refine ⟨?_, ha'.2.1, ha'.2.2⟩
        have hmem := ha'.1
        simp at hmem ⊢
        rcases hmem with h1 | h2 | h3
        · exact Or.inl h1
        · exfalso
          have heq : a = x := by rw [← ha'.2.1, h2, hx.2.1]
          exact hndx.1 (heq ▸ ha)
        · exact Or.inr h3) (by
        intro y hy
        have hy' := hgf y (by simp at hy ⊢; rcases hy with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2))
        have hne : g y ≠ x := by
          intro heq
          have hyeq : y = f x := by rw [← hy'.2, heq]
          exact hnot (hyeq ▸ hy)
        have hmem := hy'.1
        simp [hne] at hmem
        exact ⟨hmem, hy'.2⟩)
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hsub ⊢
      rw [hx.2.2]
      omega

theorem nodup_allWords (L len : Nat) : (Spec.allWords L len).Nodup := by
  induction len with
  | zero => simp [Spec.allWords]
  | succ k ih =>
      simp only [Spec.allWords]
      have hflat : ∀ (xs : List Nat), xs.Nodup →
          (xs.flatMap (fun a => (Spec.allWords L k).map (fun w => a :: w))).Nodup := by
        intro xs hnd
        induction xs with
        | nil => simp
        | cons a as ihas =>
            rw [List.nodup_cons] at hnd
            simp only [List.flatMap_cons]
            rw [List.nodup_append]
            refine ⟨?_, ihas hnd.2, ?_⟩
            · exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
            · intro u hu v hv heq
              subst heq
              simp only [List.mem_map] at hu
              simp only [List.mem_flatMap, List.mem_map] at hv
              rcases hu with ⟨w1, _, rfl⟩
              rcases hv with ⟨b, hb, w2, _, hcons⟩
              have hab : b = a := (List.cons.inj hcons).1
              exact hnd.1 (hab ▸ hb)
      exact hflat (List.range L) List.nodup_range

/-- Monotonicity of an occupied spot across one backgammon step (with `car ≠ 0`). -/
theorem backStep_occupied_ge {b : List Nat} {car pref q : Nat}
    (hcar : car ≠ 0) (hbq : b.getD q 0 ≠ 0) (hq : q < b.length) :
    (Spec.backStep b car pref).getD q 0 = b.getD q 0 ∨
    (Spec.backStep b car pref).getD q 0 = car := by
  by_cases hpref : pref < b.length
  · have hget := getD_eq_getElem?_some b pref hpref
    cases hval : b.getD pref 0 with
    | zero =>
        rw [hval] at hget
        rw [backStep_zero hget]
        by_cases hqp : q = pref
        · subst hqp; rw [hval] at hbq; exact False.elim (hbq rfl)
        · left; exact getD_set_ne _ _ _ _ hqp
    | succ old' =>
        rw [hval] at hget
        rw [backStep_succ hget]
        have hfz_ne : firstZero (b.set pref car) ≠ q := by
          intro heq
          have hlt : firstZero (b.set pref car) < (b.set pref car).length := by simp; omega
          have hz := getD_firstZero (b.set pref car) hlt
          rw [heq] at hz
          by_cases hqp : q = pref
          · subst hqp; rw [getD_set_eq _ _ _ hpref] at hz; exact hcar hz
          · rw [getD_set_ne _ _ _ _ hqp] at hz; exact hbq hz
        rw [getD_set_ne _ _ _ _ (Ne.symm hfz_ne)]
        by_cases hqp : q = pref
        · subst hqp; right; exact getD_set_eq _ _ _ hpref
        · left; exact getD_set_ne _ _ _ _ hqp
  · have hnone : b[pref]? = none := List.getElem?_eq_none (by omega)
    simp [Spec.backStep, hnone]

theorem length_backStep (b : List Nat) (car pref : Nat) :
    (Spec.backStep b car pref).length = b.length := by
  unfold Spec.backStep
  cases b[pref]? with
  | none => rfl
  | some v =>
      cases v with
      | zero => simp
      | succ _ => simp

theorem length_backRunAux (b : List Nat) (car : Nat) (s : List Nat) :
    (Spec.backRunAux b car s).length = b.length := by
  induction s generalizing b car with
  | nil => rfl
  | cons a as ih =>
      simp only [Spec.backRunAux]
      rw [ih, length_backStep]

/-- Multi-step monotonicity of an occupied spot: if `b[q] ≠ 0`, then after running
cars `r+1, r+2, ...`, spot `q` either still holds `b[q]` or holds some car `> r`. -/
theorem backRunAux_occupied_ge (b : List Nat) (r : Nat) (s : List Nat) {q : Nat}
    (hbq : b.getD q 0 ≠ 0) (hq : q < b.length) :
    (Spec.backRunAux b (r + 1) s).getD q 0 = b.getD q 0 ∨
    r < (Spec.backRunAux b (r + 1) s).getD q 0 := by
  induction s generalizing b r with
  | nil => left; rfl
  | cons pref rest ih =>
      simp only [Spec.backRunAux]
      have h1 := backStep_occupied_ge (pref := pref) (by omega : r + 1 ≠ 0) hbq hq
      have hlen1 : (Spec.backStep b (r + 1) pref).length = b.length := length_backStep _ _ _
      rcases h1 with heq | hcar
      · have hne1 : (Spec.backStep b (r + 1) pref).getD q 0 ≠ 0 := by rw [heq]; exact hbq
        rcases ih (Spec.backStep b (r + 1) pref) (r + 1) hne1 (by omega) with h2 | h2
        · left; exact h2.trans heq
        · right; omega
      · have hne1 : (Spec.backStep b (r + 1) pref).getD q 0 ≠ 0 := by rw [hcar]; omega
        rcases ih (Spec.backStep b (r + 1) pref) (r + 1) hne1 (by omega) with h2 | h2
        · right; rw [h2, hcar]; omega
        · right; omega

/-- If a car `car ≥ r + 1` prefers spot `a < b.length`, then after that step spot `a` holds `car`,
and hence at the end of `backRunAux`, spot `a` holds some car `≥ car > r`. -/
theorem backStep_getD_pref {b : List Nat} {car pref : Nat}
    (hcar : car ≠ 0) (hpref : pref < b.length) :
    (Spec.backStep b car pref).getD pref 0 = car := by
  have hget := getD_eq_getElem?_some b pref hpref
  cases hval : b.getD pref 0 with
  | zero =>
      rw [hval] at hget
      rw [backStep_zero hget, getD_set_eq _ _ _ hpref]
  | succ old' =>
      rw [hval] at hget
      rw [backStep_succ hget]
      have hfz_ne : firstZero (b.set pref car) ≠ pref := by
        intro heq
        have hlt : firstZero (b.set pref car) < (b.set pref car).length := by simp; omega
        have hz := getD_firstZero (b.set pref car) hlt
        rw [heq, getD_set_eq _ _ _ hpref] at hz
        exact hcar hz
      rw [getD_set_ne _ _ _ _ (Ne.symm hfz_ne), getD_set_eq _ _ _ hpref]

theorem backRunAux_mem_pref_gt {b : List Nat} {r : Nat} {s : List Nat} {a : Nat}
    (ha : a ∈ s) (halt : a < b.length) :
    r < (Spec.backRunAux b (r + 1) s).getD a 0 := by
  induction s generalizing b r with
  | nil => simp at ha
  | cons pref rest ih =>
      simp only [Spec.backRunAux]
      simp at ha
      rcases ha with rfl | hrest
      · have h1 := backStep_getD_pref (by omega : r + 1 ≠ 0) halt
        have hlen1 := length_backStep b (r + 1) a
        rcases backRunAux_occupied_ge (Spec.backStep b (r + 1) a) (r + 1) rest
            (by rw [h1]; omega) (by omega) with h2 | h2
        · rw [h2, h1]; omega
        · omega
      · have hlen1 := length_backStep b (r + 1) pref
        have h2 := ih hrest (b := Spec.backStep b (r + 1) pref) (r := r + 1) (by omega)
        omega

/-- For any `ValidBoard L r B`, `firstZero B ≤ r`. -/
theorem firstZero_le_r {L r : Nat} {B : List Nat} (hB : ValidBoard L r B) :
    firstZero B ≤ r := by
  by_cases hle : firstZero B ≤ r
  · exact hle
  · exfalso
    -- Every index i < firstZero B has 1 ≤ B[i] ≤ r, so r + 1 distinct indices have values in [1, r]
    have hfz_le : firstZero B ≤ L := by rw [← hB.1]; exact firstZero_le_length B
    have hall : ∀ i, i < r + 1 → 1 ≤ B.getD i 0 ∧ B.getD i 0 ≤ r := by
      intro i hi
      have hne := getD_lt_firstZero B (by omega : i < firstZero B)
      have hle2 := hB.2.1 i (by omega)
      omega
    have hcount : ∀ k, (List.filter (fun i => decide (1 ≤ B.getD i 0 ∧ B.getD i 0 ≤ k)) (List.range (r + 1))).length ≤ k := by
      intro k
      induction k with
      | zero =>
          have hempty : List.filter (fun i => decide (1 ≤ B.getD i 0 ∧ B.getD i 0 ≤ 0)) (List.range (r + 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro i _ hdec; have := of_decide_eq_true hdec; omega
          rw [hempty]; exact Nat.zero_le _
      | succ k ih =>
          have hpart : ∀ (xs : List Nat),
              (xs.filter (fun i => decide (1 ≤ B.getD i 0 ∧ B.getD i 0 ≤ k + 1))).length ≤
              (xs.filter (fun i => decide (1 ≤ B.getD i 0 ∧ B.getD i 0 ≤ k))).length +
              (xs.filter (fun i => decide (B.getD i 0 = k + 1))).length := by
            intro xs
            induction xs with
            | nil => simp
            | cons a as ihas =>
                simp only [List.filter_cons]
                by_cases h1 : 1 ≤ B.getD a 0 ∧ B.getD a 0 ≤ k
                · have h2 : 1 ≤ B.getD a 0 ∧ B.getD a 0 ≤ k + 1 := by omega
                  have h3 : ¬ (B.getD a 0 = k + 1) := by omega
                  rw [decide_eq_true h2, decide_eq_true h1, decide_eq_false h3]
                  simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
                · by_cases h3 : B.getD a 0 = k + 1
                  · have h2 : 1 ≤ B.getD a 0 ∧ B.getD a 0 ≤ k + 1 := by omega
                    rw [decide_eq_true h2, decide_eq_false h1, decide_eq_true h3]
                    simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
                  · have h2 : ¬ (1 ≤ B.getD a 0 ∧ B.getD a 0 ≤ k + 1) := by omega
                    rw [decide_eq_false h2, decide_eq_false h1, decide_eq_false h3]
                    simp only [Bool.false_eq_true, ↓reduceIte]; exact ihas
          have huniq : ((List.range (r + 1)).filter (fun i => decide (B.getD i 0 = k + 1))).length ≤ 1 := by
            by_cases hkr : k + 1 ≤ r
            · rcases hB.2.2 (k + 1) (by omega) hkr with ⟨p, hp, _, huniq_p⟩
              have hsub : ∀ xs : List Nat, xs.Nodup → (∀ i ∈ xs, i < L) →
                  (xs.filter (fun i => decide (B.getD i 0 = k + 1))).length ≤ 1 := by
                intro xs hnd hlt
                induction xs with
                | nil => simp
                | cons a as ihas =>
                    rw [List.nodup_cons] at hnd
                    simp only [List.filter_cons]
                    by_cases ha : B.getD a 0 = k + 1
                    · have hap : a = p := huniq_p a (hlt a (by simp)) ha
                      have hnil : as.filter (fun i => decide (B.getD i 0 = k + 1)) = [] := by
                        rw [List.filter_eq_nil_iff]
                        intro j hj hdec
                        have hjp := huniq_p j (hlt j (by simp [hj])) (of_decide_eq_true hdec)
                        exact hnd.1 (hap ▸ hjp ▸ hj)
                      rw [decide_eq_true ha, hnil]; simp
                    · rw [decide_eq_false ha]; simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ihas hnd.2 (fun j hj => hlt j (by simp [hj]))
              exact hsub (List.range (r + 1)) List.nodup_range (fun i hi => by simp at hi; omega)
            · have hnil : (List.range (r + 1)).filter (fun i => decide (B.getD i 0 = k + 1)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro i hi hdec; simp at hi
                have := hB.2.1 i (by omega); have := of_decide_eq_true hdec; omega
              rw [hnil]; simp
          have hp := hpart (List.range (r + 1))
          omega
    have hall_f : (List.range (r + 1)).filter (fun i => decide (1 ≤ B.getD i 0 ∧ B.getD i 0 ≤ r)) = List.range (r + 1) := by
      rw [List.filter_eq_self]
      intro i hi; simp at hi; exact decide_eq_true (hall i hi)
    have hcr := hcount r
    rw [hall_f, List.length_range] at hcr
    omega

/-- Prefix-Identity Invariant: any valid `r`-board `B` that can reach an outcome `pi`
starting with `1, 2, ..., r` must satisfy `PrefixId B`, and every suffix preference must be `≥ firstZero B`. -/
theorem prefixId_and_suffix_ge_of_ext {L r : Nat} {B pi s : List Nat}
    (hB : ValidBoard L r B)
    (hpi : ∀ q, q < r → pi.getD q 0 = q + 1)
    (hrun : Spec.backRunAux B (r + 1) s = pi)
    (hs : ∀ a ∈ s, a < L) :
    PrefixId B ∧ ∀ a ∈ s, firstZero B ≤ a := by
  have hfz_le : firstZero B ≤ r := firstZero_le_r hB
  have hfz_le_L : firstZero B ≤ L := by rw [← hB.1]; exact firstZero_le_length B
  constructor
  · intro q hq
    have hne := getD_lt_firstZero B hq
    have hocc := backRunAux_occupied_ge B r s hne (by rw [hB.1]; omega)
    rw [hrun, hpi q (by omega)] at hocc
    rcases hocc with heq | hgt
    · exact heq.symm
    · omega
  · intro a ha
    by_cases hge : firstZero B ≤ a
    · exact hge
    · exfalso
      have hgt := backRunAux_mem_pref_gt ha (b := B) (r := r) (by rw [hB.1]; exact hs a ha)
      rw [hrun, hpi a (by omega)] at hgt
      omega

/-- Drop the first `j` spots of a board and shift all nonzero car labels down by `j`. -/
def dropShift (j : Nat) (b : List Nat) : List Nat :=
  (b.drop j).map (fun x => if x == 0 then 0 else x - j)

/-- Prepend `(1, 2, ..., j)` and shift all nonzero car labels up by `j`. -/
def prependShift (j : Nat) (b' : List Nat) : List Nat :=
  (List.range j).map (· + 1) ++ b'.map (fun x => if x == 0 then 0 else x + j)

theorem length_dropShift (j : Nat) (b : List Nat) :
    (dropShift j b).length = b.length - j := by
  simp [dropShift]

theorem length_prependShift (j : Nat) (b' : List Nat) :
    (prependShift j b').length = j + b'.length := by
  simp [prependShift]

theorem getD_dropShift (j : Nat) (b : List Nat) (i : Nat) :
    (dropShift j b).getD i 0 =
      let x := b.getD (j + i) 0
      if x == 0 then 0 else x - j := by
  by_cases hi : i < b.length - j
  · change ((dropShift j b)[i]?).getD 0 = _
    simp only [dropShift, List.getElem?_map, List.getElem?_drop]
    rw [getD_eq_getElem?_some b (j + i) (by omega)]
    rfl
  · have h1 : (dropShift j b).length ≤ i := by rw [length_dropShift]; omega
    have h2 : b.length ≤ j + i := by omega
    simp [List.getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem getD_prependShift (j : Nat) (b' : List Nat) (i : Nat) :
    (prependShift j b').getD i 0 =
      if i < j then i + 1
      else let x := b'.getD (i - j) 0; if x == 0 then 0 else x + j := by
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    change ((prependShift j b')[i]?).getD 0 = i + 1
    simp only [prependShift]
    rw [List.getElem?_append_left (by simp [hij])]
    simp [List.getElem?_map, List.getElem?_range hij]
  · simp only [hij, ↓reduceIte]
    change ((prependShift j b')[i]?).getD 0 = _
    simp only [prependShift]
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range]
    by_cases hlt : i - j < b'.length
    · rw [List.getElem?_map, getD_eq_getElem?_some b' (i - j) hlt]
      rfl
    · have hnone : b'.getD (i - j) 0 = 0 := by
        simp [List.getD, List.getElem?_eq_none (by omega : b'.length ≤ i - j)]
      rw [List.getElem?_eq_none (by simp; omega), hnone]
      rfl

theorem firstZero_dropShift {j : Nat} {b : List Nat} (hj : j ≤ firstZero b)
    (hgt : ∀ i, j ≤ i → i < b.length → b.getD i 0 = 0 ∨ j < b.getD i 0) :
    firstZero (dropShift j b) = firstZero b - j := by
  by_cases hlt : firstZero b < b.length
  · apply firstZero_eq_of_spec
    · intro q hq
      rw [getD_dropShift]
      have hne := getD_lt_firstZero b (by omega : j + q < firstZero b)
      have hgtq := hgt (j + q) (by omega) (by omega)
      rcases hgtq with hz | hg
      · exact False.elim (hne hz)
      · have hbf : (b.getD (j + q) 0 == 0) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
    · rw [length_dropShift]; omega
    · rw [getD_dropShift]
      have heq : j + (firstZero b - j) = firstZero b := by omega
      rw [heq, getD_firstZero b hlt]; simp
  · have hfull : firstZero b = b.length := by have := firstZero_le_length b; omega
    have hle := firstZero_le_length (dropShift j b)
    rw [length_dropShift] at hle
    cases Nat.lt_or_eq_of_le hle with
    | inr heq => omega
    | inl hlt2 =>
        exfalso
        have hz := getD_firstZero (dropShift j b) (by rw [length_dropShift]; exact hlt2)
        rw [getD_dropShift] at hz
        have hne := getD_lt_firstZero b (by omega : j + firstZero (dropShift j b) < firstZero b)
        have hgtq := hgt (j + firstZero (dropShift j b)) (by omega) (by omega)
        rcases hgtq with h0 | hg
        · exact hne h0
        · have hbf : (b.getD (j + firstZero (dropShift j b)) 0 == 0) = false := beq_false_of_ne hne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hz; omega

theorem dropShift_prependShift (j : Nat) (b' : List Nat) :
    dropShift j (prependShift j b') = b' := by
  apply list_ext_getD _ _ (by rw [length_dropShift, length_prependShift]; omega)
  intro i hi
  rw [length_dropShift, length_prependShift] at hi
  rw [getD_dropShift, getD_prependShift]
  have hnot : ¬ (j + i < j) := by omega
  simp only [hnot, ↓reduceIte]
  have hsub : j + i - j = i := by omega
  rw [hsub]
  cases hx : b'.getD i 0 with
  | zero => simp
  | succ x' =>
      have hne : x' + 1 + j ≠ 0 := by omega
      have hbf : (x' + 1 + j == 0) = false := beq_false_of_ne hne
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, hbf, Bool.false_eq_true]
      omega

theorem prependShift_dropShift {L r j : Nat} {B : List Nat}
    (hB : ValidBoard L r B) (hpre : PrefixId B) (hj : j ≤ firstZero B) :
    prependShift j (dropShift j B) = B := by
  have hfz_le_L : firstZero B ≤ L := by rw [← hB.1]; exact firstZero_le_length B
  have hgt : ∀ i, j ≤ i → i < L → B.getD i 0 = 0 ∨ j < B.getD i 0 := by
    intro i hi hiL
    by_cases h0 : B.getD i 0 = 0
    · left; exact h0
    · right
      by_cases hle : B.getD i 0 ≤ j
      · exfalso
        let c := B.getD i 0
        have hc1 : 1 ≤ c := by omega
        have hcr : c ≤ r := hB.2.1 i hiL
        rcases hB.2.2 c hc1 hcr with ⟨p, _, _, huniq⟩
        have hprev : B.getD (c - 1) 0 = c := by
          have h := hpre (c - 1) (by omega)
          omega
        have hi_eq : i = c - 1 := (huniq i hiL rfl).trans (huniq (c - 1) (by omega) hprev).symm
        omega
      · omega
  apply list_ext_getD _ _ (by rw [length_prependShift, length_dropShift, hB.1]; omega)
  intro i hi
  rw [length_prependShift, length_dropShift, hB.1] at hi
  rw [getD_prependShift]
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact (hpre i (by omega)).symm
  · simp only [hij, ↓reduceIte, getD_dropShift]
    have hadd : j + (i - j) = i := by omega
    rw [hadd]
    rcases hgt i (by omega) (by omega) with h0 | hg
    · rw [h0]; rfl
    · have hne1 : B.getD i 0 ≠ 0 := by omega
      have hne2 : B.getD i 0 - j ≠ 0 := by omega
      have hb1 : (B.getD i 0 == 0) = false := beq_false_of_ne hne1
      have hb2 : (B.getD i 0 - j == 0) = false := beq_false_of_ne hne2
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
      omega

theorem dropShift_validBoard {L r j : Nat} {B : List Nat}
    (hB : ValidBoard L r B) (hpre : PrefixId B) (hj : j ≤ firstZero B) :
    ValidBoard (L - j) (r - j) (dropShift j B) ∧ PrefixId (dropShift j B) := by
  have hfz_le_r : firstZero B ≤ r := firstZero_le_r hB
  have hfz_le_L : firstZero B ≤ L := by rw [← hB.1]; exact firstZero_le_length B
  have hgt : ∀ i, j ≤ i → i < B.length → B.getD i 0 = 0 ∨ j < B.getD i 0 := by
    intro i hi hiL
    rw [hB.1] at hiL
    by_cases h0 : B.getD i 0 = 0
    · left; exact h0
    · right
      by_cases hle : B.getD i 0 ≤ j
      · exfalso
        let c := B.getD i 0
        rcases hB.2.2 c (by omega) (hB.2.1 i hiL) with ⟨p, _, _, huniq⟩
        have hprev : B.getD (c - 1) 0 = c := by have := hpre (c - 1) (by omega); omega
        have hi_eq := (huniq i hiL rfl).trans (huniq (c - 1) (by omega) hprev).symm
        omega
      · omega
  have hfz_ds := firstZero_dropShift hj hgt
  refine ⟨⟨by rw [length_dropShift, hB.1], ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [getD_dropShift]
    have hle := hB.2.1 (j + i) (by omega)
    cases hx : B.getD (j + i) 0 with
    | zero => simp
    | succ x' => simp; omega
  · intro c hc1 hcr
    rcases hB.2.2 (c + j) (by omega) (by omega) with ⟨p, hp, hBp, huniq⟩
    have hpge : j ≤ p := by
      by_cases hlt : p < j
      · have := hpre p (by omega); omega
      · omega
    refine ⟨p - j, by omega, ?_, ?_⟩
    · rw [getD_dropShift]
      have hadd : j + (p - j) = p := by omega
      rw [hadd, hBp]
      have hbf : (c + j == 0) = false := beq_false_of_ne (by omega)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
    · intro q hq hbq
      rw [getD_dropShift] at hbq
      rcases hgt (j + q) (by omega) (by rw [hB.1]; omega) with h0 | hg
      · rw [h0] at hbq; simp at hbq; omega
      · have hbf : (B.getD (j + q) 0 == 0) = false := beq_false_of_ne (by omega)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hbq
        have heq : B.getD (j + q) 0 = c + j := by omega
        have hqp := huniq (j + q) (by omega) heq
        omega
  · intro q hq
    rw [hfz_ds] at hq
    rw [getD_dropShift, hpre (j + q) (by omega)]
    have hbf : (j + q + 1 == 0) = false := beq_false_of_ne (by omega)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega

theorem prependShift_validBoard {L r j : Nat} {B' : List Nat}
    (hB' : ValidBoard L r B') (hpre' : PrefixId B') :
    ValidBoard (j + L) (j + r) (prependShift j B') ∧
    PrefixId (prependShift j B') ∧
    firstZero (prependShift j B') = j + firstZero B' := by
  have hfz : firstZero (prependShift j B') = j + firstZero B' := by
    by_cases hlt : firstZero B' < B'.length
    · apply firstZero_eq_of_spec
      · intro q hq
        rw [getD_prependShift]
        by_cases hqj : q < j
        · simp only [hqj, ↓reduceIte]; omega
        · simp only [hqj, ↓reduceIte]
          have hne := getD_lt_firstZero B' (by omega : q - j < firstZero B')
          have hbf : (B'.getD (q - j) 0 == 0) = false := beq_false_of_ne hne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [length_prependShift]; omega
      · rw [getD_prependShift]
        have hnot : ¬ (j + firstZero B' < j) := by omega
        simp only [hnot, ↓reduceIte]
        have hsub : j + firstZero B' - j = firstZero B' := by omega
        rw [hsub, getD_firstZero B' hlt]; simp
    · have hfull : firstZero B' = B'.length := by have := firstZero_le_length B'; omega
      have hle := firstZero_le_length (prependShift j B')
      rw [length_prependShift] at hle
      cases Nat.lt_or_eq_of_le hle with
      | inr heq => omega
      | inl hlt2 =>
          exfalso
          have hz := getD_firstZero (prependShift j B') (by rw [length_prependShift]; exact hlt2)
          rw [getD_prependShift] at hz
          by_cases hj2 : firstZero (prependShift j B') < j
          · simp only [hj2, ↓reduceIte] at hz; omega
          · simp only [hj2, ↓reduceIte] at hz
            have hne := getD_lt_firstZero B' (by omega : firstZero (prependShift j B') - j < firstZero B')
            have hbf : (B'.getD (firstZero (prependShift j B') - j) 0 == 0) = false := beq_false_of_ne hne
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hz; omega
  refine ⟨⟨by rw [length_prependShift, hB'.1], ?_, ?_⟩, ?_, hfz⟩
  · intro i hi
    rw [getD_prependShift]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]; omega
    · simp only [hij, ↓reduceIte]
      have hle := hB'.2.1 (i - j) (by omega)
      cases hx : B'.getD (i - j) 0 with
      | zero => simp
      | succ x' => simp; omega
  · intro c hc1 hcr
    by_cases hcj : c ≤ j
    · refine ⟨c - 1, by omega, ?_, ?_⟩
      · rw [getD_prependShift]; have hlt : c - 1 < j := by omega
        simp only [hlt, ↓reduceIte]; omega
      · intro q hq hbq
        rw [getD_prependShift] at hbq
        by_cases hqj : q < j
        · simp only [hqj, ↓reduceIte] at hbq; omega
        · simp only [hqj, ↓reduceIte] at hbq
          cases hx : B'.getD (q - j) 0 with
          | zero => rw [hx] at hbq; simp at hbq; omega
          | succ x' =>
              rw [hx] at hbq
              have hbf : (x' + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hbq; omega
    · rcases hB'.2.2 (c - j) (by omega) (by omega) with ⟨p, hp, hBp, huniq⟩
      refine ⟨j + p, by omega, ?_, ?_⟩
      · rw [getD_prependShift]
        have hnot : ¬ (j + p < j) := by omega
        simp only [hnot, ↓reduceIte]
        have hsub : j + p - j = p := by omega
        rw [hsub, hBp]
        have hbf : (c - j == 0) = false := beq_false_of_ne (by omega)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
      · intro q hq hbq
        rw [getD_prependShift] at hbq
        by_cases hqj : q < j
        · simp only [hqj, ↓reduceIte] at hbq; omega
        · simp only [hqj, ↓reduceIte] at hbq
          cases hx : B'.getD (q - j) 0 with
          | zero => rw [hx] at hbq; simp at hbq; omega
          | succ x' =>
              rw [hx] at hbq
              have hbf : (x' + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hbq
              have heq : B'.getD (q - j) 0 = c - j := by omega
              have hqp := huniq (q - j) (by omega) heq
              omega
  · intro q hq
    rw [hfz] at hq
    rw [getD_prependShift]
    by_cases hqj : q < j
    · simp only [hqj, ↓reduceIte]
    · simp only [hqj, ↓reduceIte]
      rw [hpre' (q - j) (by omega)]
      have hbf : (q - j + 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega

/-- Commutation of `backStep` with `dropShift` (requires only the first `j` spots hold `1..j`). -/
theorem backStep_dropShift {L r j car pref : Nat} {B : List Nat}
    (hB : ValidBoard L r B) (hj_pre : ∀ q, q < j → B.getD q 0 = q + 1) (hjL : j ≤ L)
    (hcar : j < car) (hpref1 : j ≤ pref) (hpref2 : pref < L) :
    dropShift j (Spec.backStep B car pref) =
      Spec.backStep (dropShift j B) (car - j) (pref - j) := by
  have hBlen : B.length = L := hB.1
  have hj_fz : j ≤ firstZero B := by
    by_cases hle : j ≤ firstZero B
    · exact hle
    · exfalso
      have hlt : firstZero B < j := by omega
      have hz := getD_firstZero B (by omega)
      have hq := hj_pre (firstZero B) hlt
      omega
  have hgt : ∀ i, j ≤ i → i < B.length → B.getD i 0 = 0 ∨ j < B.getD i 0 := by
    intro i hi hiL
    rw [hBlen] at hiL
    by_cases h0 : B.getD i 0 = 0
    · left; exact h0
    · right
      by_cases hle : B.getD i 0 ≤ j
      · exfalso
        let c := B.getD i 0
        rcases hB.2.2 c (by omega) (hB.2.1 i hiL) with ⟨p, _, _, huniq⟩
        have hprev : B.getD (c - 1) 0 = c := by have := hj_pre (c - 1) (by omega); omega
        have hi_eq := (huniq i hiL rfl).trans (huniq (c - 1) (by omega) hprev).symm
        omega
      · omega
  have hfz_ds := firstZero_dropShift hj_fz hgt
  have hgetB := getD_eq_getElem?_some B pref (by omega)
  have hgetDS := getD_eq_getElem?_some (dropShift j B) (pref - j) (by rw [length_dropShift, hBlen]; omega)
  have hvalDS : (dropShift j B).getD (pref - j) 0 =
      if B.getD pref 0 == 0 then 0 else B.getD pref 0 - j := by
    rw [getD_dropShift]
    have hadd : j + (pref - j) = pref := by omega
    rw [hadd]
  rcases hgt pref hpref1 (by omega) with h0 | hg
  · rw [h0] at hgetB
    have h0ds : (dropShift j B).getD (pref - j) 0 = 0 := by rw [hvalDS, h0]; simp
    rw [h0ds] at hgetDS
    rw [backStep_zero hgetB, backStep_zero hgetDS]
    apply list_ext_getD _ _ (by simp [length_dropShift, hBlen])
    intro i hi
    rw [length_dropShift, List.length_set, hBlen] at hi
    rw [getD_dropShift]
    by_cases hip : i = pref - j
    · subst hip
      have hadd : j + (pref - j) = pref := by omega
      rw [hadd, getD_set_eq _ _ _ (by omega), getD_set_eq _ _ _ (by rw [length_dropShift, hBlen]; omega)]
      have hbf : (car == 0) = false := beq_false_of_ne (by omega)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hip, getD_dropShift]
  · cases hval : B.getD pref 0 with
    | zero => omega
    | succ old' =>
        rw [hval] at hgetB
        have hbf_old : (B.getD pref 0 == 0) = false := beq_false_of_ne (by omega)
        have hold_gt : j < old' + 1 := by omega
        cases hdiff : old' + 1 - j with
        | zero => omega
        | succ d' =>
            have hvalDS' : (dropShift j B).getD (pref - j) 0 = d' + 1 := by
              rw [hvalDS, hbf_old]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval, hdiff]
            rw [hvalDS'] at hgetDS
            rw [backStep_succ hgetB, backStep_succ hgetDS]
            have hfz1 : firstZero (B.set pref car) = firstZero B :=
              firstZero_set_nonzero B pref car (by omega) (by omega) (by omega)
            have hfz2 : firstZero ((dropShift j B).set (pref - j) (car - j)) = firstZero B - j := by
              rw [firstZero_set_nonzero (dropShift j B) (pref - j) (car - j)
                (by rw [length_dropShift, hBlen]; omega) (by rw [hvalDS']; omega) (by omega), hfz_ds]
            rw [hfz1, hfz2]
            apply list_ext_getD _ _ (by simp [length_dropShift, hBlen])
            intro i hi
            rw [length_dropShift, List.length_set, List.length_set, hBlen] at hi
            rw [getD_dropShift]
            by_cases hifz : i = firstZero B - j
            · subst hifz
              have hadd : j + (firstZero B - j) = firstZero B := by omega
              rw [hadd]
              by_cases hltfz : firstZero B < L
              · rw [getD_set_eq _ _ _ (by simp [hBlen]; omega),
                    getD_set_eq _ _ _ (by simp [length_dropShift, hBlen]; omega)]
                have hbf : (old' + 1 == 0) = false := beq_false_of_ne (by omega)
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact hdiff
              · have hfull : firstZero B = L := by have := firstZero_le_length B; omega
                omega
            · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hifz]
              by_cases hip : i = pref - j
              · subst hip
                have hadd : j + (pref - j) = pref := by omega
                rw [hadd, getD_set_eq _ _ _ (by omega),
                    getD_set_eq _ _ _ (by rw [length_dropShift, hBlen]; omega)]
                have hbf : (car == 0) = false := beq_false_of_ne (by omega)
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hip, getD_dropShift]

/-- Multi-step preservation of `∀ q < j, B[q] = q + 1` when all preferences are `≥ j`. -/
theorem backStep_preserves_prefix {L r j car pref : Nat} {B : List Nat}
    (hB : ValidBoard L r B) (hj_pre : ∀ q, q < j → B.getD q 0 = q + 1) (_hjL : j ≤ L)
    (hcar : car ≠ 0) (hpref1 : j ≤ pref) (hpref2 : pref < L) :
    ∀ q, q < j → (Spec.backStep B car pref).getD q 0 = q + 1 := by
  intro q hq
  have hBlen : B.length = L := hB.1
  have hget := getD_eq_getElem?_some B pref (by omega)
  cases hval : B.getD pref 0 with
  | zero =>
      rw [hval] at hget
      rw [backStep_zero hget, getD_set_ne _ _ _ _ (by omega)]
      exact hj_pre q hq
  | succ old' =>
      rw [hval] at hget
      rw [backStep_succ hget]
      have hfz_ge : j ≤ firstZero (B.set pref car) := by
        rw [firstZero_set_nonzero B pref car (by omega) (by omega) hcar]
        by_cases hle : j ≤ firstZero B
        · exact hle
        · exfalso
          have hz := getD_firstZero B (by omega)
          have h1 := hj_pre (firstZero B) (by omega)
          omega
      rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
      exact hj_pre q hq

/-- Multi-step commutation of `backRunAux` with `dropShift`. -/
theorem backRunAux_dropShift {L r j : Nat} {B s : List Nat}
    (hB : ValidBoard L r B) (hj_pre : ∀ q, q < j → B.getD q 0 = q + 1)
    (hjr : j ≤ r) (hjL : j ≤ L)
    (hs1 : ∀ a ∈ s, j ≤ a) (hs2 : ∀ a ∈ s, a < L) (hlen : r + s.length ≤ L) :
    dropShift j (Spec.backRunAux B (r + 1) s) =
      Spec.backRunAux (dropShift j B) (r - j + 1) (s.map (· - j)) := by
  induction s generalizing r B with
  | nil => simp [Spec.backRunAux]
  | cons a as ih =>
      simp only [Spec.backRunAux, List.map_cons, List.length_cons] at hlen ⊢
      have ha1 : j ≤ a := hs1 a (by simp)
      have ha2 : a < L := hs2 a (by simp)
      have hstep := backStep_dropShift hB hj_pre hjL (by omega : j < r + 1) ha1 ha2
      have hpre1 := backStep_preserves_prefix hB hj_pre hjL (by omega : r + 1 ≠ 0) ha1 ha2
      have hv1 := validBoard_backStep hB (by omega) ha2
      have hres := ih hv1 hpre1 (by omega) (fun x hx => hs1 x (by simp [hx]))
        (fun x hx => hs2 x (by simp [hx])) (by omega)
      have heq1 : r + 1 - j = r - j + 1 := by omega
      rw [hres, hstep, heq1]

/-- Multi-step preservation of `∀ q < j, B[q] = q + 1` along `backRunAux`. -/
theorem backRunAux_preserves_prefix {L r j : Nat} {B s : List Nat}
    (hB : ValidBoard L r B) (hj_pre : ∀ q, q < j → B.getD q 0 = q + 1)
    (hjL : j ≤ L) (hs1 : ∀ a ∈ s, j ≤ a) (hs2 : ∀ a ∈ s, a < L) (hlen : r + s.length ≤ L) :
    ∀ q, q < j → (Spec.backRunAux B (r + 1) s).getD q 0 = q + 1 := by
  induction s generalizing r B with
  | nil => exact hj_pre
  | cons a as ih =>
      simp only [Spec.backRunAux, List.length_cons] at hlen ⊢
      have ha1 := hs1 a (by simp)
      have ha2 := hs2 a (by simp)
      have hpre1 := backStep_preserves_prefix hB hj_pre hjL (by omega : r + 1 ≠ 0) ha1 ha2
      have hv1 := validBoard_backStep hB (by omega) ha2
      exact ih hv1 hpre1 (fun x hx => hs1 x (by simp [hx])) (fun x hx => hs2 x (by simp [hx])) (by omega)

/-- Suffix-Shift Bijection: for any prefix-identity `r`-board `B` with `j ≤ firstZero B`,
and any target permutation `pi` starting with `1..r`,
`extCount L r B pi = extCount (L - j) (r - j) (dropShift j B) (dropShift j pi)`. -/
theorem extCount_dropShift {L r j : Nat} {B pi : List Nat}
    (hB : ValidBoard L r B) (hpi_v : ValidBoard L L pi) (hr : r ≤ L)
    (hpre : PrefixId B) (hj : j ≤ firstZero B)
    (hpi : ∀ q, q < r → pi.getD q 0 = q + 1) :
    extCount L r B pi = extCount (L - j) (r - j) (dropShift j B) (dropShift j pi) := by
  have hfz_le_r : firstZero B ≤ r := firstZero_le_r hB
  have hfz_le_L : firstZero B ≤ L := by rw [← hB.1]; exact firstZero_le_length B
  have hlen_eq : L - r = L - j - (r - j) := by omega
  unfold extCount
  rw [← hlen_eq]
  have hj_pre : ∀ q, q < j → B.getD q 0 = q + 1 := fun q hq => hpre q (by omega)
  have hpi_reconstruct : ∀ (X : List Nat), ValidBoard L L X → (∀ q, q < j → X.getD q 0 = q + 1) →
      dropShift j X = dropShift j pi → X = pi := by
    intro X hX hXpre hds
    apply list_ext_getD _ _ (by rw [hX.1, hpi_v.1])
    intro i hi
    rw [hX.1] at hi
    by_cases hij : i < j
    · rw [hXpre i hij, hpi i (by omega)]
    · have hXgt : j < X.getD i 0 ∨ X.getD i 0 = 0 := by
        by_cases h0 : X.getD i 0 = 0
        · right; exact h0
        · left
          by_cases hle : X.getD i 0 ≤ j
          · exfalso
            let c := X.getD i 0
            rcases hX.2.2 c (by omega) (hX.2.1 i hi) with ⟨_, _, _, huniq⟩
            have h1 := hXpre (c - 1) (by omega)
            have hi_eq := (huniq i hi rfl).trans (huniq (c - 1) (by omega) (by omega)).symm
            omega
          · omega
      have hpigt : j < pi.getD i 0 ∨ pi.getD i 0 = 0 := by
        by_cases h0 : pi.getD i 0 = 0
        · right; exact h0
        · left
          by_cases hle : pi.getD i 0 ≤ j
          · exfalso
            let c := pi.getD i 0
            rcases hpi_v.2.2 c (by omega) (hpi_v.2.1 i hi) with ⟨_, _, _, huniq⟩
            have h1 := hpi (c - 1) (by omega)
            have hi_eq := (huniq i hi rfl).trans (huniq (c - 1) (by omega) (by omega)).symm
            omega
          · omega
      have hget : (dropShift j X).getD (i - j) 0 = (dropShift j pi).getD (i - j) 0 := by rw [hds]
      rw [getD_dropShift, getD_dropShift] at hget
      have hadd : j + (i - j) = i := by omega
      rw [hadd] at hget
      rcases hXgt with hXpos | hX0 <;> rcases hpigt with hpipos | hpi0
      · have hb1 : (X.getD i 0 == 0) = false := beq_false_of_ne (by omega)
        have hb2 : (pi.getD i 0 == 0) = false := beq_false_of_ne (by omega)
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hget; omega
      · have hb1 : (X.getD i 0 == 0) = false := beq_false_of_ne (by omega)
        rw [hpi0] at hget
        simp only [hb1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hget; omega
      · have hb2 : (pi.getD i 0 == 0) = false := beq_false_of_ne (by omega)
        rw [hX0] at hget
        simp only [hb2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hget; omega
      · rw [hX0, hpi0]
  have hmap_sub_add : ∀ (xs : List Nat), (∀ a ∈ xs, j ≤ a) → (xs.map (· - j)).map (· + j) = xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a as ih =>
        have ha := hxs a (by simp)
        simp only [List.map_cons]
        rw [ih (fun x hx => hxs x (by simp [hx]))]
        congr 1; omega
  have hmap_add_sub : ∀ (xs : List Nat), (xs.map (· + j)).map (· - j) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons]
        rw [ih]
        congr 1; omega
  apply nodup_filter_card_eq
    (Spec.allWords L (L - r)) (Spec.allWords (L - j) (L - r))
    (fun s => Spec.backRunAux B (r + 1) s == pi)
    (fun s' => Spec.backRunAux (dropShift j B) (r - j + 1) s' == dropShift j pi)
    (fun s => s.map (· - j)) (fun s' => s'.map (· + j))
    (nodup_allWords L (L - r)) (nodup_allWords (L - j) (L - r))
  · intro s hs hrun_b
    rcases mem_allWords.mp hs with ⟨hslen, hsin⟩
    have hrun : Spec.backRunAux B (r + 1) s = pi := eq_of_beq hrun_b
    have hge := (prefixId_and_suffix_ge_of_ext hB hpi hrun hsin).2
    refine ⟨mem_allWords.mpr ⟨by simp [hslen], ?_⟩, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩
      have ha1 := hge a ha; have ha2 := hsin a ha; omega
    · apply beq_iff_eq.mpr
      have hcomm := backRunAux_dropShift hB hj_pre (by omega) (by omega)
        (fun a ha => Nat.le_trans hj (hge a ha)) hsin (by omega)
      rw [← hcomm, hrun]
    · exact hmap_sub_add s (fun a ha => Nat.le_trans hj (hge a ha))
  · intro s' hs' hrun_b'
    rcases mem_allWords.mp hs' with ⟨hslen', hsin'⟩
    have hrun' : Spec.backRunAux (dropShift j B) (r - j + 1) s' = dropShift j pi := eq_of_beq hrun_b'
    let s := s'.map (· + j)
    have hs_in : ∀ a ∈ s, a < L := by
      intro a ha
      simp only [s, List.mem_map] at ha
      rcases ha with ⟨x, hx, rfl⟩
      have := hsin' x hx; omega
    have hs_ge : ∀ a ∈ s, j ≤ a := by
      intro a ha
      simp only [s, List.mem_map] at ha
      rcases ha with ⟨x, _, rfl⟩
      omega
    have hs_map : s.map (· - j) = s' := hmap_add_sub s'
    have hcomm := backRunAux_dropShift hB hj_pre (by omega) (by omega) hs_ge hs_in (by simp [s, hslen']; omega)
    rw [hs_map, hrun'] at hcomm
    have hv_end : ValidBoard L L (Spec.backRunAux B (r + 1) s) := by
      have h1 := validBoard_backRunAux hB s hs_in (by simp [s, hslen']; omega)
      have heq : r + s.length = L := by simp [s, hslen']; omega
      rw [heq] at h1; exact h1
    have hpre_end := backRunAux_preserves_prefix hB hj_pre (by omega) hs_ge hs_in (by simp [s, hslen']; omega)
    have heq_pi : Spec.backRunAux B (r + 1) s = pi := hpi_reconstruct _ hv_end hpre_end hcomm
    exact ⟨mem_allWords.mpr ⟨by simp [hslen'], hs_in⟩, beq_iff_eq.mpr heq_pi, hs_map⟩

end BGP52
