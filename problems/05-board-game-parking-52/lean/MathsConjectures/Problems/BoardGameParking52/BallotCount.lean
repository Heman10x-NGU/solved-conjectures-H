module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.BoardBasics

@[expose] public section

namespace BGP52

/-- Number of length-`r` preference lists over `{0, ..., L - 1}` yielding partial board `B`. -/
noncomputable def partialCount (L r : Nat) (B : List Nat) : Nat :=
  ((Spec.allWords L r).filter (fun w => Spec.backRunAux (List.replicate L 0) 1 w == B)).length

/-- Number of length-`(L - r)` suffixes over `{0, ..., L - 1}` taking board `B` to `pi`. -/
noncomputable def extCount (L r : Nat) (B pi : List Nat) : Nat :=
  ((Spec.allWords L (L - r)).filter (fun s => Spec.backRunAux B (r + 1) s == pi)).length

/-- Prefix-identity condition: every spot before `firstZero B` holds `q + 1`. -/
def PrefixId (B : List Nat) : Prop :=
  ∀ q, q < firstZero B → B.getD q 0 = q + 1

theorem backRunAux_append (b : List Nat) (c : Nat) (u v : List Nat) :
    Spec.backRunAux b c (u ++ v) = Spec.backRunAux (Spec.backRunAux b c u) (c + u.length) v := by
  induction u generalizing b c with
  | nil => simp [Spec.backRunAux]
  | cons a as ih =>
      simp only [List.cons_append, Spec.backRunAux, List.length_cons]
      rw [ih (Spec.backStep b c a) (c + 1)]
      have h : c + 1 + as.length = c + (as.length + 1) := by omega
      rw [h]

theorem mem_allWords {L len : Nat} {w : List Nat} :
    w ∈ Spec.allWords L len ↔ w.length = len ∧ ∀ a ∈ w, a < L := by
  induction len generalizing w with
  | zero =>
      simp only [Spec.allWords, List.mem_singleton]
      constructor
      · intro h; subst h; simp
      · intro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ k ih =>
      simp only [Spec.allWords, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨a, ha, u, hu, rfl⟩
        rcases (ih.mp hu) with ⟨hlu, hau⟩
        refine ⟨by simp [hlu], ?_⟩
        intro x hx
        simp at hx
        rcases hx with rfl | hxu
        · exact ha
        · exact hau x hxu
      · intro ⟨hl, hall⟩
        cases w with
        | nil => simp at hl
        | cons a u =>
            refine ⟨a, hall a (by simp), u, ih.mpr ⟨by simp at hl; exact hl, fun x hx => hall x (by simp [hx])⟩, rfl⟩

theorem list_sum_map_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [List.map_append, List.sum_append, ih]

theorem filter_length_eq_sum_indicator {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p a <;> simp [ih] <;> omega

theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]; omega

theorem sum_map_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sum_map_range (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = sumUp f n := by
  induction n with
  | zero => simp [sumUp]
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [sumUp]

theorem sum_map_sumUp {α : Type} (xs : List α) (n : Nat) (f : α → Nat → Nat) :
    (xs.map (fun x => sumUp (f x) n)).sum = sumUp (fun i => (xs.map (fun x => f x i)).sum) n := by
  induction n with
  | zero =>
      simp [sumUp]
      induction xs with
      | nil => simp
      | cons a as ih => simp [ih]
  | succ k ih =>
      simp only [sumUp]
      rw [sum_map_add, ih]

/-- Splitting `allWords L (a + b)` into prefix `u ∈ allWords L a` and suffix `v ∈ allWords L b`. -/
theorem allWords_split_filter (L a b : Nat) (P : List Nat → Bool) :
    ((Spec.allWords L (a + b)).filter P).length =
      ((Spec.allWords L a).map (fun u => ((Spec.allWords L b).filter (fun v => P (u ++ v))).length)).sum := by
  induction a generalizing P with
  | zero =>
      simp [Spec.allWords]
  | succ a ih =>
      have hlen : a + 1 + b = (a + b) + 1 := by omega
      rw [hlen]
      simp only [Spec.allWords]
      rw [filter_length_eq_sum_indicator, list_sum_map_flatMap]
      rw [list_sum_map_flatMap]
      apply sum_map_congr
      intro x _
      rw [List.map_map, List.map_map]
      have h1 :
          ((Spec.allWords L (a + b)).map (fun w => if P (x :: w) then 1 else 0)).sum =
            ((Spec.allWords L (a + b)).filter (fun w => P (x :: w))).length := by
        symm; exact filter_length_eq_sum_indicator _ _
      exact h1.trans (ih (fun w => P (x :: w)))

theorem validBoard_pred_zero {L r : Nat} {B : List Nat} (hB : ValidBoard L (r + 1) B)
    {p : Nat} (hp : p < L) (hBp : B.getD p 0 = r + 1) :
    ValidBoard L r (B.set p 0) := by
  have hBlen : B.length = L := hB.1
  refine ⟨by simp [hBlen], ?_, ?_⟩
  · intro i hi
    by_cases hip : i = p
    · subst hip; rw [getD_set_eq _ _ _ (by omega)]; omega
    · rw [getD_set_ne _ _ _ _ hip]
      have hle := hB.2.1 i hi
      have hne : B.getD i 0 ≠ r + 1 := by
        intro heq
        rcases hB.2.2 (r + 1) (by omega) (Nat.le_refl _) with ⟨p0, _, _, huniq⟩
        exact hip ((huniq i hi heq).trans (huniq p hp hBp).symm)
      omega
  · intro c hc1 hcr
    rcases hB.2.2 c hc1 (by omega) with ⟨pc, hpc, hBpc, huniq⟩
    have hpcne : pc ≠ p := by intro heq; rw [heq, hBp] at hBpc; omega
    refine ⟨pc, hpc, by rw [getD_set_ne _ _ _ _ hpcne]; exact hBpc, ?_⟩
    intro q hq hbq
    by_cases hqp : q = p
    · subst hqp; rw [getD_set_eq _ _ _ (by omega)] at hbq; omega
    · rw [getD_set_ne _ _ _ _ hqp] at hbq
      exact huniq q hq hbq

theorem validBoard_pred_swap {L r : Nat} {B : List Nat} (hB : ValidBoard L (r + 1) B)
    {p q : Nat} (hp : p < L) (hBp : B.getD p 0 = r + 1)
    (hq_lt : q < firstZero B) (hq_ne : q ≠ p) :
    ValidBoard L r ((B.set p (B.getD q 0)).set q 0) := by
  have hBlen : B.length = L := hB.1
  have hq_lt_L : q < L := by have := firstZero_le_length B; omega
  have hBq_ne0 : B.getD q 0 ≠ 0 := getD_lt_firstZero B hq_lt
  have hBq_le : B.getD q 0 ≤ r := by
    have hle := hB.2.1 q hq_lt_L
    have hne : B.getD q 0 ≠ r + 1 := by
      intro heq
      rcases hB.2.2 (r + 1) (by omega) (Nat.le_refl _) with ⟨p0, _, _, huniq⟩
      exact hq_ne ((huniq q hq_lt_L heq).trans (huniq p hp hBp).symm)
    omega
  refine ⟨by simp [hBlen], ?_, ?_⟩
  · intro i hi
    by_cases hiq : i = q
    · subst hiq; rw [getD_set_eq _ _ _ (by simp [hBlen]; omega)]; omega
    · rw [getD_set_ne _ _ _ _ hiq]
      by_cases hip : i = p
      · subst hip; rw [getD_set_eq _ _ _ (by omega)]; exact hBq_le
      · rw [getD_set_ne _ _ _ _ hip]
        have hle := hB.2.1 i hi
        have hne : B.getD i 0 ≠ r + 1 := by
          intro heq
          rcases hB.2.2 (r + 1) (by omega) (Nat.le_refl _) with ⟨p0, _, _, huniq⟩
          exact hip ((huniq i hi heq).trans (huniq p hp hBp).symm)
        omega
  · intro c hc1 hcr
    by_cases hc : c = B.getD q 0
    · subst hc
      refine ⟨p, hp, ?_, ?_⟩
      · rw [getD_set_ne _ _ _ _ (Ne.symm hq_ne), getD_set_eq _ _ _ (by omega)]
      · intro i hi hbi
        by_cases hiq : i = q
        · subst hiq; rw [getD_set_eq _ _ _ (by simp [hBlen]; omega)] at hbi; omega
        · rw [getD_set_ne _ _ _ _ hiq] at hbi
          by_cases hip : i = p
          · exact hip
          · rw [getD_set_ne _ _ _ _ hip] at hbi
            rcases hB.2.2 (B.getD q 0) (by omega) (by omega) with ⟨p0, _, _, huniq⟩
            exact False.elim (hiq ((huniq i hi hbi).trans (huniq q hq_lt_L rfl).symm))
    · rcases hB.2.2 c hc1 (by omega) with ⟨pc, hpc, hBpc, huniq⟩
      have hpcq : pc ≠ q := by intro heq; rw [heq] at hBpc; exact hc hBpc.symm
      have hpcp : pc ≠ p := by intro heq; rw [heq, hBp] at hBpc; omega
      refine ⟨pc, hpc, ?_, ?_⟩
      · rw [getD_set_ne _ _ _ _ hpcq, getD_set_ne _ _ _ _ hpcp]; exact hBpc
      · intro i hi hbi
        by_cases hiq : i = q
        · subst hiq; rw [getD_set_eq _ _ _ (by simp [hBlen]; omega)] at hbi; omega
        · rw [getD_set_ne _ _ _ _ hiq] at hbi
          by_cases hip : i = p
          · subst hip; rw [getD_set_eq _ _ _ (by omega)] at hbi; exact False.elim (hc hbi.symm)
          · rw [getD_set_ne _ _ _ _ hip] at hbi
            exact huniq i hi hbi

/-- One-step backward recurrence for `partialCount L (r + 1) B`. -/
theorem partialCount_succ {L r : Nat} {B : List Nat} (hB : ValidBoard L (r + 1) B)
    (hr : r < L) {p : Nat} (hp : p < L) (hBp : B.getD p 0 = r + 1) :
    partialCount L (r + 1) B =
      partialCount L r (B.set p 0) +
      sumUp (fun q => if q == p then 0 else partialCount L r ((B.set p (B.getD q 0)).set q 0))
        (firstZero B) := by
  have hBlen : B.length = L := hB.1
  unfold partialCount
  rw [allWords_split_filter L r 1 (fun w => Spec.backRunAux (List.replicate L 0) 1 w == B)]
  -- Simplify the inner filter over allWords L 1
  have hinner : ∀ u ∈ Spec.allWords L r,
      ((Spec.allWords L 1).filter (fun v => Spec.backRunAux (List.replicate L 0) 1 (u ++ v) == B)).length =
      (if Spec.backRunAux (List.replicate L 0) 1 u == B.set p 0 then 1 else 0) +
      sumUp (fun q => if q == p then 0 else
        if Spec.backRunAux (List.replicate L 0) 1 u == (B.set p (B.getD q 0)).set q 0 then 1 else 0)
        (firstZero B) := by
    intro u hu
    rcases mem_allWords.mp hu with ⟨hulen, huin⟩
    let b := Spec.backRunAux (List.replicate L 0) 1 u
    have hvb : ValidBoard L r b := by
      have h1 := validBoard_backRunAux (validBoard_replicate_zero L) u huin (by omega)
      simpa [hulen] using h1
    -- Express LHS as sum over pref in List.range L
    have h1word :
        ((Spec.allWords L 1).filter (fun v => Spec.backRunAux (List.replicate L 0) 1 (u ++ v) == B)).length =
        ((List.range L).map (fun pref => if Spec.backStep b (r + 1) pref == B then 1 else 0)).sum := by
      rw [filter_length_eq_sum_indicator]
      simp only [Spec.allWords]
      rw [list_sum_map_flatMap]
      apply sum_map_congr
      intro pref _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        backRunAux_append, hulen, Spec.backRunAux]
      rw [Nat.add_comm 1 r]
      rfl
    rw [h1word]
    -- In the sum over pref ∈ range L, only pref = p can be nonzero
    have honlyp :
        ((List.range L).map (fun pref => if Spec.backStep b (r + 1) pref == B then 1 else 0)).sum =
        (if Spec.backStep b (r + 1) p == B then 1 else 0) := by
      have hgen : ∀ (xs : List Nat), xs.Nodup → (∀ a ∈ xs, a < L) →
          (xs.map (fun pref => if Spec.backStep b (r + 1) pref == B then 1 else 0)).sum =
          if p ∈ xs then (if Spec.backStep b (r + 1) p == B then 1 else 0) else 0 := by
        intro xs hnd hlt
        induction xs with
        | nil => simp
        | cons a as ihas =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rw [ihas hnd.2 (fun x hx => hlt x (by simp [hx]))]
            by_cases hap : a = p
            · subst a
              have hnot : p ∉ as := hnd.1
              simp [hnot]
            · have hfalse : (Spec.backStep b (r + 1) a == B) = false := by
                cases heq : (Spec.backStep b (r + 1) a == B)
                · rfl
                · exfalso
                  have hst := (backStep_eq_iff hvb hB hr (hlt a (by simp)) hp hBp).mp (eq_of_beq heq)
                  exact hap hst.1
              have hmem : (p ∈ a :: as) ↔ (p ∈ as) := by
                simp [Ne.symm hap]
              rw [hfalse]
              by_cases hpa : p ∈ as
              · simp [hmem, hpa]
              · simp [hmem, hpa]
      rw [hgen (List.range L) List.nodup_range (fun a ha => by simpa using ha)]
      have hpin : p ∈ List.range L := by simpa using hp
      simp [hpin]
    rw [honlyp]
    -- Now compare indicator of `backStep b (r+1) p = B` with sum of mutually exclusive indicators
    have hsum_ind : ∀ m, m ≤ firstZero B →
        sumUp (fun q => if q == p then 0 else
          if b == (B.set p (B.getD q 0)).set q 0 then 1 else 0) m =
        if ∃ q, q < m ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0 then 1 else 0 := by
      intro m hm
      induction m with
      | zero => simp [sumUp]
      | succ k ihk =>
          rw [sumUp_succ, ihk (by omega)]
          by_cases hkp : k = p
          · subst k
            simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]
            have hiff :
                (∃ q, q < p + 1 ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0) ↔
                (∃ q, q < p ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0) := by
              constructor
              · rintro ⟨q, hql, hqn, hqb⟩; exact ⟨q, by omega, hqn, hqb⟩
              · rintro ⟨q, hql, hqn, hqb⟩; exact ⟨q, by omega, hqn, hqb⟩
            by_cases hex : ∃ q, q < p ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0
            · have hex' := hiff.mpr hex
              simp only [hex, hex', ↓reduceIte]
            · have hex' : ¬ ∃ q, q < p + 1 ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0 :=
                fun h => hex (hiff.mp h)
              simp only [hex, hex', ↓reduceIte]
          · have hbeq_f : (k == p) = false := beq_false_of_ne hkp
            simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte]
            by_cases hbk : b = (B.set p (B.getD k 0)).set k 0
            · have hno : ¬ ∃ q, q < k ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0 := by
                rintro ⟨q, hql, hqp, hbq⟩
                have hk_lt_L : k < L := by have := firstZero_le_length B; omega
                have h1 : b.getD k 0 = 0 := by
                  rw [hbk, getD_set_eq _ _ _ (by simp [hBlen]; omega)]
                have h2 : b.getD k 0 = B.getD k 0 := by
                  rw [hbq, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hkp]
                exact getD_lt_firstZero B (by omega) (h2.symm.trans h1)
              have hex2 : ∃ q, q < k + 1 ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0 :=
                ⟨k, Nat.lt_succ_self k, hkp, hbk⟩
              have hbt : (b == (B.set p (B.getD k 0)).set k 0) = true := beq_iff_eq.mpr hbk
              simp only [hno, hbt, hex2, ↓reduceIte, Nat.zero_add]
            · have hbeq2 : (b == (B.set p (B.getD k 0)).set k 0) = false := beq_false_of_ne hbk
              rw [hbeq2]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hiff :
                  (∃ q, q < k + 1 ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0) ↔
                  (∃ q, q < k ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0) := by
                constructor
                · rintro ⟨q, hql, hqp, hqb⟩
                  by_cases hqk : q = k
                  · subst hqk; exact False.elim (hbk hqb)
                  · exact ⟨q, by omega, hqp, hqb⟩
                · rintro ⟨q, hql, hqp, hqb⟩; exact ⟨q, by omega, hqp, hqb⟩
              by_cases hex : ∃ q, q < k ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0
              · have hex' := hiff.mpr hex
                simp only [hex, hex', ↓reduceIte]
              · have hex' : ¬ ∃ q, q < k + 1 ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0 :=
                  fun h => hex (hiff.mp h)
                simp only [hex, hex', ↓reduceIte]
    rw [hsum_ind (firstZero B) (Nat.le_refl _)]
    have hdisj : ¬ (b = B.set p 0 ∧ ∃ q, q < firstZero B ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0) := by
      rintro ⟨h1, q, hql, hqp, h2⟩
      have h0 : b.getD p 0 = 0 := by rw [h1, getD_set_eq _ _ _ (by omega)]
      have hne : b.getD p 0 = B.getD q 0 := by
        rw [h2, getD_set_ne _ _ _ _ (Ne.symm hqp), getD_set_eq _ _ _ (by omega)]
      exact getD_lt_firstZero B hql (hne.symm.trans h0)
    by_cases hcase1 : b = B.set p 0
    · have hcase2 : ¬ ∃ q, q < firstZero B ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0 :=
        fun h => hdisj ⟨hcase1, h⟩
      have hstep : (Spec.backStep b (r + 1) p == B) = true :=
        beq_iff_eq.mpr ((backStep_eq_iff hvb hB hr hp hp hBp).mpr ⟨rfl, Or.inl hcase1⟩)
      have hb1 : (Spec.backRunAux (List.replicate L 0) 1 u == B.set p 0) = true := beq_iff_eq.mpr hcase1
      simp only [hstep, hb1, hcase2, ↓reduceIte, Nat.add_zero]
    · have hbeq1 : (Spec.backRunAux (List.replicate L 0) 1 u == B.set p 0) = false := beq_false_of_ne hcase1
      rw [hbeq1]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      by_cases hcase2 : ∃ q, q < firstZero B ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0
      · have hstep : (Spec.backStep b (r + 1) p == B) = true :=
          beq_iff_eq.mpr ((backStep_eq_iff hvb hB hr hp hp hBp).mpr ⟨rfl, Or.inr hcase2⟩)
        simp only [hstep, hcase2, ↓reduceIte]
      · have hstep : (Spec.backStep b (r + 1) p == B) = false := by
          apply beq_false_of_ne
          intro heq
          have h := (backStep_eq_iff hvb hB hr hp hp hBp).mp heq
          rcases h.2 with h1 | h2
          · exact hcase1 h1
          · exact hcase2 h2
        simp only [hstep, Bool.false_eq_true, hcase2, ↓reduceIte]
  rw [sum_map_congr hinner, sum_map_add, sum_map_sumUp]
  congr 1
  · symm; exact filter_length_eq_sum_indicator _ _
  · apply sumUp_congr
    intro q _
    by_cases hqp : q = p
    · subst hqp
      simp only [beq_self_eq_true, ↓reduceIte]
      induction (Spec.allWords L r) with
      | nil => simp
      | cons _ _ ih => simp [ih]
    · have hbf : (q == p) = false := beq_false_of_ne hqp
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      symm; exact filter_length_eq_sum_indicator _ _

/-- **Universal Ballot-Number Theorem**: for every valid partial backgammon board `B`
of length `L > r` with `r` cars whose initial nonzero prefix before `firstZero B` is
`1, 2, ..., firstZero B`, the number of length-`r` preference lists yielding `B` is
exactly `ballot r (firstZero B)`. -/
theorem partialCount_prefixId :
    ∀ r L B, ValidBoard L r B → r < L → PrefixId B →
      partialCount L r B = ballot r (firstZero B) := by
  intro r
  induction r with
  | zero =>
      intro L B hB hr _
      have hBrep : B = List.replicate L 0 := by
        apply list_ext_getD _ _ (by simp [hB.1])
        intro i hi
        rw [hB.1] at hi
        have hle := hB.2.1 i hi
        have hrep : (List.replicate L 0).getD i 0 = 0 := by simp [List.getD, hi]
        omega
      subst hBrep
      have hfz : firstZero (List.replicate L 0) = 0 := by
        cases L with
        | zero => omega
        | succ L' => simp [List.replicate, firstZero_cons_zero]
      rw [hfz, ballot_zero_right]
      simp [partialCount, Spec.allWords, Spec.backRunAux]
  | succ r ih =>
      intro L B hB hr hpre
      have hBlen : B.length = L := hB.1
      have hfz_lt_L : firstZero B < L := firstZero_lt_of_valid hB hr
      rcases hB.2.2 (r + 1) (by omega) (Nat.le_refl _) with ⟨p, hp, hBp, huniq⟩
      -- Note: for all q < firstZero B, B[q] = q + 1 ≤ r + 1, so firstZero B ≤ r + 1
      have hfz_le : firstZero B ≤ r + 1 := by
        by_cases hle : firstZero B ≤ r + 1
        · exact hle
        · have hlt : r + 1 < firstZero B := by omega
          have hval := hpre (r + 1) hlt
          have hle2 := hB.2.1 (r + 1) (by omega)
          omega
      rw [partialCount_succ hB (by omega) hp hBp]
      by_cases hfull : firstZero B = r + 1
      · -- Corner case: firstZero B = r + 1, so p = r
        have hpr : p = r := by
          have hval := hpre r (by omega)
          exact (huniq r (by omega) hval).symm
        subst p
        have hv0 := validBoard_pred_zero hB hp hBp
        have hfz0 : firstZero (B.set r 0) = r := by
          apply firstZero_eq_of_spec
          · intro q hq
            rw [getD_set_ne _ _ _ _ (by omega)]
            exact getD_lt_firstZero B (by omega)
          · simp [hBlen]; omega
          · exact getD_set_eq _ _ _ (by omega)
        have hpre0 : PrefixId (B.set r 0) := by
          intro q hq
          rw [hfz0] at hq
          rw [getD_set_ne _ _ _ _ (by omega)]
          exact hpre q (by omega)
        rw [ih L (B.set r 0) hv0 (by omega) hpre0, hfz0]
        rw [hfull]
        have hsum_eq :
            sumUp (fun q => if q == r then 0 else partialCount L r ((B.set r (B.getD q 0)).set q 0)) (r + 1) =
            sumUp (fun q => ballot r q) r := by
          rw [sumUp_succ]
          simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]
          apply sumUp_congr
          intro q hq
          have hqne : q ≠ r := by omega
          have hbf : (q == r) = false := beq_false_of_ne hqne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          have hvq := validBoard_pred_swap hB hp hBp (by omega) hqne
          have hfzq : firstZero ((B.set r (B.getD q 0)).set q 0) = q := by
            apply firstZero_eq_of_spec
            · intro i hi
              rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
              exact getD_lt_firstZero B (by omega)
            · simp [hBlen]; omega
            · exact getD_set_eq _ _ _ (by simp [hBlen]; omega)
          have hpreq : PrefixId ((B.set r (B.getD q 0)).set q 0) := by
            intro i hi
            rw [hfzq] at hi
            rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
            exact hpre i (by omega)
          rw [ih L _ hvq (by omega) hpreq, hfzq]
        rw [hsum_eq]
        simp only [ballot]
        have hmin : Nat.min (r + 1) r = r := Nat.min_eq_right (Nat.le_succ r)
        rw [hmin, sumUp_succ]
        omega
      · -- Interior case: firstZero B ≤ r, so p > firstZero B
        have hfz_le_r : firstZero B ≤ r := by omega
        have hp_gt : firstZero B < p := by
          by_cases hlt : p < firstZero B
          · have hval := hpre p hlt
            omega
          · have hne : p ≠ firstZero B := by
              intro heq; rw [heq] at hBp
              have hz := getD_firstZero B (by omega); omega
            omega
        have hv0 := validBoard_pred_zero hB hp hBp
        have hfz0 : firstZero (B.set p 0) = firstZero B := by
          apply firstZero_eq_of_spec
          · intro q hq
            rw [getD_set_ne _ _ _ _ (by omega)]
            exact getD_lt_firstZero B hq
          · simp [hBlen]; exact hfz_lt_L
          · rw [getD_set_ne _ _ _ _ (by omega)]
            exact getD_firstZero B (by omega)
        have hpre0 : PrefixId (B.set p 0) := by
          intro q hq
          rw [hfz0] at hq
          rw [getD_set_ne _ _ _ _ (by omega)]
          exact hpre q hq
        rw [ih L (B.set p 0) hv0 (by omega) hpre0, hfz0]
        have hsum_eq :
            sumUp (fun q => if q == p then 0 else partialCount L r ((B.set p (B.getD q 0)).set q 0)) (firstZero B) =
            sumUp (fun q => ballot r q) (firstZero B) := by
          apply sumUp_congr
          intro q hq
          have hqne : q ≠ p := by omega
          have hbf : (q == p) = false := beq_false_of_ne hqne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          have hvq := validBoard_pred_swap hB hp hBp hq hqne
          have hfzq : firstZero ((B.set p (B.getD q 0)).set q 0) = q := by
            apply firstZero_eq_of_spec
            · intro i hi
              rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
              exact getD_lt_firstZero B (by omega)
            · simp [hBlen]; omega
            · exact getD_set_eq _ _ _ (by simp [hBlen]; omega)
          have hpreq : PrefixId ((B.set p (B.getD q 0)).set q 0) := by
            intro i hi
            rw [hfzq] at hi
            rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
            exact hpre i (by omega)
          rw [ih L _ hvq (by omega) hpreq, hfzq]
        rw [hsum_eq]
        simp only [ballot]
        have hmin : Nat.min (firstZero B) r = firstZero B := Nat.min_eq_left hfz_le_r
        rw [hmin, sumUp_succ]
        omega

end BGP52
