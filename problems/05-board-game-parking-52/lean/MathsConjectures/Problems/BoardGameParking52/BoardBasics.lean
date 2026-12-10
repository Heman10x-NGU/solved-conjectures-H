module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.Ballot

@[expose] public section

namespace BGP52

/-- First index `i` where `b[i] = 0`, or `b.length` if no `0` appears. -/
noncomputable def firstZero (b : List Nat) : Nat :=
  Spec.firstZeroAux b 0

theorem firstZeroAux_shift (b : List Nat) (k : Nat) :
    Spec.firstZeroAux b k = k + Spec.firstZeroAux b 0 := by
  induction b generalizing k with
  | nil => simp [Spec.firstZeroAux]
  | cons x xs ih =>
      simp only [Spec.firstZeroAux]
      cases hx : (x == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (k + 1), ih 1]; omega
      · simp

theorem firstZero_nil : firstZero [] = 0 := rfl

theorem firstZero_cons_zero (xs : List Nat) : firstZero (0 :: xs) = 0 := by
  simp [firstZero, Spec.firstZeroAux]

theorem firstZero_cons_ne_zero {x : Nat} (hx : x ≠ 0) (xs : List Nat) :
    firstZero (x :: xs) = firstZero xs + 1 := by
  have hb : (x == 0) = false := by
    cases x with
    | zero => exact False.elim (hx rfl)
    | succ _ => rfl
  simp only [firstZero, Spec.firstZeroAux, hb, Bool.false_eq_true, ↓reduceIte]
  rw [firstZeroAux_shift xs 1]
  omega

theorem firstZero_le_length (b : List Nat) : firstZero b ≤ b.length := by
  induction b with
  | nil => simp [firstZero_nil]
  | cons x xs ih =>
      by_cases hx : x = 0
      · subst hx; simp [firstZero_cons_zero]
      · rw [firstZero_cons_ne_zero hx]; simp; omega

theorem getD_lt_firstZero (b : List Nat) {q : Nat} (hq : q < firstZero b) :
    b.getD q 0 ≠ 0 := by
  induction b generalizing q with
  | nil => simp [firstZero_nil] at hq
  | cons x xs ih =>
      by_cases hx : x = 0
      · subst hx; simp [firstZero_cons_zero] at hq
      · rw [firstZero_cons_ne_zero hx] at hq
        cases q with
        | zero => simpa using hx
        | succ q' =>
            have hq' : q' < firstZero xs := by omega
            simpa using ih hq'

theorem getD_firstZero (b : List Nat) (h : firstZero b < b.length) :
    b.getD (firstZero b) 0 = 0 := by
  induction b with
  | nil => simp [firstZero_nil] at h
  | cons x xs ih =>
      by_cases hx : x = 0
      · subst hx; simp [firstZero_cons_zero]
      · rw [firstZero_cons_ne_zero hx] at h ⊢
        simp at h
        simpa using ih (by omega)

theorem firstZero_eq_of_spec (b : List Nat) (g : Nat)
    (hpre : ∀ q, q < g → b.getD q 0 ≠ 0)
    (hg : g < b.length) (hz : b.getD g 0 = 0) :
    firstZero b = g := by
  have hle : firstZero b ≤ g := by
    by_cases h : firstZero b ≤ g
    · exact h
    · exact False.elim (getD_lt_firstZero b (by omega) hz)
  have hge : g ≤ firstZero b := by
    by_cases h : g ≤ firstZero b
    · exact h
    · exact False.elim (hpre (firstZero b) (by omega) (getD_firstZero b (by omega)))
  omega

theorem getD_set_eq (b : List Nat) (p v : Nat) (hp : p < b.length) :
    (b.set p v).getD p 0 = v := by
  induction b generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
      cases p with
      | zero => simp
      | succ p' =>
          simp at hp ⊢
          exact ih p' (by omega)

theorem getD_set_ne (b : List Nat) (p q v : Nat) (hne : q ≠ p) :
    (b.set p v).getD q 0 = b.getD q 0 := by
  induction b generalizing p q with
  | nil => simp
  | cons x xs ih =>
      cases p with
      | zero =>
          cases q with
          | zero => exact False.elim (hne rfl)
          | succ q' => simp
      | succ p' =>
          cases q with
          | zero => simp
          | succ q' =>
              simp
              exact ih p' q' (by omega)

theorem getD_eq_getElem?_some (b : List Nat) (p : Nat) (hp : p < b.length) :
    b[p]? = some (b.getD p 0) := by
  induction b generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
      cases p with
      | zero => simp
      | succ p' =>
          simp at hp ⊢
          exact ih p' (by omega)

theorem list_ext_getD (a b : List Nat) (hlen : a.length = b.length)
    (h : ∀ i, i < a.length → a.getD i 0 = b.getD i 0) : a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases b with
      | nil => simp at hlen
      | cons y ys =>
          have h0 : x = y := by simpa using h 0 (by simp)
          subst h0
          congr 1
          apply ih ys (by simpa using hlen)
          intro i hi
          simpa using h (i + 1) (by simp; omega)

theorem firstZero_set_nonzero (b : List Nat) (p c : Nat)
    (hp : p < b.length) (hold : b.getD p 0 ≠ 0) (hc : c ≠ 0) :
    firstZero (b.set p c) = firstZero b := by
  by_cases hlt : firstZero b < b.length
  · apply firstZero_eq_of_spec
    · intro q hq
      by_cases hqp : q = p
      · subst hqp; rw [getD_set_eq _ _ _ hp]; exact hc
      · rw [getD_set_ne _ _ _ _ hqp]; exact getD_lt_firstZero b hq
    · simp [hlt]
    · have hne : firstZero b ≠ p := by
        intro heq
        have hz := getD_firstZero b hlt
        rw [heq] at hz
        exact hold hz
      rw [getD_set_ne _ _ _ _ hne]
      exact getD_firstZero b hlt
  · have hfull : firstZero b = b.length := by
      have := firstZero_le_length b; omega
    have hle := firstZero_le_length (b.set p c)
    simp at hle
    cases Nat.lt_or_eq_of_le hle with
    | inr heq => omega
    | inl hlt2 =>
        have hlt2' : firstZero (b.set p c) < (b.set p c).length := by simp; exact hlt2
        have hz := getD_firstZero (b.set p c) hlt2'
        by_cases hqp : firstZero (b.set p c) = p
        · rw [hqp, getD_set_eq _ _ _ hp] at hz; exact False.elim (hc hz)
        · rw [getD_set_ne _ _ _ _ hqp] at hz
          have h1 : firstZero (b.set p c) < firstZero b := by rw [hfull]; exact hlt2
          exact False.elim (getD_lt_firstZero b h1 hz)

/-- A valid partial backgammon board of length `L` after `r` cars `{1, ..., r}` have parked. -/
def ValidBoard (L r : Nat) (b : List Nat) : Prop :=
  b.length = L ∧
  (∀ i, i < L → b.getD i 0 ≤ r) ∧
  (∀ c, 1 ≤ c → c ≤ r →
    ∃ p, p < L ∧ b.getD p 0 = c ∧ ∀ q, q < L → b.getD q 0 = c → q = p)

theorem validBoard_replicate_zero (L : Nat) : ValidBoard L 0 (List.replicate L 0) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi
    have hget : (List.replicate L 0).getD i 0 = 0 := by
      simp [List.getD, hi]
    omega
  · intro c hc1 hc0; omega

/-- Count how many indices `i < m` satisfy `b.getD i 0 ≠ 0`. -/
noncomputable def nonzeroCount (b : List Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => nonzeroCount b m + if b.getD m 0 == 0 then 0 else 1

theorem nonzeroCount_le (b : List Nat) (m : Nat) : nonzeroCount b m ≤ m := by
  induction m with
  | zero => simp [nonzeroCount]
  | succ m ih =>
      simp only [nonzeroCount]
      split <;> omega

theorem backStep_zero {b : List Nat} {car pref : Nat} (hb : b[pref]? = some 0) :
    Spec.backStep b car pref = b.set pref car := by
  simp [Spec.backStep, hb]

theorem backStep_succ {b : List Nat} {car pref old : Nat} (hb : b[pref]? = some (old + 1)) :
    Spec.backStep b car pref = (b.set pref car).set (firstZero (b.set pref car)) (old + 1) := by
  simp [Spec.backStep, hb, firstZero]

/-- If `r < L` and `ValidBoard L r b`, then `b` has at least one empty spot (`firstZero b < L`). -/
theorem firstZero_lt_of_valid {L r : Nat} {b : List Nat}
    (hv : ValidBoard L r b) (hr : r < L) : firstZero b < L := by
  cases Nat.lt_or_ge (firstZero b) L with
  | inl hlt => exact hlt
  | inr hge =>
  exfalso
  have hall : ∀ i, i < L → 1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ r := by
    intro i hi
    have hlt : i < firstZero b := by omega
    have hne := getD_lt_firstZero b hlt
    have hle := hv.2.1 i hi
    omega
  have hcount : ∀ k, (List.filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ k)) (List.range L)).length ≤ k := by
    intro k
    induction k with
    | zero =>
        have hempty : List.filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ 0)) (List.range L) = [] := by
          rw [List.filter_eq_nil_iff]
          intro i _
          intro hdec
          have h := of_decide_eq_true hdec
          omega
        rw [hempty]; exact Nat.zero_le _
    | succ k ih =>
        have hpart : ∀ (xs : List Nat),
            (xs.filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ k + 1))).length ≤
            (xs.filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ k))).length +
            (xs.filter (fun i => decide (b.getD i 0 = k + 1))).length := by
          intro xs
          induction xs with
          | nil => simp
          | cons a as ihas =>
              simp only [List.filter_cons]
              by_cases h1 : 1 ≤ b.getD a 0 ∧ b.getD a 0 ≤ k
              · have h2 : 1 ≤ b.getD a 0 ∧ b.getD a 0 ≤ k + 1 := by omega
                have h3 : ¬ (b.getD a 0 = k + 1) := by omega
                rw [decide_eq_true h2, decide_eq_true h1, decide_eq_false h3]
                simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
              · by_cases h3 : b.getD a 0 = k + 1
                · have h2 : 1 ≤ b.getD a 0 ∧ b.getD a 0 ≤ k + 1 := by omega
                  rw [decide_eq_true h2, decide_eq_false h1, decide_eq_true h3]
                  simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
                · have h2 : ¬ (1 ≤ b.getD a 0 ∧ b.getD a 0 ≤ k + 1) := by omega
                  rw [decide_eq_false h2, decide_eq_false h1, decide_eq_false h3]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ihas
        have huniq : ((List.range L).filter (fun i => decide (b.getD i 0 = k + 1))).length ≤ 1 := by
          by_cases hkr : k + 1 ≤ r
          · rcases hv.2.2 (k + 1) (by omega) hkr with ⟨p, hp, hbp, huniq_p⟩
            have hsub : ∀ xs : List Nat, xs.Nodup → (∀ i ∈ xs, i < L) →
                (xs.filter (fun i => decide (b.getD i 0 = k + 1))).length ≤ 1 := by
              intro xs hnd hlt
              induction xs with
              | nil => simp
              | cons a as ihas =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.filter_cons]
                  by_cases ha : b.getD a 0 = k + 1
                  · have hap : a = p := huniq_p a (hlt a (by simp)) ha
                    have hnil : as.filter (fun i => decide (b.getD i 0 = k + 1)) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro j hj hdec
                      have hjb := of_decide_eq_true hdec
                      have hjp : j = p := huniq_p j (hlt j (by simp [hj])) hjb
                      exact hnd.1 (hap ▸ hjp ▸ hj)
                    rw [decide_eq_true ha, hnil]; simp
                  · rw [decide_eq_false ha]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ihas hnd.2 (fun j hj => hlt j (by simp [hj]))
            exact hsub (List.range L) (List.nodup_range) (fun i hi => by simpa using hi)
          · have hnil : (List.range L).filter (fun i => decide (b.getD i 0 = k + 1)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro i hi hdec
              have hiL : i < L := by simpa using hi
              have hjb := of_decide_eq_true hdec
              have := hv.2.1 i hiL
              omega
            rw [hnil]; simp
        have hp := hpart (List.range L)
        omega
  have hall_f : (List.range L).filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ r)) = List.range L := by
    rw [List.filter_eq_self]
    intro i hi
    have hiL : i < L := by simpa using hi
    exact decide_eq_true (hall i hiL)
  have hcr := hcount r
  rw [hall_f, List.length_range] at hcr
  omega

/-- Single backgammon step preserves `ValidBoard`. -/
theorem validBoard_backStep {L r : Nat} {b : List Nat} (hv : ValidBoard L r b)
    (hr : r < L) {pref : Nat} (hpref : pref < L) :
    ValidBoard L (r + 1) (Spec.backStep b (r + 1) pref) := by
  have hlen : b.length = L := hv.1
  have hget : b[pref]? = some (b.getD pref 0) := getD_eq_getElem?_some b pref (by omega)
  cases hval : b.getD pref 0 with
  | zero =>
      rw [hval] at hget
      rw [backStep_zero hget]
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro i hi
        by_cases hip : i = pref
        · subst hip; rw [getD_set_eq _ _ _ (by omega)]; omega
        · rw [getD_set_ne _ _ _ _ hip]; have := hv.2.1 i hi; omega
      · intro c hc1 hcr
        by_cases hceq : c = r + 1
        · subst hceq
          refine ⟨pref, hpref, getD_set_eq _ _ _ (by omega), ?_⟩
          intro q hq hbq
          by_cases hqp : q = pref
          · exact hqp
          · rw [getD_set_ne _ _ _ _ hqp] at hbq
            have := hv.2.1 q hq; omega
        · rcases hv.2.2 c hc1 (by omega) with ⟨p, hp, hbp, huniq⟩
          have hpne : p ≠ pref := by intro heq; rw [heq, hval] at hbp; omega
          refine ⟨p, hp, by rw [getD_set_ne _ _ _ _ hpne]; exact hbp, ?_⟩
          intro q hq hbq
          by_cases hqp : q = pref
          · subst hqp; rw [getD_set_eq _ _ _ (by omega)] at hbq; omega
          · rw [getD_set_ne _ _ _ _ hqp] at hbq
            exact huniq q hq hbq
  | succ old' =>
      rw [hval] at hget
      rw [backStep_succ hget]
      let old := old' + 1
      have hold_ne : b.getD pref 0 ≠ 0 := by rw [hval]; omega
      have hfz_eq : firstZero (b.set pref (r + 1)) = firstZero b :=
        firstZero_set_nonzero b pref (r + 1) (by omega) hold_ne (by omega)
      have hfz_lt : firstZero b < L := firstZero_lt_of_valid hv hr
      have hfz_ne : firstZero b ≠ pref := by
        intro heq
        have hz := getD_firstZero b (by omega)
        rw [heq] at hz
        exact hold_ne hz
      have hlen1 : (b.set pref (r + 1)).length = L := by simp [hlen]
      rw [hfz_eq]
      refine ⟨by simp [hlen], ?_, ?_⟩
      · intro i hi
        by_cases hi1 : i = firstZero b
        · subst hi1; rw [getD_set_eq _ _ _ (by omega)]
          have := hv.2.1 pref hpref; omega
        · rw [getD_set_ne _ _ _ _ hi1]
          by_cases hi2 : i = pref
          · subst hi2; rw [getD_set_eq _ _ _ (by omega)]; omega
          · rw [getD_set_ne _ _ _ _ hi2]; have := hv.2.1 i hi; omega
      · intro c hc1 hcr
        by_cases hceq : c = r + 1
        · subst hceq
          refine ⟨pref, hpref, ?_, ?_⟩
          · rw [getD_set_ne _ _ _ _ (Ne.symm hfz_ne), getD_set_eq _ _ _ (by omega)]
          · intro q hq hbq
            by_cases hq1 : q = firstZero b
            · subst hq1; rw [getD_set_eq _ _ _ (by omega)] at hbq
              have := hv.2.1 pref hpref; omega
            · rw [getD_set_ne _ _ _ _ hq1] at hbq
              by_cases hq2 : q = pref
              · exact hq2
              · rw [getD_set_ne _ _ _ _ hq2] at hbq
                have := hv.2.1 q hq; omega
        · by_cases hcold : c = old
          · subst hcold
            refine ⟨firstZero b, hfz_lt, getD_set_eq _ _ _ (by omega), ?_⟩
            intro q hq hbq
            by_cases hq1 : q = firstZero b
            · exact hq1
            · rw [getD_set_ne _ _ _ _ hq1] at hbq
              by_cases hq2 : q = pref
              · subst hq2; rw [getD_set_eq _ _ _ (by omega)] at hbq; omega
              · rw [getD_set_ne _ _ _ _ hq2] at hbq
                rcases hv.2.2 old (by omega) (by have := hv.2.1 pref hpref; omega) with ⟨p, hp, hbp, huniq⟩
                have hp1 : pref = p := huniq pref hpref hval
                have hp2 : q = p := huniq q hq hbq
                exact False.elim (hq2 (hp2.trans hp1.symm))
          · rcases hv.2.2 c hc1 (by omega) with ⟨p, hp, hbp, huniq⟩
            have hp1 : p ≠ firstZero b := by
              intro heq; rw [heq] at hbp
              have hz := getD_firstZero b (by omega); omega
            have hp2 : p ≠ pref := by intro heq; rw [heq, hval] at hbp; exact hcold hbp.symm
            refine ⟨p, hp, ?_, ?_⟩
            · rw [getD_set_ne _ _ _ _ hp1, getD_set_ne _ _ _ _ hp2]; exact hbp
            · intro q hq hbq
              by_cases hq1 : q = firstZero b
              · subst hq1; rw [getD_set_eq _ _ _ (by omega)] at hbq; exact False.elim (hcold hbq.symm)
              · rw [getD_set_ne _ _ _ _ hq1] at hbq
                by_cases hq2 : q = pref
                · subst hq2; rw [getD_set_eq _ _ _ (by omega)] at hbq; omega
                · rw [getD_set_ne _ _ _ _ hq2] at hbq
                  exact huniq q hq hbq

/-- Multi-step backgammon run preserves `ValidBoard`. -/
theorem validBoard_backRunAux {L r : Nat} {b : List Nat} (hv : ValidBoard L r b)
    (w : List Nat) (hw : ∀ a ∈ w, a < L) (hlen : r + w.length ≤ L) :
    ValidBoard L (r + w.length) (Spec.backRunAux b (r + 1) w) := by
  induction w generalizing r b with
  | nil => simpa [Spec.backRunAux] using hv
  | cons pref rest ih =>
      simp only [Spec.backRunAux, List.length_cons] at hlen ⊢
      have hv1 := validBoard_backStep hv (by omega) (hw pref (by simp))
      have hres := ih hv1 (fun a ha => hw a (by simp [ha])) (by omega)
      have heq : r + 1 + rest.length = r + (rest.length + 1) := by omega
      rw [heq] at hres
      exact hres

/-- Exact backward characterization of `Spec.backStep b (r + 1) pref = B`. -/
theorem backStep_eq_iff {L r : Nat} {b B : List Nat} (hv : ValidBoard L r b) (hB : ValidBoard L (r + 1) B)
    (hr : r < L) {pref : Nat} (hpref : pref < L) {p : Nat} (hp : p < L) (hBp : B.getD p 0 = r + 1) :
    Spec.backStep b (r + 1) pref = B ↔
      pref = p ∧
      (b = B.set p 0 ∨
       ∃ q, q < firstZero B ∧ q ≠ p ∧ b = (B.set p (B.getD q 0)).set q 0) := by
  have hblen : b.length = L := hv.1
  have hBlen : B.length = L := hB.1
  have hget : b[pref]? = some (b.getD pref 0) := getD_eq_getElem?_some b pref (by omega)
  constructor
  · intro heq
    have hval_pref : (Spec.backStep b (r + 1) pref).getD pref 0 = r + 1 := by
      cases hbp : b.getD pref 0 with
      | zero =>
          rw [hbp] at hget
          rw [backStep_zero hget, getD_set_eq _ _ _ (by omega)]
      | succ old' =>
          rw [hbp] at hget
          rw [backStep_succ hget]
          have hold_ne : b.getD pref 0 ≠ 0 := by rw [hbp]; omega
          have hfz_eq : firstZero (b.set pref (r + 1)) = firstZero b :=
            firstZero_set_nonzero b pref (r + 1) (by omega) hold_ne (by omega)
          have hfz_lt : firstZero b < L := firstZero_lt_of_valid hv hr
          have hfz_ne : firstZero b ≠ pref := by
            intro h1; have hz := getD_firstZero b (by omega); rw [h1] at hz; exact hold_ne hz
          rw [hfz_eq, getD_set_ne _ _ _ _ (Ne.symm hfz_ne), getD_set_eq _ _ _ (by omega)]
    rw [heq] at hval_pref
    rcases hB.2.2 (r + 1) (by omega) (Nat.le_refl _) with ⟨p0, hp0, hBp0, huniq⟩
    have hpref_eq : pref = p := (huniq pref hpref hval_pref).trans (huniq p hp hBp).symm
    refine ⟨hpref_eq, ?_⟩
    subst hpref_eq
    cases hbp : b.getD pref 0 with
    | zero =>
        rw [hbp] at hget
        rw [backStep_zero hget] at heq
        left
        apply list_ext_getD _ _ (by simp [hblen, hBlen])
        intro i hi
        rw [hblen] at hi
        by_cases hip : i = pref
        · subst hip; rw [getD_set_eq _ _ _ (by omega)]; exact hbp
        · rw [getD_set_ne _ _ _ _ hip, ← heq, getD_set_ne _ _ _ _ hip]
    | succ old' =>
        rw [hbp] at hget
        rw [backStep_succ hget] at heq
        right
        let old := old' + 1
        have hold_ne : b.getD pref 0 ≠ 0 := by rw [hbp]; omega
        have hfz_eq : firstZero (b.set pref (r + 1)) = firstZero b :=
          firstZero_set_nonzero b pref (r + 1) (by omega) hold_ne (by omega)
        have hfz_lt : firstZero b < L := firstZero_lt_of_valid hv hr
        have hfz_ne : firstZero b ≠ pref := by
          intro h1; have hz := getD_firstZero b (by omega); rw [h1] at hz; exact hold_ne hz
        rw [hfz_eq] at heq
        refine ⟨firstZero b, ?_, hfz_ne, ?_⟩
        · cases Nat.lt_or_ge (firstZero b) (firstZero B) with
          | inl h => exact h
          | inr hge =>
              exfalso
              have hltB : firstZero B < L := by omega
              have hzB : B.getD (firstZero B) 0 = 0 := getD_firstZero B (by omega)
              have hzB' : ((b.set pref (r + 1)).set (firstZero b) (old' + 1)).getD (firstZero B) 0 = 0 := by
                rw [heq]; exact hzB
              by_cases h1 : firstZero B = firstZero b
              · rw [h1, getD_set_eq _ _ _ (by simp [hblen]; omega)] at hzB'; omega
              · rw [getD_set_ne _ _ _ _ h1] at hzB'
                by_cases h2 : firstZero B = pref
                · rw [h2, getD_set_eq _ _ _ (by omega)] at hzB'; omega
                · rw [getD_set_ne _ _ _ _ h2] at hzB'
                  have hlt1 : firstZero B < firstZero b := by omega
                  exact getD_lt_firstZero b hlt1 hzB'
        · have hBq : B.getD (firstZero b) 0 = old := by
            rw [← heq, getD_set_eq _ _ _ (by simp [hblen]; omega)]
          rw [hBq]
          apply list_ext_getD _ _ (by simp [hblen, hBlen])
          intro i hi
          rw [hblen] at hi
          by_cases h1 : i = firstZero b
          · subst h1
            rw [getD_set_eq _ _ _ (by simp [hBlen]; omega)]
            exact getD_firstZero b (by omega)
          · rw [getD_set_ne _ _ _ _ h1]
            by_cases h2 : i = pref
            · subst h2
              rw [getD_set_eq _ _ _ (by omega)]
              exact hbp
            · rw [getD_set_ne _ _ _ _ h2, ← heq, getD_set_ne _ _ _ _ h1, getD_set_ne _ _ _ _ h2]
  · rintro ⟨rfl, hcase⟩
    rcases hcase with rfl | ⟨q, hq_lt, hq_ne, rfl⟩
    · have h0 : (B.set pref 0).getD pref 0 = 0 := getD_set_eq _ _ _ (by omega)
      rw [h0] at hget
      rw [backStep_zero hget]
      apply list_ext_getD _ _ (by simp [hBlen])
      intro i hi
      simp [hBlen] at hi
      by_cases hip : i = pref
      · subst hip; rw [getD_set_eq _ _ _ (by simp [hBlen]; omega), hBp]
      · rw [getD_set_ne _ _ _ _ hip, getD_set_ne _ _ _ _ hip]
    · have hq_lt_L : q < L := by
        have := firstZero_le_length B; omega
      have hBq_ne : B.getD q 0 ≠ 0 := getD_lt_firstZero B hq_lt
      have hb_pref : ((B.set pref (B.getD q 0)).set q 0).getD pref 0 = B.getD q 0 := by
        rw [getD_set_ne _ _ _ _ (Ne.symm hq_ne), getD_set_eq _ _ _ (by omega)]
      cases hval : B.getD q 0 with
      | zero => exact False.elim (hBq_ne hval)
      | succ old' =>
          have hbp : ((B.set pref (B.getD q 0)).set q 0).getD pref 0 = old' + 1 := by
            rw [hb_pref, hval]
          rw [hbp] at hget
          rw [hval] at hget
          rw [backStep_succ hget]
          let b0 := (B.set pref (old' + 1)).set q 0
          have hfz_b0 : firstZero b0 = q := by
            apply firstZero_eq_of_spec
            · intro i hi
              have hi_ne_q : i ≠ q := by omega
              rw [getD_set_ne _ _ _ _ hi_ne_q]
              by_cases hi_p : i = pref
              · subst hi_p; rw [getD_set_eq _ _ _ (by omega)]; omega
              · rw [getD_set_ne _ _ _ _ hi_p]
                exact getD_lt_firstZero B (by omega)
            · simp [b0, hBlen]; omega
            · exact getD_set_eq _ _ _ (by simp [hBlen]; omega)
          have hb0_pref : b0.getD pref 0 = old' + 1 := by
            rw [getD_set_ne _ _ _ _ (Ne.symm hq_ne), getD_set_eq _ _ _ (by omega)]
          have hfz1 : firstZero (b0.set pref (r + 1)) = q := by
            rw [firstZero_set_nonzero b0 pref (r + 1) (by simp [b0, hBlen]; omega)
              (by rw [hb0_pref]; omega) (by omega), hfz_b0]
          change (b0.set pref (r + 1)).set (firstZero (b0.set pref (r + 1))) (old' + 1) = B
          rw [hfz1]
          apply list_ext_getD _ _ (by simp [b0, hBlen])
          intro i hi
          simp [b0, hBlen] at hi
          by_cases h1 : i = q
          · subst h1; rw [getD_set_eq _ _ _ (by simp [b0, hBlen]; omega), hval]
          · rw [getD_set_ne _ _ _ _ h1]
            by_cases h2 : i = pref
            · subst h2; rw [getD_set_eq _ _ _ (by simp [b0, hBlen]; omega), hBp]
            · rw [getD_set_ne _ _ _ _ h2, getD_set_ne _ _ _ _ h1, getD_set_ne _ _ _ _ h2]

end BGP52
