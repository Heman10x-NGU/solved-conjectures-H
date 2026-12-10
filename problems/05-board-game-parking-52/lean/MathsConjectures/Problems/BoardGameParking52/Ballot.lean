module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.Spec

@[expose] public section

namespace BGP52

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
noncomputable def sumUp (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumUp f n + f n

theorem sumUp_zero (f : Nat → Nat) : sumUp f 0 = 0 := rfl

theorem sumUp_succ (f : Nat → Nat) (n : Nat) :
    sumUp f (n + 1) = sumUp f n + f n := rfl

theorem sumUp_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumUp f n = sumUp g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumUp]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUp_add (f g : Nat → Nat) (n : Nat) :
    sumUp (fun i => f i + g i) n = sumUp f n + sumUp g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumUp, ih]
      omega

theorem sumUp_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumUp (fun i => c * f i) n = c * sumUp f n := by
  induction n with
  | zero => simp [sumUp]
  | succ k ih =>
      simp only [sumUp, ih, Nat.mul_add]

/-- Catalan triangle / ballot numbers `T(r, g)`:
`T(0, 0) = 1`, `T(0, g+1) = 0`, and `T(r+1, g) = ∑_{q=0}^{min(g, r)} T(r, q)`. -/
noncomputable def ballot : Nat → Nat → Nat
  | 0, g => if g == 0 then 1 else 0
  | r + 1, g => sumUp (fun q => ballot r q) (Nat.min g r + 1)

/-- The `n`-th Catalan number `C_n = T(n, n)`. -/
noncomputable def catalan (n : Nat) : Nat := ballot n n

theorem ballot_zero_right (r : Nat) : ballot r 0 = 1 := by
  induction r with
  | zero => rfl
  | succ k ih => simp [ballot, sumUp, ih]

theorem ballot_self_eq_pred (r : Nat) : ballot (r + 1) (r + 1) = ballot (r + 1) r := by
  simp [ballot]

theorem ballot_succ_succ {r g : Nat} (h : g < r) :
    ballot (r + 1) (g + 1) = ballot (r + 1) g + ballot r (g + 1) := by
  simp only [ballot]
  have h1 : Nat.min (g + 1) r = g + 1 := Nat.min_eq_left (Nat.succ_le_of_lt h)
  have h2 : Nat.min g r = g := Nat.min_eq_left (Nat.le_of_lt h)
  rw [h1, h2, sumUp_succ]

/-- Ballot-Catalan convolution identity:
for all `g ≤ r`, `T(r + 1, g) = ∑_{j=0}^{g} C_j * T(r - j, g - j)`. -/
theorem ballot_catalan_conv (r : Nat) :
    ∀ g, g ≤ r →
      ballot (r + 1) g = sumUp (fun j => catalan j * ballot (r - j) (g - j)) (g + 1) := by
  induction r with
  | zero =>
      intro g hg
      have hg0 : g = 0 := by omega
      subst hg0
      simp [ballot, catalan, sumUp]
  | succ r ih =>
      intro g hg
      induction g with
      | zero =>
          simp [ballot_zero_right, catalan, sumUp]
      | succ g ihg =>
          by_cases hgr : g + 1 = r + 1
          · -- Corner case g + 1 = r + 1
            have hlt : g < r + 1 := by omega
            rw [ballot_succ_succ hlt]
            rw [ihg (Nat.le_of_lt hlt)]
            rw [sumUp_succ (fun j => catalan j * ballot (r + 1 - j) (g + 1 - j)) (g + 1)]
            have hlast : catalan (g + 1) * ballot (r + 1 - (g + 1)) (g + 1 - (g + 1)) =
                ballot (r + 1) (g + 1) := by
              have hsub : r + 1 - (g + 1) = 0 := by omega
              have hsub2 : g + 1 - (g + 1) = 0 := Nat.sub_self _
              rw [hsub, hsub2, ballot_zero_right, Nat.mul_one, catalan, hgr]
            rw [hlast]
            congr 1
            apply sumUp_congr
            intro j hj
            have hjeq : r + 1 - j = g + 1 - j := by omega
            have hstep : g + 1 - j = (g - j) + 1 := by omega
            rw [hjeq, hstep, ballot_self_eq_pred]
          · -- Interior case g + 1 < r + 1 (so g + 1 ≤ r)
            have hlt : g < r + 1 := by omega
            have hle : g + 1 ≤ r := by omega
            rw [ballot_succ_succ hlt]
            rw [ihg (Nat.le_of_lt hlt)]
            rw [ih (g + 1) hle]
            rw [sumUp_succ (fun j => catalan j * ballot (r - j) (g + 1 - j)) (g + 1)]
            rw [sumUp_succ (fun j => catalan j * ballot (r + 1 - j) (g + 1 - j)) (g + 1)]
            have hlast : catalan (g + 1) * ballot (r + 1 - (g + 1)) (g + 1 - (g + 1)) =
                catalan (g + 1) * ballot (r - (g + 1)) (g + 1 - (g + 1)) := by
              rw [Nat.sub_self, ballot_zero_right, ballot_zero_right]
            rw [hlast]
            have hsum_add :
                sumUp (fun j => catalan j * ballot (r + 1 - j) (g - j)) (g + 1) +
                sumUp (fun j => catalan j * ballot (r - j) (g + 1 - j)) (g + 1) =
                sumUp (fun j => catalan j * ballot (r + 1 - j) (g + 1 - j)) (g + 1) := by
              rw [← sumUp_add]
              apply sumUp_congr
              intro j hj
              have hrj : r + 1 - j = (r - j) + 1 := by omega
              have hgj : g + 1 - j = (g - j) + 1 := by omega
              have hltj : g - j < r - j := by omega
              rw [hrj, hgj, ballot_succ_succ hltj, Nat.mul_add]
            omega

/-- Shift all index offsets in a Laurent-polynomial Motzkin sum by `delta`. -/
noncomputable def shiftTerms (delta : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | (c, s) :: rest => (c, s + delta) :: shiftTerms delta rest

/-- Scale all coefficients in a Motzkin sum by `a`. -/
noncomputable def scaleTerms (a : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | (c, s) :: rest => (a * c, s) :: scaleTerms a rest

theorem evalMotzkinSum_append (t1 t2 : List (Int × Int)) (n : Nat) :
    Spec.evalMotzkinSum (t1 ++ t2) n =
      Spec.evalMotzkinSum t1 n + Spec.evalMotzkinSum t2 n := by
  induction t1 with
  | nil => simp [Spec.evalMotzkinSum]
  | cons p rest ih =>
      rcases p with ⟨c, s⟩
      simp [Spec.evalMotzkinSum, ih]
      omega

theorem evalMotzkinSum_scale (a : Int) (ts : List (Int × Int)) (n : Nat) :
    Spec.evalMotzkinSum (scaleTerms a ts) n = a * Spec.evalMotzkinSum ts n := by
  induction ts with
  | nil => simp [scaleTerms, Spec.evalMotzkinSum]
  | cons p rest ih =>
      rcases p with ⟨c, s⟩
      simp [scaleTerms, Spec.evalMotzkinSum, ih, Int.mul_add, Int.mul_assoc]

theorem evalMotzkinSum_shift (delta : Int) (ts : List (Int × Int)) (n m : Nat)
    (hnm : (m : Int) = (n : Int) + delta) :
    Spec.evalMotzkinSum (shiftTerms delta ts) n = Spec.evalMotzkinSum ts m := by
  induction ts with
  | nil => simp [shiftTerms, Spec.evalMotzkinSum]
  | cons p rest ih =>
      rcases p with ⟨c, s⟩
      simp only [shiftTerms, Spec.evalMotzkinSum]
      have harg : (n : Int) + (s + delta) = (m : Int) + s := by omega
      rw [harg, ih]

theorem mem_shiftTerms {delta : Int} {ts : List (Int × Int)} {p : Int × Int}
    (hp : p ∈ shiftTerms delta ts) :
    ∃ q ∈ ts, p = (q.1, q.2 + delta) := by
  induction ts with
  | nil => simp [shiftTerms] at hp
  | cons q rest ih =>
      rcases q with ⟨c, s⟩
      simp [shiftTerms] at hp
      rcases hp with rfl | hrest
      · exact ⟨(c, s), by simp, rfl⟩
      · rcases ih hrest with ⟨q0, hq0, rfl⟩
        exact ⟨q0, by simp [hq0], rfl⟩

theorem mem_scaleTerms {a : Int} {ts : List (Int × Int)} {p : Int × Int}
    (hp : p ∈ scaleTerms a ts) :
    ∃ q ∈ ts, p = (a * q.1, q.2) := by
  induction ts with
  | nil => simp [scaleTerms] at hp
  | cons q rest ih =>
      rcases q with ⟨c, s⟩
      simp [scaleTerms] at hp
      rcases hp with rfl | hrest
      · exact ⟨(c, s), by simp, rfl⟩
      · rcases ih hrest with ⟨q0, hq0, rfl⟩
        exact ⟨q0, by simp [hq0], rfl⟩

/-- Auxiliary helper building the list of Motzkin terms for `k` given the list
`prev` of term-lists `[P_0, P_1, ..., P_{k-1}]` (stored in reverse order: head is `P_{k-1}`). -/
noncomputable def convTermsAux : Nat → List (List (Int × Int)) → List (Int × Int)
  | _, [] => []
  | j, p :: rest =>
      scaleTerms (-(catalan j : Int)) (shiftTerms (-(j : Int)) p) ++ convTermsAux (j + 1) rest

/-- Table `[P_k, P_{k-1}, ..., P_0]` of explicit Motzkin Laurent-polynomial expansions. -/
noncomputable def polyTable : Nat → List (List (Int × Int))
  | 0 => [[(1, 0)]]
  | k + 1 =>
      let prev := polyTable k
      let lead := shiftTerms 1 (prev.headD [])
      let corr := convTermsAux 0 prev
      (lead ++ corr) :: prev

/-- Explicit Motzkin sum coefficients/shifts for `Q^{(k)}_n`. -/
noncomputable def polyTerms (k : Nat) : List (Int × Int) :=
  (polyTable k).headD []

theorem polyTable_length (k : Nat) : (polyTable k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [polyTable, ih]

theorem polyTable_getD (k : Nat) :
    ∀ j, j ≤ k → (polyTable k).getD j [] = polyTerms (k - j) := by
  induction k with
  | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      rfl
  | succ k ih =>
      intro j hj
      cases j with
      | zero => simp [polyTerms, polyTable]
      | succ j' =>
          have h1 : (polyTable (k + 1)).getD (j' + 1) [] = (polyTable k).getD j' [] := by
            simp [polyTable]
          rw [h1, ih j' (by omega)]
          have h2 : k + 1 - (j' + 1) = k - j' := by omega
          rw [h2]

theorem polyTerms_zero : polyTerms 0 = [(1, 0)] := rfl

theorem polyTerms_succ (k : Nat) :
    polyTerms (k + 1) = shiftTerms 1 (polyTerms k) ++ convTermsAux 0 (polyTable k) := by
  simp [polyTerms, polyTable]

theorem convTermsAux_bound (j0 : Nat) (ps : List (List (Int × Int))) (bound : Int)
    (h : ∀ idx, idx < ps.length → ∀ p ∈ ps.getD idx [],
      bound ≤ (ps.length - 1 - idx : Nat) + 1 + p.2) :
    ∀ p ∈ convTermsAux j0 ps, bound ≤ (ps.length : Int) + (j0 : Int) + p.2 := by
  induction ps generalizing j0 with
  | nil =>
      intro p hp
      simp [convTermsAux] at hp
  | cons q rest ih =>
      intro p hp
      simp [convTermsAux] at hp
      rcases hp with hhead | htail
      · rcases mem_scaleTerms hhead with ⟨q1, hq1, rfl⟩
        rcases mem_shiftTerms hq1 with ⟨q2, hq2, rfl⟩
        have h0 := h 0 (by simp) q2 (by simpa using hq2)
        simp at h0 ⊢
        omega
      · have hih := ih (j0 + 1) (by
          intro idx hidx p' hp'
          have h1 := h (idx + 1) (by simp; omega) p' (by simpa using hp')
          have heq : rest.length - 1 - idx = (q :: rest).length - 1 - (idx + 1) := by
            simp; omega
          rw [heq]
          exact h1) p htail
        simp at hih ⊢
        omega

theorem polyTerms_shift_bound_aux (k : Nat) :
    ∀ m, m ≤ k → ∀ p ∈ polyTerms m, (0 : Int) ≤ (m : Int) + 1 + p.2 := by
  induction k with
  | zero =>
      intro m hm p hp
      have hm0 : m = 0 := by omega
      subst hm0
      simp [polyTerms_zero] at hp
      rcases hp with rfl
      omega
  | succ k ih =>
      intro m hm p hp
      by_cases hmk : m ≤ k
      · exact ih m hmk p hp
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        rw [polyTerms_succ] at hp
        simp at hp
        rcases hp with hlead | hcorr
        · rcases mem_shiftTerms hlead with ⟨q, hq, rfl⟩
          have hq0 := ih k (Nat.le_refl k) q hq
          omega
        · have h := convTermsAux_bound 0 (polyTable k) 0 (by
            intro idx hidx p' hp'
            rw [polyTable_length] at hidx
            rw [polyTable_getD k idx (by omega)] at hp'
            have hsub := ih (k - idx) (by omega) p' hp'
            have heq : (polyTable k).length - 1 - idx = k - idx := by
              rw [polyTable_length]; omega
            rw [heq]
            exact hsub) p hcorr
          rw [polyTable_length] at h
          omega

/-- Every shift in `polyTerms k` satisfies `0 ≤ k + 1 + s` (so `n + s ≥ 0` for all `n > k`). -/
theorem polyTerms_shift_bound (k : Nat) :
    ∀ p ∈ polyTerms k, (0 : Int) ≤ (k : Int) + 1 + p.2 :=
  polyTerms_shift_bound_aux k k (Nat.le_refl k)

theorem eval_convTermsAux (Q : Nat → Nat → Nat) (j0 : Nat) (ps : List (List (Int × Int))) (n : Nat)
    (hvalid : ∀ idx, idx < ps.length →
      j0 + idx < n ∧
      (Q (ps.length - 1 - idx) (n - (j0 + idx)) : Int) =
        Spec.evalMotzkinSum (ps.getD idx []) (n - (j0 + idx))) :
    Spec.evalMotzkinSum (convTermsAux j0 ps) n =
      -(sumUp (fun idx => catalan (j0 + idx) * Q (ps.length - 1 - idx) (n - (j0 + idx))) ps.length : Int) := by
  induction ps generalizing j0 with
  | nil =>
      simp [convTermsAux, Spec.evalMotzkinSum, sumUp]
  | cons q rest ih =>
      simp only [convTermsAux, evalMotzkinSum_append, evalMotzkinSum_scale]
      have h0 := hvalid 0 (by simp)
      have h0lt : j0 < n := by omega
      have h0eq : (Q rest.length (n - j0) : Int) = Spec.evalMotzkinSum q (n - j0) := by
        simpa using h0.2
      have hshift :
          Spec.evalMotzkinSum (shiftTerms (-(j0 : Int)) q) n =
            Spec.evalMotzkinSum q (n - j0) := by
        apply evalMotzkinSum_shift
        omega
      rw [hshift, ← h0eq]
      have hrest := ih (j0 + 1) (by
        intro idx hidx
        have h1 := hvalid (idx + 1) (by simp; omega)
        constructor
        · omega
        · have heq1 : rest.length - 1 - idx = (q :: rest).length - 1 - (idx + 1) := by
            simp; omega
          have heq2 : j0 + 1 + idx = j0 + (idx + 1) := by omega
          rw [heq1, heq2]
          simpa using h1.2)
      rw [hrest]
      -- Now match sumUp over rest.length + 1 with head term + shifted sum
      have hsum :
          sumUp (fun idx => catalan (j0 + idx) * Q (rest.length + 1 - 1 - idx) (n - (j0 + idx)))
            (rest.length + 1) =
          catalan j0 * Q rest.length (n - j0) +
          sumUp (fun idx => catalan (j0 + 1 + idx) * Q (rest.length - 1 - idx) (n - (j0 + 1 + idx)))
            rest.length := by
        clear hrest hshift h0eq h0lt h0 hvalid ih
        generalize hlen : rest.length = L
        have hstep : ∀ m,
            sumUp (fun idx => catalan (j0 + idx) * Q (L - idx) (n - (j0 + idx))) (m + 1) =
            catalan j0 * Q L (n - j0) +
            sumUp (fun idx => catalan (j0 + 1 + idx) * Q (L - 1 - idx) (n - (j0 + 1 + idx))) m := by
          intro m
          induction m with
          | zero => simp [sumUp]
          | succ m ihm =>
              rw [sumUp_succ, ihm, sumUp_succ]
              have e1 : j0 + (m + 1) = j0 + 1 + m := by omega
              have e2 : L - (m + 1) = L - 1 - m := by omega
              rw [e1, e2]
              omega
        have hcongr :
            sumUp (fun idx => catalan (j0 + idx) * Q (L + 1 - 1 - idx) (n - (j0 + idx))) (L + 1) =
            sumUp (fun idx => catalan (j0 + idx) * Q (L - idx) (n - (j0 + idx))) (L + 1) := by
          apply sumUp_congr
          intro idx _
          simp
        rw [hcongr, hstep L]
      simp only [List.length_cons]
      rw [hsum, Int.natCast_add, Int.natCast_mul]
      have hmul : -(catalan j0 : Int) * (Q rest.length (n - j0) : Int) =
          -((catalan j0 : Int) * (Q rest.length (n - j0) : Int)) :=
        Int.neg_mul _ _
      rw [hmul]
      omega

/-- Master algebraic induction: if `Q 0 n = motzkin n` (for all `n ≥ 1`) and
`Q k (n + 1) = Q (k + 1) n + ∑_{j=0}^{k} C_j * Q (k - j) (n - j)` (for all `k + 1 < n`),
then `(Q k n : Int) = evalMotzkinSum (polyTerms k) n` for every `k < n`. -/
theorem evalMotzkinSum_of_recurrence (Q : Nat → Nat → Nat)
    (hbase : ∀ n, 0 < n → Q 0 n = Spec.motzkin n)
    (hrec : ∀ k n, k + 1 < n →
      Q k (n + 1) = Q (k + 1) n + sumUp (fun j => catalan j * Q (k - j) (n - j)) (k + 1)) :
    ∀ k n, k < n → (Q k n : Int) = Spec.evalMotzkinSum (polyTerms k) n := by
  have hstrong : ∀ K m, m ≤ K → ∀ n, m < n → (Q m n : Int) = Spec.evalMotzkinSum (polyTerms m) n := by
    intro K
    induction K with
    | zero =>
        intro m hm n hmn
        have hm0 : m = 0 := by omega
        subst hm0
        rw [hbase n hmn, polyTerms_zero]
        simp [Spec.evalMotzkinSum]
    | succ K ih =>
        intro m hm n hmn
        by_cases hmk : m ≤ K
        · exact ih m hmk n hmn
        · have hmeq : m = K + 1 := by omega
          subst hmeq
          have hr := hrec K n hmn
          rw [polyTerms_succ, evalMotzkinSum_append]
          have hlead :
              Spec.evalMotzkinSum (shiftTerms 1 (polyTerms K)) n =
                Spec.evalMotzkinSum (polyTerms K) (n + 1) := by
            apply evalMotzkinSum_shift
            omega
          rw [hlead, ← ih K (Nat.le_refl K) (n + 1) (by omega)]
          have hcorr := eval_convTermsAux Q 0 (polyTable K) n (by
            intro idx hidx
            rw [polyTable_length] at hidx
            rw [polyTable_getD K idx (by omega)]
            constructor
            · omega
            · have heq1 : (polyTable K).length - 1 - idx = K - idx := by
                rw [polyTable_length]; omega
              have heq2 : 0 + idx = idx := Nat.zero_add idx
              rw [heq1, heq2]
              exact ih (K - idx) (by omega) (n - idx) (by omega))
          rw [hcorr]
          have hlen : (polyTable K).length = K + 1 := polyTable_length K
          have hsum_eq :
              sumUp (fun idx => catalan (0 + idx) * Q ((polyTable K).length - 1 - idx) (n - (0 + idx)))
                (polyTable K).length =
              sumUp (fun j => catalan j * Q (K - j) (n - j)) (K + 1) := by
            rw [hlen]
            apply sumUp_congr
            intro j _
            simp
          rw [hsum_eq]
          omega
  intro k n hkn
  exact hstrong k k (Nat.le_refl k) n hkn

end BGP52
