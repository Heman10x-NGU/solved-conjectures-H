module

public import Init
public import MathsConjectures.Problems.LiuMdsEvenAll.Spec
public import MathsConjectures.Problems.LiuMdsEvenAll.FieldAlgebra

@[expose] public section

namespace LiuMdsEvenAll.TranslationBranch
open Spec
open LiuMdsEvenAll.FieldAlgebra

def chooseI (m : Nat) : Nat :=
  if m % 2 = 1 then 2 else if m % 4 = 0 then m / 2 - 1 else m / 2 - 2

private theorem gcd_two_odd {a : Nat} (ha : a % 2 = 1) : Nat.gcd 2 a = 1 := by
  have h : a = (a / 2) * 2 + 1 := by omega
  rw [h, gcd_mul_add_right]
  decide

private theorem gcd_four_odd {a : Nat} (ha : a % 2 = 1) : Nat.gcd a 4 = 1 := by
  have h1 : Nat.gcd a 4 ∣ a := Nat.gcd_dvd_left a 4
  have h2 : Nat.gcd a 4 ∣ 4 := Nat.gcd_dvd_right a 4
  have hle : Nat.gcd a 4 ≤ 4 := Nat.le_of_dvd (by decide) h2
  have hne0 : Nat.gcd a 4 ≠ 0 := by
    intro h0
    rw [h0] at h2
    have : 4 = 0 := Nat.eq_zero_of_zero_dvd h2
    omega
  have hne2 : Nat.gcd a 4 ≠ 2 := by
    intro heq
    rw [heq] at h1
    omega
  have hne3 : Nat.gcd a 4 ≠ 3 := by
    intro heq
    rw [heq] at h2
    omega
  have hne4 : Nat.gcd a 4 ≠ 4 := by
    intro heq
    rw [heq] at h1
    omega
  omega

theorem chooseI_props {m : Nat} (hm : (5 ≤ m ∧ m % 2 = 1) ∨ (8 ≤ m ∧ m % 2 = 0)) :
    2 ≤ chooseI m ∧ chooseI m + 3 ≤ m ∧ Nat.gcd (chooseI m) m = 1 := by
  rcases hm with ⟨hm5, hmod⟩ | ⟨hm8, hmod⟩
  · have hi : chooseI m = 2 := by simp [chooseI, hmod]
    rw [hi]
    refine ⟨by omega, by omega, gcd_two_odd hmod⟩
  · have hmod1 : m % 2 ≠ 1 := by omega
    by_cases hm4 : m % 4 = 0
    · have hi : chooseI m = m / 2 - 1 := by simp [chooseI, hmod1, hm4]
      rw [hi]
      refine ⟨by omega, by omega, ?_⟩
      have heq : m = 2 * (m / 2 - 1) + 2 := by omega
      have hodd : (m / 2 - 1) % 2 = 1 := by omega
      have hres : Nat.gcd (m / 2 - 1) (2 * (m / 2 - 1) + 2) = 1 := by
        rw [gcd_mul_add_right, Nat.gcd_comm, gcd_two_odd hodd]
      simpa [← heq] using hres
    · have hi : chooseI m = m / 2 - 2 := by simp [chooseI, hmod1, hm4]
      rw [hi]
      have hm10 : 10 ≤ m := by omega
      refine ⟨by omega, by omega, ?_⟩
      have heq : m = 2 * (m / 2 - 2) + 4 := by omega
      have hodd : (m / 2 - 2) % 2 = 1 := by omega
      have hres : Nat.gcd (m / 2 - 2) (2 * (m / 2 - 2) + 4) = 1 := by
        rw [gcd_mul_add_right, gcd_four_odd hodd]
      simpa [← heq] using hres

theorem sumList_append {q : Nat} (K : F2Field q) {α : Type} (f : α → Fin q) (l1 l2 : List α) :
    sumList K f (l1 ++ l2) = K.add (sumList K f l1) (sumList K f l2) := by
  induction l1 with
  | nil => simp [sumList_nil, K.zero_add]
  | cons a as ih =>
    simp only [List.cons_append, sumList_cons, ih, K.add_assoc]

theorem sumFin_succ {q : Nat} (K : F2Field q) (n : Nat) (f : Fin (n + 1) → Fin q) :
    sumFin K (n + 1) f = K.add (sumFin K n (fun x => f x.castSucc)) (f (Fin.last n)) := by
  rw [sumFin_eq_sumList, List.finRange_succ_last, sumList_append, sumList_map]
  simp only [sumList_cons, sumList_nil, add_zero]
  rfl

theorem dot_code_split {q : Nat} (K : F2Field q)
    (aff : Fin q → Fin 3 → Fin q) (i1 i2 : Fin 3 → Fin q) (r1 r2 : Fin 3) :
    let G : Fin (q + 2) → Fin 3 → Fin q := fun j =>
      if h : j.val < q then aff ⟨j.val, h⟩
      else if j.val = q then i1 else i2
    dot K G r1 r2 = K.add (sumFin K q (fun x => K.mul (aff x r1) (aff x r2)))
      (K.add (K.mul (i1 r1) (i1 r2)) (K.mul (i2 r1) (i2 r2))) := by
  intro G
  unfold dot
  rw [sumFin_succ, sumFin_succ, K.add_assoc]
  have h1 : G (Fin.last (q + 1)) = i2 := by
    have hlt : ¬ (Fin.last (q + 1)).val < q := by simp
    have hne : (Fin.last (q + 1)).val ≠ q := by simp
    simp only [G, dite_eq_right hlt, ite_eq_right hne]
  have h2 : G (Fin.last q).castSucc = i1 := by
    have hlt : ¬ (Fin.last q).castSucc.val < q := by simp
    have heq : (Fin.last q).castSucc.val = q := by simp
    simp only [G, dite_eq_right hlt, ite_eq_left heq]
  have h3 : sumFin K q (fun x => K.mul (G x.castSucc.castSucc r1) (G x.castSucc.castSucc r2)) =
      sumFin K q (fun x => K.mul (aff x r1) (aff x r2)) := by
    apply sumFin_congr
    intro x
    have hx : x.castSucc.castSucc.val < q := x.isLt
    have hgx : G x.castSucc.castSucc = aff x := by
      have hfin : (⟨x.castSucc.castSucc.val, hx⟩ : Fin q) = x := Fin.ext rfl
      simp only [G, dite_eq_left hx, hfin]
    rw [hgx]
  rw [h1, h2, h3]

theorem translation_hasCode (m : Nat)
    (hm : (5 ≤ m ∧ m % 2 = 1) ∨ (8 ≤ m ∧ m % 2 = 0))
    (K : F2Field (2 ^ m)) : HasCode (2 ^ m) K := by
  obtain ⟨hi2, him, hgcd_im⟩ := chooseI_props hm
  let q := 2 ^ m
  let N := q - 1
  let i := chooseI m
  let r := 2 ^ i
  have hm_ge5 : 5 ≤ m := by
    rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hq_even : q % 2 = 0 := by
    have hm1 : m = (m - 1) + 1 := by omega
    change (2 ^ m) % 2 = 0
    rw [hm1, Nat.pow_succ]
    omega
  have hr_ge4 : 4 ≤ r := by
    change 2 ^ 2 ≤ 2 ^ i
    exact Nat.pow_le_pow_right (by decide) hi2
  have hr8_le_q : 8 * r ≤ q := by
    have h2 : 2 ^ (i + 3) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) him
    have heq : 2 ^ (i + 3) = 8 * 2 ^ i := by
      rw [Nat.pow_add, Nat.mul_comm]
    omega
  have hr2_lt_N : 2 * r < N := by omega
  have hq_ge1 : 1 ≤ q := by omega
  have hN_pos : 0 < N := by omega
  -- Find c outside the image of y ↦ y + y^r
  let f : Fin q → Fin q := fun y => K.add y (pow K y r)
  have hf0 : f K.zero = K.zero := by
    dsimp [f]
    rw [zero_pow K (by omega), K.zero_add]
  have hf1 : f K.one = K.zero := by
    dsimp [f]
    rw [one_pow, K.add_self]
  have hnot_surj : ∃ c : Fin q, ∀ y : Fin q, f y ≠ c :=
    not_inj_imp_not_surj_fin ⟨K.zero, K.one, K.zero_ne_one, hf0.trans hf1.symm⟩
  rcases hnot_surj with ⟨c, hc⟩
  have hc_ne_zero : c ≠ K.zero := by
    intro h0
    apply hc K.zero
    rw [hf0, h0]
  -- Define squared weights W(x) and column scales s(x)
  let W : Fin q → Fin q := fun x =>
    K.add c (K.add (pow K x (N - 2)) (pow K x (N - 2 * r)))
  have hW_ne_zero : ∀ x : Fin q, W x ≠ K.zero := by
    intro x
    by_cases hx0 : x = K.zero
    · subst hx0
      dsimp [W]
      rw [zero_pow K (by omega), zero_pow K (by omega), K.add_self, add_zero]
      exact hc_ne_zero
    · dsimp [W]
      let y := pow K x (N - 2)
      have hyr : pow K y r = pow K x (N - 2 * r) := by
        dsimp [y]
        rw [← pow_mul]
        have hexp : (N - 2) * r = (r - 1) * N + (N - 2 * r) := by
          have h1 : 1 ≤ r := by omega
          have h2 : 2 ≤ N := by omega
          have h3 : 2 * r ≤ N := by omega
          have ha : (N - 2) * r = N * r - 2 * r := Nat.mul_sub_right_distrib N 2 r
          have hb : (r - 1) * N = r * N - 1 * N := Nat.mul_sub_right_distrib r 1 N
          have hcomm : N * r = r * N := Nat.mul_comm N r
          have hle : N ≤ r * N := Nat.le_mul_of_pos_left N h1
          have hle2 : 2 * r ≤ r * N := by omega
          omega
        rw [hexp, pow_add, Nat.mul_comm (r - 1) N, pow_mul, pow_q_sub_one_eq_one K hx0,
            one_pow, K.one_mul]
      rw [← hyr]
      intro h0
      exact hc y ((add_eq_zero_iff K).mp h0).symm
  let s : Fin q → Fin q := fun x => pow K (W x) (2 ^ (m - 1))
  have hs_ne_zero : ∀ x : Fin q, s x ≠ K.zero := fun x => pow_ne_zero K (hW_ne_zero x) _
  have hs_sq : ∀ x : Fin q, K.mul (s x) (s x) = W x := by
    intro x
    dsimp [s]
    rw [← pow_two, ← pow_mul]
    have hexp : 2 ^ (m - 1) * 2 = q := by
      have hm1 : (m - 1) + 1 = m := by omega
      change 2 ^ (m - 1) * 2 ^ 1 = 2 ^ m
      rw [← Nat.pow_add, hm1]
    rw [hexp]
    exact pow_q_eq_self K hq_ge1 (W x)
  let affCol : Fin q → Fin 3 → Fin q := fun x rd =>
    K.mul (s x) (match rd with | 0 => K.one | 1 => x | 2 => pow K x r)
  let inf1 : Fin 3 → Fin q := fun rd =>
    K.mul K.one (match rd with | 0 => K.zero | 1 => K.one | 2 => K.zero)
  let inf2 : Fin 3 → Fin q := fun rd =>
    K.mul K.one (match rd with | 0 => K.zero | 1 => K.zero | 2 => K.one)
  let G : Fin (q + 2) → Fin 3 → Fin q := fun j =>
    if h : j.val < q then affCol ⟨j.val, h⟩
    else if j.val = q then inf1 else inf2
  refine ⟨G, ?_, ?_⟩
  · -- Orth K G
    have hdot_W : ∀ (pt qt : Fin q → Fin q),
        sumFin K q (fun x => K.mul (K.mul (s x) (pt x)) (K.mul (s x) (qt x))) =
          sumFin K q (fun x => K.mul (W x) (K.mul (pt x) (qt x))) := by
      intro pt qt
      apply sumFin_congr
      intro x
      letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
      letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
      calc K.mul (K.mul (s x) (pt x)) (K.mul (s x) (qt x))
          = K.mul (K.mul (s x) (s x)) (K.mul (pt x) (qt x)) := by ac_rfl
        _ = K.mul (W x) (K.mul (pt x) (qt x)) := by rw [hs_sq]
    have hmul_sub2 : ∀ (j : Nat), 2 < j → ∀ x : Fin q,
        K.mul (pow K x (N - 2)) (pow K x j) = pow K x (j - 2) := by
      intro j hj x
      by_cases hx0 : x = K.zero
      · subst hx0
        rw [zero_pow K (by omega), zero_pow K (by omega), zero_pow K (by omega), mul_zero]
      · rw [← pow_add]
        have hexp : (N - 2) + j = N + (j - 2) := by omega
        rw [hexp, pow_add, pow_q_sub_one_eq_one K hx0, K.one_mul]
    have hmul_sub2_eq2 : ∀ x : Fin q,
        K.mul (pow K x (N - 2)) (pow K x 2) = if x = K.zero then K.zero else K.one := by
      intro x
      by_cases hx0 : x = K.zero
      · subst hx0
        simp only [ite_true]
        rw [zero_pow K (by omega), zero_pow K (by omega), mul_zero]
      · simp only [hx0, ite_false]
        rw [← pow_add, show (N - 2) + 2 = N by omega, pow_q_sub_one_eq_one K hx0]
    have hmul_sub2r_eq : ∀ x : Fin q,
        K.mul (pow K x (N - 2 * r)) (pow K x (2 * r)) = if x = K.zero then K.zero else K.one := by
      intro x
      by_cases hx0 : x = K.zero
      · subst hx0
        simp only [ite_true]
        rw [zero_pow K (by omega), zero_pow K (by omega), mul_zero]
      · simp only [hx0, ite_false]
        rw [← pow_add, show (N - 2 * r) + 2 * r = N by omega, pow_q_sub_one_eq_one K hx0]
    have hW_expand : ∀ (e : Nat),
        sumFin K q (fun x => K.mul (W x) (pow K x e)) =
          K.add (sumFin K q (fun x => K.mul c (pow K x e)))
            (K.add (sumFin K q (fun x => K.mul (pow K x (N - 2)) (pow K x e)))
              (sumFin K q (fun x => K.mul (pow K x (N - 2 * r)) (pow K x e)))) := by
      intro e
      have hexp : ∀ x : Fin q,
          K.mul (W x) (pow K x e) =
            K.add (K.mul c (pow K x e))
              (K.add (K.mul (pow K x (N - 2)) (pow K x e))
                (K.mul (pow K x (N - 2 * r)) (pow K x e))) := by
        intro x
        dsimp [W]
        rw [right_distrib, right_distrib]
      rw [sumFin_congr K hexp, sumFin_add, sumFin_add]
    have m00 : sumFin K q (fun x => K.mul (W x) (pow K x 0)) = K.zero := by
      rw [hW_expand 0]
      have h1 : sumFin K q (fun x => K.mul c (pow K x 0)) = K.zero := by
        simp only [pow_zero, mul_one]
        exact sumFin_const_even K hq_even c
      have h2 : sumFin K q (fun x => K.mul (pow K x (N - 2)) (pow K x 0)) = K.zero := by
        simp only [pow_zero, mul_one]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      have h3 : sumFin K q (fun x => K.mul (pow K x (N - 2 * r)) (pow K x 0)) = K.zero := by
        simp only [pow_zero, mul_one]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      rw [h1, h2, h3, K.zero_add, K.zero_add]
    have m01 : sumFin K q (fun x => K.mul (W x) (pow K x 1)) = K.zero := by
      rw [hW_expand 1]
      have h1 : sumFin K q (fun x => K.mul c (pow K x 1)) = K.zero := by
        rw [sumFin_mul_left, sumFin_pow_eq_zero K (by omega) (by omega), mul_zero]
      have h2 : sumFin K q (fun x => K.mul (pow K x (N - 2)) (pow K x 1)) = K.zero := by
        rw [sumFin_congr K (fun x => by rw [← pow_add, show (N - 2) + 1 = N - 1 by omega])]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      have h3 : sumFin K q (fun x => K.mul (pow K x (N - 2 * r)) (pow K x 1)) = K.zero := by
        rw [sumFin_congr K (fun x => by rw [← pow_add])]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      rw [h1, h2, h3, K.zero_add, K.zero_add]
    have m02 : sumFin K q (fun x => K.mul (W x) (pow K x r)) = K.zero := by
      rw [hW_expand r]
      have h1 : sumFin K q (fun x => K.mul c (pow K x r)) = K.zero := by
        rw [sumFin_mul_left, sumFin_pow_eq_zero K (by omega) (by omega), mul_zero]
      have h2 : sumFin K q (fun x => K.mul (pow K x (N - 2)) (pow K x r)) = K.zero := by
        rw [sumFin_congr K (hmul_sub2 r (by omega))]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      have h3 : sumFin K q (fun x => K.mul (pow K x (N - 2 * r)) (pow K x r)) = K.zero := by
        rw [sumFin_congr K (fun x => by rw [← pow_add, show (N - 2 * r) + r = N - r by omega])]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      rw [h1, h2, h3, K.zero_add, K.zero_add]
    have m11 : sumFin K q (fun x => K.mul (W x) (pow K x 2)) = K.one := by
      rw [hW_expand 2]
      have h1 : sumFin K q (fun x => K.mul c (pow K x 2)) = K.zero := by
        rw [sumFin_mul_left, sumFin_pow_eq_zero K (by omega) (by omega), mul_zero]
      have h2 : sumFin K q (fun x => K.mul (pow K x (N - 2)) (pow K x 2)) = K.one := by
        rw [sumFin_congr K hmul_sub2_eq2]
        exact sumFin_units_one K hq_even
      have h3 : sumFin K q (fun x => K.mul (pow K x (N - 2 * r)) (pow K x 2)) = K.zero := by
        rw [sumFin_congr K (fun x => by rw [← pow_add])]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      rw [h1, h2, h3, add_zero, K.zero_add]
    have m12 : sumFin K q (fun x => K.mul (W x) (pow K x (r + 1))) = K.zero := by
      rw [hW_expand (r + 1)]
      have h1 : sumFin K q (fun x => K.mul c (pow K x (r + 1))) = K.zero := by
        rw [sumFin_mul_left, sumFin_pow_eq_zero K (by omega) (by omega), mul_zero]
      have h2 : sumFin K q (fun x => K.mul (pow K x (N - 2)) (pow K x (r + 1))) = K.zero := by
        rw [sumFin_congr K (hmul_sub2 (r + 1) (by omega))]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      have h3 : sumFin K q (fun x => K.mul (pow K x (N - 2 * r)) (pow K x (r + 1))) = K.zero := by
        rw [sumFin_congr K (fun x => by rw [← pow_add, show (N - 2 * r) + (r + 1) = N - r + 1 by omega])]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      rw [h1, h2, h3, K.zero_add, K.zero_add]
    have m22 : sumFin K q (fun x => K.mul (W x) (pow K x (2 * r))) = K.one := by
      rw [hW_expand (2 * r)]
      have h1 : sumFin K q (fun x => K.mul c (pow K x (2 * r))) = K.zero := by
        rw [sumFin_mul_left, sumFin_pow_eq_zero K (by omega) (by omega), mul_zero]
      have h2 : sumFin K q (fun x => K.mul (pow K x (N - 2)) (pow K x (2 * r))) = K.zero := by
        rw [sumFin_congr K (hmul_sub2 (2 * r) (by omega))]
        exact sumFin_pow_eq_zero K (by omega) (by omega)
      have h3 : sumFin K q (fun x => K.mul (pow K x (N - 2 * r)) (pow K x (2 * r))) = K.one := by
        rw [sumFin_congr K hmul_sub2r_eq]
        exact sumFin_units_one K hq_even
      rw [h1, h2, h3, K.zero_add, K.zero_add]
    intro r1 r2
    rw [dot_code_split]
    rcases r1 with ⟨r1, hr1⟩
    rcases r2 with ⟨r2, hr2⟩
    match r1, r2 with
    | 0, 0 =>
      simp only [affCol, inf1, inf2, K.one_mul, zero_mul, add_zero]
      rw [hdot_W (fun _ => K.one) (fun _ => K.one)]
      simpa [pow_zero, mul_one] using m00
    | 0, 1 =>
      simp only [affCol, inf1, inf2, K.one_mul, mul_zero, zero_mul, add_zero]
      rw [hdot_W (fun _ => K.one) (fun x => x)]
      simpa [K.one_mul, pow_one] using m01
    | 1, 0 =>
      simp only [affCol, inf1, inf2, K.one_mul, mul_zero, add_zero]
      rw [hdot_W (fun x => x) (fun _ => K.one)]
      simpa [mul_one, pow_one] using m01
    | 0, 2 =>
      simp only [affCol, inf1, inf2, K.one_mul, mul_zero, zero_mul, add_zero]
      rw [hdot_W (fun _ => K.one) (fun x => pow K x r)]
      simpa [K.one_mul] using m02
    | 2, 0 =>
      simp only [affCol, inf1, inf2, K.one_mul, mul_zero, add_zero]
      rw [hdot_W (fun x => pow K x r) (fun _ => K.one)]
      simpa [mul_one] using m02
    | 1, 1 =>
      simp only [affCol, inf1, inf2, K.one_mul, mul_zero, add_zero]
      rw [hdot_W (fun x => x) (fun x => x)]
      have hm2 : sumFin K q (fun x => K.mul (W x) (K.mul x x)) = K.one := by
        simpa [pow_two] using m11
      rw [hm2, K.add_self]
    | 1, 2 =>
      simp only [affCol, inf1, inf2, K.one_mul, zero_mul, add_zero]
      rw [hdot_W (fun x => x) (fun x => pow K x r)]
      have hpow : ∀ x : Fin q, K.mul x (pow K x r) = pow K x (r + 1) := fun x =>
        (pow_succ K x r).symm
      simpa [hpow] using m12
    | 2, 1 =>
      simp only [affCol, inf1, inf2, K.one_mul, zero_mul, add_zero]
      rw [hdot_W (fun x => pow K x r) (fun x => x)]
      have hpow : ∀ x : Fin q, K.mul (pow K x r) x = pow K x (r + 1) := fun x => by
        rw [K.mul_comm]; exact (pow_succ K x r).symm
      simpa [hpow] using m12
    | 2, 2 =>
      simp only [affCol, inf1, inf2, K.one_mul, zero_mul, K.zero_add]
      rw [hdot_W (fun x => pow K x r) (fun x => pow K x r)]
      have hpow : ∀ x : Fin q, K.mul (pow K x r) (pow K x r) = pow K x (2 * r) := fun x => by
        rw [← pow_add, show r + r = 2 * r by omega]
      have hm2r : sumFin K q (fun x => K.mul (W x) (K.mul (pow K x r) (pow K x r))) = K.one := by
        simpa [hpow] using m22
      rw [hm2r, K.add_self]
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  · -- Arc K G
    apply arc_of_affine_and_slopes K id (fun x => pow K x r) s K.one K.one
      hs_ne_zero (K.zero_ne_one.symm) (K.zero_ne_one.symm)
    · intro a b h; exact h
    · intro a b h
      have hsub : K.add (pow K a r) (pow K b r) = K.zero := (add_eq_zero_iff K).mpr h
      rw [← pow_two_pow_add] at hsub
      have h0 := (pow_eq_zero_iff K (by omega : 0 < r)).mp hsub
      exact (add_eq_zero_iff K).mp h0
    · intro a b c hab hac hbc hslope
      have hgcd : Nat.gcd (r - 1) N = 1 := by
        change Nat.gcd (2 ^ i - 1) (2 ^ m - 1) = 1
        rw [nat_gcd_pow2_sub_one, hgcd_im]
      rcases bezout_nat (r - 1) N (by omega) hN_pos with ⟨kx, ly, hbez⟩
      rw [hgcd] at hbez
      have hslope_simp : ∀ z : Fin q, z ≠ a →
          K.mul (K.add (pow K z r) (pow K a r)) (K.inv (K.add z a)) = pow K (K.add z a) (r - 1) := by
        intro z hza
        have hnz : K.add z a ≠ K.zero := fun h => hza ((add_eq_zero_iff K).mp h)
        rw [← pow_two_pow_add]
        have hr1 : r = (r - 1) + 1 := by omega
        have hpow : pow K (K.add z a) r = K.mul (pow K (K.add z a) (r - 1)) (K.add z a) := by
          have hrpow : pow K (K.add z a) r = pow K (K.add z a) ((r - 1) + 1) := by congr 1
          rw [hrpow, pow_add, pow_one]
        rw [hpow, K.mul_assoc, K.mul_inv_cancel _ hnz, mul_one]
      dsimp [id] at hslope
      rw [hslope_simp b hab.symm, hslope_simp c hac.symm] at hslope
      have hba_nz : K.add b a ≠ K.zero := fun h => hab.symm ((add_eq_zero_iff K).mp h)
      have hca_nz : K.add c a ≠ K.zero := fun h => hac.symm ((add_eq_zero_iff K).mp h)
      have hpow_k := congrArg (fun u => pow K u kx) hslope
      rw [← pow_mul, ← pow_mul, hbez] at hpow_k
      have hred : ∀ u : Fin q, u ≠ K.zero → pow K u (N * ly + 1) = u := by
        intro u hu
        rw [pow_add, pow_mul, pow_q_sub_one_eq_one K hu, one_pow, K.one_mul, pow_one]
      rw [hred _ hba_nz, hred _ hca_nz] at hpow_k
      rw [K.add_comm b a, K.add_comm c a] at hpow_k
      exact hbc (add_cancel_left K hpow_k)

end LiuMdsEvenAll.TranslationBranch
