module

public import Init
public import MathsConjectures.Problems.CoonsLiminf.Spec

@[expose] public section

namespace Proof
open Spec

private theorem sum_map_congr {f g : Nat → Nat} {l : List Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem countAux_eq_of_lt_fuel (ℓ k : Nat) (hℓ : 2 ≤ ℓ) :
    ∀ n f g, n < f → n < g → countAux ℓ k f n = countAux ℓ k g n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f g hf hg
    cases n with
    | zero =>
      cases f with
      | zero => omega
      | succ f' =>
        cases g with
        | zero => omega
        | succ g' => rfl
    | succ n =>
      cases f with
      | zero => omega
      | succ f' =>
        cases g with
        | zero => omega
        | succ g' =>
          simp only [countAux]
          apply sum_map_congr
          intro d hd
          by_cases hcond : d ≤ n + 1 ∧ d % ℓ = (n + 1) % ℓ
          · simp [hcond]
            have hdivle : (n + 1 - d) / ℓ ≤ (n + 1) / ℓ :=
              Nat.div_le_div_right (Nat.sub_le (n + 1) d)
            have hdivlt : (n + 1) / ℓ < n + 1 :=
              Nat.div_lt_self (by omega) (by omega)
            have hm : (n + 1 - d) / ℓ < n + 1 :=
              Nat.lt_of_le_of_lt hdivle hdivlt
            exact ih ((n + 1 - d) / ℓ) hm f' g' (by omega) (by omega)
          · simp [hcond]

private theorem bCount_succ (ℓ k : Nat) (hℓ : 2 ≤ ℓ) (n : Nat) :
    bCount ℓ k (n + 1) =
      ((List.range (k + 1)).map fun d =>
        if d ≤ n + 1 ∧ d % ℓ = (n + 1) % ℓ then
          bCount ℓ k ((n + 1 - d) / ℓ)
        else
          0).sum := by
  simp only [bCount, countAux]
  apply sum_map_congr
  intro d hd
  by_cases hcond : d ≤ n + 1 ∧ d % ℓ = (n + 1) % ℓ
  · simp [hcond]
    have hdivle : (n + 1 - d) / ℓ ≤ (n + 1) / ℓ :=
      Nat.div_le_div_right (Nat.sub_le (n + 1) d)
    have hdivlt : (n + 1) / ℓ < n + 1 :=
      Nat.div_lt_self (by omega) (by omega)
    have hm : (n + 1 - d) / ℓ < n + 1 :=
      Nat.lt_of_le_of_lt hdivle hdivlt
    exact countAux_eq_of_lt_fuel ℓ k hℓ ((n + 1 - d) / ℓ) (n + 1)
      ((n + 1 - d) / ℓ + 1) hm (Nat.lt_succ_self _)
  · simp [hcond]

private theorem b8_two_branch_lower (n : Nat) (hn : 4 ≤ n) :
    bCount 4 8 (n / 4) + bCount 4 8 (n / 4 - 1) ≤ bCount 4 8 n := by
  have hrec := bCount_succ 4 8 (by omega) (n - 1)
  rw [show n - 1 + 1 = n by omega] at hrec
  rw [hrec]
  have hm : n % 4 < 4 := Nat.mod_lt n (by omega)
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hq1 : (n - 0) / 4 = n / 4 := by omega
    have hq2 : (n - (0 + 4)) / 4 = n / 4 - 1 := by omega
    simp [List.range_succ, h0, hn]
    rw [hq2]
    omega
  · have hq1 : (n - 1) / 4 = n / 4 := by omega
    have hq2 : (n - (1 + 4)) / 4 = n / 4 - 1 := by omega
    have hn1 : 1 ≤ n := by omega
    have hn5 : 5 ≤ n := by omega
    simp [List.range_succ, h1, hn1, hn5]
    rw [hq1, hq2]
    omega
  · have hq1 : (n - 2) / 4 = n / 4 := by omega
    have hq2 : (n - (2 + 4)) / 4 = n / 4 - 1 := by omega
    have hn2 : 2 ≤ n := by omega
    have hn6 : 6 ≤ n := by omega
    simp [List.range_succ, h2, hn2, hn6]
    rw [hq1, hq2]
    omega
  · have hq1 : (n - 3) / 4 = n / 4 := by omega
    have hq2 : (n - (3 + 4)) / 4 = n / 4 - 1 := by omega
    have hn3 : 3 ≤ n := by omega
    have hn7 : 7 ≤ n := by omega
    simp [List.range_succ, h3, hn3, hn7]
    rw [hq1, hq2]
    omega

private theorem b9_two_branch (n : Nat) (hn : 4 ≤ n) (hr : n % 4 = 2 ∨ n % 4 = 3) :
    bCount 4 9 n = bCount 4 9 (n / 4) + bCount 4 9 (n / 4 - 1) := by
  have hrec := bCount_succ 4 9 (by omega) (n - 1)
  rw [show n - 1 + 1 = n by omega] at hrec
  rw [hrec]
  rcases hr with h2 | h3
  · have hq1 : (n - 2) / 4 = n / 4 := by omega
    have hq2 : (n - (2 + 4)) / 4 = n / 4 - 1 := by omega
    have hn2 : 2 ≤ n := by omega
    have hn6 : 6 ≤ n := by omega
    simp [List.range_succ, h2, hn2, hn6]
    rw [hq1, hq2]
  · have hq1 : (n - 3) / 4 = n / 4 := by omega
    have hq2 : (n - (3 + 4)) / 4 = n / 4 - 1 := by omega
    have hn3 : 3 ≤ n := by omega
    have hn7 : 7 ≤ n := by omega
    simp [List.range_succ, h3, hn3, hn7]
    rw [hq1, hq2]

private theorem b8_two_branch (n : Nat) (hn : 4 ≤ n) (hr : n % 4 = 2 ∨ n % 4 = 3) :
    bCount 4 8 n = bCount 4 8 (n / 4) + bCount 4 8 (n / 4 - 1) := by
  have hrec := bCount_succ 4 8 (by omega) (n - 1)
  rw [show n - 1 + 1 = n by omega] at hrec
  rw [hrec]
  rcases hr with h2 | h3
  · have hq1 : (n - 2) / 4 = n / 4 := by omega
    have hq2 : (n - (2 + 4)) / 4 = n / 4 - 1 := by omega
    have hn2 : 2 ≤ n := by omega
    have hn6 : 6 ≤ n := by omega
    simp [List.range_succ, h2, hn2, hn6]
    rw [hq1, hq2]
  · have hq1 : (n - 3) / 4 = n / 4 := by omega
    have hq2 : (n - (3 + 4)) / 4 = n / 4 - 1 := by omega
    have hn3 : 3 ≤ n := by omega
    have hn7 : 7 ≤ n := by omega
    simp [List.range_succ, h3, hn3, hn7]
    rw [hq1, hq2]

private theorem b8_positive : ∀ n : Nat, 0 < bCount 4 8 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have hrec := bCount_succ 4 8 (by omega) n
      rw [hrec]
      have hm : (n + 1) % 4 < 4 := Nat.mod_lt (n + 1) (by omega)
      have hcases : (n + 1) % 4 = 0 ∨ (n + 1) % 4 = 1 ∨
          (n + 1) % 4 = 2 ∨ (n + 1) % 4 = 3 := by omega
      have hqpos : 0 < bCount 4 8 ((n + 1) / 4) := by
        apply ih ((n + 1) / 4)
        exact Nat.div_lt_self (by omega) (by omega)
      rcases hcases with h0 | h1 | h2 | h3
      · have hle : 0 ≤ n + 1 := by omega
        simp [List.range_succ, h0, hle]
        omega
      · have hle : 1 ≤ n + 1 := by omega
        have hqeq : (n + 1) / 4 = n / 4 := by omega
        rw [hqeq] at hqpos
        simp [List.range_succ, h1, hle]
        omega
      · have hle : 2 ≤ n + 1 := by omega
        have hqeq : (n + 1) / 4 = (n - 1) / 4 := by omega
        rw [hqeq] at hqpos
        simp [List.range_succ, h2, hle]
        omega
      · have hle : 3 ≤ n + 1 := by omega
        have hqeq : (n + 1) / 4 = (n - 2) / 4 := by omega
        rw [hqeq] at hqpos
        simp [List.range_succ, h3, hle]
        omega

private theorem b9_pow4_pred_pair :
    ∀ t : Nat, 1 ≤ t →
      bCount 4 9 (4 ^ t - 1) = 2 ^ (t - 1) ∧
      bCount 4 9 (4 ^ t - 2) = 2 ^ (t - 1) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht
    cases t with
    | zero =>
      constructor <;> decide
    | succ s =>
      have ihp := ih (by omega)
      obtain ⟨ihA, ihB⟩ := ihp
      let x := 4 ^ (s + 1)
      have hx4 : 4 ≤ x := by
        dsimp only [x]
        simpa using Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ s + 1)
      have hpow : 4 ^ (s + 2) = 4 * x := by
        dsimp only [x]
        rw [show s + 2 = (s + 1) + 1 by omega, Nat.pow_succ]
        exact Nat.mul_comm _ _
      have hrecA : bCount 4 9 (4 * x - 1) =
          bCount 4 9 (x - 1) + bCount 4 9 (x - 2) := by
        have hr : (4 * x - 1) % 4 = 3 := by omega
        have hbig : 4 ≤ 4 * x - 1 := by omega
        have hrec := b9_two_branch (4 * x - 1) hbig (Or.inr hr)
        have hdiv : (4 * x - 1) / 4 = x - 1 := by omega
        have hdiv2 : (4 * x - 1) / 4 - 1 = x - 2 := by omega
        rw [hdiv2, hdiv] at hrec
        exact hrec
      have hrecB : bCount 4 9 (4 * x - 2) =
          bCount 4 9 (x - 1) + bCount 4 9 (x - 2) := by
        have hr : (4 * x - 2) % 4 = 2 := by omega
        have hbig : 4 ≤ 4 * x - 2 := by omega
        have hrec := b9_two_branch (4 * x - 2) hbig (Or.inl hr)
        have hdiv : (4 * x - 2) / 4 = x - 1 := by omega
        have hdiv2 : (4 * x - 2) / 4 - 1 = x - 2 := by omega
        rw [hdiv2, hdiv] at hrec
        exact hrec
      have ihAx : bCount 4 9 (x - 1) = 2 ^ s := by
        simpa [x] using ihA
      have ihBx : bCount 4 9 (x - 2) = 2 ^ s := by
        simpa [x] using ihB
      rw [hpow]
      constructor
      · calc bCount 4 9 (4 * x - 1)
          = bCount 4 9 (x - 1) + bCount 4 9 (x - 2) := hrecA
        _ = 2 ^ s + 2 ^ s := by rw [ihAx, ihBx]
        _ = 2 ^ (s + 1) := by
          rw [Nat.pow_succ]
          omega
      · calc bCount 4 9 (4 * x - 2)
          = bCount 4 9 (x - 1) + bCount 4 9 (x - 2) := hrecB
        _ = 2 ^ s + 2 ^ s := by rw [ihAx, ihBx]
        _ = 2 ^ (s + 1) := by
          rw [Nat.pow_succ]
          omega

private theorem b8_pow4_pred_pair :
    ∀ t : Nat, 1 ≤ t →
      bCount 4 8 (4 ^ t - 1) = 2 ^ (t - 1) ∧
      bCount 4 8 (4 ^ t - 2) = 2 ^ (t - 1) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht
    cases t with
    | zero =>
      constructor <;> decide
    | succ s =>
      have ihp := ih (by omega)
      obtain ⟨ihA, ihB⟩ := ihp
      let x := 4 ^ (s + 1)
      have hx4 : 4 ≤ x := by
        dsimp only [x]
        simpa using Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ s + 1)
      have hpow : 4 ^ (s + 2) = 4 * x := by
        dsimp only [x]
        rw [show s + 2 = (s + 1) + 1 by omega, Nat.pow_succ]
        exact Nat.mul_comm _ _
      have hrecA : bCount 4 8 (4 * x - 1) =
          bCount 4 8 (x - 1) + bCount 4 8 (x - 2) := by
        have hr : (4 * x - 1) % 4 = 3 := by omega
        have hbig : 4 ≤ 4 * x - 1 := by omega
        have hrec := b8_two_branch (4 * x - 1) hbig (Or.inr hr)
        have hdiv : (4 * x - 1) / 4 = x - 1 := by omega
        have hdiv2 : (4 * x - 1) / 4 - 1 = x - 2 := by omega
        rw [hdiv2, hdiv] at hrec
        exact hrec
      have hrecB : bCount 4 8 (4 * x - 2) =
          bCount 4 8 (x - 1) + bCount 4 8 (x - 2) := by
        have hr : (4 * x - 2) % 4 = 2 := by omega
        have hbig : 4 ≤ 4 * x - 2 := by omega
        have hrec := b8_two_branch (4 * x - 2) hbig (Or.inl hr)
        have hdiv : (4 * x - 2) / 4 = x - 1 := by omega
        have hdiv2 : (4 * x - 2) / 4 - 1 = x - 2 := by omega
        rw [hdiv2, hdiv] at hrec
        exact hrec
      have ihAx : bCount 4 8 (x - 1) = 2 ^ s := by
        simpa [x] using ihA
      have ihBx : bCount 4 8 (x - 2) = 2 ^ s := by
        simpa [x] using ihB
      rw [hpow]
      constructor
      · calc bCount 4 8 (4 * x - 1)
          = bCount 4 8 (x - 1) + bCount 4 8 (x - 2) := hrecA
        _ = 2 ^ s + 2 ^ s := by rw [ihAx, ihBx]
        _ = 2 ^ (s + 1) := by
          rw [Nat.pow_succ]
          omega
      · calc bCount 4 8 (4 * x - 2)
          = bCount 4 8 (x - 1) + bCount 4 8 (x - 2) := hrecB
        _ = 2 ^ s + 2 ^ s := by rw [ihAx, ihBx]
        _ = 2 ^ (s + 1) := by
          rw [Nat.pow_succ]
          omega


private theorem b8_uniform_lower :
    ∀ t n : Nat, 1 ≤ t → 4 ^ t ≤ n → n < 4 ^ (t + 1) →
      2 ^ (t - 1) ≤ bCount 4 8 n := by
  intro t
  induction t with
  | zero => intro n ht _ _; omega
  | succ t ih =>
    intro n ht hlo hhi
    cases t with
    | zero =>
      exact Nat.succ_le_of_lt (b8_positive n)
    | succ s =>
      let x := 4 ^ (s + 1)
      have hx4 : 4 ≤ x := by
        dsimp only [x]
        simpa using Nat.pow_le_pow_right (by omega : 0 < 4) (by omega : 1 ≤ s + 1)
      have hxpos : 0 < x := by omega
      have hpow : 4 ^ (s + 2) = 4 * x := by
        dsimp only [x]
        rw [show s + 2 = (s + 1) + 1 by omega, Nat.pow_succ]
        exact Nat.mul_comm _ _
      have hpowNext : 4 ^ ((s + 2) + 1) = 16 * x := by
        calc 4 ^ ((s + 2) + 1) = 4 ^ (s + 2) * 4 := Nat.pow_succ _ _
        _ = (4 * x) * 4 := by rw [hpow]
        _ = 16 * x := by omega
      have hlo' : 4 * x ≤ n := by
        rw [← hpow]
        exact hlo
      have hhi' : n < 16 * x := by
        rw [← hpowNext]
        exact hhi
      have hn4 : 4 ≤ n := by omega
      have hrec := b8_two_branch_lower n hn4
      have hqlo : x ≤ n / 4 := by omega
      have hqhi : n / 4 < 4 * x := by omega
      have hqhi_power : n / 4 < 4 ^ (s + 1 + 1) := by
        rw [show s + 1 + 1 = s + 2 by omega, hpow]
        exact hqhi
      have hqmain : 2 ^ s ≤ bCount 4 8 (n / 4) := by
        exact ih (n / 4) (by omega) hqlo hqhi_power
      have hqminus : 2 ^ s ≤ bCount 4 8 (n / 4 - 1) := by
        by_cases hqeq : n / 4 = x
        · rw [hqeq]
          have hx := (b8_pow4_pred_pair (s + 1) (by omega)).1
          have hx' : bCount 4 8 (x - 1) = 2 ^ s := by
            simpa [x] using hx
          omega
        · have hq1lo : x ≤ n / 4 - 1 := by omega
          have hq1hi : n / 4 - 1 < 4 * x := by omega
          have hq1hi_power : n / 4 - 1 < 4 ^ (s + 1 + 1) := by
            rw [show s + 1 + 1 = s + 2 by omega, hpow]
            exact hq1hi
          exact ih (n / 4 - 1) (by omega) hq1lo hq1hi_power
      have hsum : 2 ^ s + 2 ^ s ≤ bCount 4 8 n :=
        Nat.le_trans (Nat.add_le_add hqmain hqminus) hrec
      change 2 ^ (s + 1) ≤ bCount 4 8 n
      have htwo : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by
        rw [Nat.pow_succ]
        omega
      rw [htwo]
      exact hsum


private theorem pow4_eq_pow2_square (t : Nat) : 4 ^ t = (2 ^ t) ^ 2 := by
  rw [show 4 = 2 * 2 by rfl, Nat.mul_pow, ← Nat.pow_two]

private theorem pow4_succ_eq_sixteen (t : Nat) (ht : 1 ≤ t) :
    4 ^ (t + 1) = 16 * (2 ^ (t - 1)) ^ 2 := by
  have h4 : 4 ^ t = (2 ^ t) ^ 2 := pow4_eq_pow2_square t
  have h2t : 2 ^ t = 2 ^ (t - 1) * 2 := by
    calc 2 ^ t = 2 ^ ((t - 1) + 1) :=
      congrArg (fun e => 2 ^ e) (show t = (t - 1) + 1 by omega)
    _ = 2 ^ (t - 1) * 2 := Nat.pow_succ _ _
  rw [Nat.pow_succ, h4, h2t, Nat.mul_pow]
  omega

private theorem pow2_le_pow4_pred (t : Nat) (ht : 1 ≤ t) :
    2 ^ (2 * t - 1) ≤ 4 ^ t - 1 := by
  have h4 : 4 ^ t = 2 ^ (2 * t) := by
    rw [show 4 = 2 ^ 2 by rfl, ← Nat.pow_mul]
  have hdouble : 2 ^ (2 * t) = 2 ^ (2 * t - 1) * 2 := by
    calc 2 ^ (2 * t) = 2 ^ ((2 * t - 1) + 1) :=
      congrArg (fun e => 2 ^ e) (show 2 * t = (2 * t - 1) + 1 by omega)
    _ = 2 ^ (2 * t - 1) * 2 := Nat.pow_succ _ _
  have hy : 1 ≤ 2 ^ (2 * t - 1) := Nat.one_le_pow _ _ (by omega)
  rw [h4, hdouble]
  omega

private theorem exists_pow4_interval :
    ∀ n : Nat, 4 ≤ n → ∃ t : Nat, 1 ≤ t ∧ 4 ^ t ≤ n ∧ n < 4 ^ (t + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsmall : n < 16
    · refine ⟨1, by omega, by omega, ?_⟩
      omega
    · have hn16 : 16 ≤ n := by omega
      let q := n / 4
      have hq4 : 4 ≤ q := by omega
      have hqlt : q < n := by
        dsimp only [q]
        exact Nat.div_lt_self (by omega) (by omega)
      obtain ⟨t, ht, hlo, hhi⟩ := ih q hqlt hq4
      refine ⟨t + 1, by omega, ?_, ?_⟩
      · have hpow : 4 ^ (t + 1) = 4 * 4 ^ t := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have hmul : 4 * 4 ^ t ≤ 4 * q := Nat.mul_le_mul_left 4 hlo
        have hqmul : 4 * q ≤ n := by omega
        exact Nat.le_trans hmul hqmul
      · have hpow : 4 ^ ((t + 1) + 1) = 4 * 4 ^ (t + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have hq1 : q + 1 ≤ 4 ^ (t + 1) := Nat.succ_le_of_lt hhi
        have hnlt : n < 4 * (q + 1) := by omega
        exact Nat.lt_of_lt_of_le hnlt (Nat.mul_le_mul_left 4 hq1)

private theorem b8_sixteen_square_lower (t n : Nat) (ht : 1 ≤ t)
    (hlo : 4 ^ t ≤ n) (hhi : n < 4 ^ (t + 1)) :
    n ≤ 16 * (bCount 4 8 n) ^ 2 := by
  have huniform := b8_uniform_lower t n ht hlo hhi
  have hsqmon : (2 ^ (t - 1)) ^ 2 ≤ (bCount 4 8 n) ^ 2 :=
    Nat.pow_le_pow_left huniform 2
  have hpow : 4 ^ (t + 1) = 16 * (2 ^ (t - 1)) ^ 2 :=
    pow4_succ_eq_sixteen t ht
  have hnlt : n < 16 * (2 ^ (t - 1)) ^ 2 := by
    rw [← hpow]
    exact hhi
  have hscale : 16 * (2 ^ (t - 1)) ^ 2 ≤ 16 * (bCount 4 8 n) ^ 2 :=
    Nat.mul_le_mul_left 16 hsqmon
  exact Nat.le_trans (Nat.le_of_lt hnlt) hscale


private theorem separator_half_le {c d : Nat}
    (hev : ∃ N : Nat, ∀ n : Nat, N ≤ n →
      n ^ c ≤ (bCount 4 9 n) ^ d) :
    2 * c ≤ d := by
  obtain ⟨N, hN⟩ := hev
  let t := N + 2
  let n := 4 ^ t - 1
  have ht1 : 1 ≤ t := by omega
  have htgt : 1 < t := by omega
  have hnN : N ≤ n := by
    dsimp only [n, t]
    have h1 : N < 4 ^ N := Nat.lt_pow_self (by omega : 1 < 4)
    have hle : 4 ^ N ≤ 4 ^ (N + 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 4) (by omega)
    have h2 : N + 1 ≤ 4 ^ (N + 2) :=
      Nat.succ_le_of_lt (Nat.lt_of_lt_of_le h1 hle)
    omega
  have hlow := hN n hnN
  have hcount : bCount 4 9 n = 2 ^ (t - 1) := by
    dsimp only [n]
    exact (b9_pow4_pred_pair t ht1).1
  rw [hcount] at hlow
  have hbase : 2 ^ (2 * t - 1) ≤ n := by
    dsimp only [n]
    exact pow2_le_pow4_pred t ht1
  have hleft : (2 ^ (2 * t - 1)) ^ c ≤ n ^ c :=
    Nat.pow_le_pow_left hbase c
  have hchain : (2 ^ (2 * t - 1)) ^ c ≤ (2 ^ (t - 1)) ^ d :=
    Nat.le_trans hleft hlow
  have hexp : (2 * t - 1) * c ≤ (t - 1) * d := by
    rw [← Nat.pow_mul, ← Nat.pow_mul] at hchain
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hchain
  by_cases hcd : 2 * c ≤ d
  · exact hcd
  · have hd2 : d < 2 * c := by omega
    have hc : 0 < c := by omega
    have hle1 : (t - 1) * d ≤ (t - 1) * (2 * c - 1) :=
      Nat.mul_le_mul_left (t - 1) (by omega)
    have hlt2 : (t - 1) * (2 * c - 1) < (t - 1) * (2 * c) :=
      (Nat.mul_lt_mul_left (by omega : 0 < t - 1)).mpr (by omega)
    have heq3 : (t - 1) * (2 * c) = (2 * t - 2) * c := by
      calc (t - 1) * (2 * c) = ((t - 1) * 2) * c := by rw [← Nat.mul_assoc]
      _ = (2 * (t - 1)) * c := by rw [Nat.mul_comm (t - 1) 2]
      _ = (2 * t - 2) * c := by
        have hlin : 2 * (t - 1) = 2 * t - 2 := by omega
        rw [hlin]
    have hlt4 : (2 * t - 2) * c < (2 * t - 1) * c :=
      (Nat.mul_lt_mul_right hc).mpr (by omega)
    omega


private theorem separator_strict_half {a b c d : Nat}
    (hsep : a * d < c * b) (hcd : 2 * c ≤ d) :
    2 * a < b := by
  have hcpos : 0 < c := by
    by_cases hz : c = 0
    · subst c
      simp at hsep
    · omega
  have hmul : a * (2 * c) ≤ a * d := Nat.mul_le_mul_left a hcd
  have hrew : a * (2 * c) = (2 * a) * c := by
    calc a * (2 * c) = (a * 2) * c := by rw [← Nat.mul_assoc]
    _ = (2 * a) * c := by rw [Nat.mul_comm a 2]
  have hcomm : c * b = b * c := Nat.mul_comm _ _
  have hchain : (2 * a) * c < b * c := by
    rw [← hrew, ← hcomm]
    exact Nat.lt_of_le_of_lt hmul hsep
  exact Nat.lt_of_mul_lt_mul_right hchain

private theorem upper_lower_power_contradiction (n B a b : Nat)
    (hupper : B ^ b ≤ n ^ a)
    (hlower : n ≤ 16 * B ^ 2)
    (hab : 2 * a < b)
    (hnlarge : 16 ^ b < n) : False := by
  have hnpos : 0 < n := by
    have hpos16 : 0 < 16 ^ b := Nat.pow_pos (by omega : 0 < 16)
    omega
  have hlowpow : n ^ b ≤ (16 * B ^ 2) ^ b :=
    Nat.pow_le_pow_left hlower b
  have hfactor : (16 * B ^ 2) ^ b = 16 ^ b * (B ^ 2) ^ b :=
    Nat.mul_pow 16 (B ^ 2) b
  have hbsq : (B ^ 2) ^ b = (B ^ b) ^ 2 := by
    calc (B ^ 2) ^ b = B ^ (2 * b) := (Nat.pow_mul B 2 b).symm
    _ = B ^ (b * 2) := congrArg (fun e => B ^ e) (Nat.mul_comm 2 b)
    _ = (B ^ b) ^ 2 := Nat.pow_mul B b 2
  have hchain1 : n ^ b ≤ 16 ^ b * (B ^ b) ^ 2 := by
    rw [hfactor, hbsq] at hlowpow
    exact hlowpow
  have hupper2 : (B ^ b) ^ 2 ≤ n ^ (2 * a) := by
    have hsq : (B ^ b) ^ 2 ≤ (n ^ a) ^ 2 :=
      Nat.pow_le_pow_left hupper 2
    have hnsq : (n ^ a) ^ 2 = n ^ (2 * a) := by
      calc (n ^ a) ^ 2 = n ^ (a * 2) := (Nat.pow_mul n a 2).symm
      _ = n ^ (2 * a) := congrArg (fun e => n ^ e) (Nat.mul_comm a 2)
    rw [hnsq] at hsq
    exact hsq
  have hcomb : n ^ b ≤ 16 ^ b * n ^ (2 * a) := by
    exact Nat.le_trans hchain1 (Nat.mul_le_mul_left (16 ^ b) hupper2)
  let r := b - 2 * a
  have hrpos : 0 < r := by omega
  have hcomb' : n ^ (2 * a + r) ≤ 16 ^ b * n ^ (2 * a) := by
    have hb : 2 * a + r = b := by omega
    rw [hb]
    exact hcomb
  rw [Nat.pow_add] at hcomb'
  have hcomm : n ^ (2 * a) * n ^ r = n ^ r * n ^ (2 * a) := Nat.mul_comm _ _
  rw [hcomm] at hcomb'
  have hposfac : 0 < n ^ (2 * a) := Nat.pow_pos hnpos
  have hlefinal : n ^ r ≤ 16 ^ b :=
    Nat.le_of_mul_le_mul_right hcomb' hposfac
  have hnr : n ≤ n ^ r := by
    have h := Nat.pow_le_pow_right hnpos (by omega : 1 ≤ r)
    simpa using h
  omega

theorem resolution : ¬ Spec.Statement := by
  intro hstatement
  have hinst := hstatement 4 8 (by omega) (by omega)
  obtain ⟨a, b, c, d, hbpos, hdpos, hsep, hinf, hev⟩ := hinst
  have hcd : 2 * c ≤ d := separator_half_le hev
  have hab : 2 * a < b := separator_strict_half hsep hcd
  obtain ⟨n, hnN, hupper⟩ := hinf (16 ^ b + 4)
  have hnlarge : 16 ^ b < n := by omega
  have hn4 : 4 ≤ n := by
    have hleN : 4 ≤ 16 ^ b + 4 := by
      have hpos16 : 0 < 16 ^ b := Nat.pow_pos (by omega : 0 < 16)
      omega
    exact Nat.le_trans hleN hnN
  obtain ⟨t, ht, hlo, hhi⟩ := exists_pow4_interval n hn4
  have hlower : n ≤ 16 * (bCount 4 8 n) ^ 2 :=
    b8_sixteen_square_lower t n ht hlo hhi
  exact upper_lower_power_contradiction n (bCount 4 8 n) a b hupper hlower hab hnlarge

end Proof
