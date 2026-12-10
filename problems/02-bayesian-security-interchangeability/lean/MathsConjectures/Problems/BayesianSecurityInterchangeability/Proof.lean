module

public import Init
public import MathsConjectures.Problems.BayesianSecurityInterchangeability.Spec

@[expose] public section

namespace Proof
open Spec

local instance (a b : Q) : Decidable (Q.eq a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

local instance (a b : Q) : Decidable (Q.le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

local instance (a b : Q) : Decidable (Q.lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

private abbrev i0 : Fin 3 := ⟨0, by decide +kernel⟩
private abbrev i1 : Fin 3 := ⟨1, by decide +kernel⟩
private abbrev i2 : Fin 3 := ⟨2, by decide +kernel⟩

/-! ### Exact Rational Arithmetic Algebra (`Q.eq`, `Q.le`, `Q.lt`) -/

private theorem q_den_pos_int (a : Q) : (0 : Int) < (a.den : Int) :=
  Int.natCast_pos.mpr a.den_pos

private theorem q_eq_refl (a : Q) : Q.eq a a := rfl

private theorem q_eq_symm {a b : Q} (h : Q.eq a b) : Q.eq b a := h.symm

private theorem q_eq_trans {a b c : Q} (h1 : Q.eq a b) (h2 : Q.eq b c) : Q.eq a c := by
  dsimp only [Q.eq] at *
  have hb : (0 : Int) < (b.den : Int) := q_den_pos_int b
  have m1 : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    rw [h1]
  have m2 : b.num * (c.den : Int) * (a.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [h2]
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m12 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hb) m12

private theorem q_le_of_eq {a b : Q} (h : Q.eq a b) : Q.le a b := by
  dsimp only [Q.le, Q.eq] at *; omega

private theorem q_le_trans {a b c : Q} (h1 : Q.le a b) (h2 : Q.le b c) : Q.le a c := by
  dsimp only [Q.le] at *
  have hb : (0 : Int) < (b.den : Int) := q_den_pos_int b
  have ha : (0 : Int) < (a.den : Int) := q_den_pos_int a
  have hc : (0 : Int) < (c.den : Int) := q_den_pos_int c
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m12 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.le_of_mul_le_mul_right m12 hb

private theorem q_not_le_of_lt {a b : Q} (h : Q.lt a b) : ¬ Q.le b a := by
  dsimp only [Q.lt, Q.le] at *; omega

private theorem q_eq_add_congr {a1 a2 b1 b2 : Q} (h1 : Q.eq a1 a2) (h2 : Q.eq b1 b2) :
    Q.eq (Q.add a1 b1) (Q.add a2 b2) := by
  dsimp only [Q.eq, Q.add] at *
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have p1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [h1]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have p2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [h2]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  omega

private theorem q_eq_mul_congr {a1 a2 b1 b2 : Q} (h1 : Q.eq a1 a2) (h2 : Q.eq b1 b2) :
    Q.eq (Q.mul a1 b1) (Q.mul a2 b2) := by
  dsimp only [Q.eq, Q.mul] at *
  rw [Int.natCast_mul, Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [h1, h2]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

private theorem q_add_zero (a : Q) : Q.eq (Q.add a Q.zero) a := by
  dsimp only [Q.eq, Q.add, Q.zero, Q.ofInt]
  simp only [Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.mul_one, Int.add_zero]

private theorem q_zero_add (a : Q) : Q.eq (Q.add Q.zero a) a := by
  dsimp only [Q.eq, Q.add, Q.zero, Q.ofInt]
  simp only [Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.mul_one, Int.one_mul, Int.zero_add]

private theorem q_add_comm (a b : Q) : Q.eq (Q.add a b) (Q.add b a) := by
  dsimp only [Q.eq, Q.add]
  rw [Int.natCast_mul, Int.natCast_mul]
  have h1 : a.num * (b.den : Int) + b.num * (a.den : Int) =
            b.num * (a.den : Int) + a.num * (b.den : Int) := Int.add_comm _ _
  rw [h1, Int.mul_comm (b.den : Int) (a.den : Int)]

private theorem q_add_assoc (a b c : Q) : Q.eq (Q.add (Q.add a b) c) (Q.add a (Q.add b c)) := by
  dsimp only [Q.eq, Q.add]
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have t2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have t3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  omega

private theorem q_zero_mul (a : Q) : Q.eq (Q.mul Q.zero a) Q.zero := by
  dsimp only [Q.eq, Q.mul, Q.zero, Q.ofInt]
  simp only [Int.zero_mul]

private theorem q_one_mul (a : Q) : Q.eq (Q.mul Q.one a) a := by
  dsimp only [Q.eq, Q.mul, Q.one, Q.ofInt]
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]

private theorem q_mul_assoc (a b c : Q) : Q.eq (Q.mul (Q.mul a b) c) (Q.mul a (Q.mul b c)) := by
  dsimp only [Q.eq, Q.mul]
  simp only [Int.natCast_mul]
  ac_rfl

private theorem q_mul_add (a b c : Q) : Q.eq (Q.mul a (Q.add b c)) (Q.add (Q.mul a b) (Q.mul a c)) := by
  dsimp only [Q.eq, Q.mul, Q.add]
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have t1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  have t2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  omega

private theorem q_le_of_mul_le {w a b : Q} (hw : Q.le Q.zero w) (hab : Q.le a b) :
    Q.le (Q.mul w a) (Q.mul w b) := by
  dsimp only [Q.le, Q.mul, Q.zero, Q.ofInt] at *
  have hw0 : (0 : Int) ≤ w.num := by omega
  have hwd : (0 : Int) ≤ (w.den : Int) := Int.natCast_nonneg w.den
  have h1 : w.num * (a.num * (b.den : Int)) ≤ w.num * (b.num * (a.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hab hw0
  have h2 : w.num * (a.num * (b.den : Int)) * (w.den : Int) ≤
            w.num * (b.num * (a.den : Int)) * (w.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 hwd
  have lhs_eq : w.num * a.num * ((w.den * b.den : Nat) : Int) =
                w.num * (a.num * (b.den : Int)) * (w.den : Int) := by
    rw [Int.natCast_mul]; ac_rfl
  have rhs_eq : w.num * b.num * ((w.den * a.den : Nat) : Int) =
                w.num * (b.num * (a.den : Int)) * (w.den : Int) := by
    rw [Int.natCast_mul]; ac_rfl
  omega

private theorem q_add_le_add {a1 a2 b1 b2 : Q} (h1 : Q.le a1 a2) (h2 : Q.le b1 b2) :
    Q.le (Q.add a1 b1) (Q.add a2 b2) := by
  dsimp only [Q.le, Q.add] at *
  have ha1 : (0 : Int) ≤ (a1.den : Int) := Int.natCast_nonneg _
  have ha2 : (0 : Int) ≤ (a2.den : Int) := Int.natCast_nonneg _
  have hb1 : (0 : Int) ≤ (b1.den : Int) := Int.natCast_nonneg _
  have hb2 : (0 : Int) ≤ (b2.den : Int) := Int.natCast_nonneg _
  have m1 : a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) ≤
            a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hb1 hb2)
  have m2 : b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) ≤
            b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha1 ha2)
  have eL : (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
            a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) +
            b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    have p1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
    have p2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
    omega
  have eR : (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int) =
            a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) +
            b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    have p1 : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
    have p2 : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
    omega
  omega

private theorem q_weighted_sum3_le (q0 q1 q2 u0 u1 u2 M : Q)
    (hq0 : Q.le Q.zero q0) (hq1 : Q.le Q.zero q1) (hq2 : Q.le Q.zero q2)
    (hsum : Q.eq (Q.add (Q.add (Q.add Q.zero q0) q1) q2) Q.one)
    (hu0 : Q.le u0 M) (hu1 : Q.le u1 M) (hu2 : Q.le u2 M) :
    Q.le (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u1)) (Q.mul q2 u2)) M := by
  have step1 :
      Q.le (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u1)) (Q.mul q2 u2))
           (Q.add (Q.add (Q.add Q.zero (Q.mul q0 M)) (Q.mul q1 M)) (Q.mul q2 M)) :=
    q_add_le_add
      (q_add_le_add
        (q_add_le_add (q_le_of_eq rfl) (q_le_of_mul_le hq0 hu0))
        (q_le_of_mul_le hq1 hu1))
      (q_le_of_mul_le hq2 hu2)
  have hmul : ∀ x : Q, Q.eq (Q.mul x M) (Q.mul M x) := by
    intro x; dsimp only [Q.eq, Q.mul]; rw [Int.natCast_mul, Int.natCast_mul]; ac_rfl
  have step2 :
      Q.eq (Q.add (Q.add (Q.add Q.zero (Q.mul q0 M)) (Q.mul q1 M)) (Q.mul q2 M)) M := by
    have e0 := q_eq_add_congr (q_eq_add_congr (q_zero_add (Q.mul q0 M)) (q_eq_refl (Q.mul q1 M))) (q_eq_refl (Q.mul q2 M))
    have e1 := q_eq_add_congr (q_eq_add_congr (hmul q0) (hmul q1)) (hmul q2)
    have e2 := q_eq_add_congr (q_eq_symm (q_mul_add M q0 q1)) (q_eq_refl (Q.mul M q2))
    have e3 := q_eq_symm (q_mul_add M (Q.add q0 q1) q2)
    have hsum' : Q.eq (Q.add (Q.add q0 q1) q2) Q.one :=
      q_eq_trans (q_eq_symm (q_eq_add_congr (q_eq_add_congr (q_zero_add q0) (q_eq_refl q1)) (q_eq_refl q2))) hsum
    have e4 := q_eq_mul_congr (q_eq_refl M) hsum'
    have e5 : Q.eq (Q.mul M Q.one) M := by
      dsimp only [Q.eq, Q.mul, Q.one, Q.ofInt]; simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one]
    exact q_eq_trans e0 (q_eq_trans e1 (q_eq_trans e2 (q_eq_trans e3 (q_eq_trans e4 e5))))
  exact q_le_trans step1 (q_le_of_eq step2)

private theorem q_lt_of_mul_lt {w a b : Q} (hw : Q.lt Q.zero w) (hab : Q.lt a b) :
    Q.lt (Q.mul w a) (Q.mul w b) := by
  dsimp only [Q.lt, Q.mul, Q.zero, Q.ofInt] at *
  have hw0 : (0 : Int) < w.num := by omega
  have hwd : (0 : Int) < (w.den : Int) := q_den_pos_int w
  have h1 : w.num * (a.num * (b.den : Int)) < w.num * (b.num * (a.den : Int)) :=
    Int.mul_lt_mul_of_pos_left hab hw0
  have h2 : w.num * (a.num * (b.den : Int)) * (w.den : Int) <
            w.num * (b.num * (a.den : Int)) * (w.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hwd
  have lhs_eq : w.num * a.num * ((w.den * b.den : Nat) : Int) =
                w.num * (a.num * (b.den : Int)) * (w.den : Int) := by
    rw [Int.natCast_mul]; ac_rfl
  have rhs_eq : w.num * b.num * ((w.den * a.den : Nat) : Int) =
                w.num * (b.num * (a.den : Int)) * (w.den : Int) := by
    rw [Int.natCast_mul]; ac_rfl
  omega

private theorem q_add_lt_of_lt_le {a1 a2 b1 b2 : Q} (h1 : Q.lt a1 a2) (h2 : Q.le b1 b2) :
    Q.lt (Q.add a1 b1) (Q.add a2 b2) := by
  dsimp only [Q.lt, Q.le, Q.add] at *
  have ha1 : (0 : Int) < (a1.den : Int) := q_den_pos_int a1
  have ha2 : (0 : Int) < (a2.den : Int) := q_den_pos_int a2
  have hb1 : (0 : Int) < (b1.den : Int) := q_den_pos_int b1
  have hb2 : (0 : Int) < (b2.den : Int) := q_den_pos_int b2
  have m1 : a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) <
            a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hb1 hb2)
  have m2 : b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) ≤
            b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos ha1 ha2))
  have eL : (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
            a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) +
            b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    have p1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
    have p2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
    omega
  have eR : (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int) =
            a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) +
            b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    have p1 : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
    have p2 : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
    omega
  omega

private theorem q_add_lt_of_le_lt {a1 a2 b1 b2 : Q} (h1 : Q.le a1 a2) (h2 : Q.lt b1 b2) :
    Q.lt (Q.add a1 b1) (Q.add a2 b2) := by
  have h := q_add_lt_of_lt_le h2 h1
  dsimp only [Q.lt] at *
  have e1 : (Q.add a1 b1).num = (Q.add b1 a1).num := by dsimp only [Q.add]; exact Int.add_comm _ _
  have e2 : (Q.add a2 b2).num = (Q.add b2 a2).num := by dsimp only [Q.add]; exact Int.add_comm _ _
  have d1 : (Q.add a1 b1).den = (Q.add b1 a1).den := by dsimp only [Q.add]; exact Nat.mul_comm _ _
  have d2 : (Q.add a2 b2).den = (Q.add b2 a2).den := by dsimp only [Q.add]; exact Nat.mul_comm _ _
  rw [e1, e2, d1, d2]; exact h

private theorem q_lt_of_lt_eq {a b c : Q} (h1 : Q.lt a b) (h2 : Q.eq b c) : Q.lt a c := by
  dsimp only [Q.lt, Q.eq] at *
  have hb : (0 : Int) < (b.den : Int) := q_den_pos_int b
  have hc : (0 : Int) < (c.den : Int) := q_den_pos_int c
  have m1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have m2 : b.num * (c.den : Int) * (a.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [h2]
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m12 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right m12 (Int.le_of_lt hb)

private theorem q_lt_of_eq_lt {a b c : Q} (h1 : Q.eq a b) (h2 : Q.lt b c) : Q.lt a c := by
  dsimp only [Q.lt, Q.eq] at *
  have hb : (0 : Int) < (b.den : Int) := q_den_pos_int b
  have ha : (0 : Int) < (a.den : Int) := q_den_pos_int a
  have m1 : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    rw [h1]
  have m2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by ac_rfl
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  have m12 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by omega
  exact Int.lt_of_mul_lt_mul_right m12 (Int.le_of_lt hb)

/-! ### Explicit 3×3 Strictly Positive Counterexample (`g3x3`) -/

def qFrac (a : Int) (b : Nat) (hb : 0 < b := by omega) : Q := ⟨a, b, hb⟩

/-- Strictly positive 3×3 Bayesian simple security game (`m = 3, n = 3, r = 2`,
uniform priors `π = (1/3, 1/3, 1/3)`, `dU = (0,0,0)`, `dC = (2,2,2)`,
`aU = [[3,4,5],[5,4,4],[3,5,3]]`, `aC = [[0,1,0],[3,2,3],[-2,1,2]]`). -/
def g3x3 : SecurityGame where
  m := 3
  n := 3
  r := 2
  pi := fun _ => qFrac 1 3
  dU := fun _ => Q.ofInt 0
  dC := fun _ => Q.ofInt 2
  aU := fun θ t =>
    match θ.val, t.val with
    | 0, 0 => Q.ofInt 3 | 0, 1 => Q.ofInt 4 | 0, 2 => Q.ofInt 5
    | 1, 0 => Q.ofInt 5 | 1, 1 => Q.ofInt 4 | 1, 2 => Q.ofInt 4
    | 2, 0 => Q.ofInt 3 | 2, 1 => Q.ofInt 5 | 2, 2 => Q.ofInt 3
    | _, _ => Q.ofInt 0
  aC := fun θ t =>
    match θ.val, t.val with
    | 0, 0 => Q.ofInt 0    | 0, 1 => Q.ofInt 1 | 0, 2 => Q.ofInt 0
    | 1, 0 => Q.ofInt 3    | 1, 1 => Q.ofInt 2 | 1, 2 => Q.ofInt 3
    | 2, 0 => Q.ofInt (-2) | 2, 1 => Q.ofInt 1 | 2, 2 => Q.ofInt 2
    | _, _ => Q.ofInt 0

/-- First equilibrium defender coverage `c0 = (11/14, 9/14, 8/14)`. -/
def c0 : Fin g3x3.m → Q
  | ⟨0, _⟩ => qFrac 11 14
  | ⟨1, _⟩ => qFrac 9 14
  | ⟨2, _⟩ => qFrac 8 14

/-- First equilibrium attacker profile `p0 = (e_2, e_0, e_1)`. -/
def p0 : Fin g3x3.n → Fin g3x3.m → Q
  | ⟨0, _⟩, ⟨2, _⟩ => Q.one
  | ⟨1, _⟩, ⟨0, _⟩ => Q.one
  | ⟨2, _⟩, ⟨1, _⟩ => Q.one
  | _, _ => Q.zero

/-- Second equilibrium defender coverage `c3 = (19/39, 32/39, 27/39)`. -/
def c3 : Fin g3x3.m → Q
  | ⟨0, _⟩ => qFrac 19 39
  | ⟨1, _⟩ => qFrac 32 39
  | ⟨2, _⟩ => qFrac 27 39

/-- Second equilibrium attacker profile `p3 = (e_1, e_0, e_2)`. -/
def p3 : Fin g3x3.n → Fin g3x3.m → Q
  | ⟨0, _⟩, ⟨1, _⟩ => Q.one
  | ⟨1, _⟩, ⟨0, _⟩ => Q.one
  | ⟨2, _⟩, ⟨2, _⟩ => Q.one
  | _, _ => Q.zero

/-- Midpoint defender coverage `cMid = (c0 + c3)/2 = (695/1092, 799/1092, 690/1092)`. -/
def cMid : Fin g3x3.m → Q
  | ⟨0, _⟩ => qFrac 695 1092
  | ⟨1, _⟩ => qFrac 799 1092
  | ⟨2, _⟩ => qFrac 690 1092

private def eTarget (k : Fin 3) : Fin g3x3.m → Q :=
  fun t => if t.val = k.val then Q.one else Q.zero

private theorem fin3_all {P : Fin 3 → Prop} (h0 : P i0) (h1 : P i1)
    (h2 : P i2) : ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem eTarget_valid (k : Fin 3) : IsTypeStrategy g3x3 (eTarget k) := by
  revert k
  exact fin3_all
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem g3x3_strictValid : g3x3.StrictValid := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · exact fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · exact fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fin3_all
      (fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem c0_valid : IsDefenderStrategy g3x3 c0 :=
  ⟨fin3_all ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem c3_valid : IsDefenderStrategy g3x3 c3 :=
  ⟨fin3_all ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem p0_valid : IsAttackerStrategy g3x3 p0 :=
  fin3_all
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem p3_valid : IsAttackerStrategy g3x3 p3 :=
  fin3_all
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
    ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

/-- Simplifies a single target's defender term `0 + (2 - 0) * x` to `2 * x`. -/
private theorem q_defTerm (x : Q) :
    Q.eq (Q.add (Q.ofInt 0) (Q.mul (Q.sub (Q.ofInt 2) (Q.ofInt 0)) x)) (Q.mul (Q.ofInt 2) x) := by
  have h1 : Q.eq (Q.sub (Q.ofInt 2) (Q.ofInt 0)) (Q.ofInt 2) := by decide +kernel
  exact q_eq_trans (q_zero_add _) (q_eq_mul_congr h1 (q_eq_refl x))

private theorem q_row_e0 (x0 x1 x2 : Q) :
    Q.eq (Q.add (Q.add (Q.add Q.zero (Q.mul Q.one x0)) (Q.mul Q.zero x1)) (Q.mul Q.zero x2)) x0 := by
  have h1 := q_eq_add_congr (q_eq_add_congr (q_eq_trans (q_zero_add _) (q_one_mul x0)) (q_zero_mul x1)) (q_zero_mul x2)
  exact q_eq_trans h1 (q_eq_trans (q_add_zero _) (q_add_zero x0))

private theorem q_row_e1 (x0 x1 x2 : Q) :
    Q.eq (Q.add (Q.add (Q.add Q.zero (Q.mul Q.zero x0)) (Q.mul Q.one x1)) (Q.mul Q.zero x2)) x1 := by
  have h1 := q_eq_add_congr (q_eq_add_congr (q_eq_trans (q_zero_add _) (q_zero_mul x0)) (q_one_mul x1)) (q_zero_mul x2)
  exact q_eq_trans h1 (q_eq_trans (q_add_zero _) (q_zero_add x1))

private theorem q_row_e2 (x0 x1 x2 : Q) :
    Q.eq (Q.add (Q.add (Q.add Q.zero (Q.mul Q.zero x0)) (Q.mul Q.zero x1)) (Q.mul Q.one x2)) x2 := by
  have h1 := q_eq_add_congr (q_eq_add_congr (q_eq_trans (q_zero_add _) (q_zero_mul x0)) (q_zero_mul x1)) (q_one_mul x2)
  have h2 := q_eq_add_congr (q_add_zero Q.zero) (q_eq_refl x2)
  exact q_eq_trans h1 (q_eq_trans h2 (q_zero_add x2))

private theorem q_third_two_mul (x : Q) :
    Q.eq (Q.mul (qFrac 1 3) (Q.mul (Q.ofInt 2) x)) (Q.mul (qFrac 2 3) x) := by
  have h1 : Q.eq (Q.mul (qFrac 1 3) (Q.ofInt 2)) (qFrac 2 3) := by decide +kernel
  exact q_eq_trans (q_eq_symm (q_mul_assoc _ _ _)) (q_eq_mul_congr h1 (q_eq_refl x))

private theorem q_sum3_perm_201 (a b c : Q) :
    Q.eq (Q.add (Q.add c a) b) (Q.add (Q.add a b) c) := by
  have s1 := q_eq_add_congr (q_add_comm c a) (q_eq_refl b)
  have s2 := q_add_assoc a c b
  have s3 := q_eq_add_congr (q_eq_refl a) (q_add_comm c b)
  have s4 := q_eq_symm (q_add_assoc a b c)
  exact q_eq_trans s1 (q_eq_trans s2 (q_eq_trans s3 s4))

private theorem q_sum3_perm_102 (a b c : Q) :
    Q.eq (Q.add (Q.add b a) c) (Q.add (Q.add a b) c) :=
  q_eq_add_congr (q_add_comm b a) (q_eq_refl c)

/-- Under permutation profile `p0 = (e_2, e_0, e_1)`, every valid defender strategy `c'`
earns the exact constant payoff `4/3`. -/
private theorem defenderUtil_g3x3_p0_const (c' : Fin g3x3.m → Q) (hc' : IsDefenderStrategy g3x3 c') :
    Q.eq (defenderUtil g3x3 c' p0) (qFrac 4 3) := by
  let x0 := c' i0
  let x1 := c' i1
  let x2 := c' i2
  have hsum0 : Q.eq (Q.add (Q.add (Q.add Q.zero x0) x1) x2) (Q.ofInt 2) := hc'.2
  have hsum : Q.eq (Q.add (Q.add x0 x1) x2) (Q.ofInt 2) :=
    q_eq_trans (q_eq_symm (q_eq_add_congr (q_eq_add_congr (q_zero_add x0) (q_eq_refl x1)) (q_eq_refl x2))) hsum0
  have r0 : Q.eq
      (Q.mul (qFrac 1 3) (Q.sumFin (fun t => Q.mul (p0 i0 t)
        (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c' t))))))
      (Q.mul (qFrac 2 3) x2) :=
    q_eq_trans (q_eq_mul_congr (q_eq_refl _) (q_eq_trans (q_row_e2 _ _ _) (q_defTerm x2))) (q_third_two_mul x2)
  have r1 : Q.eq
      (Q.mul (qFrac 1 3) (Q.sumFin (fun t => Q.mul (p0 i1 t)
        (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c' t))))))
      (Q.mul (qFrac 2 3) x0) :=
    q_eq_trans (q_eq_mul_congr (q_eq_refl _) (q_eq_trans (q_row_e0 _ _ _) (q_defTerm x0))) (q_third_two_mul x0)
  have r2 : Q.eq
      (Q.mul (qFrac 1 3) (Q.sumFin (fun t => Q.mul (p0 i2 t)
        (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c' t))))))
      (Q.mul (qFrac 2 3) x1) :=
    q_eq_trans (q_eq_mul_congr (q_eq_refl _) (q_eq_trans (q_row_e1 _ _ _) (q_defTerm x1))) (q_third_two_mul x1)
  have htot : Q.eq (defenderUtil g3x3 c' p0)
      (Q.add (Q.add (Q.mul (qFrac 2 3) x2) (Q.mul (qFrac 2 3) x0)) (Q.mul (qFrac 2 3) x1)) :=
    q_eq_add_congr (q_eq_add_congr (q_eq_trans (q_zero_add _) r0) r1) r2
  have hf1 : Q.eq
      (Q.add (Q.add (Q.mul (qFrac 2 3) x2) (Q.mul (qFrac 2 3) x0)) (Q.mul (qFrac 2 3) x1))
      (Q.mul (qFrac 2 3) (Q.add (Q.add x2 x0) x1)) :=
    q_eq_trans
      (q_eq_add_congr (q_eq_symm (q_mul_add _ x2 x0)) (q_eq_refl _))
      (q_eq_symm (q_mul_add _ (Q.add x2 x0) x1))
  have hf2 : Q.eq (Q.mul (qFrac 2 3) (Q.add (Q.add x2 x0) x1)) (Q.mul (qFrac 2 3) (Q.ofInt 2)) :=
    q_eq_mul_congr (q_eq_refl _) (q_eq_trans (q_sum3_perm_201 x0 x1 x2) hsum)
  have hf3 : Q.eq (Q.mul (qFrac 2 3) (Q.ofInt 2)) (qFrac 4 3) := by decide +kernel
  exact q_eq_trans htot (q_eq_trans hf1 (q_eq_trans hf2 hf3))

/-- Under permutation profile `p3 = (e_1, e_0, e_2)`, every valid defender strategy `c'`
earns the exact constant payoff `4/3`. -/
private theorem defenderUtil_g3x3_p3_const (c' : Fin g3x3.m → Q) (hc' : IsDefenderStrategy g3x3 c') :
    Q.eq (defenderUtil g3x3 c' p3) (qFrac 4 3) := by
  let x0 := c' i0
  let x1 := c' i1
  let x2 := c' i2
  have hsum0 : Q.eq (Q.add (Q.add (Q.add Q.zero x0) x1) x2) (Q.ofInt 2) := hc'.2
  have hsum : Q.eq (Q.add (Q.add x0 x1) x2) (Q.ofInt 2) :=
    q_eq_trans (q_eq_symm (q_eq_add_congr (q_eq_add_congr (q_zero_add x0) (q_eq_refl x1)) (q_eq_refl x2))) hsum0
  have r0 : Q.eq
      (Q.mul (qFrac 1 3) (Q.sumFin (fun t => Q.mul (p3 i0 t)
        (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c' t))))))
      (Q.mul (qFrac 2 3) x1) :=
    q_eq_trans (q_eq_mul_congr (q_eq_refl _) (q_eq_trans (q_row_e1 _ _ _) (q_defTerm x1))) (q_third_two_mul x1)
  have r1 : Q.eq
      (Q.mul (qFrac 1 3) (Q.sumFin (fun t => Q.mul (p3 i1 t)
        (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c' t))))))
      (Q.mul (qFrac 2 3) x0) :=
    q_eq_trans (q_eq_mul_congr (q_eq_refl _) (q_eq_trans (q_row_e0 _ _ _) (q_defTerm x0))) (q_third_two_mul x0)
  have r2 : Q.eq
      (Q.mul (qFrac 1 3) (Q.sumFin (fun t => Q.mul (p3 i2 t)
        (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c' t))))))
      (Q.mul (qFrac 2 3) x2) :=
    q_eq_trans (q_eq_mul_congr (q_eq_refl _) (q_eq_trans (q_row_e2 _ _ _) (q_defTerm x2))) (q_third_two_mul x2)
  have htot : Q.eq (defenderUtil g3x3 c' p3)
      (Q.add (Q.add (Q.mul (qFrac 2 3) x1) (Q.mul (qFrac 2 3) x0)) (Q.mul (qFrac 2 3) x2)) :=
    q_eq_add_congr (q_eq_add_congr (q_eq_trans (q_zero_add _) r0) r1) r2
  have hf1 : Q.eq
      (Q.add (Q.add (Q.mul (qFrac 2 3) x1) (Q.mul (qFrac 2 3) x0)) (Q.mul (qFrac 2 3) x2))
      (Q.mul (qFrac 2 3) (Q.add (Q.add x1 x0) x2)) :=
    q_eq_trans
      (q_eq_add_congr (q_eq_symm (q_mul_add _ x1 x0)) (q_eq_refl _))
      (q_eq_symm (q_mul_add _ (Q.add x1 x0) x2))
  have hf2 : Q.eq (Q.mul (qFrac 2 3) (Q.add (Q.add x1 x0) x2)) (Q.mul (qFrac 2 3) (Q.ofInt 2)) :=
    q_eq_mul_congr (q_eq_refl _) (q_eq_trans (q_sum3_perm_102 x0 x1 x2) hsum)
  have hf3 : Q.eq (Q.mul (qFrac 2 3) (Q.ofInt 2)) (qFrac 4 3) := by decide +kernel
  exact q_eq_trans htot (q_eq_trans hf1 (q_eq_trans hf2 hf3))

private theorem isBNE_c0_p0 : IsBNE g3x3 c0 p0 := by
  refine ⟨c0_valid, p0_valid, ?_, ?_⟩
  · intro c' hc'
    exact q_le_of_eq (q_eq_trans (defenderUtil_g3x3_p0_const c' hc') (q_eq_symm (defenderUtil_g3x3_p0_const c0 c0_valid)))
  · exact fin3_all
      (fun q ⟨hq_nn, hq_sum⟩ =>
        q_weighted_sum3_le (q i0) (q i1) (q i2) _ _ _ _
          (hq_nn i0) (hq_nn i1) (hq_nn i2) hq_sum
          (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fun q ⟨hq_nn, hq_sum⟩ =>
        q_weighted_sum3_le (q i0) (q i1) (q i2) _ _ _ _
          (hq_nn i0) (hq_nn i1) (hq_nn i2) hq_sum
          (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fun q ⟨hq_nn, hq_sum⟩ =>
        q_weighted_sum3_le (q i0) (q i1) (q i2) _ _ _ _
          (hq_nn i0) (hq_nn i1) (hq_nn i2) hq_sum
          (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem isBNE_c3_p3 : IsBNE g3x3 c3 p3 := by
  refine ⟨c3_valid, p3_valid, ?_, ?_⟩
  · intro c' hc'
    exact q_le_of_eq (q_eq_trans (defenderUtil_g3x3_p3_const c' hc') (q_eq_symm (defenderUtil_g3x3_p3_const c3 c3_valid)))
  · exact fin3_all
      (fun q ⟨hq_nn, hq_sum⟩ =>
        q_weighted_sum3_le (q i0) (q i1) (q i2) _ _ _ _
          (hq_nn i0) (hq_nn i1) (hq_nn i2) hq_sum
          (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fun q ⟨hq_nn, hq_sum⟩ =>
        q_weighted_sum3_le (q i0) (q i1) (q i2) _ _ _ _
          (hq_nn i0) (hq_nn i1) (hq_nn i2) hq_sum
          (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (fun q ⟨hq_nn, hq_sum⟩ =>
        q_weighted_sum3_le (q i0) (q i1) (q i2) _ _ _ _
          (hq_nn i0) (hq_nn i1) (hq_nn i2) hq_sum
          (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- `(c0, p3)` is NOT a Bayes–Nash equilibrium: type `0` strictly prefers target `2` (`30/14`)
over `p3 0 = e_1` (`29/14`). -/
theorem not_isBNE_c0_p3 : ¬ IsBNE g3x3 c0 p3 := by
  intro ⟨_, _, _, hbr⟩
  have hdev := hbr i0 (eTarget i2) (eTarget_valid i2)
  exact q_not_le_of_lt (by decide +kernel : Q.lt (attackerMixedUtil g3x3 c0 i0 (p3 i0))
    (attackerMixedUtil g3x3 c0 i0 (eTarget i2))) hdev

/-- Symmetrically, `(c3, p0)` is NOT a Bayes–Nash equilibrium: type `2` strictly prefers target `2`
(`90/39`) over `p0 2 = e_1` (`67/39`). -/
theorem not_isBNE_c3_p0 : ¬ IsBNE g3x3 c3 p0 := by
  intro ⟨_, _, _, hbr⟩
  have hdev := hbr i2 (eTarget i2) (eTarget_valid i2)
  exact q_not_le_of_lt (by decide +kernel : Q.lt (attackerMixedUtil g3x3 c3 i2 (p0 i2))
    (attackerMixedUtil g3x3 c3 i2 (eTarget i2))) hdev

/-! ### Main Disproof of Li–Conitzer–Korzhyk (IJCAI 2016) Theorem 2 -/

theorem resolution : ¬ Spec.Statement := by
  intro hstmt
  have hcross := hstmt g3x3 g3x3_strictValid c0 p0 c3 p3 isBNE_c0_p0 isBNE_c3_p3
  exact not_isBNE_c0_p3 hcross

/-! ### Bonus Structural Theorem: Non-Convexity of the BNE Defender Coverage Set -/

private theorem q_eq_zero_of_strict_best_0 (q0 q1 q2 u0 u1 u2 : Q)
    (_hq0 : Q.le Q.zero q0) (hq1 : Q.le Q.zero q1) (hq2 : Q.le Q.zero q2)
    (hsum : Q.eq (Q.add (Q.add (Q.add Q.zero q0) q1) q2) Q.one)
    (hu1 : Q.lt u1 u0) (hu2 : Q.lt u2 u0)
    (hopt : Q.le u0 (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u1)) (Q.mul q2 u2))) :
    Q.eq q1 Q.zero ∧ Q.eq q2 Q.zero := by
  have hmul : ∀ x : Q, Q.eq (Q.mul x u0) (Q.mul u0 x) := by
    intro x; dsimp only [Q.eq, Q.mul]; rw [Int.natCast_mul, Int.natCast_mul]; ac_rfl
  have s3 : Q.eq (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u0)) (Q.mul q2 u0)) u0 := by
    have e0 := q_eq_add_congr (q_eq_add_congr (q_zero_add (Q.mul q0 u0)) (q_eq_refl (Q.mul q1 u0))) (q_eq_refl (Q.mul q2 u0))
    have e1 := q_eq_add_congr (q_eq_add_congr (hmul q0) (hmul q1)) (hmul q2)
    have e2 := q_eq_add_congr (q_eq_symm (q_mul_add u0 q0 q1)) (q_eq_refl (Q.mul u0 q2))
    have e3 := q_eq_symm (q_mul_add u0 (Q.add q0 q1) q2)
    have hsum' : Q.eq (Q.add (Q.add q0 q1) q2) Q.one :=
      q_eq_trans (q_eq_symm (q_eq_add_congr (q_eq_add_congr (q_zero_add q0) (q_eq_refl q1)) (q_eq_refl q2))) hsum
    have e4 := q_eq_mul_congr (q_eq_refl u0) hsum'
    have e5 : Q.eq (Q.mul u0 Q.one) u0 := by
      dsimp only [Q.eq, Q.mul, Q.one, Q.ofInt]; simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one]
    exact q_eq_trans e0 (q_eq_trans e1 (q_eq_trans e2 (q_eq_trans e3 (q_eq_trans e4 e5))))
  have h1 : Q.eq q1 Q.zero := Classical.byContradiction fun hne => by
    have hq1_pos : Q.lt Q.zero q1 := by
      dsimp only [Q.lt, Q.le, Q.eq, Q.zero, Q.ofInt] at *; omega
    have m1 : Q.lt (Q.mul q1 u1) (Q.mul q1 u0) := q_lt_of_mul_lt hq1_pos hu1
    have m2 : Q.le (Q.mul q2 u2) (Q.mul q2 u0) := q_le_of_mul_le hq2 (by dsimp only [Q.lt, Q.le] at *; omega)
    have s1 : Q.lt (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u1))
                   (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u0)) :=
      q_add_lt_of_le_lt (q_le_of_eq rfl) m1
    have s2 : Q.lt (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u1)) (Q.mul q2 u2))
                   (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u0)) (Q.mul q2 u0)) :=
      q_add_lt_of_lt_le s1 m2
    exact q_not_le_of_lt (q_lt_of_lt_eq s2 s3) hopt
  have h2 : Q.eq q2 Q.zero := Classical.byContradiction fun hne => by
    have hq2_pos : Q.lt Q.zero q2 := by
      dsimp only [Q.lt, Q.le, Q.eq, Q.zero, Q.ofInt] at *; omega
    have m1 : Q.le (Q.mul q1 u1) (Q.mul q1 u0) := q_le_of_mul_le hq1 (by dsimp only [Q.lt, Q.le] at *; omega)
    have m2 : Q.lt (Q.mul q2 u2) (Q.mul q2 u0) := q_lt_of_mul_lt hq2_pos hu2
    have s1 : Q.le (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u1))
                   (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u0)) :=
      q_add_le_add (q_le_of_eq rfl) m1
    have s2 : Q.lt (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u1)) (Q.mul q2 u2))
                   (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u0)) (Q.mul q2 u0)) :=
      q_add_lt_of_le_lt s1 m2
    exact q_not_le_of_lt (q_lt_of_lt_eq s2 s3) hopt
  exact ⟨h1, h2⟩

private theorem q_eq_zero_of_strict_best_2 (q0 q1 q2 u0 u1 u2 : Q)
    (hq0 : Q.le Q.zero q0) (hq1 : Q.le Q.zero q1) (hq2 : Q.le Q.zero q2)
    (hsum : Q.eq (Q.add (Q.add (Q.add Q.zero q0) q1) q2) Q.one)
    (hu0 : Q.lt u0 u2) (hu1 : Q.lt u1 u2)
    (hopt : Q.le u2 (Q.add (Q.add (Q.add Q.zero (Q.mul q0 u0)) (Q.mul q1 u1)) (Q.mul q2 u2))) :
    Q.eq q0 Q.zero ∧ Q.eq q1 Q.zero := by
  have hsum_perm : Q.eq (Q.add (Q.add (Q.add Q.zero q2) q0) q1) Q.one := by
    have e0 := q_eq_add_congr (q_eq_add_congr (q_zero_add q2) (q_eq_refl q0)) (q_eq_refl q1)
    have e1 := q_sum3_perm_201 q0 q1 q2
    have e2 := q_eq_symm (q_eq_add_congr (q_eq_add_congr (q_zero_add q0) (q_eq_refl q1)) (q_eq_refl q2))
    exact q_eq_trans e0 (q_eq_trans e1 (q_eq_trans e2 hsum))
  have hopt_perm : Q.le u2 (Q.add (Q.add (Q.add Q.zero (Q.mul q2 u2)) (Q.mul q0 u0)) (Q.mul q1 u1)) := by
    have e0 := q_eq_add_congr (q_eq_add_congr (q_zero_add (Q.mul q0 u0)) (q_eq_refl (Q.mul q1 u1))) (q_eq_refl (Q.mul q2 u2))
    have e1 := q_eq_symm (q_sum3_perm_201 (Q.mul q0 u0) (Q.mul q1 u1) (Q.mul q2 u2))
    have e2 := q_eq_symm (q_eq_add_congr (q_eq_add_congr (q_zero_add (Q.mul q2 u2)) (q_eq_refl (Q.mul q0 u0))) (q_eq_refl (Q.mul q1 u1)))
    exact q_le_trans hopt (q_le_of_eq (q_eq_trans e0 (q_eq_trans e1 e2)))
  exact q_eq_zero_of_strict_best_0 q2 q0 q1 u2 u0 u1 hq2 hq0 hq1 hsum_perm hu0 hu1 hopt_perm

private theorem q_eq_one_of_sum_zeros_0 {q0 q1 q2 : Q}
    (hsum : Q.eq (Q.add (Q.add (Q.add Q.zero q0) q1) q2) Q.one)
    (h1 : Q.eq q1 Q.zero) (h2 : Q.eq q2 Q.zero) : Q.eq q0 Q.one := by
  have e1 := q_eq_add_congr (q_eq_add_congr (q_zero_add q0) h1) h2
  have e2 := q_eq_trans (q_add_zero _) (q_add_zero q0)
  exact q_eq_trans (q_eq_symm (q_eq_trans e1 e2)) hsum

private theorem q_eq_one_of_sum_zeros_2 {q0 q1 q2 : Q}
    (hsum : Q.eq (Q.add (Q.add (Q.add Q.zero q0) q1) q2) Q.one)
    (h0 : Q.eq q0 Q.zero) (h1 : Q.eq q1 Q.zero) : Q.eq q2 Q.one := by
  have e1 := q_eq_add_congr (q_eq_add_congr (q_zero_add q0) h1) (q_eq_refl q2)
  have e2 := q_eq_add_congr (q_eq_trans (q_eq_add_congr h0 (q_eq_refl Q.zero)) (q_add_zero Q.zero)) (q_eq_refl q2)
  have e3 := q_zero_add q2
  exact q_eq_trans (q_eq_symm (q_eq_trans e1 (q_eq_trans e2 e3))) hsum

def cDevMid : Fin g3x3.m → Q
  | ⟨0, _⟩ => Q.one
  | ⟨1, _⟩ => Q.zero
  | ⟨2, _⟩ => Q.one

private theorem cDevMid_valid : IsDefenderStrategy g3x3 cDevMid :=
  ⟨fin3_all ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- `cMid = (c0 + c3)/2` is the exact componentwise midpoint of two BNE defender strategies,
yet NO attacker profile `p` makes `(cMid, p)` a Bayes–Nash equilibrium: unique attacker best
responses force `(e_2, e_0, e_2)`, leaving target `1` unattacked so the defender strictly
prefers `(1, 0, 1)` (`payoff = 2`) over `cMid` (`payoff = 4150/3276`). -/
theorem bne_coverage_nonconvex :
    (∀ t : Fin g3x3.m, Q.eq (Q.mul (Q.ofInt 2) (cMid t)) (Q.add (c0 t) (c3 t))) ∧
    ¬ ∃ p, IsBNE g3x3 cMid p := by
  refine ⟨fin3_all (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_⟩
  rintro ⟨p, _, hp_valid, hdef_br, hatt_br⟩
  -- Pin attacker 0 to e_2
  have h0_dev := hatt_br i0 (eTarget i2) (eTarget_valid i2)
  have h0_val : Q.eq (attackerTargetUtil g3x3 cMid i0 i2)
      (attackerMixedUtil g3x3 cMid i0 (eTarget i2)) :=
    q_eq_symm (q_row_e2 _ _ _)
  have ⟨hp00, hp01⟩ := q_eq_zero_of_strict_best_2
    (p i0 i0) (p i0 i1) (p i0 i2)
    _ _ _ ((hp_valid i0).1 i0)
    ((hp_valid i0).1 i1) ((hp_valid i0).1 i2)
    (hp_valid i0).2 (by decide +kernel) (by decide +kernel) (q_le_trans (q_le_of_eq h0_val) h0_dev)
  have hp02 := q_eq_one_of_sum_zeros_2 (hp_valid i0).2 hp00 hp01
  -- Pin attacker 1 to e_0
  have h1_dev := hatt_br i1 (eTarget i0) (eTarget_valid i0)
  have h1_val : Q.eq (attackerTargetUtil g3x3 cMid i1 i0)
      (attackerMixedUtil g3x3 cMid i1 (eTarget i0)) :=
    q_eq_symm (q_row_e0 _ _ _)
  have ⟨hp11, hp12⟩ := q_eq_zero_of_strict_best_0
    (p i1 i0) (p i1 i1) (p i1 i2)
    _ _ _ ((hp_valid i1).1 i0)
    ((hp_valid i1).1 i1) ((hp_valid i1).1 i2)
    (hp_valid i1).2 (by decide +kernel) (by decide +kernel) (q_le_trans (q_le_of_eq h1_val) h1_dev)
  have hp10 := q_eq_one_of_sum_zeros_0 (hp_valid i1).2 hp11 hp12
  -- Pin attacker 2 to e_2
  have h2_dev := hatt_br i2 (eTarget i2) (eTarget_valid i2)
  have h2_val : Q.eq (attackerTargetUtil g3x3 cMid i2 i2)
      (attackerMixedUtil g3x3 cMid i2 (eTarget i2)) :=
    q_eq_symm (q_row_e2 _ _ _)
  have ⟨hp20, hp21⟩ := q_eq_zero_of_strict_best_2
    (p i2 i0) (p i2 i1) (p i2 i2)
    _ _ _ ((hp_valid i2).1 i0)
    ((hp_valid i2).1 i1) ((hp_valid i2).1 i2)
    (hp_valid i2).2 (by decide +kernel) (by decide +kernel) (q_le_trans (q_le_of_eq h2_val) h2_dev)
  have hp22 := q_eq_one_of_sum_zeros_2 (hp_valid i2).2 hp20 hp21
  -- Therefore defenderUtil g3x3 c p agrees with defenderUtil g3x3 c pMid for all c
  let pMid : Fin g3x3.n → Fin g3x3.m → Q := fun θ t =>
    match θ.val, t.val with
    | 0, 2 => Q.one
    | 1, 0 => Q.one
    | 2, 2 => Q.one
    | _, _ => Q.zero
  have hcongr : ∀ c : Fin g3x3.m → Q, Q.eq (defenderUtil g3x3 c p) (defenderUtil g3x3 c pMid) := by
    intro c
    have row0 : Q.eq
        (Q.sumFin (fun t => Q.mul (p i0 t) (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c t)))))
        (Q.sumFin (fun t => Q.mul (pMid i0 t) (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c t))))) :=
      q_eq_add_congr (q_eq_add_congr (q_eq_add_congr (q_eq_refl _)
        (q_eq_mul_congr hp00 (q_eq_refl _)))
        (q_eq_mul_congr hp01 (q_eq_refl _)))
        (q_eq_mul_congr hp02 (q_eq_refl _))
    have row1 : Q.eq
        (Q.sumFin (fun t => Q.mul (p i1 t) (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c t)))))
        (Q.sumFin (fun t => Q.mul (pMid i1 t) (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c t))))) :=
      q_eq_add_congr (q_eq_add_congr (q_eq_add_congr (q_eq_refl _)
        (q_eq_mul_congr hp10 (q_eq_refl _)))
        (q_eq_mul_congr hp11 (q_eq_refl _)))
        (q_eq_mul_congr hp12 (q_eq_refl _))
    have row2 : Q.eq
        (Q.sumFin (fun t => Q.mul (p i2 t) (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c t)))))
        (Q.sumFin (fun t => Q.mul (pMid i2 t) (Q.add (g3x3.dU t) (Q.mul (Q.sub (g3x3.dC t) (g3x3.dU t)) (c t))))) :=
      q_eq_add_congr (q_eq_add_congr (q_eq_add_congr (q_eq_refl _)
        (q_eq_mul_congr hp20 (q_eq_refl _)))
        (q_eq_mul_congr hp21 (q_eq_refl _)))
        (q_eq_mul_congr hp22 (q_eq_refl _))
    exact q_eq_add_congr (q_eq_add_congr (q_eq_add_congr (q_eq_refl _)
      (q_eq_mul_congr (q_eq_refl _) row0))
      (q_eq_mul_congr (q_eq_refl _) row1))
      (q_eq_mul_congr (q_eq_refl _) row2)
  have hdev := hdef_br cDevMid cDevMid_valid
  have hlt_mid : Q.lt (defenderUtil g3x3 cMid pMid) (defenderUtil g3x3 cDevMid pMid) := by decide +kernel
  have hlt_p : Q.lt (defenderUtil g3x3 cMid p) (defenderUtil g3x3 cDevMid p) :=
    q_lt_of_eq_lt (hcongr cMid) (q_lt_of_lt_eq hlt_mid (q_eq_symm (hcongr cDevMid)))
  exact q_not_le_of_lt hlt_p hdev

end Proof
