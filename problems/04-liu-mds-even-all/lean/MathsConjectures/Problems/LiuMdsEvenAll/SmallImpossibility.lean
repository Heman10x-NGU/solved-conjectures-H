module

public import Init
public import MathsConjectures.Problems.LiuMdsEvenAll.Spec
public import MathsConjectures.Problems.LiuMdsEvenAll.FieldAlgebra
public import MathsConjectures.Problems.LiuMdsEvenAll.FieldTransport

@[expose] public section

namespace LiuMdsEvenAll.SmallImpossibility
open Spec
open LiuMdsEvenAll.FieldAlgebra
open LiuMdsEvenAll.FieldTransport

section MatrixNormalization
variable {q : Nat} (K : F2Field q)

def dot3 (u v : Fin 3 → Fin q) : Fin q :=
  K.add (K.mul (u 0) (v 0)) (K.add (K.mul (u 1) (v 1)) (K.mul (u 2) (v 2)))

def cross (u v : Fin 3 → Fin q) : Fin 3 → Fin q
  | 0 => K.add (K.mul (u 1) (v 2)) (K.mul (u 2) (v 1))
  | 1 => K.add (K.mul (u 2) (v 0)) (K.mul (u 0) (v 2))
  | 2 => K.add (K.mul (u 0) (v 1)) (K.mul (u 1) (v 0))

def transform (u v w c : Fin 3 → Fin q) : Fin 3 → Fin q
  | 0 => dot3 K u c
  | 1 => dot3 K v c
  | 2 => dot3 K w c

def diagScale (s0 s1 s2 : Fin q) (c : Fin 3 → Fin q) : Fin 3 → Fin q
  | 0 => K.mul s0 (c 0)
  | 1 => K.mul s1 (c 1)
  | 2 => K.mul s2 (c 2)

theorem det3_self12 (a b : Fin 3 → Fin q) : det3 K a a b = K.zero := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [det3, K.left_distrib]
  have h1 : K.add (K.mul (a 0) (K.mul (a 1) (b 2))) (K.mul (a 1) (K.mul (a 0) (b 2))) = K.zero := by
    rw [show K.mul (a 1) (K.mul (a 0) (b 2)) = K.mul (a 0) (K.mul (a 1) (b 2)) by ac_rfl, K.add_self]
  have h2 : K.add (K.mul (a 0) (K.mul (a 2) (b 1))) (K.mul (a 2) (K.mul (a 0) (b 1))) = K.zero := by
    rw [show K.mul (a 2) (K.mul (a 0) (b 1)) = K.mul (a 0) (K.mul (a 2) (b 1)) by ac_rfl, K.add_self]
  have h3 : K.add (K.mul (a 1) (K.mul (a 2) (b 0))) (K.mul (a 2) (K.mul (a 1) (b 0))) = K.zero := by
    rw [show K.mul (a 2) (K.mul (a 1) (b 0)) = K.mul (a 1) (K.mul (a 2) (b 0)) by ac_rfl, K.add_self]
  have hre :
      K.add (K.add (K.mul (a 0) (K.mul (a 1) (b 2))) (K.mul (a 0) (K.mul (a 2) (b 1))))
        (K.add (K.add (K.mul (a 1) (K.mul (a 2) (b 0))) (K.mul (a 1) (K.mul (a 0) (b 2))))
          (K.add (K.mul (a 2) (K.mul (a 0) (b 1))) (K.mul (a 2) (K.mul (a 1) (b 0))))) =
      K.add (K.add (K.mul (a 0) (K.mul (a 1) (b 2))) (K.mul (a 1) (K.mul (a 0) (b 2))))
        (K.add (K.add (K.mul (a 0) (K.mul (a 2) (b 1))) (K.mul (a 2) (K.mul (a 0) (b 1))))
          (K.add (K.mul (a 1) (K.mul (a 2) (b 0))) (K.mul (a 2) (K.mul (a 1) (b 0))))) := by ac_rfl
  rw [hre, h1, h2, h3, K.zero_add, K.zero_add]

theorem det3_self23 (a b : Fin 3 → Fin q) : det3 K a b b = K.zero := by
  rw [det3_cycle, det3_self12]

theorem det3_self13 (a b : Fin 3 → Fin q) : det3 K a b a = K.zero := by
  rw [det3_swap23, det3_self12]

theorem det3_add1 (a1 a2 b c : Fin 3 → Fin q) :
    det3 K (fun r => K.add (a1 r) (a2 r)) b c = K.add (det3 K a1 b c) (det3 K a2 b c) := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  simp only [det3, right_distrib]
  ac_rfl

theorem det3_add2 (a b1 b2 c : Fin 3 → Fin q) :
    det3 K a (fun r => K.add (b1 r) (b2 r)) c = K.add (det3 K a b1 c) (det3 K a b2 c) := by
  rw [det3_swap12, det3_add1, det3_swap12 K a b1 c, det3_swap12 K a b2 c]

theorem det3_add3 (a b c1 c2 : Fin 3 → Fin q) :
    det3 K a b (fun r => K.add (c1 r) (c2 r)) = K.add (det3 K a b c1) (det3 K a b c2) := by
  rw [det3_swap23, det3_add2, det3_swap23 K a b c1, det3_swap23 K a b c2]

theorem det3_scale1 (s : Fin q) (a b c : Fin 3 → Fin q) :
    det3 K (fun r => K.mul s (a r)) b c = K.mul s (det3 K a b c) := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [det3, K.left_distrib]
  ac_rfl

theorem det3_scale2 (s : Fin q) (a b c : Fin 3 → Fin q) :
    det3 K a (fun r => K.mul s (b r)) c = K.mul s (det3 K a b c) := by
  rw [det3_swap12, det3_scale1, det3_swap12]

theorem det3_scale3 (s : Fin q) (a b c : Fin 3 → Fin q) :
    det3 K a b (fun r => K.mul s (c r)) = K.mul s (det3 K a b c) := by
  rw [det3_swap23, det3_scale2, det3_swap23]

theorem det3_transpose (a b c : Fin 3 → Fin q) :
    det3 K a b c = det3 K
      (fun r => match r with | 0 => a 0 | 1 => b 0 | 2 => c 0)
      (fun r => match r with | 0 => a 1 | 1 => b 1 | 2 => c 1)
      (fun r => match r with | 0 => a 2 | 1 => b 2 | 2 => c 2) := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [det3, K.left_distrib]
  ac_rfl

private theorem det3_x_comb (v0 v1 v2 w0 w1 w2 : Fin q) (x y z : Fin 3 → Fin q) :
    det3 K x
      (fun j => K.add (K.mul v0 (x j)) (K.add (K.mul v1 (y j)) (K.mul v2 (z j))))
      (fun j => K.add (K.mul w0 (x j)) (K.add (K.mul w1 (y j)) (K.mul w2 (z j)))) =
    K.mul (K.add (K.mul v1 w2) (K.mul v2 w1)) (det3 K x y z) := by
  rw [det3_add2, det3_scale2, det3_self12, mul_zero, K.zero_add]
  rw [det3_add2, det3_scale2, det3_scale2]
  have h1 : det3 K x y (fun j => K.add (K.mul w0 (x j)) (K.add (K.mul w1 (y j)) (K.mul w2 (z j)))) =
      K.mul w2 (det3 K x y z) := by
    rw [det3_add3, det3_scale3, det3_self13, mul_zero, K.zero_add]
    rw [det3_add3, det3_scale3, det3_self23, mul_zero, K.zero_add]
    rw [det3_scale3]
  have h2 : det3 K x z (fun j => K.add (K.mul w0 (x j)) (K.add (K.mul w1 (y j)) (K.mul w2 (z j)))) =
      K.mul w1 (det3 K x y z) := by
    rw [det3_add3, det3_scale3, det3_self13, mul_zero, K.zero_add]
    rw [det3_add3, det3_scale3, det3_scale3, det3_self23, mul_zero, add_zero, det3_swap23]
  rw [h1, h2, ← K.mul_assoc, ← K.mul_assoc, ← right_distrib]

theorem det3_transform (u v w a b c : Fin 3 → Fin q) :
    det3 K (transform K u v w a) (transform K u v w b) (transform K u v w c) =
      K.mul (det3 K u v w) (det3 K a b c) := by
  let r0 : Fin 3 → Fin q := fun j => match j with | 0 => a 0 | 1 => b 0 | 2 => c 0
  let r1 : Fin 3 → Fin q := fun j => match j with | 0 => a 1 | 1 => b 1 | 2 => c 1
  let r2 : Fin 3 → Fin q := fun j => match j with | 0 => a 2 | 1 => b 2 | 2 => c 2
  have htr : det3 K (transform K u v w a) (transform K u v w b) (transform K u v w c) =
      det3 K
        (fun j => K.add (K.mul (u 0) (r0 j)) (K.add (K.mul (u 1) (r1 j)) (K.mul (u 2) (r2 j))))
        (fun j => K.add (K.mul (v 0) (r0 j)) (K.add (K.mul (v 1) (r1 j)) (K.mul (v 2) (r2 j))))
        (fun j => K.add (K.mul (w 0) (r0 j)) (K.add (K.mul (w 1) (r1 j)) (K.mul (w 2) (r2 j)))) := by
    rw [det3_transpose]
    congr 1 <;> funext j <;> rcases j with ⟨j, hj⟩ <;> match j with
      | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  rw [htr, det3_add1, det3_scale1, det3_add1, det3_scale1, det3_scale1]
  rw [det3_x_comb K (v 0) (v 1) (v 2) (w 0) (w 1) (w 2) r0 r1 r2]
  have hv_re : ∀ (p0 p1 p2 : Fin q) (x y z : Fin 3 → Fin q),
      (fun j => K.add (K.mul p0 (x j)) (K.add (K.mul p1 (y j)) (K.mul p2 (z j)))) =
      (fun j => K.add (K.mul p1 (y j)) (K.add (K.mul p2 (z j)) (K.mul p0 (x j)))) := by
    intro p0 p1 p2 x y z; funext j
    letI : Std.Associative K.add := ⟨K.add_assoc⟩
    letI : Std.Commutative K.add := ⟨K.add_comm⟩
    ac_rfl
  have hv_re2 : ∀ (p0 p1 p2 : Fin q) (x y z : Fin 3 → Fin q),
      (fun j => K.add (K.mul p0 (x j)) (K.add (K.mul p1 (y j)) (K.mul p2 (z j)))) =
      (fun j => K.add (K.mul p2 (z j)) (K.add (K.mul p0 (x j)) (K.mul p1 (y j)))) := by
    intro p0 p1 p2 x y z; funext j
    letI : Std.Associative K.add := ⟨K.add_assoc⟩
    letI : Std.Commutative K.add := ⟨K.add_comm⟩
    ac_rfl
  rw [hv_re (v 0) (v 1) (v 2), hv_re (w 0) (w 1) (w 2)]
  rw [det3_x_comb K (v 1) (v 2) (v 0) (w 1) (w 2) (w 0) r1 r2 r0]
  rw [← hv_re (v 0) (v 1) (v 2), ← hv_re (w 0) (w 1) (w 2)]
  rw [hv_re2 (v 0) (v 1) (v 2), hv_re2 (w 0) (w 1) (w 2)]
  rw [det3_x_comb K (v 2) (v 0) (v 1) (w 2) (w 0) (w 1) r2 r0 r1]
  have hc1 : det3 K r1 r2 r0 = det3 K r0 r1 r2 := (det3_cycle K r0 r1 r2).symm
  have hc2 : det3 K r2 r0 r1 = det3 K r0 r1 r2 := det3_cycle K r2 r0 r1
  have hd : det3 K r0 r1 r2 = det3 K a b c := (det3_transpose K a b c).symm
  rw [hc1, hc2, hd, ← K.mul_assoc, ← K.mul_assoc, ← K.mul_assoc, ← right_distrib, ← right_distrib]
  rfl

theorem dot3_cross_left (u v : Fin 3 → Fin q) :
    dot3 K (cross K u v) u = K.zero := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [dot3, cross, right_distrib]
  have h1 : K.add (K.mul (K.mul (u 1) (v 2)) (u 0)) (K.mul (K.mul (u 0) (v 2)) (u 1)) = K.zero := by
    rw [show K.mul (K.mul (u 0) (v 2)) (u 1) = K.mul (K.mul (u 1) (v 2)) (u 0) by ac_rfl, K.add_self]
  have h2 : K.add (K.mul (K.mul (u 2) (v 1)) (u 0)) (K.mul (K.mul (u 0) (v 1)) (u 2)) = K.zero := by
    rw [show K.mul (K.mul (u 0) (v 1)) (u 2) = K.mul (K.mul (u 2) (v 1)) (u 0) by ac_rfl, K.add_self]
  have h3 : K.add (K.mul (K.mul (u 2) (v 0)) (u 1)) (K.mul (K.mul (u 1) (v 0)) (u 2)) = K.zero := by
    rw [show K.mul (K.mul (u 1) (v 0)) (u 2) = K.mul (K.mul (u 2) (v 0)) (u 1) by ac_rfl, K.add_self]
  have hre :
      K.add (K.add (K.mul (K.mul (u 1) (v 2)) (u 0)) (K.mul (K.mul (u 2) (v 1)) (u 0)))
        (K.add (K.add (K.mul (K.mul (u 2) (v 0)) (u 1)) (K.mul (K.mul (u 0) (v 2)) (u 1)))
          (K.add (K.mul (K.mul (u 0) (v 1)) (u 2)) (K.mul (K.mul (u 1) (v 0)) (u 2)))) =
      K.add (K.add (K.mul (K.mul (u 1) (v 2)) (u 0)) (K.mul (K.mul (u 0) (v 2)) (u 1)))
        (K.add (K.add (K.mul (K.mul (u 2) (v 1)) (u 0)) (K.mul (K.mul (u 0) (v 1)) (u 2)))
          (K.add (K.mul (K.mul (u 2) (v 0)) (u 1)) (K.mul (K.mul (u 1) (v 0)) (u 2)))) := by ac_rfl
  rw [hre, h1, h2, h3, K.zero_add, K.zero_add]

theorem dot3_cross_right (u v : Fin 3 → Fin q) :
    dot3 K (cross K u v) v = K.zero := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [dot3, cross, right_distrib]
  have h1 : K.add (K.mul (K.mul (u 1) (v 2)) (v 0)) (K.mul (K.mul (u 1) (v 0)) (v 2)) = K.zero := by
    rw [show K.mul (K.mul (u 1) (v 0)) (v 2) = K.mul (K.mul (u 1) (v 2)) (v 0) by ac_rfl, K.add_self]
  have h2 : K.add (K.mul (K.mul (u 2) (v 1)) (v 0)) (K.mul (K.mul (u 2) (v 0)) (v 1)) = K.zero := by
    rw [show K.mul (K.mul (u 2) (v 0)) (v 1) = K.mul (K.mul (u 2) (v 1)) (v 0) by ac_rfl, K.add_self]
  have h3 : K.add (K.mul (K.mul (u 0) (v 2)) (v 1)) (K.mul (K.mul (u 0) (v 1)) (v 2)) = K.zero := by
    rw [show K.mul (K.mul (u 0) (v 1)) (v 2) = K.mul (K.mul (u 0) (v 2)) (v 1) by ac_rfl, K.add_self]
  have hre :
      K.add (K.add (K.mul (K.mul (u 1) (v 2)) (v 0)) (K.mul (K.mul (u 2) (v 1)) (v 0)))
        (K.add (K.add (K.mul (K.mul (u 2) (v 0)) (v 1)) (K.mul (K.mul (u 0) (v 2)) (v 1)))
          (K.add (K.mul (K.mul (u 0) (v 1)) (v 2)) (K.mul (K.mul (u 1) (v 0)) (v 2)))) =
      K.add (K.add (K.mul (K.mul (u 1) (v 2)) (v 0)) (K.mul (K.mul (u 1) (v 0)) (v 2)))
        (K.add (K.add (K.mul (K.mul (u 2) (v 1)) (v 0)) (K.mul (K.mul (u 2) (v 0)) (v 1)))
          (K.add (K.mul (K.mul (u 0) (v 2)) (v 1)) (K.mul (K.mul (u 0) (v 1)) (v 2)))) := by ac_rfl
  rw [hre, h1, h2, h3, K.zero_add, K.zero_add]

theorem dot3_cross_cycle (u v w : Fin 3 → Fin q) :
    dot3 K (cross K u v) w = det3 K w u v := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [dot3, cross, det3, K.left_distrib, right_distrib]
  ac_rfl

theorem adj_first (a b c : Fin 3 → Fin q) :
    transform K (cross K b c) (cross K c a) (cross K a b) a =
      fun r => match r with | 0 => det3 K a b c | 1 => K.zero | 2 => K.zero := by
  funext r
  rcases r with ⟨r, hr⟩
  match r with
  | 0 => exact dot3_cross_cycle K b c a
  | 1 => exact dot3_cross_right K c a
  | 2 => exact dot3_cross_left K a b
  | _ + 3 => omega

theorem adj_second (a b c : Fin 3 → Fin q) :
    transform K (cross K b c) (cross K c a) (cross K a b) b =
      fun r => match r with | 0 => K.zero | 1 => det3 K a b c | 2 => K.zero := by
  funext r
  rcases r with ⟨r, hr⟩
  match r with
  | 0 => exact dot3_cross_left K b c
  | 1 =>
    dsimp [transform]
    rw [dot3_cross_cycle, ← det3_cycle]
  | 2 => exact dot3_cross_right K a b
  | _ + 3 => omega

theorem adj_third (a b c : Fin 3 → Fin q) :
    transform K (cross K b c) (cross K c a) (cross K a b) c =
      fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => det3 K a b c := by
  funext r
  rcases r with ⟨r, hr⟩
  match r with
  | 0 => exact dot3_cross_right K b c
  | 1 => exact dot3_cross_left K c a
  | 2 =>
    dsimp [transform]
    rw [dot3_cross_cycle, ← det3_cycle, ← det3_cycle]
  | _ + 3 => omega

theorem orth_transform (u v w : Fin 3 → Fin q) (G : Fin (q + 2) → Fin 3 → Fin q)
    (horth : Orth K G) :
    Orth K (fun j => transform K u v w (G j)) := by
  intro r1 r2
  let row : Fin 3 → Fin 3 → Fin q := fun r => match r with | 0 => u | 1 => v | 2 => w
  have htr : ∀ j r, transform K u v w (G j) r = dot3 K (row r) (G j) := by
    intro j r
    rcases r with ⟨r, hr⟩
    match r with
    | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  dsimp [dot]
  have hterm : ∀ j : Fin (q + 2),
      K.mul (transform K u v w (G j) r1) (transform K u v w (G j) r2) =
      K.add (K.mul (K.mul (row r1 0) (row r2 0)) (K.mul (G j 0) (G j 0)))
        (K.add (K.mul (K.mul (row r1 0) (row r2 1)) (K.mul (G j 0) (G j 1)))
        (K.add (K.mul (K.mul (row r1 0) (row r2 2)) (K.mul (G j 0) (G j 2)))
        (K.add (K.mul (K.mul (row r1 1) (row r2 0)) (K.mul (G j 1) (G j 0)))
        (K.add (K.mul (K.mul (row r1 1) (row r2 1)) (K.mul (G j 1) (G j 1)))
        (K.add (K.mul (K.mul (row r1 1) (row r2 2)) (K.mul (G j 1) (G j 2)))
        (K.add (K.mul (K.mul (row r1 2) (row r2 0)) (K.mul (G j 2) (G j 0)))
        (K.add (K.mul (K.mul (row r1 2) (row r2 1)) (K.mul (G j 2) (G j 1)))
               (K.mul (K.mul (row r1 2) (row r2 2)) (K.mul (G j 2) (G j 2)))))))))) := by
    intro j
    rw [htr j r1, htr j r2]
    letI : Std.Associative K.add := ⟨K.add_assoc⟩
    letI : Std.Commutative K.add := ⟨K.add_comm⟩
    letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
    letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
    simp only [dot3, K.left_distrib, right_distrib]
    ac_rfl
  rw [sumFin_congr K hterm]
  repeat rw [sumFin_add, sumFin_mul_left]
  rw [sumFin_mul_left]
  have h00 := horth 0 0; have h01 := horth 0 1; have h02 := horth 0 2
  have h10 := horth 1 0; have h11 := horth 1 1; have h12 := horth 1 2
  have h20 := horth 2 0; have h21 := horth 2 1; have h22 := horth 2 2
  dsimp [dot] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  simp only [mul_zero, K.zero_add]

theorem det3_diagScale (s0 s1 s2 : Fin q) (a b c : Fin 3 → Fin q) :
    det3 K (diagScale K s0 s1 s2 a) (diagScale K s0 s1 s2 b) (diagScale K s0 s1 s2 c) =
      K.mul (K.mul s0 (K.mul s1 s2)) (det3 K a b c) := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [det3, diagScale, K.left_distrib]
  ac_rfl

theorem orth_diagScale (s0 s1 s2 : Fin q) (G : Fin (q + 2) → Fin 3 → Fin q)
    (horth : Orth K G) :
    Orth K (fun j => diagScale K s0 s1 s2 (G j)) := by
  intro r1 r2
  let s : Fin 3 → Fin q := fun r => match r with | 0 => s0 | 1 => s1 | 2 => s2
  have hds : ∀ j r, diagScale K s0 s1 s2 (G j) r = K.mul (s r) (G j r) := by
    intro j r
    rcases r with ⟨r, hr⟩
    match r with
    | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  dsimp [dot]
  have hterm : ∀ j : Fin (q + 2),
      K.mul (diagScale K s0 s1 s2 (G j) r1) (diagScale K s0 s1 s2 (G j) r2) =
      K.mul (K.mul (s r1) (s r2)) (K.mul (G j r1) (G j r2)) := by
    intro j
    rw [hds j r1, hds j r2]
    letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
    letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
    ac_rfl
  rw [sumFin_congr K hterm, sumFin_mul_left]
  have h := horth r1 r2
  dsimp [dot] at h
  rw [h, mul_zero]

def evalQ (qf : Fin 6 → Fin q) (v : Fin 3 → Fin q) : Fin q :=
  K.add (K.mul (qf 0) (K.mul (v 0) (v 0)))
    (K.add (K.mul (qf 1) (K.mul (v 0) (v 1)))
    (K.add (K.mul (qf 2) (K.mul (v 0) (v 2)))
    (K.add (K.mul (qf 3) (K.mul (v 1) (v 1)))
    (K.add (K.mul (qf 4) (K.mul (v 1) (v 2)))
           (K.mul (qf 5) (K.mul (v 2) (v 2)))))))

theorem evalQ_scale (qf : Fin 6 → Fin q) (l : Fin q) (v : Fin 3 → Fin q) :
    evalQ K qf (fun r => K.mul l (v r)) = K.mul (K.mul l l) (evalQ K qf v) := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [evalQ, K.left_distrib]
  ac_rfl

theorem sumFin_evalQ_eq_zero (G : Fin (q + 2) → Fin 3 → Fin q) (horth : Orth K G)
    (qf : Fin 6 → Fin q) :
    sumFin K (q + 2) (fun j => evalQ K qf (G j)) = K.zero := by
  dsimp [evalQ]
  repeat rw [sumFin_add, sumFin_mul_left]
  rw [sumFin_mul_left]
  have h00 := horth 0 0; have h01 := horth 0 1; have h02 := horth 0 2
  have h11 := horth 1 1; have h12 := horth 1 2; have h22 := horth 2 2
  dsimp [dot] at h00 h01 h02 h11 h12 h22
  rw [h00, h01, h02, h11, h12, h22]
  simp only [mul_zero, K.zero_add]

theorem quad_cert_contradiction (G : Fin (q + 2) → Fin 3 → Fin q) (horth : Orth K G)
    (lam : Fin (q + 2) → Fin q) (P : Fin (q + 2) → Fin 3 → Fin q)
    (hlam : ∀ j, lam j ≠ K.zero)
    (hGP : ∀ j r, G j r = K.mul (lam j) (P j r))
    (qf : Fin 6 → Fin q) (keep : Fin (q + 2))
    (hkeep : evalQ K qf (P keep) ≠ K.zero)
    (hvanish : ∀ j : Fin (q + 2), j ≠ keep → evalQ K qf (P j) = K.zero) :
    False := by
  have hsum0 := sumFin_evalQ_eq_zero K G horth qf
  have hterm : ∀ j : Fin (q + 2),
      evalQ K qf (G j) = if j = keep then evalQ K qf (G keep) else K.zero := by
    intro j
    by_cases hj : j = keep
    · simp [hj]
    · simp only [hj, ite_false]
      have hG : G j = fun r => K.mul (lam j) (P j r) := funext (hGP j)
      rw [hG, evalQ_scale, hvanish j hj, mul_zero]
  rw [sumFin_congr K hterm, sumFin_ite_single] at hsum0
  have hGk : G keep = fun r => K.mul (lam keep) (P keep r) := funext (hGP keep)
  rw [hGk, evalQ_scale] at hsum0
  rcases (mul_eq_zero K).mp hsum0 with hll | hk0
  · rcases (mul_eq_zero K).mp hll with hl | hl <;> exact hlam keep hl
  · exact hkeep hk0

private theorem det3_diag (a b c : Fin q) :
    det3 K (fun r => match r with | 0 => a | 1 => K.zero | 2 => K.zero)
           (fun r => match r with | 0 => K.zero | 1 => b | 2 => K.zero)
           (fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => c) =
      K.mul a (K.mul b c) := by
  simp only [det3, mul_zero, zero_mul, add_zero, K.zero_add]

private theorem det3_axis_yz (v : Fin 3 → Fin q) (d1 d2 : Fin q) :
    det3 K v (fun r => match r with | 0 => K.zero | 1 => d1 | 2 => K.zero)
             (fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => d2) =
      K.mul (v 0) (K.mul d1 d2) := by
  simp only [det3, mul_zero, zero_mul, add_zero, K.zero_add]

private theorem det3_axis_xz (d0 : Fin q) (v : Fin 3 → Fin q) (d2 : Fin q) :
    det3 K (fun r => match r with | 0 => d0 | 1 => K.zero | 2 => K.zero)
           v
           (fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => d2) =
      K.mul d0 (K.mul (v 1) d2) := by
  simp only [det3, mul_zero, zero_mul, add_zero, K.zero_add]

private theorem det3_axis_xy (d0 d1 : Fin q) (v : Fin 3 → Fin q) :
    det3 K (fun r => match r with | 0 => d0 | 1 => K.zero | 2 => K.zero)
           (fun r => match r with | 0 => K.zero | 1 => d1 | 2 => K.zero)
           v =
      K.mul d0 (K.mul d1 (v 2)) := by
  simp only [det3, mul_zero, zero_mul, add_zero, K.zero_add]

theorem normalize_frame (hq : 4 ≤ q) (G : Fin (q + 2) → Fin 3 → Fin q)
    (horth : Orth K G) (harc : Arc K G) :
    ∃ (G2 P : Fin (q + 2) → Fin 3 → Fin q) (lam : Fin (q + 2) → Fin q),
      Orth K G2 ∧ Arc K P ∧ (∀ j, lam j ≠ K.zero) ∧
      (∀ j r, G2 j r = K.mul (lam j) (P j r)) ∧
      (P ⟨0, by omega⟩ = fun r => match r with | 0 => K.one | 1 => K.zero | 2 => K.zero) ∧
      (P ⟨1, by omega⟩ = fun r => match r with | 0 => K.zero | 1 => K.one | 2 => K.zero) ∧
      (P ⟨2, by omega⟩ = fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => K.one) ∧
      (P ⟨3, by omega⟩ = fun _ => K.one) ∧
      (∀ j : Fin (q + 2), 4 ≤ j.val → P j 0 = K.one) := by
  let c0 : Fin (q + 2) := ⟨0, by omega⟩
  let c1 : Fin (q + 2) := ⟨1, by omega⟩
  let c2 : Fin (q + 2) := ⟨2, by omega⟩
  let c3 : Fin (q + 2) := ⟨3, by omega⟩
  have h01 : c0 ≠ c1 := by intro h; have hv := congrArg Fin.val h; dsimp only [c0, c1] at hv; omega
  have h02 : c0 ≠ c2 := by intro h; have hv := congrArg Fin.val h; dsimp only [c0, c2] at hv; omega
  have h12 : c1 ≠ c2 := by intro h; have hv := congrArg Fin.val h; dsimp only [c1, c2] at hv; omega
  have h03 : c0 ≠ c3 := by intro h; have hv := congrArg Fin.val h; dsimp only [c0, c3] at hv; omega
  have h13 : c1 ≠ c3 := by intro h; have hv := congrArg Fin.val h; dsimp only [c1, c3] at hv; omega
  have h23 : c2 ≠ c3 := by intro h; have hv := congrArg Fin.val h; dsimp only [c2, c3] at hv; omega
  let a := G c0; let b := G c1; let c := G c2
  let Δ := det3 K a b c
  have hΔ : Δ ≠ K.zero := harc c0 c1 c2 h01 h02 h12
  let G1 : Fin (q + 2) → Fin 3 → Fin q := fun j =>
    transform K (cross K b c) (cross K c a) (cross K a b) (G j)
  have hG1_orth : Orth K G1 := orth_transform K _ _ _ G horth
  have hG1_0 : G1 c0 = fun r => match r with | 0 => Δ | 1 => K.zero | 2 => K.zero :=
    adj_first K a b c
  have hG1_1 : G1 c1 = fun r => match r with | 0 => K.zero | 1 => Δ | 2 => K.zero :=
    adj_second K a b c
  have hG1_2 : G1 c2 = fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => Δ :=
    adj_third K a b c
  have hadj_det : det3 K (cross K b c) (cross K c a) (cross K a b) ≠ K.zero := by
    have heq : det3 K (G1 c0) (G1 c1) (G1 c2) =
        K.mul (det3 K (cross K b c) (cross K c a) (cross K a b)) Δ :=
      det3_transform K _ _ _ a b c
    have hdiag : det3 K (G1 c0) (G1 c1) (G1 c2) = K.mul Δ (K.mul Δ Δ) := by
      rw [hG1_0, hG1_1, hG1_2, det3_diag]
    have hnz : K.mul Δ (K.mul Δ Δ) ≠ K.zero := by
      intro h0
      rcases (mul_eq_zero K).mp h0 with h | h
      · exact hΔ h
      · rcases (mul_eq_zero K).mp h with h1 | h1 <;> exact hΔ h1
    intro h0
    rw [h0, zero_mul] at heq
    exact hnz (hdiag.symm.trans heq)
  have hG1_arc : Arc K G1 := by
    intro i j k hij hik hjk
    rw [det3_transform]
    intro h0
    rcases (mul_eq_zero K).mp h0 with h1 | h2
    · exact hadj_det h1
    · exact harc i j k hij hik hjk h2
  have hd0 : G1 c3 0 ≠ K.zero := by
    have h := hG1_arc c3 c1 c2 h13.symm h23.symm h12
    rw [hG1_1, hG1_2, det3_axis_yz] at h
    intro hz; apply h; rw [hz, zero_mul]
  have hd1 : G1 c3 1 ≠ K.zero := by
    have h := hG1_arc c0 c3 c2 h03 h02 h23.symm
    rw [hG1_0, hG1_2, det3_axis_xz] at h
    intro hz; apply h; rw [hz, zero_mul, mul_zero]
  have hd2 : G1 c3 2 ≠ K.zero := by
    have h := hG1_arc c0 c1 c3 h01 h03 h13
    rw [hG1_0, hG1_1, det3_axis_xy] at h
    intro hz; apply h; rw [hz, mul_zero, mul_zero]
  let s0 := K.inv (G1 c3 0)
  let s1 := K.inv (G1 c3 1)
  let s2 := K.inv (G1 c3 2)
  have hs0 : s0 ≠ K.zero := inv_ne_zero K hd0
  have hs1 : s1 ≠ K.zero := inv_ne_zero K hd1
  have hs2 : s2 ≠ K.zero := inv_ne_zero K hd2
  let G2 : Fin (q + 2) → Fin 3 → Fin q := fun j => diagScale K s0 s1 s2 (G1 j)
  have hG2_orth : Orth K G2 := orth_diagScale K s0 s1 s2 G1 hG1_orth
  have hG2_arc : Arc K G2 := by
    intro i j k hij hik hjk
    rw [det3_diagScale]
    intro h0
    rcases (mul_eq_zero K).mp h0 with h1 | h2
    · rcases (mul_eq_zero K).mp h1 with ha | hb
      · exact hs0 ha
      · rcases (mul_eq_zero K).mp hb with hc | hd
        · exact hs1 hc
        · exact hs2 hd
    · exact hG1_arc i j k hij hik hjk h2
  have hG2_0 : G2 c0 = fun r => match r with | 0 => K.mul s0 Δ | 1 => K.zero | 2 => K.zero := by
    funext r; rcases r with ⟨r, hr⟩
    match r with
    | 0 => change K.mul s0 (G1 c0 0) = K.mul s0 Δ; rw [hG1_0]
    | 1 => change K.mul s1 (G1 c0 1) = K.zero; rw [hG1_0]; exact mul_zero K s1
    | 2 => change K.mul s2 (G1 c0 2) = K.zero; rw [hG1_0]; exact mul_zero K s2
    | _ + 3 => omega
  have hG2_1 : G2 c1 = fun r => match r with | 0 => K.zero | 1 => K.mul s1 Δ | 2 => K.zero := by
    funext r; rcases r with ⟨r, hr⟩
    match r with
    | 0 => change K.mul s0 (G1 c1 0) = K.zero; rw [hG1_1]; exact mul_zero K s0
    | 1 => change K.mul s1 (G1 c1 1) = K.mul s1 Δ; rw [hG1_1]
    | 2 => change K.mul s2 (G1 c1 2) = K.zero; rw [hG1_1]; exact mul_zero K s2
    | _ + 3 => omega
  have hG2_2 : G2 c2 = fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => K.mul s2 Δ := by
    funext r; rcases r with ⟨r, hr⟩
    match r with
    | 0 => change K.mul s0 (G1 c2 0) = K.zero; rw [hG1_2]; exact mul_zero K s0
    | 1 => change K.mul s1 (G1 c2 1) = K.zero; rw [hG1_2]; exact mul_zero K s1
    | 2 => change K.mul s2 (G1 c2 2) = K.mul s2 Δ; rw [hG1_2]
    | _ + 3 => omega
  have hG2_3 : G2 c3 = fun _ => K.one := by
    funext r; rcases r with ⟨r, hr⟩
    match r with
    | 0 => change K.mul s0 (G1 c3 0) = K.one; exact inv_mul_cancel K hd0
    | 1 => change K.mul s1 (G1 c3 1) = K.one; exact inv_mul_cancel K hd1
    | 2 => change K.mul s2 (G1 c3 2) = K.one; exact inv_mul_cancel K hd2
    | _ + 3 => omega
  have hlam0 : K.mul s0 Δ ≠ K.zero := fun h => by
    rcases (mul_eq_zero K).mp h with h1 | h2
    · exact hs0 h1
    · exact hΔ h2
  have hlam1 : K.mul s1 Δ ≠ K.zero := fun h => by
    rcases (mul_eq_zero K).mp h with h1 | h2
    · exact hs1 h1
    · exact hΔ h2
  have hlam2 : K.mul s2 Δ ≠ K.zero := fun h => by
    rcases (mul_eq_zero K).mp h with h1 | h2
    · exact hs2 h1
    · exact hΔ h2
  have htail_nz : ∀ j : Fin (q + 2), 4 ≤ j.val → G2 j 0 ≠ K.zero := by
    intro j hj hz
    have hj1 : j ≠ c1 := by intro h; have hv := congrArg Fin.val h; dsimp only [c1] at hv; omega
    have hj2 : j ≠ c2 := by intro h; have hv := congrArg Fin.val h; dsimp only [c2] at hv; omega
    have hd := hG2_arc j c1 c2 hj1 hj2 h12
    rw [hG2_1, hG2_2, det3_axis_yz, hz, zero_mul] at hd
    exact hd rfl
  let lam : Fin (q + 2) → Fin q := fun j =>
    match j.val with
    | 0 => K.mul s0 Δ
    | 1 => K.mul s1 Δ
    | 2 => K.mul s2 Δ
    | 3 => K.one
    | _ + 4 => G2 j 0
  have hlam : ∀ j, lam j ≠ K.zero := by
    intro j
    match hjv : j.val with
    | 0 => dsimp only [lam]; rw [hjv]; exact hlam0
    | 1 => dsimp only [lam]; rw [hjv]; exact hlam1
    | 2 => dsimp only [lam]; rw [hjv]; exact hlam2
    | 3 => dsimp only [lam]; rw [hjv]; exact K.zero_ne_one.symm
    | _ + 4 => dsimp only [lam]; rw [hjv]; exact htail_nz j (by omega)
  let P : Fin (q + 2) → Fin 3 → Fin q := fun j r => K.mul (K.inv (lam j)) (G2 j r)
  refine ⟨G2, P, lam, hG2_orth, ?_, hlam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k hij hik hjk
    change det3 K (fun r => K.mul (K.inv (lam i)) (G2 i r))
                  (fun r => K.mul (K.inv (lam j)) (G2 j r))
                  (fun r => K.mul (K.inv (lam k)) (G2 k r)) ≠ K.zero
    rw [det3_scale1, det3_scale2, det3_scale3]
    intro h0
    rcases (mul_eq_zero K).mp h0 with hi | h0'
    · exact inv_ne_zero K (hlam i) hi
    · rcases (mul_eq_zero K).mp h0' with hj | h0''
      · exact inv_ne_zero K (hlam j) hj
      · rcases (mul_eq_zero K).mp h0'' with hk | hd
        · exact inv_ne_zero K (hlam k) hk
        · exact hG2_arc i j k hij hik hjk hd
  · intro j r
    change G2 j r = K.mul (lam j) (K.mul (K.inv (lam j)) (G2 j r))
    rw [← K.mul_assoc, K.mul_inv_cancel _ (hlam j), K.one_mul]
  · funext r
    have hl : lam c0 = K.mul s0 Δ := rfl
    change K.mul (K.inv (lam c0)) (G2 c0 r) = _
    rw [hl, hG2_0]
    rcases r with ⟨r, hr⟩
    match r with
    | 0 => exact inv_mul_cancel K hlam0
    | 1 => exact mul_zero K _
    | 2 => exact mul_zero K _
    | _ + 3 => omega
  · funext r
    have hl : lam c1 = K.mul s1 Δ := rfl
    change K.mul (K.inv (lam c1)) (G2 c1 r) = _
    rw [hl, hG2_1]
    rcases r with ⟨r, hr⟩
    match r with
    | 0 => exact mul_zero K _
    | 1 => exact inv_mul_cancel K hlam1
    | 2 => exact mul_zero K _
    | _ + 3 => omega
  · funext r
    have hl : lam c2 = K.mul s2 Δ := rfl
    change K.mul (K.inv (lam c2)) (G2 c2 r) = _
    rw [hl, hG2_2]
    rcases r with ⟨r, hr⟩
    match r with
    | 0 => exact mul_zero K _
    | 1 => exact mul_zero K _
    | 2 => exact inv_mul_cancel K hlam2
    | _ + 3 => omega
  · funext r
    have hl : lam c3 = K.one := rfl
    change K.mul (K.inv (lam c3)) (G2 c3 r) = K.one
    rw [hl, hG2_3]
    have h11 : K.inv K.one = K.one := by
      have := K.mul_inv_cancel K.one K.zero_ne_one.symm
      rwa [K.one_mul] at this
    rw [h11, K.one_mul]
  · intro j hj
    have hlamj : lam j = G2 j 0 := by
      dsimp only [lam]
      rcases Nat.exists_eq_add_of_le' hj with ⟨k, hk⟩
      rw [hk]
    change K.mul (K.inv (lam j)) (G2 j 0) = K.one
    rw [hlamj]
    exact inv_mul_cancel K (htail_nz j hj)

end MatrixNormalization

section SmallImpossibilityProofs

-- m = 2 (q = 4, mod 0x7 = X^2 + X + 1)
private def Q2 : List Bool := [false, true, true]

private noncomputable def invFn2 : BitVec 2 → BitVec 2
  | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2

private theorem q4_quad_vanishes :
    (List.finRange 4).all (fun u : Fin 4 => (List.finRange 4).all (fun v : Fin 4 =>
      let ub : BitVec 2 := BitVec.ofFin u
      let vb : BitVec 2 := BitVec.ofFin v
      (ub == 0) || (ub == 1) || (vb == 0) || (vb == 1) || (ub == vb) ||
      ((1 : BitVec 2) ^^^ mulBV (BitVec.ofNat 2 3) ub vb == 0))) = true := by
  decide

theorem noCode_4 (K : F2Field (2 ^ 2)) : ¬ HasCode (2 ^ 2) K := by
  intro hhas
  rcases bvFieldOfHom (by decide) K (BitVec.ofNat 2 3) invFn2 Q2
    (by decide) (by decide) (by decide) (by decide) with
    ⟨K2, hz, h1, hadd, hmul, hinv, hiff⟩
  rw [hiff] at hhas
  rcases hhas with ⟨G, horth, harc⟩
  rcases normalize_frame K2 (by decide) G horth harc with
    ⟨G2, P, lam, hG2_orth, hP_arc, hlam, hGP, hP0, hP1, hP2, hP3, hPtail⟩
  let qf : Fin 6 → Fin 4 := fun i => match i with
    | 0 => K2.one | 1 => K2.zero | 2 => K2.zero | 3 => K2.zero | 4 => K2.one | 5 => K2.zero
  have hkeep : evalQ K2 qf (P ⟨0, by decide⟩) ≠ K2.zero := by
    rw [hP0]
    simp only [evalQ, qf, K2.one_mul, zero_mul, add_zero, K2.zero_add]
    exact K2.zero_ne_one.symm
  have hvan : ∀ j : Fin 6, j ≠ ⟨0, by decide⟩ → evalQ K2 qf (P j) = K2.zero := by
    intro j hj0
    by_cases hj4 : j.val < 4
    · rcases j with ⟨j, hj6⟩
      match j with
      | 0 => exact absurd rfl hj0
      | 1 =>
        rw [hP1]
        simp only [evalQ, qf, zero_mul, mul_zero, K2.zero_add]
      | 2 =>
        rw [hP2]
        simp only [evalQ, qf, zero_mul, mul_zero, K2.zero_add]
      | 3 =>
        rw [hP3]
        simp only [evalQ, qf, K2.one_mul, zero_mul, add_zero, K2.zero_add, K2.add_self]
      | _ + 4 => dsimp at hj4; omega
    · have hj4' : 4 ≤ j.val := by omega
      have hp0 := hPtail j hj4'
      have hc0 : (⟨0, by decide⟩ : Fin 6) ≠ j := by intro h; rw [← h] at hj4'; exact absurd hj4' (by decide)
      have hc1 : (⟨1, by decide⟩ : Fin 6) ≠ j := by intro h; rw [← h] at hj4'; exact absurd hj4' (by decide)
      have hc2 : (⟨2, by decide⟩ : Fin 6) ≠ j := by intro h; rw [← h] at hj4'; exact absurd hj4' (by decide)
      have hc3 : (⟨3, by decide⟩ : Fin 6) ≠ j := by intro h; rw [← h] at hj4'; exact absurd hj4' (by decide)
      have h012 : (⟨0, by decide⟩ : Fin 6) ≠ ⟨2, by decide⟩ := by decide
      have h01 : (⟨0, by decide⟩ : Fin 6) ≠ ⟨1, by decide⟩ := by decide
      have h13 : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ := by decide
      have h23 : (⟨2, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ := by decide
      have h03 : (⟨0, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩ := by decide
      have hu0 : P j 1 ≠ K2.zero := by
        have hd := hP_arc ⟨0, by decide⟩ ⟨2, by decide⟩ j h012 hc0 hc2
        rw [hP0, hP2] at hd
        simp only [det3, hp0, K2.one_mul, zero_mul, mul_zero, add_zero, K2.zero_add] at hd
        exact hd
      have hv0 : P j 2 ≠ K2.zero := by
        have hd := hP_arc ⟨0, by decide⟩ ⟨1, by decide⟩ j h01 hc0 hc1
        rw [hP0, hP1] at hd
        simp only [det3, hp0, K2.one_mul, zero_mul, mul_zero, add_zero, K2.zero_add] at hd
        exact hd
      have hu1 : P j 1 ≠ K2.one := by
        have hd := hP_arc ⟨2, by decide⟩ ⟨3, by decide⟩ j h23 hc2 hc3
        rw [hP2, hP3] at hd
        simp only [det3, hp0, K2.one_mul, zero_mul, mul_zero, add_zero, K2.zero_add] at hd
        intro h; apply hd; rw [h, K2.add_self]
      have hv1 : P j 2 ≠ K2.one := by
        have hd := hP_arc ⟨1, by decide⟩ ⟨3, by decide⟩ j h13 hc1 hc3
        rw [hP1, hP3] at hd
        simp only [det3, hp0, K2.one_mul, zero_mul, mul_zero, add_zero, K2.zero_add] at hd
        intro h; apply hd; rw [h, K2.add_self]
      have huv : P j 1 ≠ P j 2 := by
        have hd := hP_arc ⟨0, by decide⟩ ⟨3, by decide⟩ j h03 hc0 hc3
        rw [hP0, hP3] at hd
        simp only [det3, hp0, K2.one_mul, zero_mul, mul_zero, add_zero, K2.zero_add] at hd
        intro h; apply hd; rw [h, K2.add_self]
      have hqall := (List.all_eq_true.mp q4_quad_vanishes) (P j 1) (List.mem_finRange _)
      have hqall2 := (List.all_eq_true.mp hqall) (P j 2) (List.mem_finRange _)
      have hbv : (1 : BitVec 2) ^^^ mulBV (BitVec.ofNat 2 3)
          (BitVec.ofFin (P j 1)) (BitVec.ofFin (P j 2)) = 0 := by
        have hu0b : BitVec.ofFin (P j 1) ≠ 0 := by
          intro h; apply hu0; rw [hz]; exact congrArg BitVec.toFin h
        have hu1b : BitVec.ofFin (P j 1) ≠ 1 := by
          intro h; apply hu1; rw [h1]; exact congrArg BitVec.toFin h
        have hv0b : BitVec.ofFin (P j 2) ≠ 0 := by
          intro h; apply hv0; rw [hz]; exact congrArg BitVec.toFin h
        have hv1b : BitVec.ofFin (P j 2) ≠ 1 := by
          intro h; apply hv1; rw [h1]; exact congrArg BitVec.toFin h
        have huvb : BitVec.ofFin (P j 1) ≠ BitVec.ofFin (P j 2) := by
          intro h; apply huv; exact congrArg BitVec.toFin h
        simp only [Bool.or_eq_true, beq_iff_eq] at hqall2
        rcases hqall2 with (((((h | h) | h) | h) | h) | h)
        · exact absurd h hu0b
        · exact absurd h hu1b
        · exact absurd h hv0b
        · exact absurd h hv1b
        · exact absurd h huvb
        · exact h
      have hfin := congrArg BitVec.toFin hbv
      have h0bv : (0 : BitVec 2).toFin = K2.zero := hz.symm
      have h1bv : (1 : BitVec 2).toFin = K2.one := h1.symm
      have hf1 : P j 1 = (BitVec.ofFin (P j 1)).toFin := rfl
      have hf2 : P j 2 = (BitVec.ofFin (P j 2)).toFin := rfl
      have heq0 : K2.add K2.one (K2.mul (P j 1) (P j 2)) = K2.zero := by
        rw [← h1bv, hf1, hf2, hmul, hadd, hfin, h0bv]
      simp only [evalQ, qf, hp0, K2.one_mul, zero_mul, add_zero, K2.zero_add]
      exact heq0
  exact quad_cert_contradiction K2 G2 hG2_orth lam P hlam hGP qf ⟨0, by decide⟩ hkeep hvan

-- m = 3 (q = 8, mod 0xB = X^3 + X + 1)
private def Q3 : List Bool := [false, true, true, true, false, true]

private noncomputable def invFn3 : BitVec 3 → BitVec 3
  | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 2 | 6 => 3 | _ => 4

private abbrev Pt3 := BitVec 3 × BitVec 3 × BitVec 3
private abbrev QCoefs3 := BitVec 3 × BitVec 3 × BitVec 3 × BitVec 3 × BitVec 3 × BitVec 3

private noncomputable def mul3 (a b : BitVec 3) : BitVec 3 :=
  mulBV (BitVec.ofNat 3 3) a b

private noncomputable def det3Bv3 (a b c : Pt3) : BitVec 3 :=
  mul3 a.1 (mul3 b.2.1 c.2.2 ^^^ mul3 b.2.2 c.2.1) ^^^
  (mul3 a.2.1 (mul3 b.2.2 c.1 ^^^ mul3 b.1 c.2.2) ^^^
   mul3 a.2.2 (mul3 b.1 c.2.1 ^^^ mul3 b.2.1 c.1))

private noncomputable def evalQBv3 (qf : QCoefs3) (v : Pt3) : BitVec 3 :=
  mul3 qf.1 (mul3 v.1 v.1) ^^^
  (mul3 qf.2.1 (mul3 v.1 v.2.1) ^^^
  (mul3 qf.2.2.1 (mul3 v.1 v.2.2) ^^^
  (mul3 qf.2.2.2.1 (mul3 v.2.1 v.2.1) ^^^
  (mul3 qf.2.2.2.2.1 (mul3 v.2.1 v.2.2) ^^^
   mul3 qf.2.2.2.2.2 (mul3 v.2.2 v.2.2)))))

private noncomputable def checkTripleCols : List Pt3 → Pt3 → Bool
  | [], _ => true
  | p :: rest, pt =>
    rest.all (fun q => det3Bv3 p q pt != 0) && checkTripleCols rest pt

private theorem checkTripleCols_of_nodup {α : Type} (l : List α) (f : α → Pt3) (pt : Pt3)
    (hnd : l.Nodup) (hdet : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → det3Bv3 (f a) (f b) pt ≠ 0) :
    checkTripleCols (l.map f) pt = true := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, checkTripleCols, Bool.and_eq_true, List.all_eq_true,
      List.mem_map, bne_iff_ne, ne_eq]
    constructor
    · rintro _ ⟨b, hb, rfl⟩
      have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact hdet a (List.mem_cons_self) b (List.mem_cons_of_mem a hb) hne
    · exact ih hnd.2 (fun x hx y hy hne =>
        hdet x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)

private def certs8 : List (Nat × QCoefs3) :=
  [ (4, (0, 3, 2, 0, 1, 0)),
    (6, (0, 5, 4, 0, 1, 0)),
    (5, (0, 2, 3, 0, 1, 0)),
    (1, (0, 0, 1, 1, 0, 0)),
    (0, (1, 0, 0, 0, 1, 0)),
    (9, (0, 6, 7, 0, 1, 0)),
    (8, (0, 7, 6, 0, 1, 0)),
    (2, (0, 1, 0, 0, 0, 1)),
    (7, (0, 4, 5, 0, 1, 0)),
    (3, (0, 1, 1, 0, 1, 0)) ]

private noncomputable def checkSearch8 : List Pt3 → Nat → Bool
  | cols, 0 =>
    certs8.any (fun c =>
      let keep := c.1
      let qf := c.2
      (keep < cols.length) &&
      (evalQBv3 qf (cols[keep]!) != 0) &&
      ((List.finRange cols.length).all (fun j => j.val == keep || evalQBv3 qf (cols[j.val]) == 0)))
  | cols, k + 1 =>
    let u : BitVec 3 := BitVec.ofNat 3 (8 - (k + 1))
    (List.finRange 8).all (fun v =>
      let pt : Pt3 := (1, u, BitVec.ofFin v)
      !checkTripleCols cols pt || checkSearch8 (cols ++ [pt]) k)

private def base8 : List Pt3 := [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]

private theorem checkSearch8_ok : checkSearch8 base8 6 = true := by decide +kernel

private theorem list_getElem!_eq {α : Type} [Inhabited α] :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), l[i]! = l[i]
  | [], _, hi => by simp at hi
  | a :: _, 0, _ => rfl
  | _ :: as, i + 1, hi => list_getElem!_eq as i (by simp at hi; exact hi)

private theorem checkSearch8_sound :
    ∀ (k : Nat) (hk : k ≤ 8) (cols rem : List Pt3),
      rem.length = k →
      (∀ idx : Fin rem.length,
        (rem[idx.val]).1 = 1 ∧ (rem[idx.val]).2.1 = BitVec.ofNat 3 (8 - k + idx.val)) →
      checkSearch8 cols k = true →
      (∀ (i : Nat) (hi : i < rem.length), checkTripleCols (cols ++ rem.take i) (rem[i]) = true) →
      ∃ c ∈ certs8,
        c.1 < (cols ++ rem).length ∧ evalQBv3 c.2 ((cols ++ rem)[c.1]!) ≠ 0 ∧
        ∀ j : Nat, j < (cols ++ rem).length → j ≠ c.1 → evalQBv3 c.2 ((cols ++ rem)[j]!) = 0 := by
  intro k
  induction k with
  | zero =>
    intro _hk cols rem hlen _ hcheck _
    have hrem : rem = [] := List.eq_nil_of_length_eq_zero hlen
    subst hrem
    simp only [List.append_nil]
    dsimp [checkSearch8] at hcheck
    rw [List.any_eq_true] at hcheck
    rcases hcheck with ⟨c, hc, hcond⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true] at hcond
    refine ⟨c, hc, of_decide_eq_true hcond.1.1, hcond.1.2, ?_⟩
    intro j hjlt hj
    have hmem := hcond.2 ⟨j, hjlt⟩ (List.mem_finRange ⟨j, hjlt⟩)
    rcases hmem with hjc | h0
    · exact absurd hjc hj
    · rw [list_getElem!_eq cols j hjlt]
      exact h0
  | succ k ih =>
    intro hk cols rem hlen hrem hcheck htrip
    cases rem with
    | nil => simp at hlen
    | cons pt0 rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hpt0_spec := hrem ⟨0, by simp⟩
      simp only [List.getElem_cons_zero, Nat.add_zero] at hpt0_spec
      have hpt0_eq : pt0 = (1, BitVec.ofNat 3 (8 - (k + 1)), BitVec.ofFin pt0.2.2.toFin) := by
        rcases pt0 with ⟨a, b, c⟩
        simp only [BitVec.ofFin_toFin]
        simp only at hpt0_spec
        rw [hpt0_spec.1, hpt0_spec.2]
      have hchk0 := (List.all_eq_true.mp hcheck) pt0.2.2.toFin (List.mem_finRange _)
      rw [← hpt0_eq] at hchk0
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hchk0
      have htrip0 : checkTripleCols cols pt0 = true := by
        have h := htrip 0 (by simp)
        simpa using h
      have hchk_next : checkSearch8 (cols ++ [pt0]) k = true := by
        rcases hchk0 with hfalse | htrue
        · rw [htrip0] at hfalse; exact absurd hfalse (by decide)
        · exact htrue
      have hrem_rest : ∀ idx : Fin rest.length,
          (rest[idx.val]).1 = 1 ∧ (rest[idx.val]).2.1 = BitVec.ofNat 3 (8 - k + idx.val) := by
        intro idx
        have h := hrem ⟨idx.val + 1, by simp⟩
        simp only [List.getElem_cons_succ] at h
        have hexp : 8 - (k + 1) + (idx.val + 1) = 8 - k + idx.val := by omega
        rw [hexp] at h
        exact h
      have htrip_rest : ∀ (i : Nat) (hi : i < rest.length),
          checkTripleCols ((cols ++ [pt0]) ++ rest.take i) rest[i] = true := by
        intro i hi
        have h := htrip (i + 1) (by simp; omega)
        simp only [List.take_succ_cons, List.getElem_cons_succ] at h
        rw [List.append_assoc]
        exact h
      rcases ih (by omega) (cols ++ [pt0]) rest hlen hrem_rest hchk_next htrip_rest with
        ⟨c, hc, hlt, hnz, hvan⟩
      have happ : (cols ++ [pt0]) ++ rest = cols ++ pt0 :: rest := by simp
      rw [happ] at hlt hnz hvan
      exact ⟨c, hc, hlt, hnz, hvan⟩

theorem noCode_8 (K : F2Field (2 ^ 3)) : ¬ HasCode (2 ^ 3) K := by
  intro hhas
  rcases bvFieldOfHom (by decide) K (BitVec.ofNat 3 3) invFn3 Q3
    (by decide) (by decide) (by decide) (by decide) with
    ⟨K3, hz, h1, hadd, hmul, hinv, hiff⟩
  rw [hiff] at hhas
  rcases hhas with ⟨G, horth, harc⟩
  rcases normalize_frame K3 (by decide) G horth harc with
    ⟨G2, P, lam, hG2_orth, hP_arc, hlam, hGP, hP0, hP1, hP2, hP3, hPtail⟩
  let c0 : Fin 10 := ⟨0, by decide⟩
  let c1 : Fin 10 := ⟨1, by decide⟩
  let c2 : Fin 10 := ⟨2, by decide⟩
  let c3 : Fin 10 := ⟨3, by decide⟩
  let uCol : Fin 6 → Fin 8 := fun t => P ⟨t.val + 4, by omega⟩ 1
  have hu_nz : ∀ t : Fin 6, uCol t ≠ K3.zero := by
    intro t
    have h0t : c0 ≠ ⟨t.val + 4, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only [c0] at this; omega
    have h2t : c2 ≠ ⟨t.val + 4, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only [c2] at this; omega
    have h02 : c0 ≠ c2 := by decide
    have hd := hP_arc c0 c2 ⟨t.val + 4, by omega⟩ h02 h0t h2t
    have hp0 := hPtail ⟨t.val + 4, by omega⟩ (by simp)
    rw [hP0, hP2] at hd
    simp only [det3, hp0, K3.one_mul, zero_mul, add_zero, K3.zero_add] at hd
    exact hd
  have hu_ne1 : ∀ t : Fin 6, uCol t ≠ K3.one := by
    intro t
    have h2t : c2 ≠ ⟨t.val + 4, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only [c2] at this; omega
    have h3t : c3 ≠ ⟨t.val + 4, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only [c3] at this; omega
    have h23 : c2 ≠ c3 := by decide
    have hd := hP_arc c2 c3 ⟨t.val + 4, by omega⟩ h23 h2t h3t
    have hp0 := hPtail ⟨t.val + 4, by omega⟩ (by simp)
    rw [hP2, hP3] at hd
    simp only [det3, hp0, K3.one_mul, zero_mul, add_zero, K3.zero_add] at hd
    intro h; apply hd
    change K3.add (uCol t) K3.one = K3.zero
    rw [h, K3.add_self]
  have hu_ge2 : ∀ t : Fin 6, 2 ≤ (uCol t).val := by
    intro t
    have hne0 : (uCol t).val ≠ 0 := by
      intro h; apply hu_nz t; rw [hz]; exact Fin.ext h
    have hne1 : (uCol t).val ≠ 1 := by
      intro h; apply hu_ne1 t; rw [h1]; exact Fin.ext h
    omega
  have hu_inj : ∀ t1 t2 : Fin 6, uCol t1 = uCol t2 → t1 = t2 := by
    intro t1 t2 heq
    apply Classical.byContradiction
    intro hne
    have h21 : c2 ≠ ⟨t1.val + 4, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only [c2] at this; omega
    have h22 : c2 ≠ ⟨t2.val + 4, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp only [c2] at this; omega
    have h12 : (⟨t1.val + 4, by omega⟩ : Fin 10) ≠ ⟨t2.val + 4, by omega⟩ := by
      intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
    have hd := hP_arc c2 ⟨t1.val + 4, by omega⟩ ⟨t2.val + 4, by omega⟩ h21 h22 h12
    have hp1 := hPtail ⟨t1.val + 4, by omega⟩ (by simp)
    have hp2 := hPtail ⟨t2.val + 4, by omega⟩ (by simp)
    rw [hP2] at hd
    simp only [det3, hp1, hp2, K3.one_mul, mul_one, zero_mul, K3.zero_add] at hd
    apply hd
    change K3.add (uCol t2) (uCol t1) = K3.zero
    rw [heq, K3.add_self]
  let shiftU : Fin 6 → Fin 6 := fun t => ⟨(uCol t).val - 2, by have := (uCol t).isLt; omega⟩
  have hshift_inj : ∀ t1 t2 : Fin 6, shiftU t1 = shiftU t2 → t1 = t2 := by
    intro t1 t2 h
    apply hu_inj t1 t2
    apply Fin.ext
    have hv := congrArg Fin.val h
    have hg1 := hu_ge2 t1
    have hg2 := hu_ge2 t2
    dsimp [shiftU] at hv
    omega
  have hshift_surj := inj_imp_surj_fin hshift_inj
  let posOf : Fin 6 → Fin 6 := fun s => Classical.choose (hshift_surj s)
  have hpos_spec : ∀ s : Fin 6, shiftU (posOf s) = s := fun s => Classical.choose_spec (hshift_surj s)
  have hpos_u : ∀ s : Fin 6, uCol (posOf s) = ⟨s.val + 2, by omega⟩ := by
    intro s
    have hv := congrArg Fin.val (hpos_spec s)
    have hg := hu_ge2 (posOf s)
    dsimp [shiftU] at hv
    apply Fin.ext
    change (uCol (posOf s)).val = s.val + 2
    omega
  have hpos_inj : ∀ s1 s2 : Fin 6, posOf s1 = posOf s2 → s1 = s2 := by
    intro s1 s2 h
    have h1 := hpos_u s1
    have h2 := hpos_u s2
    rw [h] at h1
    have hv := congrArg Fin.val (h1.symm.trans h2)
    change s1.val + 2 = s2.val + 2 at hv
    exact Fin.ext (by omega)
  let perm : Fin 10 → Fin 10 := fun i =>
    if hi : i.val < 4 then i else ⟨(posOf ⟨i.val - 4, by omega⟩).val + 4, by omega⟩
  have hperm_inj : ∀ i j : Fin 10, perm i = perm j → i = j := by
    intro i j hij
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [perm, hi, hj, dite_true] at hij; exact hij
    · simp only [perm, hi, hj, dite_true, dite_false] at hij
      have hv := congrArg Fin.val hij
      dsimp at hv
      omega
    · simp only [perm, hi, hj, dite_true, dite_false] at hij
      have hv := congrArg Fin.val hij
      dsimp at hv
      omega
    · simp only [perm, hi, hj, dite_false] at hij
      have hv := congrArg Fin.val hij
      change (posOf ⟨i.val - 4, by omega⟩).val + 4 = (posOf ⟨j.val - 4, by omega⟩).val + 4 at hv
      have hpeq : posOf ⟨i.val - 4, by omega⟩ = posOf ⟨j.val - 4, by omega⟩ :=
        Fin.ext (by omega)
      have hseq := hpos_inj _ _ hpeq
      have hsv := congrArg Fin.val hseq
      change i.val - 4 = j.val - 4 at hsv
      exact Fin.ext (by omega)
  have hperm_surj := inj_imp_surj_fin hperm_inj
  let Pfn : Fin 10 → Fin 3 → Fin 8 := fun i r => P (perm i) r
  let ptBV : Fin 10 → Pt3 := fun i =>
    (BitVec.ofFin (Pfn i 0), BitVec.ofFin (Pfn i 1), BitVec.ofFin (Pfn i 2))
  have hfin0 : (BitVec.ofFin K3.zero : BitVec 3) = 0 := by rw [hz, BitVec.ofFin_toFin]
  have hfin1 : (BitVec.ofFin K3.one : BitVec 3) = 1 := by rw [h1, BitVec.ofFin_toFin]
  have hpt0 : ptBV ⟨0, by decide⟩ = (1, 0, 0) := by
    have hp : perm ⟨0, by decide⟩ = c0 := rfl
    change (BitVec.ofFin (P (perm ⟨0, by decide⟩) 0),
            BitVec.ofFin (P (perm ⟨0, by decide⟩) 1),
            BitVec.ofFin (P (perm ⟨0, by decide⟩) 2)) = (1, 0, 0)
    rw [hp, hP0]; simp only [hfin1, hfin0]
  have hpt1 : ptBV ⟨1, by decide⟩ = (0, 1, 0) := by
    have hp : perm ⟨1, by decide⟩ = c1 := rfl
    change (BitVec.ofFin (P (perm ⟨1, by decide⟩) 0),
            BitVec.ofFin (P (perm ⟨1, by decide⟩) 1),
            BitVec.ofFin (P (perm ⟨1, by decide⟩) 2)) = (0, 1, 0)
    rw [hp, hP1]; simp only [hfin1, hfin0]
  have hpt2 : ptBV ⟨2, by decide⟩ = (0, 0, 1) := by
    have hp : perm ⟨2, by decide⟩ = c2 := rfl
    change (BitVec.ofFin (P (perm ⟨2, by decide⟩) 0),
            BitVec.ofFin (P (perm ⟨2, by decide⟩) 1),
            BitVec.ofFin (P (perm ⟨2, by decide⟩) 2)) = (0, 0, 1)
    rw [hp, hP2]; simp only [hfin1, hfin0]
  have hpt3 : ptBV ⟨3, by decide⟩ = (1, 1, 1) := by
    have hp : perm ⟨3, by decide⟩ = c3 := rfl
    change (BitVec.ofFin (P (perm ⟨3, by decide⟩) 0),
            BitVec.ofFin (P (perm ⟨3, by decide⟩) 1),
            BitVec.ofFin (P (perm ⟨3, by decide⟩) 2)) = (1, 1, 1)
    rw [hp, hP3]; simp only [hfin1]
  have hpt_tail : ∀ s : Fin 6,
      (ptBV ⟨s.val + 4, by omega⟩).1 = 1 ∧
      (ptBV ⟨s.val + 4, by omega⟩).2.1 = BitVec.ofNat 3 (s.val + 2) := by
    intro s
    have hnot4 : ¬ (s.val + 4 < 4) := by omega
    have hperm_s : perm ⟨s.val + 4, by omega⟩ = ⟨(posOf s).val + 4, by omega⟩ := by
      dsimp [perm]; simp only [hnot4, dite_false]
      apply Fin.ext
      dsimp
    constructor
    · change (BitVec.ofFin (P (perm ⟨s.val + 4, by omega⟩) 0) : BitVec 3) = 1
      rw [hperm_s, hPtail ⟨(posOf s).val + 4, by omega⟩ (by simp), hfin1]
    · dsimp [ptBV, Pfn]; rw [hperm_s]
      have hu := hpos_u s
      dsimp [uCol] at hu
      rw [hu]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofFin, BitVec.toNat_ofNat]
      have hlt8 : s.val + 2 < 8 := by have := s.isLt; omega
      exact (Nat.mod_eq_of_lt hlt8).symm
  have hdet_bv : ∀ a b c : Fin 10,
      (BitVec.ofFin (det3 K3 (Pfn a) (Pfn b) (Pfn c)) : BitVec 3) =
        det3Bv3 (ptBV a) (ptBV b) (ptBV c) := by
    intro a b c
    dsimp [det3, det3Bv3, mul3, ptBV]
    have ha0 : Pfn a 0 = (BitVec.ofFin (Pfn a 0) : BitVec 3).toFin := rfl
    have ha1 : Pfn a 1 = (BitVec.ofFin (Pfn a 1) : BitVec 3).toFin := rfl
    have ha2 : Pfn a 2 = (BitVec.ofFin (Pfn a 2) : BitVec 3).toFin := rfl
    have hb0 : Pfn b 0 = (BitVec.ofFin (Pfn b 0) : BitVec 3).toFin := rfl
    have hb1 : Pfn b 1 = (BitVec.ofFin (Pfn b 1) : BitVec 3).toFin := rfl
    have hb2 : Pfn b 2 = (BitVec.ofFin (Pfn b 2) : BitVec 3).toFin := rfl
    have hc0 : Pfn c 0 = (BitVec.ofFin (Pfn c 0) : BitVec 3).toFin := rfl
    have hc1 : Pfn c 1 = (BitVec.ofFin (Pfn c 1) : BitVec 3).toFin := rfl
    have hc2 : Pfn c 2 = (BitVec.ofFin (Pfn c 2) : BitVec 3).toFin := rfl
    rw [ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hc2]
    simp only [hmul, hadd, BitVec.ofFin_toFin]
  have harc_bv : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      det3Bv3 (ptBV a) (ptBV b) (ptBV c) ≠ 0 := by
    intro a b c hab hac hbc h0
    have hnz : det3 K3 (Pfn a) (Pfn b) (Pfn c) ≠ K3.zero :=
      hP_arc (perm a) (perm b) (perm c)
        (fun h => hab (hperm_inj _ _ h))
        (fun h => hac (hperm_inj _ _ h))
        (fun h => hbc (hperm_inj _ _ h))
    apply hnz
    have hfin := congrArg BitVec.toFin ((hdet_bv a b c).trans h0)
    simpa [hz] using hfin
  let rem : List Pt3 := (List.finRange 6).map (fun s => ptBV ⟨s.val + 4, by omega⟩)
  have hrem_len : rem.length = 6 := by simp [rem]
  have hrem_get : ∀ (k : Nat) (hk : k < 6),
      rem[k]'(by rw [hrem_len]; exact hk) = ptBV ⟨k + 4, by omega⟩ := by
    intro k hk
    dsimp [rem]
    simp only [List.getElem_map, List.getElem_finRange]
    rfl
  have hrem_spec : ∀ idx : Fin rem.length,
      (rem[idx.val]).1 = 1 ∧ (rem[idx.val]).2.1 = BitVec.ofNat 3 (8 - 6 + idx.val) := by
    intro idx
    have hidx6 : idx.val < 6 := by simpa [hrem_len] using idx.isLt
    rw [hrem_get idx.val hidx6]
    rw [show 8 - 6 + idx.val = idx.val + 2 by omega]
    exact hpt_tail ⟨idx.val, hidx6⟩
  have hbase_get : ∀ k : Fin 4,
      base8[k.val]'(by simp [base8]) = ptBV ⟨k.val, by omega⟩ := by
    intro k
    rcases k with ⟨kv, hk4⟩
    match kv with
    | 0 => exact hpt0.symm
    | 1 => exact hpt1.symm
    | 2 => exact hpt2.symm
    | 3 => exact hpt3.symm
    | _ + 4 => omega
  have htrip_rem : ∀ (i : Nat) (hi : i < rem.length),
      checkTripleCols (base8 ++ rem.take i) (rem[i]) = true := by
    intro i hi
    have hi6 : i < 6 := by simpa [hrem_len] using hi
    have hcat : base8 ++ rem.take i =
        (List.finRange (4 + i)).map (fun j : Fin (4 + i) => ptBV ⟨j.val, by omega⟩) := by
      apply List.ext_getElem
      · simp [base8, hrem_len, Nat.min_eq_left (Nat.le_of_lt hi6)] <;> omega
      · intro k hk1 hk2
        by_cases hk4 : k < 4
        · rw [List.getElem_append_left (by simp [base8]; exact hk4), hbase_get ⟨k, hk4⟩]
          simp
        · rw [List.getElem_append_right (by simp [base8]; omega), List.getElem_take]
          have hk_sub : k - base8.length < 6 := by
            have hbl : base8.length = 4 := rfl
            simp [List.length_map, List.length_finRange] at hk2
            omega
          rw [hrem_get _ hk_sub]
          simp only [List.getElem_map, List.getElem_finRange]
          congr 1
          apply Fin.ext
          have hbl : base8.length = 4 := rfl
          change k - 4 + 4 = k
          omega
    rw [hcat, hrem_get i hi6]
    apply checkTripleCols_of_nodup (List.finRange (4 + i)) _ _ (List.nodup_finRange _)
    intro a _ b _ hab
    apply harc_bv
    · exact fun h => hab (Fin.ext (by have := congrArg Fin.val h; exact this))
    · intro h; have hv := congrArg Fin.val h; change a.val = i + 4 at hv; omega
    · intro h; have hv := congrArg Fin.val h; change b.val = i + 4 at hv; omega
  rcases checkSearch8_sound 6 (by decide) base8 rem hrem_len hrem_spec checkSearch8_ok htrip_rem with
    ⟨c, _, hclt, hcnz, hcvan⟩
  have hfull_len : (base8 ++ rem).length = 10 := by simp [base8, hrem_len]
  have hfull_get : ∀ j : Fin 10, (base8 ++ rem)[j.val]'(by omega) = ptBV j := by
    intro j
    by_cases hj4 : j.val < 4
    · rw [List.getElem_append_left (by simp [base8]; exact hj4), hbase_get ⟨j.val, hj4⟩]
    · rw [List.getElem_append_right (by simp [base8]; omega)]
      have hj_sub : j.val - base8.length < 6 := by
        have hbl : base8.length = 4 := rfl
        have := j.isLt
        omega
      rw [hrem_get _ hj_sub]
      congr 1
      apply Fin.ext
      dsimp [base8]
      omega
  have hclt10 : c.1 < 10 := by omega
  let qfK : Fin 6 → Fin 8 := fun i => match i with
    | 0 => c.2.1.toFin
    | 1 => c.2.2.1.toFin
    | 2 => c.2.2.2.1.toFin
    | 3 => c.2.2.2.2.1.toFin
    | 4 => c.2.2.2.2.2.1.toFin
    | 5 => c.2.2.2.2.2.2.toFin
  have heval_eq : ∀ j : Fin 10,
      evalQ K3 qfK (Pfn j) = (evalQBv3 c.2 (ptBV j)).toFin := by
    intro j
    dsimp [evalQ, evalQBv3, mul3, ptBV, qfK]
    have hp0 : Pfn j 0 = (BitVec.ofFin (Pfn j 0) : BitVec 3).toFin := rfl
    have hp1 : Pfn j 1 = (BitVec.ofFin (Pfn j 1) : BitVec 3).toFin := rfl
    have hp2 : Pfn j 2 = (BitVec.ofFin (Pfn j 2) : BitVec 3).toFin := rfl
    rw [hp0, hp1, hp2]
    simp only [hmul, hadd]
  let keep0 : Fin 10 := perm ⟨c.1, hclt10⟩
  have hkeep : evalQ K3 qfK (P keep0) ≠ K3.zero := by
    change evalQ K3 qfK (Pfn ⟨c.1, hclt10⟩) ≠ K3.zero
    rw [heval_eq ⟨c.1, hclt10⟩]
    intro h0
    apply hcnz
    have hgetk : (base8 ++ rem)[c.1]! = (base8 ++ rem)[c.1]'hclt :=
      list_getElem!_eq (base8 ++ rem) c.1 hclt
    rw [hgetk, hfull_get ⟨c.1, hclt10⟩]
    rw [hz] at h0
    exact BitVec.eq_of_toFin_eq h0
  have hvan : ∀ j : Fin 10, j ≠ keep0 → evalQ K3 qfK (P j) = K3.zero := by
    intro j hj
    rcases hperm_surj j with ⟨i, rfl⟩
    change evalQ K3 qfK (Pfn i) = K3.zero
    rw [heval_eq i]
    have hic : i.val ≠ c.1 := by
      intro heq
      apply hj
      exact congrArg perm (Fin.ext heq)
    have hbv0 := hcvan i.val (by omega) hic
    have hget_i : (base8 ++ rem)[i.val]'(by omega) = ptBV i := hfull_get i
    rw [list_getElem!_eq (base8 ++ rem) i.val (by omega), hget_i] at hbv0
    rw [hbv0, hz]
  exact quad_cert_contradiction K3 G2 hG2_orth lam P hlam hGP qfK keep0 hkeep hvan

end SmallImpossibilityProofs

end LiuMdsEvenAll.SmallImpossibility
