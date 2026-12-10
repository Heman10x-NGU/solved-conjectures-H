module

public import Init

@[expose] public section

namespace Spec

/-- An explicit characteristic-2 finite field structure on `Fin q`.
Contains only the standard commutative field laws together with `add a a = zero`. -/
structure F2Field (q : Nat) where
  zero : Fin q
  one : Fin q
  add : Fin q → Fin q → Fin q
  mul : Fin q → Fin q → Fin q
  inv : Fin q → Fin q
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c : Fin q, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Fin q, add a b = add b a
  zero_add : ∀ a : Fin q, add zero a = a
  add_self : ∀ a : Fin q, add a a = zero
  mul_assoc : ∀ a b c : Fin q, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : Fin q, mul a b = mul b a
  one_mul : ∀ a : Fin q, mul one a = a
  left_distrib : ∀ a b c : Fin q, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : Fin q, a ≠ zero → mul a (inv a) = one

/-- Sum of `f` over `Fin n` in `K`. -/
def sumFin {q : Nat} (K : F2Field q) (n : Nat) (f : Fin n → Fin q) : Fin q :=
  (List.finRange n).foldr (fun j acc => K.add (f j) acc) K.zero

/-- Euclidean inner product of rows `r1` and `r2` of a `3 × (q + 2)` generator matrix `G`. -/
def dot {q : Nat} (K : F2Field q) (G : Fin (q + 2) → Fin 3 → Fin q)
    (r1 r2 : Fin 3) : Fin q :=
  sumFin K (q + 2) (fun j => K.mul (G j r1) (G j r2))

/-- Euclidean self-orthogonality (`G * Gᵀ = 0`). -/
abbrev Orth {q : Nat} (K : F2Field q) (G : Fin (q + 2) → Fin 3 → Fin q) : Prop :=
  ∀ r1 r2 : Fin 3, dot K G r1 r2 = K.zero

/-- Characteristic-2 `3 × 3` determinant of three column vectors. -/
def det3 {q : Nat} (K : F2Field q) (a b c : Fin 3 → Fin q) : Fin q :=
  K.add
    (K.mul (a 0) (K.add (K.mul (b 1) (c 2)) (K.mul (b 2) (c 1))))
    (K.add
      (K.mul (a 1) (K.add (K.mul (b 2) (c 0)) (K.mul (b 0) (c 2))))
      (K.mul (a 2) (K.add (K.mul (b 0) (c 1)) (K.mul (b 1) (c 0)))))

/-- MDS `[q + 2, 3, q]` condition: every three distinct columns are linearly independent. -/
abbrev Arc {q : Nat} (K : F2Field q) (G : Fin (q + 2) → Fin 3 → Fin q) : Prop :=
  ∀ i j k : Fin (q + 2), i ≠ j → i ≠ k → j ≠ k → det3 K (G i) (G j) (G k) ≠ K.zero

/-- Existence of a `[q + 2, 3, q]` Euclidean self-orthogonal MDS code over `K`. -/
def HasCode (q : Nat) (K : F2Field q) : Prop :=
  ∃ G : Fin (q + 2) → Fin 3 → Fin q, Orth K G ∧ Arc K G

/-- Complete characterization of Liu Conjecture 1 for all even prime powers `q = 2^m ≥ 4`:
a `[q + 2, 3, q]` Euclidean self-orthogonal MDS code exists over `K : F2Field (2^m)`
if and only if `4 ≤ m` (nonexistence at `q = 4, 8`; existence for all `q = 2^m ≥ 16`). -/
def Statement : Prop :=
  ∀ (m : Nat), 2 ≤ m → ∀ K : F2Field (2 ^ m), HasCode (2 ^ m) K ↔ 4 ≤ m

-- Compile-time sanity controls over GF(2)
private def gf2 : F2Field 2 where
  zero := 0
  one := 1
  add a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv a := a
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private def g2Arc : Fin 4 → Fin 3 → Fin 2
  | 0, r => if r = 0 then 1 else 0
  | 1, r => if r = 1 then 1 else 0
  | 2, r => if r = 2 then 1 else 0
  | 3, _ => 1

private def g2Orth : Fin 4 → Fin 3 → Fin 2
  | 0, r => if r = 0 then 1 else 0
  | 1, r => if r = 0 then 1 else 0
  | 2, r => if r = 1 then 1 else 0
  | 3, r => if r = 1 then 1 else 0

example : Arc gf2 g2Arc := by decide
example : ¬ Orth gf2 g2Arc := by decide
example : Orth gf2 g2Orth := by decide
example : ¬ Arc gf2 g2Orth := by decide

end Spec
