module

public import Init

@[expose] public section

/-!
# Complete Even-q Classification of Self-Orthogonal `[q + 2, 3, q]` MDS Codes (Challenge)

Self-contained specification and complete classification target for Conjecture 1 of
Shu Liu, *On Self-Orthogonal MDS Codes* (`arXiv:2611.30048v1`, Nov 2026):

> "For an even `q ≥ 4`, there do not exist `q`-ary `[q + 2, 3]` self-orthogonal MDS codes."

The main theorem `LiuMdsEvenAll.even_q_classification` resolves Conjecture 1 completely for
every even prime power `q = 2^m ≥ 4` and every explicit characteristic-2 finite field
structure `K : Spec.F2Field (2 ^ m)`: a `[2^m + 2, 3, 2^m]` Euclidean self-orthogonal MDS
code over `K` exists if and only if `4 ≤ m` (nonexistence at `q = 4, 8`; existence for every
`q = 2^m ≥ 16`).
-/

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

end Spec

namespace LiuMdsEvenAll

/-- Complete classification resolving Liu Conjecture 1 (`arXiv:2611.30048v1`) for every even
prime power `q = 2^m ≥ 4`: a `[2^m + 2, 3, 2^m]` Euclidean self-orthogonal MDS code exists
over every characteristic-2 field `K` of order `2^m` if and only if `4 ≤ m`. -/
theorem even_q_classification : Spec.Statement := by
  sorry

end LiuMdsEvenAll
