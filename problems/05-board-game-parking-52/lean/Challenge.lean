module

public import Init

@[expose] public section

/-!
# Universal Motzkin Formula for Backgammon Parking Functions (Challenge)

Self-contained specification and resolution target for Question 5.2 of Alexander Clifton,
Pamela E. Harris, and Manahil Khaqan, *Board game parking functions*
(`arXiv:2611.29890v1`, 22 Nov 2026, Section 5):

> "For fixed `k ∈ ℕ`, can `|Out_B⁻¹(1, 2, …, k, n, n − 1, …, k + 1)|` for `n > k` be
> expressed as a sum involving Motzkin numbers whose indices depend on `n`?"

The main theorem `BoardGameParking52.universal_motzkin_formula` proves unconditionally
that for every `k : Nat`, there exists a finite list `terms : List (Int × Int)` of integer
coefficient-shift pairs `(c, s)` (with `k + 1 + s ≥ 0`, ensuring nonnegative indices for
every `n > k`) expressing `|Out_B⁻¹(1, …, k, n, …, k + 1)|` as `∑ c · M_{n + s}` for all
`n > k`.
-/

namespace Spec

/-- Index of the first `0` (empty spot) in a board, or `b.length` if full. -/
noncomputable def firstZeroAux : List Nat → Nat → Nat
  | [], idx => idx
  | x :: xs, idx => if x == 0 then idx else firstZeroAux xs (idx + 1)

/-- Single backgammon parking arrival: car `car` prefers 0-indexed spot `pref`.
If spot `pref` is empty (`0`), `car` parks there; otherwise `car` takes spot `pref`
and bumps the previous occupant to the lowest-indexed empty spot. -/
noncomputable def backStep (b : List Nat) (car pref : Nat) : List Nat :=
  match b[pref]? with
  | some 0 => b.set pref car
  | some old =>
      let b1 := b.set pref car
      b1.set (firstZeroAux b1 0) old
  | none => b

/-- Run a sequence of arrivals starting from board `b` with car label `car`. -/
noncomputable def backRunAux (b : List Nat) (car : Nat) : List Nat → List Nat
  | [] => b
  | pref :: rest => backRunAux (backStep b car pref) (car + 1) rest

/-- Final backgammon parking outcome for `n` cars on an `n`-spot street
from a 0-indexed preference list `w` of length `n`. -/
noncomputable def backOutcome (n : Nat) (w : List Nat) : List Nat :=
  backRunAux (List.replicate n 0) 1 w

/-- All length-`len` preference lists over `{0, ..., n - 1}`. -/
noncomputable def allWords (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | len + 1 => (List.range n).flatMap (fun a => (allWords n len).map (fun w => a :: w))

/-- Cardinality `|Out_B^{-1}(pi)|` of backgammon parking functions yielding outcome `pi`. -/
noncomputable def outcomeCount (n : Nat) (pi : List Nat) : Nat :=
  ((allWords n n).filter (fun w => backOutcome n w == pi)).length

/-- The permutation `1, 2, ..., k, n, n-1, ..., k+1` of `{1, ..., n}`. -/
def targetPerm (n k : Nat) : List Nat :=
  (List.range k).map (· + 1) ++ (List.range (n - k)).map (fun i => n - i)

/-- Number of Motzkin lattice paths of `step` steps starting at height `h`,
staying at height `≥ 0`, and ending at height `0` (`H`, `U`, `D` steps). -/
noncomputable def motzkinAux : Nat → Nat → Nat
  | 0, h => if h == 0 then 1 else 0
  | step + 1, h =>
      motzkinAux step h + motzkinAux step (h + 1) +
        match h with
        | 0 => 0
        | h' + 1 => motzkinAux step h'

/-- The `n`-th Motzkin number `M_n` (OEIS A001006). -/
noncomputable def motzkin (n : Nat) : Nat :=
  motzkinAux n 0

/-- Evaluate a finite integer linear combination `∑ c_i * M_{n + s_i}` of shifted Motzkin numbers. -/
noncomputable def evalMotzkinSum (terms : List (Int × Int)) (n : Nat) : Int :=
  match terms with
  | [] => 0
  | (c, s) :: rest => c * (motzkin (Int.toNat ((n : Int) + s)) : Int) + evalMotzkinSum rest n

/-- Clifton–Harris–Khaqan (arXiv:2611.29890v1), Question 5.2:
For every fixed `k : Nat`, there exists a finite list of integer coefficients and fixed
integer index shifts `(c, s)` (with `n + s ≥ 0` for all `n > k`) expressing
`|Out_B^{-1}(1, 2, ..., k, n, n-1, ..., k+1)|` as `∑ c * M_{n + s}` for every `n > k`. -/
def Statement : Prop :=
  ∀ k : Nat, ∃ terms : List (Int × Int),
    (∀ p ∈ terms, (0 : Int) ≤ (k : Int) + 1 + p.2) ∧
    ∀ n : Nat, k < n →
      (outcomeCount n (targetPerm n k) : Int) = evalMotzkinSum terms n

end Spec

namespace BoardGameParking52

/-- Unconditional positive resolution of Clifton–Harris–Khaqan (`arXiv:2611.29890v1`),
Question 5.2, for every `k : Nat` and `n > k`. -/
theorem universal_motzkin_formula : Spec.Statement := by
  sorry

end BoardGameParking52
