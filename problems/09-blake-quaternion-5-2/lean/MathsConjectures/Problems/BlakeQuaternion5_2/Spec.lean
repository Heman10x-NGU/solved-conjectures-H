module

public import Std

@[expose] public section

/-!
  Sam Blake, "A Recursive Construction of Perfect and Odd Perfect Sequences
  of Unbounded Length over the Unit Quaternions", arXiv:2611.19627v1 (14 Nov 2026),
  Definition 2.1 and Conjecture 5.2:

    "No sequence of length M >= 2 over Q_8 has type ±i, ±j, or ±k."

  Here Q_8 = {±1, ±i, ±j, ±k}, the right-twisted extension of a word s of length M
  by twist u ∈ Q_8 is w_{qM + r} = s_r * u^q (for q ∈ ℤ, 0 ≤ r < M), and the
  twisted periodic autocorrelation at integer lag t is
    ϑ_s^u(t) = ∑_{m=0}^{M-1} s_m * conj(w_{m+t}).
  A sequence s has type u iff ϑ_s^u(t) = 0 for every off-peak lag t ≢ 0 (mod M).
-/

namespace Spec

inductive Axis where
  | r | i | j | k
  deriving DecidableEq, Repr

structure Q8 where
  axis : Axis
  neg : Bool
  deriving DecidableEq, Repr

def one : Q8 := ⟨.r, false⟩

def basisMul : Axis → Axis → Q8
  | .r, b => ⟨b, false⟩
  | a, .r => ⟨a, false⟩
  | .i, .i | .j, .j | .k, .k => ⟨.r, true⟩
  | .i, .j => ⟨.k, false⟩
  | .j, .k => ⟨.i, false⟩
  | .k, .i => ⟨.j, false⟩
  | .j, .i => ⟨.k, true⟩
  | .k, .j => ⟨.i, true⟩
  | .i, .k => ⟨.j, true⟩

def mul (x y : Q8) : Q8 :=
  let b := basisMul x.axis y.axis
  ⟨b.axis, (x.neg ^^ y.neg) ^^ b.neg⟩

def conj (x : Q8) : Q8 := ⟨x.axis, x.neg ^^ (x.axis != .r)⟩

def coord (x : Q8) (a : Axis) : Int :=
  if x.axis = a then (if x.neg then -1 else 1) else 0

-- Right multiplication by u^q. Every element of Q8 has fourth power one.
def twist (x u : Q8) (q : Int) : Q8 :=
  match (q % 4).toNat with
  | 0 => x
  | 1 => mul x u
  | 2 => mul x (mul u u)
  | _ => mul x (conj u)

def extend (s : List Q8) (u : Q8) (z : Int) : Q8 :=
  let m : Int := s.length
  twist (s[(z % m).toNat]?.getD one) u (z / m)

-- Sum the first n products along the extended word, coordinate by coordinate.
def corr (w : Int → Q8) (lag : Int) (a : Axis) : Nat → Int :=
  Nat.rec 0 (fun n acc => acc + coord (mul (w n) (conj (w ((n : Int) + lag)))) a)

def HasType (s : List Q8) (u : Q8) : Prop :=
  ∀ lag : Int, lag % (s.length : Int) ≠ 0 →
    ∀ a : Axis, corr (extend s u) lag a s.length = 0

/-- Sam Blake (arXiv:2611.19627v1), Conjecture 5.2:
    No sequence of length M >= 2 over Q_8 has type ±i, ±j, or ±k. -/
def Statement : Prop :=
  ∀ (s : List Q8) (u : Q8), 2 ≤ s.length → u.axis ≠ .r → ¬ HasType s u

/-! ### Two-Sided Paper-Calibrated Sanity Checks -/

-- Boundary check: M = 1 vacuously has every type (explaining why M >= 2 is necessary).
example (u : Q8) : HasType [one] u := by simp [HasType]

-- Positive control: normalized quaternary word [1, i] has type 1 (perfect at length 2).
example (a : Axis) : corr (extend [one, ⟨.i, false⟩] one) 1 a 2 = 0 := by
  cases a <;> decide

-- Negative control: twisting [1, i] by i produces nonzero real component at lag 1.
example : corr (extend [one, ⟨.i, false⟩] ⟨.i, false⟩) 1 .r 2 = 1 := by decide

-- Group-law sanity: u^4 = 1 and u * conj u = 1 for all u ∈ Q_8.
example : ∀ a : Axis, ∀ b : Bool, mul ⟨a, b⟩ (conj ⟨a, b⟩) = one := by
  intro a b; cases a <;> cases b <;> decide

end Spec
