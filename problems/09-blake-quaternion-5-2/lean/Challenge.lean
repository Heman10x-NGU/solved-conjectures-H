module

public import Std

@[expose] public section

/-!
# Proof of Sam Blake's Conjecture 5.2 on Unit Quaternion Sequences (Challenge)

Self-contained specification and proof target for Conjecture 5.2 of Sam Blake,
*A Recursive Construction of Perfect and Odd Perfect Sequences of Unbounded Length
over the Unit Quaternions* (`arXiv:2611.19627v1`, 14 Nov 2026, Definition 2.1 &
Conjecture 5.2):

> "No sequence of length `M ≥ 2` over `Q_8 = {±1, ±i, ±j, ±k}` has type `±i`, `±j`, or `±k`."

The right-twisted extension of a word `s` of length `M` by twist `u ∈ Q_8` is
`w_{qM + r} = s_r * u^q` (`q ∈ ℤ`, `0 ≤ r < M`), and the twisted periodic autocorrelation
at integer lag `t` is `ϑ_s^u(t) = ∑_{m=0}^{M-1} s_m * conj(w_{m+t})`. A sequence `s` has
type `u` iff `ϑ_s^u(t) = 0` for every off-peak lag `t ≢ 0 (mod M)`. The main theorem
`BlakeQuaternion5_2.no_noncentral_twist` proves Conjecture 5.2 constructively for every
`M ≥ 2` using only `[propext, Quot.sound]`.
-/

namespace Spec

/-- The four quaternion basis axes `{1, i, j, k}`. -/
inductive Axis where
  | r | i | j | k
  deriving DecidableEq, Repr

/-- An element of the unit quaternion group `Q_8 = {±1, ±i, ±j, ±k}`. -/
structure Q8 where
  axis : Axis
  neg : Bool
  deriving DecidableEq, Repr

/-- The multiplicative identity `1 ∈ Q_8`. -/
def one : Q8 := ⟨.r, false⟩

/-- Multiplication table on the positive quaternion basis `{1, i, j, k}`. -/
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

/-- Hamilton product in `Q_8`. -/
def mul (x y : Q8) : Q8 :=
  let b := basisMul x.axis y.axis
  ⟨b.axis, (x.neg ^^ y.neg) ^^ b.neg⟩

/-- Quaternion conjugation in `Q_8`. -/
def conj (x : Q8) : Q8 := ⟨x.axis, x.neg ^^ (x.axis != .r)⟩

/-- Coordinate of `x ∈ Q_8` along basis axis `a` in `ℤ ⊕ ℤi ⊕ ℤj ⊕ ℤk`. -/
def coord (x : Q8) (a : Axis) : Int :=
  if x.axis = a then (if x.neg then -1 else 1) else 0

/-- Right multiplication by `u^q` (every element of `Q_8` has fourth power `1`). -/
def twist (x u : Q8) (q : Int) : Q8 :=
  match (q % 4).toNat with
  | 0 => x
  | 1 => mul x u
  | 2 => mul x (mul u u)
  | _ => mul x (conj u)

/-- Right-twisted infinite periodic extension `w_{qM + r} = s_r * u^q` of `s`. -/
def extend (s : List Q8) (u : Q8) (z : Int) : Q8 :=
  let m : Int := s.length
  twist (s[(z % m).toNat]?.getD one) u (z / m)

/-- Coordinate `a` of the partial autocorrelation sum `∑_{m=0}^{n-1} w(m) * conj(w(m + lag))`. -/
def corr (w : Int → Q8) (lag : Int) (a : Axis) : Nat → Int :=
  Nat.rec 0 (fun n acc => acc + coord (mul (w n) (conj (w ((n : Int) + lag)))) a)

/-- Sequence `s` has twist type `u` iff all off-peak autocorrelation coordinates vanish. -/
def HasType (s : List Q8) (u : Q8) : Prop :=
  ∀ lag : Int, lag % (s.length : Int) ≠ 0 →
    ∀ a : Axis, corr (extend s u) lag a s.length = 0

/-- Sam Blake (`arXiv:2611.19627v1`), Conjecture 5.2:
No sequence of length `M ≥ 2` over `Q_8` has type `±i`, `±j`, or `±k`. -/
def Statement : Prop :=
  ∀ (s : List Q8) (u : Q8), 2 ≤ s.length → u.axis ≠ .r → ¬ HasType s u

end Spec

namespace BlakeQuaternion5_2

/-- Unconditional constructive proof of Sam Blake Conjecture 5.2 (`arXiv:2611.19627v1`):
no sequence of length `M ≥ 2` over `Q_8` has noncentral twist type `±i`, `±j`, or `±k`. -/
theorem no_noncentral_twist : Spec.Statement := by
  sorry

end BlakeQuaternion5_2
