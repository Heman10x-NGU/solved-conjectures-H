module

public import Init
public import MathsConjectures.Problems.BlakeQuaternion5_2.Spec

@[expose] public section

namespace Proof
open Spec

private def arm (b : Bool) : Axis := if b then .j else .i

private def bit (b : Bool) (x : Q8) : Int :=
  if x.axis = arm b ∨ x.axis = .k then 1 else 0

private instance (p : Axis → Prop) [DecidablePred p] : Decidable (∀ a, p a) :=
  decidable_of_iff (p .r ∧ p .i ∧ p .j ∧ p .k)
    ⟨fun ⟨r, i, j, k⟩ a => by cases a <;> assumption,
     fun h => ⟨h .r, h .i, h .j, h .k⟩⟩

private instance (p : Q8 → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a : Axis, ∀ s : Bool, p ⟨a, s⟩)
    ⟨fun h ⟨a, s⟩ => h a s, fun h a s => h ⟨a, s⟩⟩

private theorem step (b : Bool) (x y : Q8) :
    (coord (mul x (conj y)) (arm b) + coord (mul x (conj y)) .k
      - bit b x + bit b y) % 2 = 0 := by
  revert b x y
  decide

-- Internal letters occur at both ends of successive edges and cancel mod 2.
private theorem corr_zero (w : Int → Q8) (a : Axis) : corr w 1 a 0 = 0 := rfl

private theorem corr_succ (w : Int → Q8) (a : Axis) (n : Nat) :
    corr w 1 a (n + 1) = corr w 1 a n + coord (mul (w n) (conj (w ((n : Int) + 1)))) a := rfl

private theorem telescope (b : Bool) (w : Int → Q8) (n : Nat) :
    (corr w 1 (arm b) n + corr w 1 .k n - bit b (w 0) + bit b (w n)) % 2 = 0 := by
  induction n with
  | zero => simp only [corr_zero, Int.natCast_zero]; omega
  | succ n ih =>
    have h := step b (w n) (w ((n : Int) + 1))
    simp only [corr_succ, Int.natCast_succ]
    omega

private theorem close_word (x u : Q8)
    (h : ∀ b, (-bit b x + bit b (mul x u)) % 2 = 0) : u.axis = .r := by
  revert x u h
  decide

theorem resolution : Spec.Statement := by
  intro s u hm hu ht
  have hlen : (1 : Int) < s.length := by omega
  have hn : (s.length : Int) ≠ 0 := by omega
  have off : (1 : Int) % (s.length : Int) ≠ 0 := by
    rw [Int.emod_eq_of_lt (by decide) hlen]
    decide
  have wrap : extend s u s.length = mul (extend s u 0) u := by
    simp [extend, Int.ediv_self hn, twist]
  apply hu
  apply close_word (extend s u 0) u
  intro b
  have h := telescope b (extend s u) s.length
  rw [ht 1 off (arm b), ht 1 off .k, wrap] at h
  omega

end Proof
