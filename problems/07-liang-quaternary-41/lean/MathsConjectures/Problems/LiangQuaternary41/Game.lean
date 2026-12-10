module

public import Init
public import MathsConjectures.Problems.LiangQuaternary41.Certificate

@[expose] public section

namespace Liang
open Spec
set_option maxRecDepth 10000

theorem legal_bounds {h s : Nat} (hl : legal h s = true) : s ≤ h := by
  simp [legal] at hl
  rcases hl with ⟨rfl,_⟩|⟨hh,_⟩ <;> omega

theorem small_empty (h : Nat) : smaller h = [] ↔ h = 0 := by
  cases h with
  | zero => decide
  | succ n =>
    have h1 : legal (n+1) 1 = true := by
      cases n <;> simp [legal]
    change ([1,2,3,4].filterMap (fun s => if legal (n+1) s then some (n+1-s) else none)) = [] ↔ _
    simp only [List.filterMap_cons,h1,ite_true,List.cons_ne_nil,Nat.succ_ne_zero]

theorem small_any (h : Nat) (f : Nat → Bool) :
    (smaller h).any (fun t => !f t) = hit h (fun s => f (h-s)) := by
  unfold smaller hit
  change (([1,2,3,4] : List Nat).filterMap (fun s => if legal h s then some (h-s) else none)).any _ = _
  cases h1 : legal h 1 <;> cases h2 : legal h 2 <;>
    cases h3 : legal h 3 <;> cases h4 : legal h 4 <;>
    simp [h1,h2,h3,h4,Bool.or_assoc]

def next (w : Nat → Nat → Nat → Nat → Bool) (a b x y : Nat) :=
  (a+b+x+y == 0) || hit a (fun s => w (a-s) b x y) ||
  hit b (fun s => w a (b-s) x y) ||
  hit x (fun s => w a b (x-s) y) || hit y (fun s => w a b x (y-s))

theorem win_next (k a b x y : Nat) :
    win (k+1) [a,b,x,y] = next (fun i j m n => win k [i,j,m,n]) a b x y := by
  have term : (moves [a,b,x,y]).isEmpty = (a+b+x+y == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [moves, small_empty, Nat.add_eq_zero_iff, and_assoc]
  rw [win, term]
  simp only [moves, List.any_append, List.any_map, Function.comp_def,
    List.map_nil, List.append_nil]
  unfold next
  simp only [small_any, Bool.or_assoc]

theorem pred_swap (a b x y : Nat) : pred a b x y = pred a b y x := by
  simp only [pred, Nat.min_comm x y, Nat.add_comm (x-y)]
theorem next_swap (a b x y : Nat) : next pred a b x y = next pred a b y x := by
  unfold next
  simp only [pred_swap _ _ y x, pred_swap _ _ y (x-_), pred_swap _ _ (y-_) x,
    show a+b+y+x = a+b+x+y by omega, Bool.or_comm, Bool.or_left_comm]

theorem ordered (a b u d : Nat) : pred a b u (u+d) = val a b u d := by
  unfold pred
  congr 1 <;> omega

theorem sorted_next (a b u d : Nat) : next pred a b u (u+d) = step a b u d := by
  unfold next step
  have term : (a+b+u+(u+d) == 0) = (a+b+u+d == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  rw [term]
  simp only [ordered]
  congr 1
  · congr 1
    apply hit_congr (fun _ _ _ => rfl)
    intro s _ _ hl
    have := legal_bounds hl
    unfold pred
    congr 1 <;> omega
  · apply hit_congr (fun _ _ _ => rfl)
    intro s _ _ hl
    have := legal_bounds hl
    unfold pred hi
    split <;> congr 1 <;> omega

theorem pred_next (a b x y : Nat) (ha : a < 3) (hb : b < 3) :
    pred a b x y = next pred a b x y := by
  have eqn (u d : Nat) : pred a b u (u+d) = next pred a b u (u+d) := by
    rw [ordered, sorted_next, recurrence a b u d ha hb]
  by_cases h : x ≤ y
  · simpa only [show x+(y-x) = y by omega] using eqn x (y-x)
  · rw [pred_swap, next_swap]
    simpa only [show y+(x-y) = x by omega] using eqn y (x-y)

theorem correct (a b x y k : Nat) (ha : a < 3) (hb : b < 3) (fuel : a+b+x+y ≤ k) :
    win k [a,b,x,y] = pred a b x y := by
  induction total : a+b+x+y using Nat.strongRecOn generalizing a b x y k with
  | ind total ih =>
    cases k with
    | zero =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ x=0 ∧ y=0 := by omega
      decide +kernel
    | succ k =>
      rw [win_next, pred_next a b x y ha hb]
      unfold next
      congr 1
      · congr 1
        · congr 1
          · congr 1
            apply hit_congr (fun _ _ _ => rfl)
            intro s hs _ hl
            have := legal_bounds hl
            exact ih _ (by omega) _ _ _ _ k (by omega) hb (by omega) rfl
          · apply hit_congr (fun _ _ _ => rfl)
            intro s hs _ hl
            have := legal_bounds hl
            exact ih _ (by omega) _ _ _ _ k ha (by omega) (by omega) rfl
        · apply hit_congr (fun _ _ _ => rfl)
          intro s hs _ hl
          have := legal_bounds hl
          exact ih _ (by omega) _ _ _ _ k ha hb (by omega) rfl
      · apply hit_congr (fun _ _ _ => rfl)
        intro s hs _ hl
        have := legal_bounds hl
        exact ih _ (by omega) _ _ _ _ k ha hb (by omega) rfl

end Liang
