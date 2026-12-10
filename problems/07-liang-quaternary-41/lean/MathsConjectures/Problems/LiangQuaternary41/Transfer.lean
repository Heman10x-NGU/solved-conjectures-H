module

public import Init
public import MathsConjectures.Problems.LiangQuaternary41.Table

@[expose] public section

set_option maxRecDepth 10000
namespace Liang
open Spec

def fold (base n : Nat) := if n < base then n else base + (n-base)%7
def val (a b u d : Nat) : Bool :=
  (rows[(a*3+b)*20 + fold 13 u]?.getD 0).testBit (fold 13 d)
def pred (a b x y : Nat) := val a b (min x y) (x-y+(y-x))
def legal (h s : Nat) := (h == s && s <= 2) || (s < h && s != 2)
def hit (h : Nat) (f : Nat → Bool) :=
  (legal h 1 && !f 1) || (legal h 2 && !f 2) ||
  (legal h 3 && !f 3) || (legal h 4 && !f 4)
theorem hit_congr {h k} {f g : Nat → Bool}
    (hl : ∀ s, 1 ≤ s → s ≤ 4 → legal h s = legal k s)
    (hf : ∀ s, 1 ≤ s → s ≤ 4 → legal h s = true → f s = g s) :
    hit h f = hit k g := by
  have e (s) (hs : 1 ≤ s) (ht : s ≤ 4) :
      (legal h s && !f s) = (legal k s && !g s) := by
    rw [← hl s hs ht]
    cases hx : legal h s
    · rfl
    · simp [hf s hs ht hx]
  unfold hit
  simp only [e 1 (by decide) (by decide), e 2 (by decide) (by decide),
    e 3 (by decide) (by decide), e 4 (by decide) (by decide)]

def hi (a b u d s : Nat) := if s ≤ d then val a b u (d-s)
  else val a b (u-(s-d)) (s-d)
def step (a b u d : Nat) :=
  (a+b+u+d == 0) || hit a (fun s => val (a-s) b u d) ||
  hit b (fun s => val a (b-s) u d) ||
  hit u (fun s => val a b (u-s) (d+s)) || hit (u+d) (hi a b u d)

theorem shifted (n i j : Nat) (hi : i ≤ 4) (hj : j ≤ 4) :
    fold 13 (n+i-j) = fold 13 (fold 17 n+i-j) := by
  unfold fold
  split <;> (repeat' split) <;> omega

theorem folded (n : Nat) : fold 13 n = fold 13 (fold 17 n) := by
  simpa using shifted n 0 0 (by decide) (by decide)

theorem val_congr {a b u d v e : Nat} (hu : fold 13 u = fold 13 v)
    (hd : fold 13 d = fold 13 e) : val a b u d = val a b v e := by
  simp [val, hu, hd]

theorem fold_small (n : Nat) : n = fold 17 n ∨ (17 ≤ n ∧ 17 ≤ fold 17 n) := by
  unfold fold
  split <;> omega
theorem legal_fold {h k : Nat} (hk : h = k ∨ (17 ≤ h ∧ 17 ≤ k))
    (s : Nat) (_ : 1 ≤ s) (hs : s ≤ 4) : legal h s = legal k s := by
  rcases hk with rfl | ⟨h1,h2⟩
  · rfl
  · simp [legal, beq_eq_false_iff_ne.mpr (show h ≠ s by omega), beq_eq_false_iff_ne.mpr (show k ≠ s by omega),
      show s < h by omega, show s < k by omega]
theorem sum_fold (u d : Nat) :
    u+d = fold 17 u + fold 17 d ∨ (17 ≤ u+d ∧ 17 ≤ fold 17 u + fold 17 d) := by
  rcases fold_small u with h|h <;> rcases fold_small d with h'|h' <;> omega

theorem step_fold (a b u d : Nat) : step a b u d = step a b (fold 17 u) (fold 17 d) := by
  have term : (a+b+u+d == 0) = (a+b+fold 17 u+fold 17 d == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rcases sum_fold u d with h|h <;> omega
  unfold step
  rw [term]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        apply hit_congr (fun _ _ _ => rfl)
        exact fun _ _ _ _ => val_congr (folded u) (folded d)
      · apply hit_congr (fun _ _ _ => rfl)
        exact fun _ _ _ _ => val_congr (folded u) (folded d)
    · apply hit_congr (legal_fold (fold_small u))
      intro s _ hs _
      apply val_congr
      · simpa using shifted u 0 s (by decide) hs
      · simpa using shifted d s 0 hs (by decide)
  · apply hit_congr (legal_fold (sum_fold u d))
    intro s _ hs _
    unfold hi
    rcases fold_small d with hd|hd
    · rw [← hd]
      split
      · exact val_congr (folded u) rfl
      · apply val_congr _ rfl
        simpa using shifted u 0 (s-d) (by decide) (by omega)
    · simp only [ite_eq_left (show s ≤ d by omega), ite_eq_left (show s ≤ fold 17 d by omega)]
      apply val_congr (folded u)
      simpa using shifted d 0 s (by decide) hs

end Liang
