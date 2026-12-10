module

public import Init

@[expose] public section

namespace Spec

def smaller (h : Nat) : List Nat :=
  ([1, 2, 3, 4] : List Nat).filterMap fun s =>
    if (h == s && s <= 2) || (s < h && s != 2) then some (h-s) else none

noncomputable def moves : List Nat → List (List Nat)
  | [] => []
  | h :: t => (smaller h).map (· :: t) ++ (moves t).map (h :: ·)

-- Every legal move decreases the total by at least one. With fuel equal
-- to the sum, zero fuel is reachable only on a terminal position.
noncomputable def win : Nat → List Nat → Bool
  | 0, _ => true
  | k+1, p =>
    let options := moves p
    options.isEmpty || options.any (fun q => !(win k q))

noncomputable def slice (x y : Nat) : Bool := win (4+x+y) [2,2,x,y]

def type98 (x y : Nat) : Nat × Nat × Bool :=
  (x % 7, y % 7, decide (x-y + (y-x) ≤ 4))

def ClassifiedFrom (k : Nat) : Prop :=
  ∀ x y u v, k ≤ x → k ≤ y → k ≤ u → k ≤ v →
    type98 x y = type98 u v → slice x y = slice u v

def OriginalConjecture : Prop := ClassifiedFrom 0

def Statement : Prop := ¬ ClassifiedFrom 0 ∧ (∀ k, ClassifiedFrom k ↔ 3 ≤ k)

example : win 0 [] = true := by decide +kernel
example : smaller 1 = [0] := by decide
example : smaller 2 = [1, 0] := by decide
example : smaller 3 = [2] := by decide
example : smaller 5 = [4, 2, 1] := by decide
example : win 1 [1] = false := by decide +kernel
example : win 2 [2] = true := by decide +kernel

end Spec
