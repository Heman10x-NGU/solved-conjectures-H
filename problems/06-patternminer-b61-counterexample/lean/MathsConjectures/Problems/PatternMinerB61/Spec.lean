module

public import Init

@[expose] public section

namespace Spec

/-- A permutation of `Fin m`, packaged with its two-sided inverse. -/
structure Perm (m : Nat) where
  f : Fin m → Fin m
  inv : Fin m → Fin m
  left_inv : ∀ i, inv (f i) = i
  right_inv : ∀ i, f (inv i) = i

theorem Perm.ext {m : Nat} {p q : Perm m} (h : ∀ i, p.f i = q.f i) : p = q := by
  have hf : p.f = q.f := funext h
  have hinv : p.inv = q.inv := by
    funext j
    have h1 : p.f (p.inv j) = j := p.right_inv j
    rw [hf] at h1
    have h2 := congrArg q.inv h1
    rw [q.left_inv] at h2
    exact h2
  cases p
  cases q
  cases hf
  cases hinv
  rfl

instance {m : Nat} : DecidableEq (Perm m) := fun p q =>
  if h : ∀ i : Fin m, p.f i = q.f i then
    isTrue (Perm.ext h)
  else
    isFalse (fun heq => h (fun i => by cases heq; rfl))

noncomputable def Perm.id (m : Nat) : Perm m where
  f := fun i => i
  inv := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

noncomputable def Perm.symm {m : Nat} (p : Perm m) : Perm m where
  f := p.inv
  inv := p.f
  left_inv := p.right_inv
  right_inv := p.left_inv

noncomputable def Perm.comp {m : Nat} (p q : Perm m) : Perm m where
  f := fun i => p.f (q.f i)
  inv := fun i => q.inv (p.inv i)
  left_inv := fun i => by rw [p.left_inv, q.left_inv]
  right_inv := fun i => by rw [q.right_inv, p.right_inv]

noncomputable def swapFin {m : Nat} (a b i : Fin m) : Fin m :=
  if i = a then b else if i = b then a else i

private theorem swapFin_invol {m : Nat} (a b i : Fin m) : swapFin a b (swapFin a b i) = i := by
  unfold swapFin
  by_cases h1 : i = a
  · subst h1; by_cases h2 : b = i <;> simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Right multiplication by the transposition `(a, b)`: swaps positions `a` and `b`. -/
noncomputable def swapPos {m : Nat} (p : Perm m) (a b : Fin m) : Perm m where
  f := fun i => p.f (swapFin a b i)
  inv := fun j => swapFin a b (p.inv j)
  left_inv := fun i => by rw [p.left_inv, swapFin_invol]
  right_inv := fun j => by rw [swapFin_invol, p.right_inv]

/-- Right multiplication by the simple transposition `s = (s, s + 1)`. -/
noncomputable def swapAdj {m : Nat} (p : Perm m) (s : Fin (m - 1)) : Perm m :=
  swapPos p ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩

/-- Coxeter length (number of inversions) of a type-A permutation. -/
noncomputable def invLen {m : Nat} (p : Perm m) : Nat :=
  (List.finRange m).foldl (fun acc i =>
    acc + (List.finRange m).countP (fun j => decide (i.val < j.val ∧ (p.f j).val < (p.f i).val))) 0

/-- Prefix rank entry `#{k ≤ i : p(k) ≥ j}` (0-based positions and values). -/
noncomputable def countPrefixGE {m : Nat} (p : Perm m) (i j : Fin m) : Nat :=
  (List.finRange m).countP (fun k => decide (k.val ≤ i.val ∧ j.val ≤ (p.f k).val))

/-- Type-A Bruhat order `x ≤ w` via the standard prefix-rank tableau criterion. -/
noncomputable def BruhatLe {m : Nat} (x w : Perm m) : Prop :=
  ∀ i j : Fin m, countPrefixGE x i j ≤ countPrefixGE w i j

/-- Strict prefix count `#{k < i : p(k) ≥ j}` used in Appendix B.4.3 cancellation `D_{x,w}(i, j)`. -/
noncomputable def countStrictPrefixGE {m : Nat} (p : Perm m) (i j : Fin m) : Nat :=
  (List.finRange m).countP (fun k => decide (k.val < i.val ∧ j.val ≤ (p.f k).val))

/-- Uncompressibility (Appendix B.4.3): no common entry `x(i) = w(i) = j` with `D_{x,w}(i, j) = 0`. -/
noncomputable def Uncompressible {m : Nat} (x w : Perm m) : Prop :=
  ∀ i : Fin m, x.f i = w.f i → countStrictPrefixGE w i (x.f i) ≠ countStrictPrefixGE x i (x.f i)

/-- A type-A Bruhat cover `u ⋖ v` by position transposition `(a, b)` with `a < b`. -/
noncomputable def IsBruhatCover {m : Nat} (u v : Perm m) (a b : Fin m) : Prop :=
  a.val < b.val ∧ (u.f a).val < (u.f b).val ∧
  (∀ c : Fin m, a.val < c.val → c.val < b.val → ¬ ((u.f a).val < (u.f c).val ∧ (u.f c).val < (u.f b).val)) ∧
  v = swapPos u a b

/-- A saturated Bruhat chain from `x` to `w`, labeled by its position transpositions. -/
noncomputable def IsSaturatedChain {m : Nat} : Perm m → Perm m → List (Fin m × Fin m) → Prop
  | x, w, [] => x = w
  | x, w, (a, b) :: rest =>
    IsBruhatCover x (swapPos x a b) a b ∧ IsSaturatedChain (swapPos x a b) w rest

/-- Connectivity of an undirected graph on `Fin m`: every proper nonempty cut crosses an edge. -/
noncomputable def GraphConnected (m : Nat) (edges : List (Fin m × Fin m)) : Prop :=
  ∀ A : Fin m → Bool, (∃ i : Fin m, A i = true) → (∃ j : Fin m, A j = false) →
    ∃ e ∈ edges, A e.1 ≠ A e.2

/-- Connected transposition graph (Appendix B.4.3, Lemma B.4.3): at least one saturated chain
    from `x` to `w` exists, and every saturated chain has a connected transposition graph on `[m]`. -/
noncomputable def AllChainsConnected {m : Nat} (x w : Perm m) : Prop :=
  (∃ ch, IsSaturatedChain x w ch) ∧ ∀ ch, IsSaturatedChain x w ch → GraphConnected m ch

noncomputable def iterFin {m : Nat} (f : Fin m → Fin m) : Nat → Fin m → Fin m
  | 0, x => x
  | k + 1, x => iterFin f k (f x)

/-- Number of cycles of `p` (including fixed points), counted via each cycle's unique minimal element. -/
noncomputable def cycleCount {m : Nat} (p : Perm m) : Nat :=
  (List.finRange m).countP (fun i =>
    (List.finRange m).all (fun t => decide (i.val ≤ (iterFin p.f t.val i).val)))

/-- Relative permutation `x⁻¹ w`. -/
noncomputable def relPerm {m : Nat} (x w : Perm m) : Perm m := x.symm.comp w

/-- Genus-zero condition `G(x, w) = (d - m - c + 2) / 2 = 0` for connected transposition graph (`k = 1`). -/
noncomputable def GenusZero {m : Nat} (x w : Perm m) : Prop :=
  invLen w - invLen x + 2 = m + cycleCount (relPerm x w)

/-- Polynomials in `ℤ[q]`, represented by their coefficient function `k ↦ [q^k] P(q)`. -/
abbrev Poly := Nat → Int

noncomputable def polyZero : Poly := fun _ => 0
noncomputable def polyOne : Poly := fun k => if k = 0 then 1 else 0
noncomputable def polyAdd (p q : Poly) : Poly := fun k => p k + q k
noncomputable def polySub (p q : Poly) : Poly := fun k => p k - q k
noncomputable def polyShift (d : Nat) (p : Poly) : Poly := fun k => if k < d then 0 else p (k - d)

noncomputable def polyMul (p q : Poly) : Poly := fun k =>
  (List.range (k + 1)).foldl (fun acc i => acc + p i * q (k - i)) 0

/-- Polynomial reversal `q^d P(q⁻¹)` for `deg P ≤ d`. -/
noncomputable def polyRev (d : Nat) (p : Poly) : Poly := fun k => if k ≤ d then p (d - k) else 0

/-- Insert the largest element `m` at position `k` in a permutation of `Fin m`. -/
noncomputable def insertPerm (m : Nat) (k : Fin (m + 1)) (p : Perm m) : Perm (m + 1) where
  f := fun i =>
    if h1 : i.val < k.val then
      ⟨(p.f ⟨i.val, by omega⟩).val, by omega⟩
    else if h2 : i.val = k.val then
      ⟨m, by omega⟩
    else
      ⟨(p.f ⟨i.val - 1, by omega⟩).val, by omega⟩
  inv := fun j =>
    if hj : j.val < m then
      let pos := p.inv ⟨j.val, hj⟩
      if pos.val < k.val then ⟨pos.val, by omega⟩ else ⟨pos.val + 1, by omega⟩
    else k
  left_inv := fun i => by
    by_cases h1 : i.val < k.val
    · have hlt : (p.f ⟨i.val, by omega⟩).val < m := (p.f ⟨i.val, by omega⟩).isLt
      simp only [h1, dite_true, hlt, p.left_inv]
      exact Fin.ext rfl
    · by_cases h2 : i.val = k.val
      · simp only [h2, dite_false, dite_true, Nat.lt_irrefl]
        exact Fin.ext h2.symm
      · have hlt : (p.f ⟨i.val - 1, by omega⟩).val < m := (p.f ⟨i.val - 1, by omega⟩).isLt
        have hnot : ¬ (i.val - 1 < k.val) := by omega
        simp only [h1, h2, dite_false, hlt, dite_true, p.left_inv, hnot, ite_false]
        apply Fin.ext; dsimp; omega
  right_inv := fun j => by
    by_cases hj : j.val < m
    · simp only [hj, dite_true]
      by_cases hp : (p.inv ⟨j.val, hj⟩).val < k.val
      · simp only [hp, ite_true, dite_true]
        have hr := congrArg Fin.val (p.right_inv ⟨j.val, hj⟩)
        exact Fin.ext hr
      · have hne : (p.inv ⟨j.val, hj⟩).val + 1 ≠ k.val := by omega
        have hnot : ¬ ((p.inv ⟨j.val, hj⟩).val + 1 < k.val) := by omega
        simp only [hp, ite_false, hnot, dite_false, hne]
        apply Fin.ext; dsimp
        exact congrArg Fin.val (p.right_inv ⟨j.val, hj⟩)
    · have hjm : j.val = m := by omega
      simp only [hj, dite_false, Nat.lt_irrefl, dite_true]
      exact Fin.ext hjm.symm

/-- Canonical enumeration of all `m!` permutations in `S_m`. -/
noncomputable def allPerms : (m : Nat) → List (Perm m)
  | 0 => [Perm.id 0]
  | m + 1 => (allPerms m).flatMap fun p => (List.finRange (m + 1)).map fun k => insertPerm m k p

/-- Standard basis element `T_y` in the Iwahori–Hecke algebra `H(S_m)`. -/
noncomputable def basisT {m : Nat} (y : Perm m) : Perm m → Poly := fun u => if u = y then polyOne else polyZero

/-- Right multiplication by `T_s` in the Iwahori–Hecke algebra `H(S_m)`:
    `T_y T_s = T_{ys}` if `ys > y`, and `q T_{ys} + (q - 1) T_y` if `ys < y`. -/
noncomputable def mulRight {m : Nat} (h : Perm m → Poly) (s : Fin (m - 1)) : Perm m → Poly := fun w =>
  let ws := swapAdj w s
  if (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val then
    fun k => h ws k + polyShift 1 (h w) k - h w k
  else
    polyShift 1 (h ws)

/-- Right multiplication by `q T_s⁻¹ = T_s - (q - 1)` in `H(S_m)`. -/
noncomputable def barStepRight {m : Nat} (h : Perm m → Poly) (s : Fin (m - 1)) : Perm m → Poly := fun w k =>
  mulRight h s w k - (polyShift 1 (h w) k - h w k)

/-- Least right descent `s` of `p`, if `p ≠ id`. -/
noncomputable def firstDescent {m : Nat} (p : Perm m) : Option (Fin (m - 1)) :=
  (List.finRange (m - 1)).find? fun s =>
    decide ((p.f ⟨s.val, by omega⟩).val > (p.f ⟨s.val + 1, by omega⟩).val)

/-- Recursive computation of `q^{ℓ(y)} \overline{T_y} = q^{ℓ(y)} T_{y⁻¹}⁻¹` in `H(S_m)`. -/
noncomputable def qBarTAux {m : Nat} : Nat → Perm m → Perm m → Poly
  | 0, y => basisT y
  | fuel + 1, y =>
    match firstDescent y with
    | none => basisT y
    | some s => barStepRight (qBarTAux fuel (swapAdj y s)) s

noncomputable def qBarT {m : Nat} (y : Perm m) : Perm m → Poly := qBarTAux (invLen y) y

/-- Kazhdan–Lusztig defining characterization (Kazhdan–Lusztig 1979 Theorem 1.1;
    Björner–Brenti 2005 Theorem 5.1.4): `P_{u,w}(q) ∈ ℤ[q]` vanishes outside `u ≤ w`,
    satisfies `P_{w,w} = 1`, `deg P_{u,w} ≤ (ℓ(w) - ℓ(u) - 1)/2` for `u < w`, and
    the Hecke bar-invariance equation `q^{ℓ(w)} \overline{C'_w} = C'_w`. -/
noncomputable def IsKLFamily (m : Nat) (P : Perm m → Perm m → Poly) : Prop :=
  (∀ u w, ¬ BruhatLe u w → P u w = polyZero) ∧
  (∀ w, P w w = polyOne) ∧
  (∀ u w, BruhatLe u w → u ≠ w → ∀ k, 2 * k ≥ invLen w - invLen u → P u w k = 0) ∧
  (∀ u w,
    (allPerms m).foldl
      (fun acc y => polyAdd acc (polyMul (polyRev (invLen w - invLen y) (P y w)) (qBarT y u)))
      polyZero = P u w)

/-- PatternMiner Conjecture B.6.1 (arXiv:2611.33966v1, Appendix B.6.2):
    "For every uncompressible type-A interval [x, w] with connected transposition graph
    and odd length d, if G(x, w) = 0, then [q^{(d-1)/2}] P_{x,w}(q) ≤ 1." -/
noncomputable def Statement : Prop :=
  ∀ (m : Nat) (x w : Perm m) (P : Perm m → Perm m → Poly),
    IsKLFamily m P →
    BruhatLe x w →
    Uncompressible x w →
    AllChainsConnected x w →
    (invLen w - invLen x) % 2 = 1 →
    GenusZero x w →
    P x w ((invLen w - invLen x - 1) / 2) ≤ 1

-- Compile-time sanity controls on S_2 and S_3
private noncomputable def s2Swap : Perm 2 := swapPos (Perm.id 2) ⟨0, by decide⟩ ⟨1, by decide⟩
example : invLen (Perm.id 2) = 0 := by decide
example : invLen s2Swap = 1 := by decide
example : BruhatLe (Perm.id 2) s2Swap := by intro i j; revert i j; decide
example : ¬ BruhatLe s2Swap (Perm.id 2) := by
  intro h; have h0 := h ⟨0, by decide⟩ ⟨1, by decide⟩; revert h0; decide
example : Uncompressible (Perm.id 2) s2Swap := by intro i hi; revert i hi; decide
example : ¬ Uncompressible (Perm.id 2) (Perm.id 2) := by
  intro h; exact h ⟨0, by decide⟩ rfl rfl
example : cycleCount (Perm.id 2) = 2 := by decide
example : cycleCount s2Swap = 1 := by decide
example : (allPerms 3).length = 6 := by decide
example : qBarT s2Swap (Perm.id 2) 0 = 1 ∧ qBarT s2Swap (Perm.id 2) 1 = -1 := by decide

end Spec
