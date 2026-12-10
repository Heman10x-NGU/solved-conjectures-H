module

public import Init
public import MathsConjectures.Problems.PatternMinerB61.HeckeKL

@[expose] public section

namespace PatternMinerB61
open Spec

/-! ### Section 1: Finite-list restriction of `permSum` -/

private theorem foldl_int_add_init' {α : Type} (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x), Int.add_assoc]

private theorem foldl_int_perm_eq' {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Int) :
    l1.foldl (fun acc x => acc + f x) 0 = l2.foldl (fun acc x => acc + f x) 0 := by
  induction hp with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init' _ f (f a), foldl_int_add_init' _ f (f a), ih]
  | swap a b l =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init' l f (f b + f a), foldl_int_add_init' l f (f a + f b)]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem foldl_polyAdd_apply {α : Type} (l : List α) (f : α → Poly) (init : Poly) (k : Nat) :
    (l.foldl (fun acc x => polyAdd acc (f x)) init) k =
    l.foldl (fun acc x => acc + f x k) (init k) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (polyAdd init (f a))

private theorem foldl_filter_eq_of_zero {α : Type} (l : List α) (p : α → Bool) (f : α → Int)
    (h0 : ∀ x ∈ l, p x = false → f x = 0) :
    l.foldl (fun acc x => acc + f x) 0 = (l.filter p).foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.filter_cons, Int.zero_add]
    have ht := ih (fun x hx hpx => h0 x (List.mem_cons_of_mem a hx) hpx)
    cases hpa : p a
    · have ha0 : f a = 0 := h0 a (List.mem_cons_self ..) hpa
      rw [ha0]; simp only [Bool.false_eq_true, ite_false]; exact ht
    · simp only [ite_true, List.foldl_cons, Int.zero_add]
      rw [foldl_int_add_init' t f (f a), foldl_int_add_init' (t.filter p) f (f a), ht]

theorem permSum_eq_listSum {m : Nat} (f : Perm m → Poly) (L : List (Perm m))
    (hnd : L.Nodup) (hcov : ∀ z, f z ≠ polyZero → z ∈ L) :
    permSum f = L.foldl (fun acc z => polyAdd acc (f z)) polyZero := by
  let p : Perm m → Bool := fun z => decide (z ∈ L)
  let L' := (allPerms m).filter p
  have hnd' : L'.Nodup := (allPerms_nodup m).filter p
  have hperm : L'.Perm L :=
    (List.perm_ext_iff_of_nodup hnd' hnd).mpr fun z => by
      simp only [L', List.mem_filter, p, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨allPerms_complete m z, h⟩⟩
  apply poly_ext; intro k
  rw [permSum_apply, foldl_polyAdd_apply]
  have h0 : ∀ z ∈ allPerms m, p z = false → f z k = 0 := by
    intro z _ hpz
    have hnot : z ∉ L := by simp only [p, decide_eq_false_iff_not] at hpz; exact hpz
    have hf0 : f z = polyZero := by
      by_cases h : f z = polyZero
      · exact h
      · exact False.elim (hnot (hcov z h))
    rw [hf0]; rfl
  rw [foldl_filter_eq_of_zero (allPerms m) p (fun z => f z k) h0]
  exact foldl_int_perm_eq' hperm (fun z => f z k)

/-! ### Section 2: Compact `List Int` polynomials -/

abbrev PolyL := List Int

noncomputable def polyOfList (l : PolyL) : Poly := fun k => l.getD k 0

noncomputable def polyAddL : PolyL → PolyL → PolyL
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAddL ps qs

noncomputable def polyNegL : PolyL → PolyL
  | [] => []
  | b :: qs => (-b) :: polyNegL qs

noncomputable def polySubL : PolyL → PolyL → PolyL
  | [], q => polyNegL q
  | p, [] => p
  | a :: ps, b :: qs => (a - b) :: polySubL ps qs

noncomputable def polyShiftL : Nat → PolyL → PolyL
  | 0, p => p
  | s + 1, p => 0 :: polyShiftL s p

noncomputable def polyScaleL (c : Int) (p : PolyL) : PolyL := p.map (c * ·)

noncomputable def polyIsZeroL : PolyL → Bool
  | [] => true
  | b :: qs => (b == 0) && polyIsZeroL qs

noncomputable def polyEqL : PolyL → PolyL → Bool
  | [], q => polyIsZeroL q
  | a :: ps, [] => (a == 0) && polyIsZeroL ps
  | a :: ps, b :: qs => (a == b) && polyEqL ps qs

private theorem getD_nil_zero (k : Nat) : ([] : List Int).getD k 0 = 0 := by
  cases k <;> rfl

theorem polyOfList_nil : polyOfList [] = polyZero :=
  poly_ext fun k => getD_nil_zero k

theorem polyOfList_one : polyOfList [1] = polyOne := by
  apply poly_ext; intro k; cases k with
  | zero => rfl
  | succ k => simp [polyOfList, polyOne]

theorem polyOfList_add (p q : PolyL) :
    polyOfList (polyAddL p q) = polyAdd (polyOfList p) (polyOfList q) := by
  induction p generalizing q with
  | nil =>
    apply poly_ext; intro k; simp [polyAddL, polyAdd, polyOfList]
  | cons a ps ih =>
    cases q with
    | nil =>
      apply poly_ext; intro k; simp [polyAddL, polyAdd, polyOfList]
    | cons b qs =>
      apply poly_ext; intro k; cases k with
      | zero => rfl
      | succ k => exact congrFun (ih qs) k

theorem polyOfList_sub (p q : PolyL) :
    polyOfList (polySubL p q) = polySub (polyOfList p) (polyOfList q) := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => apply poly_ext; intro k; simp [polySubL, polyNegL, polySub, polyOfList]
    | cons b qs ihq =>
      apply poly_ext; intro k; cases k with
      | zero => simp [polySubL, polyNegL, polySub, polyOfList]
      | succ k => exact congrFun ihq k
  | cons a ps ih =>
    cases q with
    | nil =>
      apply poly_ext; intro k; simp [polySubL, polySub, polyOfList]
    | cons b qs =>
      apply poly_ext; intro k; cases k with
      | zero => rfl
      | succ k => exact congrFun (ih qs) k

theorem polyOfList_shift (s : Nat) (p : PolyL) :
    polyOfList (polyShiftL s p) = polyShift s (polyOfList p) := by
  induction s with
  | zero =>
    apply poly_ext; intro k; simp [polyShiftL, polyShift]
  | succ s ih =>
    apply poly_ext; intro k; cases k with
    | zero => simp [polyShiftL, polyShift, polyOfList]
    | succ k =>
      have hk := congrFun ih k
      simp only [polyShiftL, polyOfList, List.getD_cons_succ] at hk ⊢
      rw [hk]; unfold polyShift
      by_cases h : k < s
      · have h' : k + 1 < s + 1 := by omega
        simp [h, h']
      · have h' : ¬ (k + 1 < s + 1) := by omega
        have hs : k + 1 - (s + 1) = k - s := by omega
        simp [h, h', hs]

theorem polyOfList_scale (c : Int) (p : PolyL) :
    polyOfList (polyScaleL c p) = polyScale c (polyOfList p) := by
  induction p with
  | nil =>
    apply poly_ext; intro k; simp [polyScaleL, polyScale, polyOfList]
  | cons a ps ih =>
    apply poly_ext; intro k; cases k with
    | zero => rfl
    | succ k => exact congrFun ih k

private theorem polyIsZeroL_sound {q : PolyL} (h : polyIsZeroL q = true) :
    polyOfList q = polyZero := by
  induction q with
  | nil => exact polyOfList_nil
  | cons b qs ih =>
    simp only [polyIsZeroL, Bool.and_eq_true, beq_iff_eq] at h
    apply poly_ext; intro k; cases k with
    | zero => simp [polyOfList, polyZero, h.1]
    | succ k => exact congrFun (ih h.2) k

theorem polyEqL_sound {p q : PolyL} (h : polyEqL p q = true) :
    polyOfList p = polyOfList q := by
  induction p generalizing q with
  | nil =>
    rw [polyOfList_nil, polyIsZeroL_sound h]
  | cons a ps ih =>
    cases q with
    | nil =>
      simp only [polyEqL, Bool.and_eq_true, beq_iff_eq] at h
      rw [polyOfList_nil]
      apply poly_ext; intro k; cases k with
      | zero => simp [polyOfList, polyZero, h.1]
      | succ k => exact congrFun (polyIsZeroL_sound h.2) k
    | cons b qs =>
      simp only [polyEqL, Bool.and_eq_true, beq_iff_eq] at h
      apply poly_ext; intro k; cases k with
      | zero => simp [polyOfList, h.1]
      | succ k => exact congrFun (ih h.2) k

/-! ### Section 3: Packed 44-bit `Perm 11` codec and bitwise semantics -/

noncomputable def pow16 : Nat → Nat
  | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | 5 => 1048576
  | 6 => 16777216 | 7 => 268435456 | 8 => 4294967296 | 9 => 68719476736
  | 10 => 1099511627776 | n => 2 ^ (4 * n)

private theorem pow16_eq (i : Nat) : pow16 i = 2 ^ (4 * i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

noncomputable def getP (p i : Nat) : Nat := (p / pow16 i) % 16

noncomputable def setP (p i val : Nat) : Nat := p ||| (val <<< (4 * i))

noncomputable def swapPosP (p a b : Nat) : Nat :=
  if a == b then p
  else
    let d := (getP p a) ^^^ (getP p b)
    p ^^^ (d <<< (4 * a)) ^^^ (d <<< (4 * b))

noncomputable def swapAdjP (p s : Nat) : Nat := swapPosP p s (s + 1)

noncomputable def invPermStep (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => invPermStep p rem (i + 1) (acc ||| (i <<< (4 * getP p i)))

noncomputable def invPermAux (p i acc : Nat) : Nat := invPermStep p (11 - i) i acc

private theorem invPermAux_eq (p i acc : Nat) :
    invPermAux p i acc =
      if i < 11 then invPermAux p (i + 1) (acc ||| (i <<< (4 * getP p i))) else acc := by
  unfold invPermAux
  by_cases h : i < 11
  · rw [show 11 - i = (11 - (i + 1)) + 1 by omega, invPermStep]; simp [h]
  · rw [show 11 - i = 0 by omega, invPermStep]; simp [h]

noncomputable def invPerm (p : Nat) : Nat := invPermAux p 0 0

noncomputable def swapLeftP (p t : Nat) : Nat := invPerm (swapAdjP (invPerm p) t)

noncomputable def invLenInner (p i : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, j, acc => invLenInner p i rem (j + 1) (if getP p i > getP p j then acc + 1 else acc)

noncomputable def invLenOuter (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => invLenOuter p rem (i + 1) (invLenInner p i (11 - (i + 1)) (i + 1) acc)

noncomputable def invLenAuxP (p i j acc : Nat) : Nat :=
  if i < 11 then invLenOuter p (10 - i) (i + 1) (invLenInner p i (11 - j) j acc) else acc

private theorem invLenAuxP_eq (p i j acc : Nat) :
    invLenAuxP p i j acc =
      if i < 11 then
        if j < 11 then invLenAuxP p i (j + 1) (if getP p i > getP p j then acc + 1 else acc)
        else invLenAuxP p (i + 1) (i + 2) acc
      else acc := by
  unfold invLenAuxP
  by_cases hi : i < 11
  · simp only [hi, ite_true]
    by_cases hj : j < 11
    · simp only [hj, ite_true]
      rw [show 11 - j = (11 - (j + 1)) + 1 by omega, invLenInner]
    · simp only [hj, ite_false]
      rw [show 11 - j = 0 by omega, invLenInner]
      by_cases hi1 : i + 1 < 11
      · simp only [hi1, ite_true]
        rw [show 10 - i = (10 - (i + 1)) + 1 by omega, invLenOuter]
      · simp only [hi1, ite_false]
        rw [show 10 - i = 0 by omega, invLenOuter]
  · simp [hi]

noncomputable def invLenP (p : Nat) : Nat := invLenAuxP p 0 1 0

noncomputable def drMaskStep (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => drMaskStep p rem (i + 1) (if getP p i > getP p (i + 1) then acc ||| (1 <<< i) else acc)

noncomputable def drMaskAux (p i acc : Nat) : Nat := drMaskStep p (10 - i) i acc

private theorem drMaskAux_eq (p i acc : Nat) :
    drMaskAux p i acc =
      if i < 10 then drMaskAux p (i + 1) (if getP p i > getP p (i + 1) then acc ||| (1 <<< i) else acc)
      else acc := by
  unfold drMaskAux
  by_cases h : i < 10
  · rw [show 10 - i = (10 - (i + 1)) + 1 by omega, drMaskStep]; simp [h]
  · rw [show 10 - i = 0 by omega, drMaskStep]; simp [h]

noncomputable def drMask (p : Nat) : Nat := drMaskAux p 0 0

noncomputable def dlMask (p : Nat) : Nat := drMask (invPerm p)

noncomputable def isValidPermStep (p ip : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    let v := getP p i
    let vi := getP ip i
    (v < 11) && (vi < 11) && (getP ip v == i) && (getP p vi == i) && isValidPermStep p ip rem (i + 1)

noncomputable def isValidPermAux (p ip i : Nat) : Bool := isValidPermStep p ip (11 - i) i

private theorem isValidPermAux_eq (p ip i : Nat) :
    isValidPermAux p ip i =
      if i < 11 then
        let v := getP p i
        let vi := getP ip i
        (v < 11) && (vi < 11) && (getP ip v == i) && (getP p vi == i) && isValidPermAux p ip (i + 1)
      else true := by
  unfold isValidPermAux
  by_cases h : i < 11
  · rw [show 11 - i = (11 - (i + 1)) + 1 by omega, isValidPermStep]; simp [h]
  · rw [show 11 - i = 0 by omega, isValidPermStep]; simp [h]

noncomputable def isValidPerm (p : Nat) : Bool :=
  let ip := invPerm p
  (p >>> 44 == 0) && (ip >>> 44 == 0) && isValidPermAux p ip 0

noncomputable def packPerm (q : Perm 11) : Nat :=
  (q.f ⟨0, by omega⟩).val |||
  ((q.f ⟨1, by omega⟩).val <<< 4) |||
  ((q.f ⟨2, by omega⟩).val <<< 8) |||
  ((q.f ⟨3, by omega⟩).val <<< 12) |||
  ((q.f ⟨4, by omega⟩).val <<< 16) |||
  ((q.f ⟨5, by omega⟩).val <<< 20) |||
  ((q.f ⟨6, by omega⟩).val <<< 24) |||
  ((q.f ⟨7, by omega⟩).val <<< 28) |||
  ((q.f ⟨8, by omega⟩).val <<< 32) |||
  ((q.f ⟨9, by omega⟩).val <<< 36) |||
  ((q.f ⟨10, by omega⟩).val <<< 40)

/-! #### Bitwise helper lemmas -/

private theorem testBit_lt_of_lt_16 {v k : Nat} (hv : v < 16) (hk : 4 ≤ k) : v.testBit k = false := by
  apply Nat.testBit_lt_two_pow
  have h16 : 16 ≤ 2 ^ k := by
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  omega

private theorem testBit_getP (p i k : Nat) :
    (getP p i).testBit k = (decide (k < 4) && p.testBit (4 * i + k)) := by
  have hdef : getP p i = (p >>> (4 * i)) &&& 15 := by
    unfold getP
    rw [pow16_eq, ← Nat.shiftRight_eq_div_pow, show (16 : Nat) = 2 ^ 4 from rfl,
        ← Nat.and_two_pow_sub_one_eq_mod _ 4]
  rw [hdef, Nat.testBit_and, Nat.testBit_shiftRight]
  have h15 : (15 : Nat).testBit k = decide (k < 4) := by
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | k + 4 =>
      have : (15 : Nat).testBit (k + 4) = false := testBit_lt_of_lt_16 (by omega) (by omega)
      simp [this]
  rw [h15, Bool.and_comm]

private theorem testBit_shiftLeft_nibble {v i k : Nat} (hv : v < 16) :
    (v <<< (4 * i)).testBit k =
      if 4 * i ≤ k ∧ k < 4 * i + 4 then v.testBit (k - 4 * i) else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases h1 : 4 * i ≤ k
  · by_cases h2 : k < 4 * i + 4
    · simp [h1, h2]
    · simp only [h1, h2, and_false, ite_false, decide_true, Bool.true_and]
      exact testBit_lt_of_lt_16 hv (by omega)
  · simp [h1]

private theorem getP_lt_16 (p i : Nat) : getP p i < 16 := by
  unfold getP; exact Nat.mod_lt _ (by omega)

private theorem lt_pow44_of_shift_zero {p : Nat} (h : (p >>> 44 == 0) = true) :
    ∀ k, 44 ≤ k → p.testBit k = false := by
  simp only [beq_iff_eq] at h
  intro k hk
  have : (p >>> 44).testBit (k - 44) = false := by rw [h]; simp
  rw [Nat.testBit_shiftRight] at this
  have heq : 44 + (k - 44) = k := by omega
  rwa [heq] at this

private theorem testBit_eq_getP {p k : Nat} (hk : k < 44) :
    p.testBit k = (getP p (k / 4)).testBit (k % 4) := by
  rw [testBit_getP]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
  have heq : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
  simp [hlt, heq]

theorem eq_of_getP_eq {p q : Nat}
    (hp : (p >>> 44 == 0) = true) (hq : (q >>> 44 == 0) = true)
    (heq : ∀ i < 11, getP p i = getP q i) : p = q := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 44
  · rw [testBit_eq_getP hk, testBit_eq_getP hk, heq (k / 4) (by omega)]
  · rw [lt_pow44_of_shift_zero hp k (by omega), lt_pow44_of_shift_zero hq k (by omega)]

theorem getP_setP {p i val j : Nat} (hval : val < 16) (hzero : getP p i = 0) :
    getP (setP p i val) j = if j = i then val else getP p j := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_getP]
  unfold setP
  rw [Nat.testBit_or, testBit_shiftLeft_nibble hval]
  by_cases hk : k < 4
  · by_cases hji : j = i
    · subst hji
      have hrange : 4 * j ≤ 4 * j + k ∧ 4 * j + k < 4 * j + 4 := by omega
      have hsub : 4 * j + k - 4 * j = k := by omega
      have hp0 : p.testBit (4 * j + k) = false := by
        have := congrArg (fun x => x.testBit k) hzero
        rw [testBit_getP] at this; simp [hk] at this; exact this
      simp [hk, hrange, hsub, hp0]
    · have hnot : ¬ (4 * i ≤ 4 * j + k ∧ 4 * j + k < 4 * i + 4) := by omega
      simp [hk, hji, hnot, testBit_getP]
  · have hk4 : 4 ≤ k := by omega
    by_cases hji : j = i
    · subst hji; simp [hk, testBit_lt_of_lt_16 hval hk4]
    · simp [hk, hji, testBit_getP]

theorem setP_shift44 {p i val : Nat} (hp : (p >>> 44 == 0) = true) (hi : i < 11) (hval : val < 16) :
    ((setP p i val) >>> 44 == 0) = true := by
  simp only [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_shiftRight, Nat.zero_testBit]
  unfold setP
  rw [Nat.testBit_or, lt_pow44_of_shift_zero hp (44 + k) (by omega), testBit_shiftLeft_nibble hval]
  have hnot : ¬ (4 * i ≤ 44 + k ∧ 44 + k < 4 * i + 4) := by omega
  simp [hnot]

private theorem testBit_packPerm_lt (q : Perm 11) (i : Fin 11) (k : Nat) (hk : k < 4) :
    (packPerm q).testBit (4 * i.val + k) = (q.f i).val.testBit k := by
  have hlt : ∀ j : Fin 11, (q.f j).val < 16 := fun j => by omega
  have hsh : ∀ (c : Nat) (j : Fin 11), ((q.f j).val <<< (4 * c)).testBit (4 * i.val + k) =
      if c = i.val then (q.f j).val.testBit k else false := by
    intro c j
    rw [testBit_shiftLeft_nibble (hlt j)]
    by_cases hc : c = i.val
    · rw [hc]
      have h1 : 4 * i.val ≤ 4 * i.val + k ∧ 4 * i.val + k < 4 * i.val + 4 := by omega
      have h2 : 4 * i.val + k - 4 * i.val = k := by omega
      simp [h1, h2]
    · have h1 : ¬ (4 * c ≤ 4 * i.val + k ∧ 4 * i.val + k < 4 * c + 4) := by omega
      simp [hc, h1]
  unfold packPerm
  simp only [Nat.testBit_or, hsh 1, hsh 2, hsh 3, hsh 4, hsh 5, hsh 6, hsh 7, hsh 8, hsh 9, hsh 10]
  clear hsh
  have h0 : ∀ n, 4 ≤ n → (q.f 0).val.testBit n = false := fun n hn =>
    testBit_lt_of_lt_16 (hlt 0) hn
  rcases i with ⟨iv, hi⟩
  revert hi
  match iv with
  | 0 => intro _; simp
  | 1 => intro _; simp [h0 (4 + k) (by omega)]
  | 2 => intro _; simp [h0 (8 + k) (by omega)]
  | 3 => intro _; simp [h0 (12 + k) (by omega)]
  | 4 => intro _; simp [h0 (16 + k) (by omega)]
  | 5 => intro _; simp [h0 (20 + k) (by omega)]
  | 6 => intro _; simp [h0 (24 + k) (by omega)]
  | 7 => intro _; simp [h0 (28 + k) (by omega)]
  | 8 => intro _; simp [h0 (32 + k) (by omega)]
  | 9 => intro _; simp [h0 (36 + k) (by omega)]
  | 10 => intro _; simp [h0 (40 + k) (by omega)]
  | _ + 11 => intro hi; omega

theorem getP_packPerm (q : Perm 11) (i : Fin 11) : getP (packPerm q) i.val = (q.f i).val := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_getP]
  by_cases hk : k < 4
  · simp only [hk, decide_true, Bool.true_and]; exact testBit_packPerm_lt q i k hk
  · have hk4 : 4 ≤ k := by omega
    simp [hk, testBit_lt_of_lt_16 (by omega : (q.f i).val < 16) hk4]

theorem packPerm_shift44 (q : Perm 11) : ((packPerm q) >>> 44 == 0) = true := by
  simp only [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_shiftRight, Nat.zero_testBit]
  have hlt : ∀ j : Fin 11, (q.f j).val < 16 := fun j => by omega
  have hsh : ∀ (c : Nat) (j : Fin 11), c ≤ 10 → ((q.f j).val <<< (4 * c)).testBit (44 + k) = false := by
    intro c j hc
    rw [testBit_shiftLeft_nibble (hlt j)]
    have : ¬ (4 * c ≤ 44 + k ∧ 44 + k < 4 * c + 4) := by omega
    simp [this]
  have h0 : (q.f ⟨0, by omega⟩).val.testBit (44 + k) = false := testBit_lt_of_lt_16 (hlt _) (by omega)
  unfold packPerm
  simp only [Nat.testBit_or, h0, hsh 1 _ (by omega), hsh 2 _ (by omega), hsh 3 _ (by omega),
             hsh 4 _ (by omega), hsh 5 _ (by omega), hsh 6 _ (by omega), hsh 7 _ (by omega),
             hsh 8 _ (by omega), hsh 9 _ (by omega), hsh 10 _ (by omega), Bool.or_false]

theorem getP_swapPosP {p a b j : Nat} (ha : a < 11) (hb : b < 11) (hj : j < 11) :
    getP (swapPosP p a b) j = if j = a then getP p b else if j = b then getP p a else getP p j := by
  unfold swapPosP
  by_cases hab : a = b
  · subst hab; simp only [beq_self_eq_true, ite_true]
    by_cases hja : j = a <;> simp [hja]
  · simp only [beq_iff_eq, hab, ite_false]
    have hd16 : (getP p a ^^^ getP p b) < 16 := by
      have ha16 := getP_lt_16 p a; have hb16 := getP_lt_16 p b
      exact Nat.xor_lt_two_pow (n := 4) ha16 hb16
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_getP, Nat.testBit_xor, Nat.testBit_xor,
        testBit_shiftLeft_nibble hd16, testBit_shiftLeft_nibble hd16]
    by_cases hk : k < 4
    · by_cases hja : j = a
      · subst hja
        have h1 : 4 * j ≤ 4 * j + k ∧ 4 * j + k < 4 * j + 4 := by omega
        have h2 : ¬ (4 * b ≤ 4 * j + k ∧ 4 * j + k < 4 * b + 4) := by omega
        have hsub : 4 * j + k - 4 * j = k := by omega
        simp only [hk, decide_true, Bool.true_and, h1, h2, ite_true, ite_false, hsub,
                   Bool.bne_false, Nat.testBit_xor, testBit_getP]
        cases p.testBit (4 * j + k) <;> cases p.testBit (4 * b + k) <;> rfl
      · by_cases hjb : j = b
        · subst hjb
          have h1 : ¬ (4 * a ≤ 4 * j + k ∧ 4 * j + k < 4 * a + 4) := by omega
          have h2 : 4 * j ≤ 4 * j + k ∧ 4 * j + k < 4 * j + 4 := by omega
          have hsub : 4 * j + k - 4 * j = k := by omega
          simp only [hk, decide_true, Bool.true_and, hja, h1, h2, ite_true, ite_false, hsub,
                     Bool.bne_false, Nat.testBit_xor, testBit_getP]
          cases p.testBit (4 * j + k) <;> cases p.testBit (4 * a + k) <;> rfl
        · have h1 : ¬ (4 * a ≤ 4 * j + k ∧ 4 * j + k < 4 * a + 4) := by omega
          have h2 : ¬ (4 * b ≤ 4 * j + k ∧ 4 * j + k < 4 * b + 4) := by omega
          simp [hk, hja, hjb, h1, h2, testBit_getP]
    · by_cases hja : j = a
      · simp only [hja, ite_true, hk, decide_false, Bool.false_and, testBit_getP]
      · by_cases hjb : j = b <;> simp only [hja, hjb, Ne.symm hab, ite_true, ite_false, hk, decide_false, Bool.false_and, testBit_getP]

theorem swapPosP_shift44 {p a b : Nat} (hp : (p >>> 44 == 0) = true) (ha : a < 11) (hb : b < 11) :
    ((swapPosP p a b) >>> 44 == 0) = true := by
  unfold swapPosP
  by_cases hab : a = b
  · simp [hab, hp]
  · simp only [beq_iff_eq, hab, ite_false]
    have hd16 : (getP p a ^^^ getP p b) < 16 :=
      Nat.xor_lt_two_pow (n := 4) (getP_lt_16 p a) (getP_lt_16 p b)
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_shiftRight, Nat.zero_testBit, Nat.testBit_xor, Nat.testBit_xor,
        lt_pow44_of_shift_zero hp (44 + k) (by omega),
        testBit_shiftLeft_nibble hd16, testBit_shiftLeft_nibble hd16]
    have h1 : ¬ (4 * a ≤ 44 + k ∧ 44 + k < 4 * a + 4) := by omega
    have h2 : ¬ (4 * b ≤ 44 + k ∧ 44 + k < 4 * b + 4) := by omega
    simp [h1, h2]

theorem invPerm_packPerm (q : Perm 11) : invPerm (packPerm q) = packPerm q.symm := by
  unfold invPerm
  have haux : ∀ i acc, i ≤ 11 →
      (acc >>> 44 == 0) = true →
      (∀ a : Fin 11, a.val < i → getP acc (q.f a).val = a.val) →
      (∀ a : Fin 11, i ≤ a.val → getP acc (q.f a).val = 0) →
      invPermAux (packPerm q) i acc = packPerm q.symm := by
    intro i
    suffices hs : ∀ rem i acc, 11 - i = rem → i ≤ 11 →
        (acc >>> 44 == 0) = true →
        (∀ a : Fin 11, a.val < i → getP acc (q.f a).val = a.val) →
        (∀ a : Fin 11, i ≤ a.val → getP acc (q.f a).val = 0) →
        invPermAux (packPerm q) i acc = packPerm q.symm from fun acc hi => hs (11 - i) i acc rfl hi
    intro rem
    induction rem with
    | zero =>
      intro i acc hrem hi hsh hlt _
      rw [invPermAux_eq]
      have hnot : ¬ (i < 11) := by omega
      simp only [hnot, ite_false]
      apply eq_of_getP_eq hsh (packPerm_shift44 q.symm)
      intro j hj
      have hqf := hlt (q.inv ⟨j, hj⟩) (by have := (q.inv ⟨j, hj⟩).isLt; omega)
      rw [q.right_inv] at hqf
      rw [getP_packPerm q.symm ⟨j, hj⟩]
      exact hqf
    | succ rem ih =>
      intro i acc hrem hi hsh hlt hge
      rw [invPermAux_eq]
      have hilt : i < 11 := by omega
      simp only [hilt, ite_true]
      have hgpi : getP (packPerm q) i = (q.f ⟨i, hilt⟩).val := getP_packPerm q ⟨i, hilt⟩
      rw [hgpi]
      have hzero : getP acc (q.f ⟨i, hilt⟩).val = 0 := hge ⟨i, hilt⟩ (Nat.le_refl i)
      change invPermAux (packPerm q) (i + 1) (setP acc (q.f ⟨i, hilt⟩).val i) = packPerm q.symm
      apply ih (i + 1) (setP acc (q.f ⟨i, hilt⟩).val i) (by omega) (by omega)
        (setP_shift44 hsh (q.f ⟨i, hilt⟩).isLt (by omega))
      · intro a ha
        rw [getP_setP (by omega) hzero]
        by_cases heq : (q.f a).val = (q.f ⟨i, hilt⟩).val
        · have hae : a = ⟨i, hilt⟩ := by
            have := congrArg q.inv (Fin.ext heq); rwa [q.left_inv, q.left_inv] at this
          have := congrArg Fin.val hae; dsimp at this; simp [heq, this]
        · simp only [heq, ite_false]
          have hne : a.val ≠ i := fun e => heq (by rw [show a = ⟨i, hilt⟩ from Fin.ext e])
          exact hlt a (by omega)
      · intro a ha
        rw [getP_setP (by omega) hzero]
        have hne : (q.f a).val ≠ (q.f ⟨i, hilt⟩).val := fun e => by
          have := congrArg q.inv (Fin.ext e); rw [q.left_inv, q.left_inv] at this
          have := congrArg Fin.val this; dsimp at this; omega
        simp only [hne, ite_false]
        exact hge a (by omega)
  exact haux 0 0 (by omega) rfl (fun a ha => by omega) (fun _ _ => by simp [getP])

theorem isValidPerm_packPerm (q : Perm 11) : isValidPerm (packPerm q) = true := by
  unfold isValidPerm
  rw [invPerm_packPerm q]
  simp only [packPerm_shift44, Bool.true_and]
  suffices h : ∀ rem i, 11 - i = rem → i ≤ 11 → isValidPermAux (packPerm q) (packPerm q.symm) i = true from
    h 11 0 rfl (by omega)
  intro rem
  induction rem with
  | zero =>
    intro i hrem hi
    rw [isValidPermAux_eq]
    have hnot : ¬ (i < 11) := by omega
    simp [hnot]
  | succ rem ih =>
    intro i hrem hi; rw [isValidPermAux_eq]
    have hilt : i < 11 := by omega
    simp only [hilt, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have h1 := getP_packPerm q ⟨i, hilt⟩
    have h2 := getP_packPerm q.symm ⟨i, hilt⟩
    have h3 : getP (packPerm q.symm) (q.f ⟨i, hilt⟩).val = i := by
      have := getP_packPerm q.symm (q.f ⟨i, hilt⟩)
      show getP (packPerm q.symm) (q.f ⟨i, hilt⟩).val = i
      rw [this]; exact congrArg Fin.val (q.left_inv ⟨i, hilt⟩)
    have h4 : getP (packPerm q) (q.inv ⟨i, hilt⟩).val = i := by
      have := getP_packPerm q (q.inv ⟨i, hilt⟩)
      rw [this]; exact congrArg Fin.val (q.right_inv ⟨i, hilt⟩)
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ih (i + 1) (by omega) (by omega)⟩
    · rw [h1]; exact (q.f ⟨i, hilt⟩).isLt
    · rw [h2]; exact (q.inv ⟨i, hilt⟩).isLt
    · rw [h1]; exact h3
    · rw [h2]; exact h4

theorem isValidPermAux_spec {p ip : Nat} (h : isValidPermAux p ip 0 = true) :
    ∀ i < 11, getP p i < 11 ∧ getP ip i < 11 ∧ getP ip (getP p i) = i ∧ getP p (getP ip i) = i := by
  suffices hs : ∀ rem k, 11 - k = rem → k ≤ 11 → isValidPermAux p ip k = true →
      ∀ i, k ≤ i → i < 11 → getP p i < 11 ∧ getP ip i < 11 ∧ getP ip (getP p i) = i ∧ getP p (getP ip i) = i from
    fun i hi => hs 11 0 rfl (by omega) h i (by omega) hi
  intro rem
  induction rem with
  | zero => intro k hrem _ _ i hki hi; omega
  | succ rem ih =>
    intro k hrem hk haux i hki hi
    rw [isValidPermAux_eq] at haux
    have hklt : k < 11 := by omega
    simp only [hklt, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at haux
    by_cases heq : i = k
    · subst heq; exact ⟨haux.1.1.1.1, haux.1.1.1.2, haux.1.1.2, haux.1.2⟩
    · exact ih (k + 1) (by omega) (by omega) haux.2 i (by omega) hi

noncomputable def unpackPerm (p : Nat) (hp : isValidPerm p = true) : Perm 11 :=
  let hspec := isValidPermAux_spec ((Bool.and_eq_true _ _).mp hp).2
  { f := fun i => ⟨getP p i.val, (hspec i.val i.isLt).1⟩
    inv := fun j => ⟨getP (invPerm p) j.val, (hspec j.val j.isLt).2.1⟩
    left_inv := fun i => Fin.ext (hspec i.val i.isLt).2.2.1
    right_inv := fun j => Fin.ext (hspec j.val j.isLt).2.2.2 }

theorem packPerm_unpackPerm (p : Nat) (hp : isValidPerm p = true) :
    packPerm (unpackPerm p hp) = p := by
  have hp44 : (p >>> 44 == 0) = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hp).1).1
  apply eq_of_getP_eq (packPerm_shift44 _) hp44
  intro i hi
  rw [getP_packPerm (unpackPerm p hp) ⟨i, hi⟩]; rfl

theorem unpackPerm_packPerm (q : Perm 11) :
    unpackPerm (packPerm q) (isValidPerm_packPerm q) = q := by
  apply Perm.ext; intro i; apply Fin.ext
  exact getP_packPerm q i

theorem packPerm_swapPos (q : Perm 11) (a b : Fin 11) :
    packPerm (swapPos q a b) = swapPosP (packPerm q) a.val b.val := by
  apply eq_of_getP_eq (packPerm_shift44 _) (swapPosP_shift44 (packPerm_shift44 q) a.isLt b.isLt)
  intro i hi
  rw [getP_packPerm (swapPos q a b) ⟨i, hi⟩, getP_swapPosP a.isLt b.isLt hi,
      getP_packPerm q a, getP_packPerm q b, getP_packPerm q ⟨i, hi⟩]
  show (q.f (swapFin a b ⟨i, hi⟩)).val = _
  by_cases ha : (⟨i, hi⟩ : Fin 11) = a
  · have hav : i = a.val := congrArg Fin.val ha
    rw [ha, swapFin_self, hav]; simp
  · have hav : i ≠ a.val := fun e => ha (Fin.ext e)
    by_cases hb : (⟨i, hi⟩ : Fin 11) = b
    · have hbv : i = b.val := congrArg Fin.val hb
      have hba : b.val ≠ a.val := hbv ▸ hav
      rw [hb, swapFin_other, hbv]; simp [hba]
    · have hbv : i ≠ b.val := fun e => hb (Fin.ext e)
      rw [swapFin_ne ha hb]; simp [hav, hbv]

theorem packPerm_swapAdj (q : Perm 11) (s : Fin 10) :
    packPerm (swapAdj q s) = swapAdjP (packPerm q) s.val :=
  packPerm_swapPos q ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩

theorem packPerm_swapLeft (q : Perm 11) (t : Fin 10) :
    packPerm (swapLeft q t) = swapLeftP (packPerm q) t.val := by
  unfold swapLeftP
  rw [invPerm_packPerm q, ← packPerm_swapAdj q.symm t, invPerm_packPerm (swapAdj q.symm t)]
  rfl

/-! #### `invLenP`, `drMask`, `dlMask` exact bridges -/

private theorem invLenAuxP_inner (q : Perm 11) (i : Fin 11) :
    ∀ rem j acc, 11 - j = rem → i.val < j → j ≤ 11 →
      invLenAuxP (packPerm q) i.val j acc =
      invLenAuxP (packPerm q) (i.val + 1) (i.val + 2)
        (acc + ((List.finRange 11).filter (fun k => decide (j ≤ k.val))).countP
          (fun k => decide ((q.f k).val < (q.f i).val))) := by
  intro rem
  induction rem with
  | zero =>
    intro j acc hrem hij hj
    rw [invLenAuxP_eq]
    have hi : i.val < 11 := i.isLt
    have hjnot : ¬ (j < 11) := by omega
    simp only [hi, hjnot, ite_true, ite_false]
    have hfilt : (List.finRange 11).filter (fun k => decide (j ≤ k.val)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr; intro k hk
      have := (List.mem_filter.mp hk).2; simp only [decide_eq_true_eq] at this; have := k.isLt; omega
    rw [hfilt]; simp
  | succ rem ih =>
    intro j acc hrem hij hj
    rw [invLenAuxP_eq]
    have hi : i.val < 11 := i.isLt
    have hjlt : j < 11 := by omega
    simp only [hi, hjlt, ite_true]
    rw [getP_packPerm q i, getP_packPerm q ⟨j, hjlt⟩]
    rw [ih (j + 1) _ (by omega) (by omega) (by omega)]
    congr 1
    have hsplit : ((List.finRange 11).filter (fun k => decide (j ≤ k.val))).countP
        (fun k => decide ((q.f k).val < (q.f i).val)) =
        (if (q.f i).val > (q.f ⟨j, hjlt⟩).val then 1 else 0) +
        ((List.finRange 11).filter (fun k => decide (j + 1 ≤ k.val))).countP
          (fun k => decide ((q.f k).val < (q.f i).val)) := by
      have hnd2 : (⟨j, hjlt⟩ :: (List.finRange 11).filter (fun k => decide (j + 1 ≤ k.val))).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, (List.nodup_finRange 11).filter _⟩
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; omega
      have hperm : ((List.finRange 11).filter (fun k => decide (j ≤ k.val))).Perm
          (⟨j, hjlt⟩ :: (List.finRange 11).filter (fun k => decide (j + 1 ≤ k.val))) :=
        (List.perm_ext_iff_of_nodup ((List.nodup_finRange 11).filter _) hnd2).mpr fun x => by
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons]
          constructor
          · intro hx
            by_cases hxj : x.val = j
            · left; exact Fin.ext hxj
            · right; omega
          · rintro (rfl | hx)
            · exact Nat.le_refl j
            · omega
      rw [hperm.countP_eq, List.countP_cons]
      by_cases hlt : (q.f i).val > (q.f ⟨j, hjlt⟩).val
      · simp [hlt]; omega
      · simp [hlt]
    rw [hsplit]
    by_cases hlt : (q.f i).val > (q.f ⟨j, hjlt⟩).val <;> simp only [hlt, ite_true, ite_false] <;> omega

private theorem foldl_nat_add_init {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x)]; omega

private theorem foldl_nat_perm_eq {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Nat) :
    l1.foldl (fun acc x => acc + f x) 0 = l2.foldl (fun acc x => acc + f x) 0 := by
  induction hp with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_nat_add_init _ f (f a), foldl_nat_add_init _ f (f a), ih]
  | swap a b l =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_nat_add_init l f (f b + f a), foldl_nat_add_init l f (f a + f b)]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem invLenP_packPerm (q : Perm 11) : invLenP (packPerm q) = invLen q := by
  unfold invLenP invLen
  let g : Fin 11 → Nat := fun x =>
    (List.finRange 11).countP (fun y => decide (x.val < y.val ∧ (q.f y).val < (q.f x).val))
  have houter : ∀ rem i acc, 11 - i = rem → i ≤ 11 →
      invLenAuxP (packPerm q) i (i + 1) acc =
      acc + ((List.finRange 11).filter (fun x => decide (i ≤ x.val))).foldl (fun a x => a + g x) 0 := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hrem hi
      rw [invLenAuxP_eq]
      have hnot : ¬ (i < 11) := by omega
      simp only [hnot, ite_false]
      have hnil : (List.finRange 11).filter (fun x => decide (i ≤ x.val)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr; intro x hx
        have := (List.mem_filter.mp hx).2; simp only [decide_eq_true_eq] at this; have := x.isLt; omega
      rw [hnil]; simp
    | succ rem ih =>
      intro i acc hrem hi
      have hilt : i < 11 := by omega
      rw [invLenAuxP_inner q ⟨i, hilt⟩ (11 - (i + 1)) (i + 1) acc rfl (Nat.lt_succ_self i) (by omega)]
      rw [ih (i + 1) _ (by omega) (by omega)]
      have hcnt : ((List.finRange 11).filter (fun k => decide (i + 1 ≤ k.val))).countP
          (fun k => decide ((q.f k).val < (q.f ⟨i, hilt⟩).val)) = g ⟨i, hilt⟩ := by
        dsimp only [g]
        rw [List.countP_filter]
        apply countP_eq_of_eq; intro k _
        have hiff : (i + 1 ≤ k.val) ↔ (i < k.val) := by omega
        by_cases h1 : i < k.val <;> by_cases h2 : (q.f k).val < (q.f ⟨i, hilt⟩).val <;>
          simp [hiff, h1, h2]
      rw [hcnt]
      have hnd2 : (⟨i, hilt⟩ :: (List.finRange 11).filter (fun x => decide (i + 1 ≤ x.val))).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, (List.nodup_finRange 11).filter _⟩
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; omega
      have hperm : ((List.finRange 11).filter (fun x => decide (i ≤ x.val))).Perm
          (⟨i, hilt⟩ :: (List.finRange 11).filter (fun x => decide (i + 1 ≤ x.val))) :=
        (List.perm_ext_iff_of_nodup ((List.nodup_finRange 11).filter _) hnd2).mpr fun x => by
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons]
          constructor
          · intro hx
            by_cases e : x.val = i
            · left; exact Fin.ext e
            · right; omega
          · rintro (rfl | hx)
            · exact Nat.le_refl i
            · omega
      rw [foldl_nat_perm_eq hperm g, List.foldl_cons, Nat.zero_add, foldl_nat_add_init _ g (g ⟨i, hilt⟩)]
      omega
  have h0 := houter 11 0 0 rfl (by omega)
  have hfilt0 : (List.finRange 11).filter (fun x => decide (0 ≤ x.val)) = List.finRange 11 := by
    apply List.filter_eq_self.mpr; intro x _; simp
  rw [hfilt0] at h0
  simpa only [g, Nat.zero_add] using h0

private theorem and_one_eq_one_iff (n k : Nat) :
    (((n >>> k) &&& 1) == 1) = true ↔ n.testBit k = true := by
  rw [Nat.testBit, Nat.and_comm 1 (n >>> k), Nat.and_one_is_mod, beq_iff_eq]
  simp only [bne_iff_ne, ne_eq]
  have hlt2 : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

private theorem and_one_eq_zero_iff (n k : Nat) :
    (((n >>> k) &&& 1) == 0) = true ↔ n.testBit k = false := by
  rw [Nat.testBit, Nat.and_comm 1 (n >>> k), Nat.and_one_is_mod, beq_iff_eq]
  simp only [bne_eq_false_iff_eq]

private theorem drMaskAux_testBit (p : Nat) :
    ∀ rem i acc k, 10 - i = rem → i ≤ 10 →
      (drMaskAux p i acc).testBit k =
        (acc.testBit k || (decide (i ≤ k ∧ k < 10 ∧ getP p k > getP p (k + 1)))) := by
  intro rem
  induction rem with
  | zero =>
    intro i acc k hrem hi
    rw [drMaskAux_eq]
    have hnot : ¬ (i < 10) := by omega
    simp only [hnot, ite_false]
    have hfalse : ¬ (i ≤ k ∧ k < 10 ∧ getP p k > getP p (k + 1)) := by omega
    simp [hfalse]
  | succ rem ih =>
    intro i acc k hrem hi
    rw [drMaskAux_eq]
    have hilt : i < 10 := by omega
    simp only [hilt, ite_true]
    rw [ih (i + 1) _ k (by omega) (by omega)]
    by_cases hgt : getP p i > getP p (i + 1)
    · simp only [hgt, ite_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1bit : (1 : Nat).testBit (k - i) = decide (k - i = 0) := by
        cases k - i with
        | zero => rfl
        | succ n =>
          have : (1 : Nat).testBit (n + 1) = false := Nat.testBit_lt_two_pow (by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n + 1); omega)
          simp [this]
      rw [h1bit]
      by_cases hki : k = i
      · subst hki; simp [hgt, hilt]
      · have hne : ¬ (i ≤ k ∧ k - i = 0) := by omega
        have hiff : (i + 1 ≤ k ∧ k < 10 ∧ getP p k > getP p (k + 1)) ↔
            (i ≤ k ∧ k < 10 ∧ getP p k > getP p (k + 1)) := by omega
        by_cases hle : i ≤ k <;> by_cases hsub : k - i = 0 <;> simp [hle, hsub, hiff] <;> omega
    · simp only [hgt, ite_false]
      have hiff : (i + 1 ≤ k ∧ k < 10 ∧ getP p k > getP p (k + 1)) ↔
          (i ≤ k ∧ k < 10 ∧ getP p k > getP p (k + 1)) := by
        constructor
        · intro h; exact ⟨by omega, h.2⟩
        · intro h
          have hne : k ≠ i := fun e => hgt (e ▸ h.2.2)
          exact ⟨by omega, h.2⟩
      simp [hiff]

theorem drMask_bit_iff (q : Perm 11) (k : Nat) :
    (((drMask (packPerm q) >>> k) &&& 1) == 1) = true ↔
    (k < 10 ∧ ∃ hk : k < 10, (q.f ⟨k + 1, by omega⟩).val < (q.f ⟨k, by omega⟩).val) := by
  rw [and_one_eq_one_iff]; unfold drMask
  rw [drMaskAux_testBit (packPerm q) 10 0 0 k rfl (by omega)]
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq, Nat.zero_le, true_and]
  constructor
  · rintro ⟨hk, hgt⟩
    rw [getP_packPerm q ⟨k, by omega⟩, getP_packPerm q ⟨k + 1, by omega⟩] at hgt
    exact ⟨hk, hk, hgt⟩
  · rintro ⟨hk, _, hgt⟩
    refine ⟨hk, ?_⟩
    rw [getP_packPerm q ⟨k, by omega⟩, getP_packPerm q ⟨k + 1, by omega⟩]
    exact hgt

theorem dlMask_bit_iff (q : Perm 11) (k : Nat) :
    (((dlMask (packPerm q) >>> k) &&& 1) == 1) = true ↔
    (k < 10 ∧ ∃ hk : k < 10, (q.inv ⟨k + 1, by omega⟩).val < (q.inv ⟨k, by omega⟩).val) := by
  unfold dlMask
  rw [invPerm_packPerm q]
  exact drMask_bit_iff q.symm k

/-! ### Section 4: SWAR 5-bit-lane Bruhat order and enumerator completeness -/

noncomputable def guardMask : Nat := 18595508138820112

noncomputable def guardMaskK : Nat → Nat
  | 0 => 0
  | k + 1 => 16 + 32 * guardMaskK k

theorem guardMaskK_11 : guardMaskK 11 = guardMask := rfl

noncomputable def onesMask5 (val : Nat) : Nat :=
  match val with
  | 0 => 1
  | 1 => 33
  | 2 => 1057
  | 3 => 33825
  | 4 => 1082401
  | 5 => 34636833
  | 6 => 1108378657
  | 7 => 35468117025
  | 8 => 1134979744801
  | 9 => 36319351833633
  | 10 => 1162219258676257
  | _ => 0

noncomputable def lane5 (w j : Nat) : Nat := (w / 32 ^ j) % 32

private theorem lane5_div32 (w j : Nat) : lane5 (w / 32) j = lane5 w (j + 1) := by
  unfold lane5
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

private theorem and_mul32_eq {r q g : Nat} (hr : r < 32) :
    (((r + 32 * q) &&& (16 + 32 * g)) == (16 + 32 * g)) = true ↔
    (16 ≤ r ∧ ((q &&& g) == g) = true) := by
  have hsplit : ∀ x y : Nat, ((x &&& y) = y) ↔ (∀ n, y.testBit n = true → x.testBit n = true) := by
    intro x y
    constructor
    · intro h n hn
      have := congrArg (fun z => z.testBit n) h
      rw [Nat.testBit_and, hn, Bool.and_true] at this; exact this
    · intro h
      apply Nat.eq_of_testBit_eq; intro n
      rw [Nat.testBit_and]
      cases hy : y.testBit n
      · simp
      · simp [h n hy]
  have htb_32 : ∀ (a b n : Nat), a < 32 →
      (a + 32 * b).testBit n = if n < 5 then a.testBit n else b.testBit (n - 5) := by
    intro a b n ha
    by_cases hn : n < 5
    · simp only [hn, ite_true]
      have hdiv : (a + 32 * b) / 2 ^ n = a / 2 ^ n + (2 ^ (5 - n) * b) := by
        have h32 : 32 = 2 ^ n * 2 ^ (5 - n) := by
          rw [← Nat.pow_add, show n + (5 - n) = 5 by omega]
        rw [h32, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n)]
      have heven : 2 ∣ 2 ^ (5 - n) := by
        obtain ⟨d, hd⟩ : ∃ d, 5 - n = d + 1 := ⟨5 - n - 1, by omega⟩
        rw [hd, Nat.pow_succ]; exact ⟨2 ^ d, Nat.mul_comm _ _⟩
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod]
      rcases heven with ⟨c, hc⟩
      rw [hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · simp only [hn, ite_false]
      have hdiv : (a + 32 * b) / 2 ^ n = b / 2 ^ (n - 5) := by
        have hpow : 2 ^ n = 32 * 2 ^ (n - 5) := by
          have : 32 = 2 ^ 5 := rfl
          rw [this, ← Nat.pow_add, show 5 + (n - 5) = n by omega]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega : 0 < 32),
            Nat.div_eq_of_lt ha, Nat.zero_add]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  simp only [beq_iff_eq, hsplit]
  have h16_bits : ∀ n < 5, (16 : Nat).testBit n = decide (n = 4) := by
    intro n hn; match n with | 0 | 1 | 2 | 3 | 4 => rfl
  have hr4 : r.testBit 4 = true ↔ 16 ≤ r := by
    rw [Nat.testBit, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    simp only [bne_iff_ne, ne_eq]
    have hpow : (2 : Nat) ^ 4 = 16 := rfl
    rw [hpow]; omega
  constructor
  · intro hall
    refine ⟨hr4.mp ?_, fun n hn => ?_⟩
    · have h4 := hall 4
      rw [htb_32 16 g 4 (by omega), htb_32 r q 4 hr] at h4
      simp only [show 4 < 5 by omega, ite_true, h16_bits 4 (by omega), decide_true] at h4
      exact h4 trivial
    · have hn5 := hall (n + 5)
      rw [htb_32 16 g (n + 5) (by omega), htb_32 r q (n + 5) hr] at hn5
      simp only [show ¬ (n + 5 < 5) by omega, ite_false, Nat.add_sub_cancel] at hn5
      exact hn5 hn
  · rintro ⟨h16, hq⟩ n hn
    rw [htb_32 16 g n (by omega)] at hn
    rw [htb_32 r q n hr]
    by_cases h5 : n < 5
    · simp only [h5, ite_true, h16_bits n h5, decide_eq_true_eq] at hn ⊢
      subst hn; exact hr4.mpr h16
    · simp only [h5, ite_false] at hn ⊢
      exact hq (n - 5) hn

private theorem le_add_guardMaskK (k a b : Nat)
    (ha : a < 32 ^ k) (hb : b < 32 ^ k)
    (hb16 : ∀ j < k, lane5 b j < 16) : b ≤ a + guardMaskK k := by
  induction k generalizing a b with
  | zero => simp at hb; omega
  | succ k ih =>
    have hb0 : b % 32 < 16 := by
      have := hb16 0 (by omega); unfold lane5 at this; simp at this; exact this
    have ha' : a / 32 < 32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at ha; exact Nat.div_lt_of_lt_mul ha
    have hb' : b / 32 < 32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at hb; exact Nat.div_lt_of_lt_mul hb
    have hb16' : ∀ j < k, lane5 (b / 32) j < 16 := fun j hj => by
      rw [lane5_div32]; exact hb16 (j + 1) (by omega)
    have hrec := ih (a / 32) (b / 32) ha' hb' hb16'
    unfold guardMaskK
    have ha_eq : a = a % 32 + 32 * (a / 32) := (Nat.mod_add_div a 32).symm
    have hb_eq : b = b % 32 + 32 * (b / 32) := (Nat.mod_add_div b 32).symm
    omega

theorem swar_ge_iff (k a b : Nat)
    (ha : a < 32 ^ k) (hb : b < 32 ^ k)
    (ha16 : ∀ j < k, lane5 a j < 16) (hb16 : ∀ j < k, lane5 b j < 16) :
    (((a + guardMaskK k - b) &&& guardMaskK k) == guardMaskK k) = true ↔
    (∀ j < k, lane5 b j ≤ lane5 a j) := by
  induction k generalizing a b with
  | zero => simp [guardMaskK]
  | succ k ih =>
    have ha0 : a % 32 < 16 := by
      have := ha16 0 (by omega); unfold lane5 at this; simp at this; exact this
    have hb0 : b % 32 < 16 := by
      have := hb16 0 (by omega); unfold lane5 at this; simp at this; exact this
    have ha' : a / 32 < 32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at ha; exact Nat.div_lt_of_lt_mul ha
    have hb' : b / 32 < 32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at hb; exact Nat.div_lt_of_lt_mul hb
    have ha16' : ∀ j < k, lane5 (a / 32) j < 16 := fun j hj => by rw [lane5_div32]; exact ha16 (j + 1) (by omega)
    have hb16' : ∀ j < k, lane5 (b / 32) j < 16 := fun j hj => by rw [lane5_div32]; exact hb16 (j + 1) (by omega)
    have hle' := le_add_guardMaskK k (a / 32) (b / 32) ha' hb' hb16'
    have hsub_eq : a + guardMaskK (k + 1) - b =
        (a % 32 + 16 - b % 32) + 32 * (a / 32 + guardMaskK k - b / 32) := by
      have hg_eq : guardMaskK (k + 1) = 16 + 32 * guardMaskK k := rfl
      have ha_eq : a = a % 32 + 32 * (a / 32) := (Nat.mod_add_div a 32).symm
      have hb_eq : b = b % 32 + 32 * (b / 32) := (Nat.mod_add_div b 32).symm
      omega
    rw [hsub_eq]
    have hg_eq : guardMaskK (k + 1) = 16 + 32 * guardMaskK k := rfl
    rw [hg_eq, and_mul32_eq (by omega : a % 32 + 16 - b % 32 < 32), ih (a / 32) (b / 32) ha' hb' ha16' hb16']
    constructor
    · rintro ⟨h16, hrest⟩ j hj
      cases j with
      | zero => unfold lane5; simp; omega
      | succ j => rw [← lane5_div32, ← lane5_div32]; exact hrest j (by omega)
    · intro hall
      refine ⟨?_, fun j hj => by rw [lane5_div32, lane5_div32]; exact hall (j + 1) (by omega)⟩
      have h0 := hall 0 (by omega); unfold lane5 at h0; simp at h0; omega

private theorem lane5_add (k a b : Nat)
    (ha : a < 32 ^ k) (hb : b < 32 ^ k)
    (hsum : ∀ j < k, lane5 a j + lane5 b j < 32) :
    a + b < 32 ^ k ∧ ∀ j < k, lane5 (a + b) j = lane5 a j + lane5 b j := by
  induction k generalizing a b with
  | zero => simp at ha hb; exact ⟨by omega, fun j hj => by omega⟩
  | succ k ih =>
    have h0 : a % 32 + b % 32 < 32 := by
      have := hsum 0 (by omega); unfold lane5 at this; simp at this; exact this
    have ha' : a / 32 < 32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at ha; exact Nat.div_lt_of_lt_mul ha
    have hb' : b / 32 < 32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm] at hb; exact Nat.div_lt_of_lt_mul hb
    have hsum' : ∀ j < k, lane5 (a / 32) j + lane5 (b / 32) j < 32 := fun j hj => by
      rw [lane5_div32, lane5_div32]; exact hsum (j + 1) (by omega)
    have ⟨hlt, hlane⟩ := ih (a / 32) (b / 32) ha' hb' hsum'
    have hab_eq : a + b = (a % 32 + b % 32) + 32 * (a / 32 + b / 32) := by
      have ha_eq := (Nat.mod_add_div a 32).symm
      have hb_eq := (Nat.mod_add_div b 32).symm
      omega
    constructor
    · rw [Nat.pow_succ, Nat.mul_comm]; omega
    · intro j hj
      cases j with
      | zero => unfold lane5; simp; omega
      | succ j =>
        rw [← lane5_div32, ← lane5_div32, ← lane5_div32]
        have hdiv : (a + b) / 32 = a / 32 + b / 32 := by
          rw [hab_eq, Nat.add_mul_div_left _ _ (by omega : 0 < 32), Nat.div_eq_of_lt h0, Nat.zero_add]
        rw [hdiv]; exact hlane j (by omega)

private theorem onesMask5_spec :
    ∀ v < 11, onesMask5 v < 32 ^ 11 ∧ ∀ j < 11, lane5 (onesMask5 v) j = if j ≤ v then 1 else 0 := by
  decide

noncomputable def prefixRow5 (q : Perm 11) : Nat → Nat
  | 0 => 0
  | pos + 1 =>
    if h : pos < 11 then prefixRow5 q pos + onesMask5 (q.f ⟨pos, h⟩).val
    else prefixRow5 q pos

private theorem prefixRow5_spec (q : Perm 11) :
    ∀ pos ≤ 11, prefixRow5 q pos < 32 ^ 11 ∧
      ∀ j < 11, lane5 (prefixRow5 q pos) j =
        (List.finRange 11).countP (fun k => decide (k.val < pos ∧ j ≤ (q.f k).val)) ∧
        lane5 (prefixRow5 q pos) j ≤ pos := by
  intro pos
  induction pos with
  | zero =>
    intro _
    simp only [prefixRow5]
    refine ⟨by omega, fun j _ => ⟨?_, by simp [lane5]⟩⟩
    have : (List.finRange 11).countP (fun k => decide (k.val < 0 ∧ j ≤ (q.f k).val)) = 0 := by
      rw [List.countP_eq_zero]; intro k _; simp
    rw [this]; simp [lane5]
  | succ pos ih =>
    intro hle
    have hlt : pos < 11 := by omega
    have ⟨hbound, hprev⟩ := ih (by omega)
    have ⟨h1bound, h1lane⟩ := onesMask5_spec (q.f ⟨pos, hlt⟩).val (q.f ⟨pos, hlt⟩).isLt
    have hsum : ∀ j < 11, lane5 (prefixRow5 q pos) j + lane5 (onesMask5 (q.f ⟨pos, hlt⟩).val) j < 32 := by
      intro j hj
      have hp := (hprev j hj).2
      rw [h1lane j hj]; split <;> omega
    have ⟨hadd_lt, hadd_lane⟩ := lane5_add 11 _ _ hbound h1bound hsum
    simp only [prefixRow5, hlt, dite_true]
    refine ⟨hadd_lt, fun j hj => ?_⟩
    rw [hadd_lane j hj, (hprev j hj).1, h1lane j hj]
    have hcnt : (List.finRange 11).countP (fun k => decide (k.val < pos + 1 ∧ j ≤ (q.f k).val)) =
        (List.finRange 11).countP (fun k => decide (k.val < pos ∧ j ≤ (q.f k).val)) +
        (if j ≤ (q.f ⟨pos, hlt⟩).val then 1 else 0) := by
      have hsplit : ∀ (l : List (Fin 11)), l.Nodup → ⟨pos, hlt⟩ ∈ l →
          l.countP (fun k => decide (k.val < pos + 1 ∧ j ≤ (q.f k).val)) =
          l.countP (fun k => decide (k.val < pos ∧ j ≤ (q.f k).val)) +
          (if j ≤ (q.f ⟨pos, hlt⟩).val then 1 else 0) := by
        intro l hnd hm
        induction l with
        | nil => cases hm
        | cons a t iht =>
          rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
          simp only [List.countP_cons]
          rcases List.mem_cons.mp hm with rfl | hmt
          · have hrest : t.countP (fun k => decide (k.val < pos + 1 ∧ j ≤ (q.f k).val)) =
                         t.countP (fun k => decide (k.val < pos ∧ j ≤ (q.f k).val)) := by
              apply countP_eq_of_eq; intro x hx
              have hne : x.val ≠ pos := fun e => hnot ((Fin.ext e : x = ⟨pos, hlt⟩) ▸ hx)
              have hiff : (x.val < pos + 1) ↔ (x.val < pos) := by omega
              by_cases h1 : x.val < pos <;> by_cases h2 : j ≤ (q.f x).val <;> simp [hiff, h1, h2]
            rw [hrest]
            by_cases h2 : j ≤ (q.f ⟨pos, hlt⟩).val <;> simp [h2]
          · have hne : a.val ≠ pos := fun e => hnot ((Fin.ext e.symm : ⟨pos, hlt⟩ = a) ▸ hmt)
            rw [iht hndt hmt]
            have hiff : (a.val < pos + 1) ↔ (a.val < pos) := by omega
            by_cases h1 : a.val < pos <;> by_cases h2 : j ≤ (q.f a).val <;> simp [hiff, h1, h2] <;> omega
      exact hsplit (List.finRange 11) (List.nodup_finRange 11) (List.mem_finRange _)
    have hp2 : (List.finRange 11).countP (fun k => decide (k.val < pos ∧ j ≤ (q.f k).val)) ≤ pos := by
      rw [← (hprev j hj).1]; exact (hprev j hj).2
    rw [hcnt]; refine ⟨rfl, ?_⟩; split <;> omega

theorem prefixRow5_countPrefixGE (q : Perm 11) (i j : Fin 11) :
    lane5 (prefixRow5 q (i.val + 1)) j.val = countPrefixGE q i j := by
  rw [((prefixRow5_spec q (i.val + 1) (by omega)).2 j.val j.isLt).1]
  unfold countPrefixGE
  apply countP_eq_of_eq; intro k _
  by_cases h1 : k.val ≤ i.val <;> by_cases h2 : j.val ≤ (q.f k).val <;> simp [h1, h2] <;> omega

noncomputable def buildRows5Step (p : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | rem + 1, pos, cur, acc =>
    let cur' := cur + onesMask5 (getP p pos)
    buildRows5Step p rem (pos + 1) cur' (cur' :: acc)

noncomputable def buildRows5Aux (p pos cur : Nat) (acc : List Nat) : List Nat :=
  buildRows5Step p (11 - pos) pos cur acc

private theorem buildRows5Aux_eq (p pos cur : Nat) (acc : List Nat) :
    buildRows5Aux p pos cur acc =
      if pos < 11 then
        let cur' := cur + onesMask5 (getP p pos)
        buildRows5Aux p (pos + 1) cur' (cur' :: acc)
      else acc.reverse := by
  unfold buildRows5Aux
  by_cases h : pos < 11
  · rw [show 11 - pos = (11 - (pos + 1)) + 1 by omega, buildRows5Step]; simp [h]
  · rw [show 11 - pos = 0 by omega, buildRows5Step]; simp [h]

noncomputable def buildRows5 (p : Nat) : List Nat := buildRows5Aux p 0 0 []

private theorem buildRows5_packPerm_aux (q : Perm 11) :
    ∀ rem pos acc, 11 - pos = rem → pos ≤ 11 →
      buildRows5Aux (packPerm q) pos (prefixRow5 q pos) acc =
      acc.reverse ++ ((List.range (11 - pos)).map fun k => prefixRow5 q (pos + k + 1)) := by
  intro rem
  induction rem with
  | zero =>
    intro pos acc hrem hle
    rw [buildRows5Aux_eq]
    have hnot : ¬ (pos < 11) := by omega
    have h0 : 11 - pos = 0 := by omega
    simp [hnot, h0]
  | succ rem ih =>
    intro pos acc hrem hle
    rw [buildRows5Aux_eq]
    have hlt : pos < 11 := by omega
    simp only [hlt, ite_true]
    rw [getP_packPerm q ⟨pos, hlt⟩]
    have hstep : prefixRow5 q pos + onesMask5 (q.f ⟨pos, hlt⟩).val = prefixRow5 q (pos + 1) := by
      simp [prefixRow5, hlt]
    rw [hstep, ih (pos + 1) _ (by omega) (by omega)]
    rw [List.reverse_cons, List.append_assoc]
    congr 1
    have hrange : 11 - pos = (11 - (pos + 1)) + 1 := by omega
    rw [hrange, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, List.singleton_append]
    congr 1; apply List.map_congr_left; intro k _
    show prefixRow5 q (pos + 1 + k + 1) = prefixRow5 q (pos + (k + 1) + 1)
    congr 1; omega

theorem buildRows5_packPerm (q : Perm 11) :
    buildRows5 (packPerm q) = (List.range 11).map fun pos => prefixRow5 q (pos + 1) := by
  unfold buildRows5
  have h := buildRows5_packPerm_aux q 11 0 [] rfl (by omega)
  simpa [prefixRow5] using h

noncomputable def rowGE5 (uRow vRow curRow : Nat) : Bool :=
  (((curRow + guardMask - uRow) &&& guardMask) == guardMask) &&
  (((vRow + guardMask - curRow) &&& guardMask) == guardMask)

noncomputable def bruhatLeRows : List Nat → List Nat → Bool
  | [], [] => true
  | ur :: uRest, vr :: vRest =>
    (((vr + guardMask - ur) &&& guardMask) == guardMask) && bruhatLeRows uRest vRest
  | _, _ => false

noncomputable def bruhatLeP (u v : Nat) : Bool := bruhatLeRows (buildRows5 u) (buildRows5 v)

theorem bruhatLeP_packPerm_iff (u v : Perm 11) :
    bruhatLeP (packPerm u) (packPerm v) = true ↔ BruhatLe u v := by
  unfold bruhatLeP
  rw [buildRows5_packPerm u, buildRows5_packPerm v]
  have hrows : ∀ (l : List Nat), (∀ i ∈ l, i < 11) →
      (bruhatLeRows (l.map fun i => prefixRow5 u (i + 1)) (l.map fun i => prefixRow5 v (i + 1)) = true ↔
       ∀ i ∈ l, ∀ (hi : i < 11) (j : Fin 11), countPrefixGE u ⟨i, hi⟩ j ≤ countPrefixGE v ⟨i, hi⟩ j) := by
    intro l
    induction l with
    | nil => intro _; simp [bruhatLeRows]
    | cons a t ih =>
      intro hall
      have ha : a < 11 := hall a (List.mem_cons_self ..)
      simp only [List.map_cons, bruhatLeRows, Bool.and_eq_true]
      rw [ih (fun x hx => hall x (List.mem_cons_of_mem a hx))]
      have hu := prefixRow5_spec u (a + 1) (by omega)
      have hv := prefixRow5_spec v (a + 1) (by omega)
      have hsw := swar_ge_iff 11 (prefixRow5 v (a + 1)) (prefixRow5 u (a + 1)) hv.1 hu.1
        (fun j hj => by have := (hv.2 j hj).2; omega)
        (fun j hj => by have := (hu.2 j hj).2; omega)
      rw [guardMaskK_11] at hsw
      rw [hsw]
      constructor
      · rintro ⟨hhead, htail⟩ i hi hilt j
        rcases List.mem_cons.mp hi with rfl | hmt
        · have := hhead j.val j.isLt
          rwa [prefixRow5_countPrefixGE u ⟨i, hilt⟩ j, prefixRow5_countPrefixGE v ⟨i, hilt⟩ j] at this
        · exact htail i hmt hilt j
      · intro h
        refine ⟨fun j hj => ?_, fun i hi hilt j => h i (List.mem_cons_of_mem a hi) hilt j⟩
        rw [prefixRow5_countPrefixGE u ⟨a, ha⟩ ⟨j, hj⟩, prefixRow5_countPrefixGE v ⟨a, ha⟩ ⟨j, hj⟩]
        exact h a (List.mem_cons_self ..) ha ⟨j, hj⟩
  rw [hrows (List.range 11) (fun i hi => List.mem_range.mp hi)]
  unfold BruhatLe
  constructor
  · intro h i j; exact h i.val (List.mem_range.mpr i.isLt) i.isLt j
  · intro h i _ hi j; exact h ⟨i, hi⟩ j

/-! #### Cover enumerator `enumCovers` and completeness -/

noncomputable def enumCoversInner (u vs s lvs a : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | rem + 1, b, acc =>
    let acc' :=
      if getP vs a > getP vs b then
        let z := swapPosP vs a b
        if (getP z s > getP z (s + 1)) && (invLenP z + 1 == lvs) && bruhatLeP u z then
          z :: acc
        else acc
      else acc
    enumCoversInner u vs s lvs a rem (b + 1) acc'

noncomputable def enumCoversOuter (u vs s lvs : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | rem + 1, a, acc => enumCoversOuter u vs s lvs rem (a + 1) (enumCoversInner u vs s lvs a (11 - (a + 1)) (a + 1) acc)

noncomputable def enumCoversAux (u vs s lvs a b : Nat) (acc : List Nat) : List Nat :=
  if a < 11 then enumCoversOuter u vs s lvs (10 - a) (a + 1) (enumCoversInner u vs s lvs a (11 - b) b acc) else acc

private theorem enumCoversAux_eq (u vs s lvs a b : Nat) (acc : List Nat) :
    enumCoversAux u vs s lvs a b acc =
      if a < 11 then
        if b < 11 then
          let acc' :=
            if getP vs a > getP vs b then
              let z := swapPosP vs a b
              if (getP z s > getP z (s + 1)) && (invLenP z + 1 == lvs) && bruhatLeP u z then
                z :: acc
              else acc
            else acc
          enumCoversAux u vs s lvs a (b + 1) acc'
        else enumCoversAux u vs s lvs (a + 1) (a + 2) acc
      else acc := by
  unfold enumCoversAux
  by_cases ha : a < 11
  · simp only [ha, ite_true]
    by_cases hb : b < 11
    · simp only [hb, ite_true]
      rw [show 11 - b = (11 - (b + 1)) + 1 by omega, enumCoversInner]
    · simp only [hb, ite_false]
      rw [show 11 - b = 0 by omega, enumCoversInner]
      by_cases ha1 : a + 1 < 11
      · simp only [ha1, ite_true]
        rw [show 10 - a = (10 - (a + 1)) + 1 by omega, enumCoversOuter]
      · simp only [ha1, ite_false]
        rw [show 10 - a = 0 by omega, enumCoversOuter]
  · simp [ha]

noncomputable def enumCovers (u vs s : Nat) : List Nat := enumCoversAux u vs s (invLenP vs) 0 1 []

private theorem mem_enumCoversAux_mono (u vs s lvs a b : Nat) (acc : List Nat) (x : Nat) (hx : x ∈ acc) :
    x ∈ enumCoversAux u vs s lvs a b acc := by
  suffices h : ∀ (m1 m2 : Nat) (a b : Nat) (acc : List Nat), 11 - a = m1 → 11 - b = m2 →
      x ∈ acc → x ∈ enumCoversAux u vs s lvs a b acc from
    h (11 - a) (11 - b) a b acc rfl rfl hx
  intro m1
  induction m1 with
  | zero =>
    intro m2 a b acc hm1 _ hx
    rw [enumCoversAux_eq]
    have hnot : ¬ (a < 11) := by omega
    simp [hnot, hx]
  | succ m1 ih1 =>
    intro m2
    induction m2 with
    | zero =>
      intro a b acc hm1 hm2 hx
      rw [enumCoversAux_eq]
      have ha : a < 11 := by omega
      have hb : ¬ (b < 11) := by omega
      simp only [ha, hb, ite_true, ite_false]
      exact ih1 (11 - (a + 2)) (a + 1) (a + 2) acc (by omega) rfl hx
    | succ m2 ih2 =>
      intro a b acc hm1 hm2 hx
      rw [enumCoversAux_eq]
      have ha : a < 11 := by omega
      have hb : b < 11 := by omega
      simp only [ha, hb, ite_true]
      apply ih2 a (b + 1) _ hm1 (by omega)
      split
      · split
        · exact List.mem_cons_of_mem _ hx
        · exact hx
      · exact hx

theorem mem_enumCovers {u vs z : Perm 11} {s : Fin 10}
    (hzvs : BruhatLe z vs) (hlen : invLen z + 1 = invLen vs)
    (hs : (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val)
    (huz : BruhatLe u z) :
    packPerm z ∈ enumCovers (packPerm u) (packPerm vs) s.val := by
  obtain ⟨a, b, hcov⟩ := bruhat_cover_of_len_sub_one hzvs hlen.symm
  have hab : a.val < b.val := hcov.1
  have hvs_eq : vs = swapPos z a b := hcov.2.2.2
  have hz_eq : z = swapPos vs a b := by
    rw [hvs_eq]; apply Perm.ext; intro i
    show z.f i = z.f (swapFin a b (swapFin a b i)); rw [swapFin_invol]
  have hzp : packPerm z = swapPosP (packPerm vs) a.val b.val := by
    rw [hz_eq, packPerm_swapPos]
  have hgt_ab : getP (packPerm vs) a.val > getP (packPerm vs) b.val := by
    rw [getP_packPerm vs a, getP_packPerm vs b, hvs_eq]
    show (z.f (swapFin a b a)).val > (z.f (swapFin a b b)).val
    rw [swapFin_self, swapFin_other]
    exact hcov.2.1
  have hcond : ((decide (getP (swapPosP (packPerm vs) a.val b.val) s.val >
        getP (swapPosP (packPerm vs) a.val b.val) (s.val + 1))) &&
      (invLenP (swapPosP (packPerm vs) a.val b.val) + 1 == invLenP (packPerm vs)) &&
      bruhatLeP (packPerm u) (swapPosP (packPerm vs) a.val b.val)) = true := by
    rw [← hzp, invLenP_packPerm z, invLenP_packPerm vs,
        getP_packPerm z ⟨s.val, by omega⟩, getP_packPerm z ⟨s.val + 1, by omega⟩]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hs, hlen⟩, (bruhatLeP_packPerm_iff u z).mpr huz⟩
  -- Walk the (a', b') loop from (0, 1) until reaching (a.val, b.val)!
  have hreach : ∀ (m1 m2 : Nat) (a' b' : Nat) (acc : List Nat), 11 - a' = m1 → 11 - b' = m2 →
      (a' < a.val ∨ (a' = a.val ∧ b' ≤ b.val)) →
      packPerm z ∈ enumCoversAux (packPerm u) (packPerm vs) s.val (invLenP (packPerm vs)) a' b' acc := by
    intro m1
    induction m1 with
    | zero => intro m2 a' b' acc hm1 _ hlt; rcases hlt with h | ⟨h, _⟩ <;> omega
    | succ m1 ih1 =>
      intro m2
      induction m2 with
      | zero =>
        intro a' b' acc hm1 hm2 hlt
        rw [enumCoversAux_eq]
        have ha' : a' < 11 := by omega
        have hb' : ¬ (b' < 11) := by omega
        simp only [ha', hb', ite_true, ite_false]
        have hlt_a : a' < a.val := by
          rcases hlt with h | ⟨h1, h2⟩
          · exact h
          · have := b.isLt; omega
        exact ih1 (11 - (a' + 2)) (a' + 1) (a' + 2) acc (by omega) rfl (by
          by_cases he : a' + 1 = a.val
          · right; exact ⟨he, by omega⟩
          · left; omega)
      | succ m2 ih2 =>
        intro a' b' acc hm1 hm2 hlt
        rw [enumCoversAux_eq]
        have ha' : a' < 11 := by omega
        have hb' : b' < 11 := by omega
        simp only [ha', hb', ite_true]
        by_cases hhit : a' = a.val ∧ b' = b.val
        · rcases hhit with ⟨rfl, rfl⟩
          simp only [hgt_ab, hcond, ite_true]
          apply mem_enumCoversAux_mono
          rw [hzp]; exact List.mem_cons_self ..
        · apply ih2 a' (b' + 1) _ hm1 (by omega)
          rcases hlt with h | ⟨rfl, hb⟩
          · left; exact h
          · right; exact ⟨rfl, by omega⟩
  unfold enumCovers
  exact hreach 11 10 0 1 [] rfl rfl (by
    by_cases h0 : a.val = 0
    · right; exact ⟨h0.symm, by omega⟩
    · left; omega)

/-! #### SWAR backtracking enumerator `enumGe3Swar` and completeness -/

noncomputable def enumGe3Try (step : Nat → List Nat → List Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, a => a
  | rem + 1, val, a => enumGe3Try step rem (val + 1) (step val a)

noncomputable def enumGe3Bt (pos : Nat) (uR vR : List Nat) (reqDr reqDl lu maxInv wantPar : Nat)
    (used curRow perm prev invSoFar : Nat) (acc : List Nat) : List Nat :=
  match uR, vR with
  | [], _ => if invSoFar >= lu && invSoFar % 2 == wantPar then perm :: acc else acc
  | _, [] => acc
  | ur :: uRest, vr :: vRest =>
    let needLt := pos > 0 && ((reqDr >>> (pos - 1)) &&& 1 == 1)
    let step (val : Nat) (a : List Nat) : List Nat :=
      if ((used >>> val) &&& 1 == 1) then a
      else if needLt && !(prev > val) then a
      else if ((reqDl >>> val) &&& 1 == 1) && ((used >>> (val + 1)) &&& 1 == 0) then a
      else
        let addInv := if val < 10 then (curRow >>> (5 * (val + 1))) &&& 15 else 0
        if invSoFar + addInv > maxInv then a
        else
          let nextRow := curRow + onesMask5 val
          if rowGE5 ur vr nextRow then
            enumGe3Bt (pos + 1) uRest vRest reqDr reqDl lu maxInv wantPar
              (used ||| (1 <<< val)) nextRow (setP perm pos val) val (invSoFar + addInv) a
          else a
    enumGe3Try step 11 0 acc

noncomputable def enumGe3Swar (uRows vRows : List Nat) (reqDr reqDl lu maxInv wantPar : Nat) : List Nat :=
  enumGe3Bt 0 uRows vRows reqDr reqDl lu maxInv wantPar 0 0 0 11 0 []

private theorem enumGe3Try_mono (step : Nat → List Nat → List Nat) (x : Nat)
    (hstep : ∀ val a, x ∈ a → x ∈ step val a) :
    ∀ rem val a, x ∈ a → x ∈ enumGe3Try step rem val a := by
  intro rem; induction rem with
  | zero => intro _ _ h; exact h
  | succ rem ih => intro val a h; exact ih (val + 1) (step val a) (hstep val a h)

private theorem enumGe3Try_hit (step : Nat → List Nat → List Nat) (x targetVal : Nat)
    (hmono : ∀ val a, x ∈ a → x ∈ step val a)
    (hhit : ∀ a, x ∈ step targetVal a) :
    ∀ rem val a, val ≤ targetVal → targetVal < val + rem → x ∈ enumGe3Try step rem val a := by
  intro rem; induction rem with
  | zero => intro val _ h1 h2; omega
  | succ rem ih =>
    intro val a h1 h2
    unfold enumGe3Try
    by_cases he : val = targetVal
    · subst he; exact enumGe3Try_mono step x hmono rem (val + 1) (step val a) (hhit a)
    · exact ih (val + 1) (step val a) (by omega) (by omega)

private theorem mem_enumGe3Bt_mono (pos : Nat) (uR vR : List Nat) (reqDr reqDl lu maxInv wantPar : Nat) :
    ∀ used curRow perm prev invSoFar acc x,
      x ∈ acc → x ∈ enumGe3Bt pos uR vR reqDr reqDl lu maxInv wantPar used curRow perm prev invSoFar acc := by
  induction uR generalizing pos vR with
  | nil =>
    intro used curRow perm prev invSoFar acc x hx
    unfold enumGe3Bt; split
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  | cons ur uRest ih =>
    intro used curRow perm prev invSoFar acc x hx
    cases vR with
    | nil => unfold enumGe3Bt; exact hx
    | cons vr vRest =>
      unfold enumGe3Bt
      dsimp only
      apply enumGe3Try_mono _ x _ 11 0 acc hx
      intro val a hxa
      generalize (if val < 10 then (curRow >>> (5 * (val + 1))) &&& 15 else 0) = addInv
      split
      · exact hxa
      · split
        · exact hxa
        · split
          · exact hxa
          · split
            · exact hxa
            · split
              · exact ih (pos + 1) vRest _ _ _ _ _ a x hxa
              · exact hxa

private noncomputable def usedOf (z : Perm 11) : Nat → Nat
  | 0 => 0
  | pos + 1 => if h : pos < 11 then usedOf z pos ||| (1 <<< (z.f ⟨pos, h⟩).val) else usedOf z pos

private noncomputable def permOf (z : Perm 11) : Nat → Nat
  | 0 => 0
  | pos + 1 => if h : pos < 11 then setP (permOf z pos) pos (z.f ⟨pos, h⟩).val else permOf z pos

private noncomputable def invOf (z : Perm 11) : Nat → Nat
  | 0 => 0
  | pos + 1 =>
    if h : pos < 11 then
      invOf z pos + (List.finRange 11).countP (fun k => decide (k.val < pos ∧ (z.f ⟨pos, h⟩).val < (z.f k).val))
    else invOf z pos

private theorem testBit_usedOf (z : Perm 11) :
    ∀ pos ≤ 11, ∀ v, (usedOf z pos).testBit v = decide (∃ k : Fin 11, k.val < pos ∧ (z.f k).val = v) := by
  intro pos
  induction pos with
  | zero =>
    intro _ v; simp [usedOf]
  | succ pos ih =>
    intro hle v
    have hlt : pos < 11 := by omega
    simp only [usedOf, hlt, dite_true, Nat.testBit_or, ih (by omega) v, Nat.testBit_shiftLeft]
    have h1 : (decide ((z.f ⟨pos, hlt⟩).val ≤ v) && (1 : Nat).testBit (v - (z.f ⟨pos, hlt⟩).val)) =
        decide ((z.f ⟨pos, hlt⟩).val = v) := by
      by_cases heq : (z.f ⟨pos, hlt⟩).val = v
      · subst heq; simp
      · by_cases hle' : (z.f ⟨pos, hlt⟩).val ≤ v
        · have hpos : 1 ≤ v - (z.f ⟨pos, hlt⟩).val := by omega
          have h0 : (1 : Nat).testBit (v - (z.f ⟨pos, hlt⟩).val) = false :=
            Nat.testBit_lt_two_pow (by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) hpos; omega)
          simp [heq, hle', h0]
        · simp [heq, hle']
    rw [h1]
    by_cases h1p : ∃ k : Fin 11, k.val < pos ∧ (z.f k).val = v
    · have hex : ∃ k : Fin 11, k.val < pos + 1 ∧ (z.f k).val = v := by
        rcases h1p with ⟨k, hk, hfk⟩; exact ⟨k, by omega, hfk⟩
      simp [h1p, hex]
    · by_cases h2p : (z.f ⟨pos, hlt⟩).val = v
      · have hex : ∃ k : Fin 11, k.val < pos + 1 ∧ (z.f k).val = v := ⟨⟨pos, hlt⟩, Nat.lt_succ_self pos, h2p⟩
        simp [h1p, h2p, hex]
      · have hnex : ¬ ∃ k : Fin 11, k.val < pos + 1 ∧ (z.f k).val = v := by
          rintro ⟨k, hk, hfk⟩
          by_cases hkp : k.val = pos
          · exact h2p (by rw [show ⟨pos, hlt⟩ = k from Fin.ext hkp.symm]; exact hfk)
          · exact h1p ⟨k, by omega, hfk⟩
        simp [h1p, h2p, hnex]

private theorem permOf_spec (z : Perm 11) :
    ∀ pos ≤ 11, ((permOf z pos) >>> 44 == 0) = true ∧
      ∀ i : Fin 11, getP (permOf z pos) i.val = if i.val < pos then (z.f i).val else 0 := by
  intro pos
  induction pos with
  | zero =>
    intro _; refine ⟨by simp [permOf], fun i => by simp [permOf, getP]⟩
  | succ pos ih =>
    intro hle
    have hlt : pos < 11 := by omega
    have ⟨hsh, hget⟩ := ih (by omega)
    simp only [permOf, hlt, dite_true]
    have hzero : getP (permOf z pos) pos = 0 := by
      have := hget ⟨pos, hlt⟩; simp at this; exact this
    refine ⟨setP_shift44 hsh hlt (by omega), fun i => ?_⟩
    rw [getP_setP (by omega) hzero]
    by_cases hip : i.val = pos
    · have hi_eq : i = ⟨pos, hlt⟩ := Fin.ext hip
      subst hi_eq; simp
    · simp only [hip, ite_false, hget i]
      have hiff : (i.val < pos + 1) ↔ (i.val < pos) := by omega
      by_cases h1 : i.val < pos <;> simp [hiff, h1]

private theorem permOf_11 (z : Perm 11) : permOf z 11 = packPerm z := by
  have ⟨hsh, hget⟩ := permOf_spec z 11 (by omega)
  apply eq_of_getP_eq hsh (packPerm_shift44 z)
  intro i hi
  rw [hget ⟨i, hi⟩, getP_packPerm z ⟨i, hi⟩]; simp [hi]

private theorem invOf_le_invLen (z : Perm 11) :
    ∀ pos ≤ 11, invOf z pos =
      ((List.finRange 11).flatMap fun i => (List.finRange 11).map fun j => (i, j)).countP
        (fun ij => decide (ij.1.val < ij.2.val ∧ ij.2.val < pos ∧ (z.f ij.2).val < (z.f ij.1).val)) := by
  intro pos
  induction pos with
  | zero =>
    intro _
    simp only [invOf]
    symm; rw [List.countP_eq_zero]; intro ij _; simp
  | succ pos ih =>
    intro hle
    have hlt : pos < 11 := by omega
    simp only [invOf, hlt, dite_true, ih (by omega)]
    -- Split pairs with ij.2.val < pos + 1 into ij.2.val < pos and ij.2.val = pos!
    have hsplit : ∀ (l : List (Fin 11 × Fin 11)),
        l.countP (fun ij => decide (ij.1.val < ij.2.val ∧ ij.2.val < pos + 1 ∧ (z.f ij.2).val < (z.f ij.1).val)) =
        l.countP (fun ij => decide (ij.1.val < ij.2.val ∧ ij.2.val < pos ∧ (z.f ij.2).val < (z.f ij.1).val)) +
        l.countP (fun ij => decide (ij.1.val < ij.2.val ∧ ij.2.val = pos ∧ (z.f ij.2).val < (z.f ij.1).val)) := by
      intro l; induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.countP_cons, iht]
        have hiff : (a.2.val < pos + 1) ↔ (a.2.val < pos ∨ a.2.val = pos) := by omega
        by_cases h1 : a.1.val < a.2.val <;> by_cases h2 : a.2.val < pos <;>
          by_cases h3 : a.2.val = pos <;> by_cases h4 : (z.f a.2).val < (z.f a.1).val <;>
          simp [hiff, h1, h2, h3, h4] <;> omega
    rw [hsplit]
    congr 1
    -- Second term equals countP over i ∈ finRange 11 of (i < pos ∧ z(pos) < z(i))!
    suffices h2 : ∀ (l : List (Fin 11)),
        (l.flatMap fun i => (List.finRange 11).map fun j => (i, j)).countP
          (fun ij => decide (ij.1.val < ij.2.val ∧ ij.2.val = pos ∧ (z.f ij.2).val < (z.f ij.1).val)) =
        l.countP (fun i => decide (i.val < pos ∧ (z.f ⟨pos, hlt⟩).val < (z.f i).val)) from
      (h2 (List.finRange 11)).symm
    intro l; induction l with
    | nil => simp
    | cons a t iht =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_map, List.countP_cons, iht]
      have hsingle : (List.finRange 11).countP
          (fun j => decide (a.val < j.val ∧ j.val = pos ∧ (z.f j).val < (z.f a).val)) =
          if decide (a.val < pos ∧ (z.f ⟨pos, hlt⟩).val < (z.f a).val) then 1 else 0 := by
        have hnd2 : (⟨pos, hlt⟩ :: (List.finRange 11).filter (fun j => decide (j.val ≠ pos))).Nodup := by
          rw [List.nodup_cons]; refine ⟨?_, (List.nodup_finRange 11).filter _⟩
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; omega
        have hperm : (List.finRange 11).Perm (⟨pos, hlt⟩ :: (List.finRange 11).filter (fun j => decide (j.val ≠ pos))) :=
          (List.perm_ext_iff_of_nodup (List.nodup_finRange 11) hnd2).mpr fun x => by
            simp only [List.mem_finRange, List.mem_cons, List.mem_filter, true_and, decide_eq_true_eq, true_iff]
            by_cases e : x.val = pos
            · left; exact Fin.ext e
            · right; exact e
        rw [hperm.countP_eq, List.countP_cons]
        have hrest : ((List.finRange 11).filter (fun j => decide (j.val ≠ pos))).countP
            (fun j => decide (a.val < j.val ∧ j.val = pos ∧ (z.f j).val < (z.f a).val)) = 0 := by
          rw [List.countP_eq_zero]; intro j hj
          have hne := (List.mem_filter.mp hj).2; simp only [decide_eq_true_eq] at hne
          simp [hne]
        rw [hrest, Nat.zero_add]
        by_cases h1 : a.val < pos <;> by_cases h2 : (z.f ⟨pos, hlt⟩).val < (z.f a).val <;> simp [h1, h2]
      dsimp only [Function.comp_def]
      rw [hsingle]; omega

private theorem invOf_11 (z : Perm 11) : invOf z 11 = invLen z := by
  rw [invOf_le_invLen z 11 (by omega), invLen_eq_sum_pairs]
  apply countP_eq_of_eq; intro ij _
  have hj : ij.2.val < 11 := ij.2.isLt
  simp [hj]

private theorem invOf_le_invLen_all (z : Perm 11) (pos : Nat) (hpos : pos ≤ 11) :
    invOf z pos ≤ invLen z := by
  rw [invOf_le_invLen z pos hpos, invLen_eq_sum_pairs]
  apply countP_le_of_imp; intro ij _ h
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨h.1, h.2.2⟩

theorem mem_enumGe3Swar {u vs z : Perm 11} {reqDr reqDl lu maxInv wantPar : Nat}
    (huz : BruhatLe u z) (hzvs : BruhatLe z vs)
    (hlu : lu ≤ invLen z) (hmax : invLen z ≤ maxInv) (hpar : invLen z % 2 = wantPar)
    (hdr : ∀ k : Fin 10, (((reqDr >>> k.val) &&& 1) == 1) = true →
      (z.f ⟨k.val + 1, by omega⟩).val < (z.f ⟨k.val, by omega⟩).val)
    (hdl : ∀ k, (((reqDl >>> k) &&& 1) == 1) = true →
      k < 10 ∧ ∃ hk : k < 10, (z.inv ⟨k + 1, by omega⟩).val < (z.inv ⟨k, by omega⟩).val) :
    packPerm z ∈ enumGe3Swar (buildRows5 (packPerm u)) (buildRows5 (packPerm vs))
      reqDr reqDl lu maxInv wantPar := by
  unfold enumGe3Swar
  rw [buildRows5_packPerm u, buildRows5_packPerm vs]
  have hbit_iff := and_one_eq_one_iff
  have hbit0_iff := and_one_eq_zero_iff
  have hbt : ∀ rem pos prev acc, 11 - pos = rem → (hle : pos ≤ 11) →
      (∀ hp : pos > 0, prev = (z.f ⟨pos - 1, by omega⟩).val) →
      packPerm z ∈ enumGe3Bt pos
        ((List.range (11 - pos)).map fun k => prefixRow5 u (pos + k + 1))
        ((List.range (11 - pos)).map fun k => prefixRow5 vs (pos + k + 1))
        reqDr reqDl lu maxInv wantPar
        (usedOf z pos) (prefixRow5 z pos) (permOf z pos) prev (invOf z pos) acc := by
    intro rem
    induction rem with
    | zero =>
      intro pos prev acc hrem hle _
      have hp11 : pos = 11 := by omega
      subst hp11
      simp only [Nat.sub_self, List.range_zero, List.map_nil]
      unfold enumGe3Bt
      rw [invOf_11 z, permOf_11 z]
      have hcond : (invLen z ≥ lu && invLen z % 2 == wantPar) = true := by
        simp [hlu, hpar]
      simp [hcond]
    | succ rem ih =>
      intro pos prev acc hrem hle hprev
      have hlt : pos < 11 := by omega
      have hrange : 11 - pos = (11 - (pos + 1)) + 1 := by omega
      rw [hrange, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, List.map_map]
      unfold enumGe3Bt
      dsimp only
      let targetVal := (z.f ⟨pos, hlt⟩).val
      have htlt : targetVal < 11 := (z.f ⟨pos, hlt⟩).isLt
      -- Show all 5 branch guards pass at val = targetVal!
      have hnot_used : (((usedOf z pos >>> targetVal) &&& 1) == 1) = false := by
        cases hc : (((usedOf z pos >>> targetVal) &&& 1) == 1)
        · rfl
        · have ht := (hbit_iff _ _).mp hc
          rw [testBit_usedOf z pos (by omega) targetVal, decide_eq_true_eq] at ht
          rcases ht with ⟨k, hkp, hfk⟩
          have keq : k = ⟨pos, hlt⟩ := by
            have := congrArg z.inv (Fin.ext hfk); rwa [z.left_inv, z.left_inv] at this
          have := congrArg Fin.val keq; dsimp at this; omega
      have hnot_dr : ((pos > 0 && ((reqDr >>> (pos - 1)) &&& 1 == 1)) && !(prev > targetVal)) = false := by
        cases hpos : decide (pos > 0)
        · simp
        · cases hr : ((reqDr >>> (pos - 1)) &&& 1 == 1)
          · simp
          · have hpos' : pos > 0 := of_decide_eq_true hpos
            have hprev_eq := hprev hpos'
            have hdesc := hdr ⟨pos - 1, by omega⟩ hr
            have hgt : prev > targetVal := by
              rw [hprev_eq]; dsimp only [targetVal]
              have hps : pos - 1 + 1 = pos := by omega
              have h1 : (⟨pos - 1 + 1, by omega⟩ : Fin 11) = ⟨pos, hlt⟩ := Fin.ext hps
              rw [h1] at hdesc; exact hdesc
            simp [hgt]
      have hnot_dl : (((reqDl >>> targetVal) &&& 1 == 1) && ((usedOf z pos >>> (targetVal + 1)) &&& 1 == 0)) = false := by
        cases hl : ((reqDl >>> targetVal) &&& 1 == 1)
        · simp
        · obtain ⟨ht10, _, hinv_lt⟩ := hdl targetVal hl
          have hinv_t : z.inv ⟨targetVal, htlt⟩ = ⟨pos, hlt⟩ := z.left_inv ⟨pos, hlt⟩
          have hpos1 : (z.inv ⟨targetVal + 1, by omega⟩).val < pos := by
            rw [hinv_t] at hinv_lt; exact hinv_lt
          have hused1 : (usedOf z pos).testBit (targetVal + 1) = true := by
            rw [testBit_usedOf z pos (by omega), decide_eq_true_eq]
            exact ⟨z.inv ⟨targetVal + 1, by omega⟩, hpos1, by rw [z.right_inv]⟩
          have hnot0 : (((usedOf z pos >>> (targetVal + 1)) &&& 1) == 0) = false := by
            cases h0 : (((usedOf z pos >>> (targetVal + 1)) &&& 1) == 0)
            · rfl
            · have := (hbit0_iff _ _).mp h0; rw [hused1] at this; cases this
          rw [hnot0]; rfl
      -- Compute addInv!
      have haddInv : (if targetVal < 10 then (prefixRow5 z pos >>> (5 * (targetVal + 1))) &&& 15 else 0) =
          (List.finRange 11).countP (fun k => decide (k.val < pos ∧ targetVal < (z.f k).val)) := by
        by_cases ht10 : targetVal < 10
        · simp only [ht10, ite_true]
          have hl5 := (prefixRow5_spec z pos (by omega)).2 (targetVal + 1) (by omega)
          have hlt16 : lane5 (prefixRow5 z pos) (targetVal + 1) < 16 := by omega
          have heq_and : (prefixRow5 z pos >>> (5 * (targetVal + 1))) &&& 15 =
              lane5 (prefixRow5 z pos) (targetVal + 1) := by
            unfold lane5
            rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod _ 4]
            have hpow : 2 ^ (5 * (targetVal + 1)) = 32 ^ (targetVal + 1) := by
              rw [show (32 : Nat) = 2 ^ 5 from rfl, ← Nat.pow_mul]
            rw [hpow]
            have hlt16' : (prefixRow5 z pos / 32 ^ (targetVal + 1)) % 32 < 16 := hlt16
            have hmod16 : (prefixRow5 z pos / 32 ^ (targetVal + 1)) % 16 =
                (prefixRow5 z pos / 32 ^ (targetVal + 1)) % 32 := by omega
            exact hmod16
          rw [heq_and, hl5.1]
          apply countP_eq_of_eq; intro k _
          by_cases h1 : k.val < pos <;> by_cases h2 : targetVal < (z.f k).val <;> simp [h1, h2] <;> omega
        · simp only [ht10, ite_false]
          have ht10_eq : targetVal = 10 := by omega
          symm; rw [List.countP_eq_zero]; intro k _
          have hklt : (z.f k).val < 11 := (z.f k).isLt
          simp; omega
      have hinv_step : invOf z pos + (if targetVal < 10 then (prefixRow5 z pos >>> (5 * (targetVal + 1))) &&& 15 else 0) =
          invOf z (pos + 1) := by
        rw [haddInv]; simp [invOf, hlt, targetVal]
      have hnot_max : ¬ (invOf z pos + (if targetVal < 10 then (prefixRow5 z pos >>> (5 * (targetVal + 1))) &&& 15 else 0) > maxInv) := by
        rw [hinv_step]
        have := invOf_le_invLen_all z (pos + 1) (by omega); omega
      have hnextRow : prefixRow5 z pos + onesMask5 targetVal = prefixRow5 z (pos + 1) := by
        simp [prefixRow5, hlt, targetVal]
      have hrowOK : rowGE5 (prefixRow5 u (pos + 0 + 1)) (prefixRow5 vs (pos + 0 + 1)) (prefixRow5 z (pos + 1)) = true := by
        unfold rowGE5
        simp only [Nat.add_zero, Bool.and_eq_true]
        have hu' := prefixRow5_spec u (pos + 1) (by omega)
        have hz' := prefixRow5_spec z (pos + 1) (by omega)
        have hv' := prefixRow5_spec vs (pos + 1) (by omega)
        rw [← guardMaskK_11,
            swar_ge_iff 11 _ _ hz'.1 hu'.1 (fun j hj => by have := (hz'.2 j hj).2; omega) (fun j hj => by have := (hu'.2 j hj).2; omega),
            swar_ge_iff 11 _ _ hv'.1 hz'.1 (fun j hj => by have := (hv'.2 j hj).2; omega) (fun j hj => by have := (hz'.2 j hj).2; omega)]
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rw [prefixRow5_countPrefixGE u ⟨pos, hlt⟩ ⟨j, hj⟩, prefixRow5_countPrefixGE z ⟨pos, hlt⟩ ⟨j, hj⟩]
          exact huz ⟨pos, hlt⟩ ⟨j, hj⟩
        · rw [prefixRow5_countPrefixGE z ⟨pos, hlt⟩ ⟨j, hj⟩, prefixRow5_countPrefixGE vs ⟨pos, hlt⟩ ⟨j, hj⟩]
          exact hzvs ⟨pos, hlt⟩ ⟨j, hj⟩
      -- Walk enumGe3Try from val = 0 to val = targetVal!
      have hgoal : packPerm z ∈ enumGe3Try (fun val a =>
            if ((usedOf z pos >>> val) &&& 1 == 1) then a
            else if (pos > 0 && ((reqDr >>> (pos - 1)) &&& 1 == 1)) && !(prev > val) then a
            else if ((reqDl >>> val) &&& 1 == 1) && ((usedOf z pos >>> (val + 1)) &&& 1 == 0) then a
            else
              let addInv := if val < 10 then (prefixRow5 z pos >>> (5 * (val + 1))) &&& 15 else 0
              if invOf z pos + addInv > maxInv then a
              else
                let nextRow := prefixRow5 z pos + onesMask5 val
                if rowGE5 (prefixRow5 u (pos + 0 + 1)) (prefixRow5 vs (pos + 0 + 1)) nextRow then
                  enumGe3Bt (pos + 1)
                    ((List.range (11 - (pos + 1))).map fun k => prefixRow5 u (pos + (k + 1) + 1))
                    ((List.range (11 - (pos + 1))).map fun k => prefixRow5 vs (pos + (k + 1) + 1))
                    reqDr reqDl lu maxInv wantPar
                    (usedOf z pos ||| (1 <<< val)) nextRow (setP (permOf z pos) pos val) val (invOf z pos + addInv) a
                else a) 11 0 acc := by
        apply enumGe3Try_hit _ (packPerm z) targetVal
        · intro val a hxa
          dsimp only
          by_cases h1 : ((usedOf z pos >>> val) &&& 1 == 1) = true
          · simp only [h1, ite_true]; exact hxa
          · simp only [h1]
            by_cases h2 : ((pos > 0 && ((reqDr >>> (pos - 1)) &&& 1 == 1)) && !(prev > val)) = true
            · simp only [h2, ite_true]; exact hxa
            · simp only [h2]
              by_cases h3 : (((reqDl >>> val) &&& 1 == 1) && ((usedOf z pos >>> (val + 1)) &&& 1 == 0)) = true
              · simp only [h3, ite_true]; exact hxa
              · simp only [h3]
                by_cases h4 : invOf z pos + (if val < 10 then (prefixRow5 z pos >>> (5 * (val + 1))) &&& 15 else 0) > maxInv
                · simp only [h4, ite_true]; exact hxa
                · simp only [h4, ite_false]
                  by_cases h5 : rowGE5 (prefixRow5 u (pos + 0 + 1)) (prefixRow5 vs (pos + 0 + 1)) (prefixRow5 z pos + onesMask5 val) = true
                  · simp only [h5, ite_true]
                    exact mem_enumGe3Bt_mono _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hxa
                  · simp only [h5]; exact hxa
        · intro a
          simp only [hnot_used, hnot_dr, hnot_dl, Bool.false_eq_true, ite_false, hnot_max, hnextRow, hrowOK, ite_true]
          rw [hinv_step]
          have hu_map : ((List.range (11 - (pos + 1))).map fun k => prefixRow5 u (pos + (k + 1) + 1)) =
                        ((List.range (11 - (pos + 1))).map fun k => prefixRow5 u (pos + 1 + k + 1)) := by
            apply List.map_congr_left; intro k _; congr 1; omega
          have hv_map : ((List.range (11 - (pos + 1))).map fun k => prefixRow5 vs (pos + (k + 1) + 1)) =
                        ((List.range (11 - (pos + 1))).map fun k => prefixRow5 vs (pos + 1 + k + 1)) := by
            apply List.map_congr_left; intro k _; congr 1; omega
          rw [hu_map, hv_map]
          have hused' : usedOf z pos ||| (1 <<< targetVal) = usedOf z (pos + 1) := by simp [usedOf, hlt, targetVal]
          have hperm' : setP (permOf z pos) pos targetVal = permOf z (pos + 1) := by simp [permOf, hlt, targetVal]
          rw [hused', hperm']
          exact ih (pos + 1) targetVal a (by omega) (by omega) (fun _ => rfl)
        · omega
        · omega
      simpa only [Function.comp_def] using hgoal
  have h0 := hbt 11 0 11 [] rfl (by omega) (fun hp => by omega)
  simpa [usedOf, prefixRow5, permOf, invOf] using h0

/-! ### Section 5: Balanced-tree DAG certificate verifier and master soundness theorem -/

inductive BTree (α : Type) where
  | leaf (val : α)
  | node (l r : BTree α)

noncomputable def getTree {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx => if idx % 2 == 0 then getTree l (idx / 2) else getTree r (idx / 2)

inductive CertKind where
  | rightInv (s : Nat) (child : Int)
  | leftInv (t : Nat) (child : Int)
  | recStep (s : Nat) (c1 c2 : Int)
      (covs : List (Nat × Int))
      (ge3s : List (Nat × Nat × Int × Int × Int))

structure CertNode where
  u : Nat
  v : Nat
  poly : PolyL
  kind : CertKind

noncomputable def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && nodupNat xs

theorem nodupNat_sound {l : List Nat} (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    have : t.any (· == a) = true := List.any_eq_true.mpr ⟨a, hm, beq_self_eq_true a⟩
    rw [h.1] at this; cases this

noncomputable def lookupPoly (dag : BTree CertNode) (nid : Nat) (u v : Nat) (idx : Int) : Option PolyL :=
  if idx < 0 then
    if !bruhatLeP u v then some []
    else if invLenP v - invLenP u ≤ 2 then some [1]
    else none
  else
    let id := idx.toNat
    if id < nid then
      let nd := getTree dag id
      if nd.u == u && nd.v == v then some nd.poly else none
    else none

noncomputable def sumCovs (dag : BTree CertNode) (nid u vs s : Nat) : List (Nat × Int) → Option PolyL
  | [] => some []
  | (z, uzIdx) :: rest =>
    if isValidPerm z && (invLenP z + 1 == invLenP vs) && bruhatLeP z vs &&
       (((drMask z >>> s) &&& 1) == 1) then
      match lookupPoly dag nid u z uzIdx, sumCovs dag nid u vs s rest with
      | some puz, some acc => some (polyAddL (polyShiftL 1 puz) acc)
      | _, _ => none
    else none

noncomputable def sumGe3s (dag : BTree CertNode) (nid u v vs s : Nat) : List (Nat × Nat × Int × Int × Int) → Option PolyL
  | [] => some []
  | (z, lz, mu, zvsIdx, uzIdx) :: rest =>
    if isValidPerm z && (invLenP z == lz) && (invLenP vs ≥ lz + 3) &&
       ((invLenP vs - lz) % 2 == 1) && bruhatLeP z vs && (((drMask z >>> s) &&& 1) == 1) then
      match lookupPoly dag nid z vs zvsIdx with
      | none => none
      | some pzvs =>
        if pzvs.getD ((invLenP vs - lz - 1) / 2) 0 == mu then
          if mu == 0 then sumGe3s dag nid u v vs s rest
          else
            match lookupPoly dag nid u z uzIdx, sumGe3s dag nid u v vs s rest with
            | some puz, some acc =>
              some (polyAddL (polyScaleL mu (polyShiftL ((invLenP v - lz) / 2) puz)) acc)
            | _, _ => none
        else none
    else none

noncomputable def verifyNode (dag : BTree CertNode) (nid : Nat) : Bool :=
  let nd := getTree dag nid
  if !(isValidPerm nd.u && isValidPerm nd.v) then false
  else match nd.kind with
    | .rightInv s child =>
      if s < 10 && (getP nd.v s > getP nd.v (s + 1)) then
        match lookupPoly dag nid (swapAdjP nd.u s) nd.v child with
        | some p => polyEqL nd.poly p
        | none => false
      else false
    | .leftInv t child =>
      if t < 10 && (getP (invPerm nd.v) t > getP (invPerm nd.v) (t + 1)) then
        match lookupPoly dag nid (swapLeftP nd.u t) nd.v child with
        | some p => polyEqL nd.poly p
        | none => false
      else false
    | .recStep s c1 c2 covs ge3s =>
      if s < 10 && (getP nd.v s > getP nd.v (s + 1)) && (getP nd.u s > getP nd.u (s + 1)) then
        let vs := swapAdjP nd.v s
        let us := swapAdjP nd.u s
        let covZs := covs.map (·.1)
        let ge3Zs := ge3s.map (·.1)
        let lu := invLenP nd.u
        let lvs := invLenP vs
        let covOK := (enumCovers nd.u vs s).all (fun z => covZs.any (· == z))
        let ge3OK :=
          if lvs < lu + 3 then true
          else
            let reqDr := drMask vs ||| (1 <<< s)
            let reqDl := dlMask vs
            (enumGe3Swar (buildRows5 nd.u) (buildRows5 vs) reqDr reqDl lu (lvs - 3) ((lvs - 1) % 2)).all
              (fun z => ge3Zs.any (· == z))
        if covOK && ge3OK && nodupNat (covZs ++ ge3Zs) then
          match lookupPoly dag nid nd.u vs c1, lookupPoly dag nid us vs c2,
                sumCovs dag nid nd.u vs s covs, sumGe3s dag nid nd.u nd.v vs s ge3s with
          | some p1, some p2, some pcov, some pge3 =>
            polyEqL nd.poly (polySubL (polyAddL (polyShiftL 1 p1) p2) (polyAddL pcov pge3))
          | _, _, _, _ => false
        else false
      else false

noncomputable def checkRange (dag : BTree CertNode) (lo len : Nat) : Bool :=
  match len with
  | 0 => true
  | len' + 1 => verifyNode dag lo && checkRange dag (lo + 1) len'

theorem checkRange_sound {dag : BTree CertNode} {lo len : Nat}
    (h : checkRange dag lo len = true) :
    ∀ nid, lo ≤ nid → nid < lo + len → verifyNode dag nid = true := by
  induction len generalizing lo with
  | zero => intro nid h1 h2; omega
  | succ len ih =>
    intro nid h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases he : nid = lo
    · subst he; exact h.1
    · exact ih h.2 nid (by omega) (by omega)

theorem checkRange_append {dag : BTree CertNode} {lo a b : Nat}
    (ha : checkRange dag lo a = true) (hb : checkRange dag (lo + a) b = true) :
    checkRange dag lo (a + b) = true := by
  induction a generalizing lo with
  | zero => simpa [Nat.zero_add] using hb
  | succ a ih =>
    rw [show (a + 1) + b = (a + b) + 1 by omega]
    simp only [checkRange, Bool.and_eq_true] at ha ⊢
    refine ⟨ha.1, ih ha.2 ?_⟩
    rwa [show lo + 1 + a = lo + (a + 1) by omega]

/-! #### Soundness of `lookupPoly`, `sumCovs`, `sumGe3s`, and `verifyDag_sound` -/

private theorem lookupPoly_sound {P : Perm 11 → Perm 11 → Poly} (hKL : IsKLFamily 11 P)
    (dag : BTree CertNode) (nid : Nat)
    (hih : ∀ k < nid, ∃ hu hv,
      P (unpackPerm (getTree dag k).u hu) (unpackPerm (getTree dag k).v hv) =
      polyOfList (getTree dag k).poly)
    {u v : Perm 11} {idx : Int} {res : PolyL}
    (h : lookupPoly dag nid (packPerm u) (packPerm v) idx = some res) :
    P u v = polyOfList res := by
  unfold lookupPoly at h
  by_cases hneg : idx < 0
  · simp only [hneg, ite_true] at h
    by_cases hle : bruhatLeP (packPerm u) (packPerm v) = true
    · simp only [hle, Bool.not_true, Bool.false_eq_true, ite_false] at h
      have huv : BruhatLe u v := (bruhatLeP_packPerm_iff u v).mp hle
      by_cases hgap : invLenP (packPerm v) - invLenP (packPerm u) ≤ 2
      · simp only [hgap, ite_true, Option.some.injEq] at h
        rw [← h, polyOfList_one]
        rw [invLenP_packPerm v, invLenP_packPerm u] at hgap
        exact kl_base_le2 hKL huv hgap
      · simp [hgap] at h
    · have hfalse : bruhatLeP (packPerm u) (packPerm v) = false := by
        cases hc : bruhatLeP (packPerm u) (packPerm v)
        · rfl
        · exact False.elim (hle hc)
      simp only [hfalse, Bool.not_false, ite_true, Option.some.injEq] at h
      rw [← h, polyOfList_nil]
      apply hKL.1 u v
      intro huv; exact hle ((bruhatLeP_packPerm_iff u v).mpr huv)
  · simp only [hneg, ite_false] at h
    by_cases hlt : idx.toNat < nid
    · simp only [hlt, ite_true] at h
      obtain ⟨hu', hv', hp'⟩ := hih idx.toNat hlt
      by_cases heq : ((getTree dag idx.toNat).u == packPerm u && (getTree dag idx.toNat).v == packPerm v) = true
      · simp only [heq, ite_true, Option.some.injEq] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        have hu_eq : unpackPerm (getTree dag idx.toNat).u hu' = u := by
          apply Perm.ext; intro i; apply Fin.ext
          rw [← getP_packPerm (unpackPerm (getTree dag idx.toNat).u hu') i,
              packPerm_unpackPerm, heq.1, getP_packPerm u i]
        have hv_eq : unpackPerm (getTree dag idx.toNat).v hv' = v := by
          apply Perm.ext; intro i; apply Fin.ext
          rw [← getP_packPerm (unpackPerm (getTree dag idx.toNat).v hv') i,
              packPerm_unpackPerm, heq.2, getP_packPerm v i]
        rw [← hu_eq, ← hv_eq, hp', h]
      · simp [heq] at h
    · simp [hlt] at h

private theorem packPerm_inj {a b : Perm 11} (h : packPerm a = packPerm b) : a = b := by
  apply Perm.ext; intro i; apply Fin.ext
  rw [← getP_packPerm a i, ← getP_packPerm b i, h]

private theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  by_cases hc : c
  · simp only [hc, ite_true]
  · exact False.elim (hc h)

private theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  by_cases hc : c
  · exact False.elim (h hc)
  · simp only [hc, ite_false]

private theorem sumCovs_sound {P : Perm 11 → Perm 11 → Poly} (hKL : IsKLFamily 11 P)
    (dag : BTree CertNode) (nid : Nat)
    (hih : ∀ k < nid, ∃ hu hv,
      P (unpackPerm (getTree dag k).u hu) (unpackPerm (getTree dag k).v hv) =
      polyOfList (getTree dag k).poly)
    (u v : Perm 11) (s : Fin 10)
    (hs : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val)
    (covs : List (Nat × Int)) (res : PolyL)
    (h : sumCovs dag nid (packPerm u) (packPerm (swapAdj v s)) s.val covs = some res) :
    ∃ L : List (Perm 11),
      L.map packPerm = covs.map (·.1) ∧
      polyOfList res = L.foldl (fun acc z =>
        polyAdd acc (
          if BruhatLe z (swapAdj v s) ∧ z ≠ swapAdj v s ∧
             (invLen (swapAdj v s) - invLen z) % 2 = 1 ∧
             (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
            polyScale (P z (swapAdj v s) ((invLen (swapAdj v s) - invLen z - 1) / 2))
              (polyShift ((invLen v - invLen z) / 2) (P u z))
          else polyZero)) polyZero := by
  let vs := swapAdj v s
  have hlen_vs : invLen vs + 1 = invLen v := invLen_swapAdj_lt v s hs
  let f : Perm 11 → Poly := fun z =>
    if BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
       (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
      polyScale (P z vs ((invLen vs - invLen z - 1) / 2))
        (polyShift ((invLen v - invLen z) / 2) (P u z))
    else polyZero
  induction covs generalizing res with
  | nil =>
    simp only [sumCovs, Option.some.injEq] at h
    exact ⟨[], rfl, by rw [← h, polyOfList_nil]; rfl⟩
  | cons entry rest ih =>
    rcases entry with ⟨zp, uzIdx⟩
    unfold sumCovs at h
    split at h
    · rename_i hguard
      simp only [Bool.and_eq_true] at hguard
      have hz_val : isValidPerm zp = true := hguard.1.1.1
      let z : Perm 11 := unpackPerm zp hz_val
      have hzp : packPerm z = zp := packPerm_unpackPerm zp hz_val
      rw [← hzp] at hguard h
      have hlen_z : invLen z + 1 = invLen vs := by
        have := beq_iff_eq.mp hguard.1.1.2; rwa [invLenP_packPerm z, invLenP_packPerm vs] at this
      have hzvs : BruhatLe z vs := (bruhatLeP_packPerm_iff z vs).mp hguard.1.2
      have hzs : (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val :=
        ((drMask_bit_iff z s.val).mp hguard.2).2.2
      cases hlu : lookupPoly dag nid (packPerm u) (packPerm z) uzIdx with
      | none => simp [hlu] at h
      | some puz =>
        cases hrest : sumCovs dag nid (packPerm u) (packPerm (swapAdj v s)) s.val rest with
        | none => simp [hlu, hrest] at h
        | some acc =>
          simp only [hlu, hrest, Option.some.injEq] at h
          obtain ⟨L, hLmap, hLsum⟩ := ih acc hrest
          refine ⟨z :: L, by simp [hzp, hLmap], ?_⟩
          rw [← h, polyOfList_add, polyOfList_shift, ← lookupPoly_sound hKL dag nid hih hlu, hLsum]
          have hfz : f z = polyShift 1 (P u z) := by
            dsimp only [f]
            have hcond : BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
                (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val :=
              ⟨hzvs, fun e => by rw [e] at hlen_z; omega, by omega, hzs⟩
            rw [ite_pos' hcond]
            have h0 : (invLen vs - invLen z - 1) / 2 = 0 := by omega
            have h1 : (invLen v - invLen z) / 2 = 1 := by omega
            rw [h0, h1, kl_const_term_one hKL hzvs]
            apply poly_ext; intro k; simp [polyScale]
          rw [← hfz]
          change polyAdd (f z) (L.foldl (fun acc x => polyAdd acc (f x)) polyZero) =
                 (z :: L).foldl (fun acc x => polyAdd acc (f x)) polyZero
          simp only [List.foldl_cons, polyZero_add]
          apply poly_ext; intro k
          dsimp only [polyAdd]
          rw [foldl_polyAdd_apply, foldl_polyAdd_apply]
          exact (foldl_int_add_init' L (fun y => f y k) (f z k)).symm
    · cases h

private theorem sumGe3s_sound {P : Perm 11 → Perm 11 → Poly} (hKL : IsKLFamily 11 P)
    (dag : BTree CertNode) (nid : Nat)
    (hih : ∀ k < nid, ∃ hu hv,
      P (unpackPerm (getTree dag k).u hu) (unpackPerm (getTree dag k).v hv) =
      polyOfList (getTree dag k).poly)
    (u v : Perm 11) (s : Fin 10)
    (hs : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val)
    (ge3s : List (Nat × Nat × Int × Int × Int)) (res : PolyL)
    (h : sumGe3s dag nid (packPerm u) (packPerm v) (packPerm (swapAdj v s)) s.val ge3s = some res) :
    ∃ L : List (Perm 11),
      L.map packPerm = ge3s.map (·.1) ∧
      polyOfList res = L.foldl (fun acc z =>
        polyAdd acc (
          if BruhatLe z (swapAdj v s) ∧ z ≠ swapAdj v s ∧
             (invLen (swapAdj v s) - invLen z) % 2 = 1 ∧
             (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
            polyScale (P z (swapAdj v s) ((invLen (swapAdj v s) - invLen z - 1) / 2))
              (polyShift ((invLen v - invLen z) / 2) (P u z))
          else polyZero)) polyZero := by
  let vs := swapAdj v s
  let f : Perm 11 → Poly := fun z =>
    if BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
       (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
      polyScale (P z vs ((invLen vs - invLen z - 1) / 2))
        (polyShift ((invLen v - invLen z) / 2) (P u z))
    else polyZero
  induction ge3s generalizing res with
  | nil =>
    simp only [sumGe3s, Option.some.injEq] at h
    exact ⟨[], rfl, by rw [← h, polyOfList_nil]; rfl⟩
  | cons entry rest ih =>
    rcases entry with ⟨zp, lz, mu, zvsIdx, uzIdx⟩
    unfold sumGe3s at h
    split at h
    · rename_i hguard
      simp only [Bool.and_eq_true] at hguard
      have hz_val : isValidPerm zp = true := hguard.1.1.1.1.1
      let z : Perm 11 := unpackPerm zp hz_val
      have hzp : packPerm z = zp := packPerm_unpackPerm zp hz_val
      rw [← hzp] at hguard h
      have hlz : invLen z = lz := by
        have := beq_iff_eq.mp hguard.1.1.1.1.2; rwa [invLenP_packPerm z] at this
      have hgap : invLen vs ≥ lz + 3 := by
        have := of_decide_eq_true hguard.1.1.1.2; rwa [invLenP_packPerm vs] at this
      have hodd : (invLen vs - lz) % 2 = 1 := by
        have := beq_iff_eq.mp hguard.1.1.2; rwa [invLenP_packPerm vs] at this
      have hzvs : BruhatLe z vs := (bruhatLeP_packPerm_iff z vs).mp hguard.1.2
      have hzs : (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val :=
        ((drMask_bit_iff z s.val).mp hguard.2).2.2
      have hcond : BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
          (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val :=
        ⟨hzvs, fun e => by rw [e] at hlz; omega, by rw [hlz]; exact hodd, hzs⟩
      cases hzvs_l : lookupPoly dag nid (packPerm z) (packPerm (swapAdj v s)) zvsIdx with
      | none => simp [hzvs_l] at h
      | some pzvs =>
        simp only [hzvs_l] at h
        split at h
        · rename_i hmu_eq
          simp only [beq_iff_eq] at hmu_eq
          have hP_mu : P z vs ((invLen vs - invLen z - 1) / 2) = mu := by
            have := congrFun (lookupPoly_sound hKL dag nid hih hzvs_l) ((invLen vs - invLen z - 1) / 2)
            rw [this]; unfold polyOfList
            rw [invLenP_packPerm vs] at hmu_eq
            rw [hlz]; exact hmu_eq
          by_cases hmu0 : mu = 0
          · simp only [hmu0, beq_self_eq_true, ite_true] at h
            obtain ⟨L, hLmap, hLsum⟩ := ih res h
            refine ⟨z :: L, by simp [hzp, hLmap], ?_⟩
            have hfz0 : f z = polyZero := by
              dsimp only [f]; rw [ite_pos' hcond, hP_mu, hmu0]
              apply poly_ext; intro k; simp [polyScale, polyZero]
            change polyOfList res = (z :: L).foldl (fun acc x => polyAdd acc (f x)) polyZero
            simp only [List.foldl_cons, polyZero_add, hfz0]
            exact hLsum
          · have hmu_f : (mu == 0) = false := by simp [hmu0]
            simp only [hmu_f, Bool.false_eq_true, ite_false] at h
            cases huz_l : lookupPoly dag nid (packPerm u) (packPerm z) uzIdx with
            | none => simp [huz_l] at h
            | some puz =>
              cases hrest : sumGe3s dag nid (packPerm u) (packPerm v) (packPerm (swapAdj v s)) s.val rest with
              | none => simp [huz_l, hrest] at h
              | some acc =>
                simp only [huz_l, hrest, Option.some.injEq] at h
                obtain ⟨L, hLmap, hLsum⟩ := ih acc hrest
                refine ⟨z :: L, by simp [hzp, hLmap], ?_⟩
                rw [← h, polyOfList_add, polyOfList_scale, polyOfList_shift,
                    ← lookupPoly_sound hKL dag nid hih huz_l, hLsum]
                have hfz : f z = polyScale mu (polyShift ((invLenP (packPerm v) - lz) / 2) (P u z)) := by
                  dsimp only [f]; rw [ite_pos' hcond, hP_mu, invLenP_packPerm v, hlz]
                rw [← hfz]
                change polyAdd (f z) (L.foldl (fun acc x => polyAdd acc (f x)) polyZero) =
                       (z :: L).foldl (fun acc x => polyAdd acc (f x)) polyZero
                simp only [List.foldl_cons, polyZero_add]
                apply poly_ext; intro k
                dsimp only [polyAdd]
                rw [foldl_polyAdd_apply, foldl_polyAdd_apply]
                exact (foldl_int_add_init' L (fun y => f y k) (f z k)).symm
        · cases h
    · cases h

theorem verifyDag_sound {P : Perm 11 → Perm 11 → Poly} (hKL : IsKLFamily 11 P)
    (dag : BTree CertNode) (N : Nat)
    (hok : ∀ nid < N, verifyNode dag nid = true) :
    ∀ nid < N, ∃ hu hv,
      P (unpackPerm (getTree dag nid).u hu) (unpackPerm (getTree dag nid).v hv) =
      polyOfList (getTree dag nid).poly := by
  suffices hstrong : ∀ M nid, nid < M → nid < N → ∃ hu hv,
      P (unpackPerm (getTree dag nid).u hu) (unpackPerm (getTree dag nid).v hv) =
      polyOfList (getTree dag nid).poly from fun nid hn => hstrong N nid hn hn
  intro M
  induction M with
  | zero => intro nid h1; omega
  | succ M ih =>
    intro nid hltM hltN
    have hih : ∀ k < nid, ∃ hu hv,
        P (unpackPerm (getTree dag k).u hu) (unpackPerm (getTree dag k).v hv) =
        polyOfList (getTree dag k).poly := fun k hk => ih k (by omega) (by omega)
    have hvn := hok nid hltN
    unfold verifyNode at hvn
    generalize hnd_eq : getTree dag nid = nd at hvn ⊢
    have hvalid : isValidPerm nd.u = true ∧ isValidPerm nd.v = true := by
      cases hu : isValidPerm nd.u <;> cases hv : isValidPerm nd.v <;> simp [hu, hv] at hvn
      exact ⟨rfl, rfl⟩
    refine ⟨hvalid.1, hvalid.2, ?_⟩
    let u := unpackPerm nd.u hvalid.1
    let v := unpackPerm nd.v hvalid.2
    have hpu : packPerm u = nd.u := packPerm_unpackPerm nd.u hvalid.1
    have hpv : packPerm v = nd.v := packPerm_unpackPerm nd.v hvalid.2
    change P u v = polyOfList nd.poly
    simp only [hvalid.1, hvalid.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false] at hvn
    cases hkind : nd.kind with
    | rightInv s child =>
      simp only [hkind] at hvn
      split at hvn
      · rename_i hguard
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        have hs10 : s < 10 := hguard.1
        have hvd : (v.f ⟨s + 1, by omega⟩).val < (v.f ⟨s, by omega⟩).val := by
          have := hguard.2
          rw [← hpv, getP_packPerm v ⟨s, by omega⟩, getP_packPerm v ⟨s + 1, by omega⟩] at this
          exact this
        cases hlu : lookupPoly dag nid (swapAdjP nd.u s) nd.v child with
        | none => simp [hlu] at hvn
        | some p =>
          simp only [hlu] at hvn
          rw [← hpu, ← hpv, ← packPerm_swapAdj u ⟨s, hs10⟩] at hlu
          have hp_eq := lookupPoly_sound hKL dag nid hih hlu
          rw [← kl_right_invariance hKL v ⟨s, hs10⟩ hvd u, hp_eq, polyEqL_sound hvn]
      · cases hvn
    | leftInv t child =>
      simp only [hkind] at hvn
      split at hvn
      · rename_i hguard
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        have ht10 : t < 10 := hguard.1
        have hvd : (v.inv ⟨t + 1, by omega⟩).val < (v.inv ⟨t, by omega⟩).val := by
          have := hguard.2
          rw [← hpv, invPerm_packPerm v, getP_packPerm v.symm ⟨t, by omega⟩, getP_packPerm v.symm ⟨t + 1, by omega⟩] at this
          exact this
        cases hlu : lookupPoly dag nid (swapLeftP nd.u t) nd.v child with
        | none => simp [hlu] at hvn
        | some p =>
          simp only [hlu] at hvn
          rw [← hpu, ← hpv, ← packPerm_swapLeft u ⟨t, ht10⟩] at hlu
          have hp_eq := lookupPoly_sound hKL dag nid hih hlu
          rw [← kl_left_invariance hKL v ⟨t, ht10⟩ hvd u, hp_eq, polyEqL_sound hvn]
      · cases hvn
    | recStep s c1 c2 covs ge3s =>
      simp only [hkind] at hvn
      split at hvn
      · rename_i hguard
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
        have hs10 : s < 10 := hguard.1.1
        let sf : Fin 10 := ⟨s, hs10⟩
        have hvd : (v.f ⟨s + 1, by omega⟩).val < (v.f ⟨s, by omega⟩).val := by
          have := hguard.1.2
          rw [← hpv, getP_packPerm v ⟨s, by omega⟩, getP_packPerm v ⟨s + 1, by omega⟩] at this
          exact this
        have hud : (u.f ⟨s + 1, by omega⟩).val < (u.f ⟨s, by omega⟩).val := by
          have := hguard.2
          rw [← hpu, getP_packPerm u ⟨s, by omega⟩, getP_packPerm u ⟨s + 1, by omega⟩] at this
          exact this
        generalize hge3_def :
          (if invLenP (swapAdjP nd.v s) < invLenP nd.u + 3 then true
           else (enumGe3Swar (buildRows5 nd.u) (buildRows5 (swapAdjP nd.v s))
             (drMask (swapAdjP nd.v s) ||| (1 <<< s)) (dlMask (swapAdjP nd.v s))
             (invLenP nd.u) (invLenP (swapAdjP nd.v s) - 3) ((invLenP (swapAdjP nd.v s) - 1) % 2)).all
             (fun z => (ge3s.map (·.1)).any (· == z))) = ge3OK at hvn
        split at hvn
        · rename_i hcov_all
          simp only [Bool.and_eq_true] at hcov_all
          rcases hcov_all with ⟨⟨hcovOK, hge3OK⟩, hnodup⟩
          rw [← hge3_def] at hge3OK
          cases hc1 : lookupPoly dag nid nd.u (swapAdjP nd.v s) c1 with
          | none => simp [hc1] at hvn
          | some p1 =>
            cases hc2 : lookupPoly dag nid (swapAdjP nd.u s) (swapAdjP nd.v s) c2 with
            | none => simp [hc1, hc2] at hvn
            | some p2 =>
              cases hsc : sumCovs dag nid nd.u (swapAdjP nd.v s) s covs with
              | none => simp [hc1, hc2, hsc] at hvn
              | some pcov =>
                cases hsg : sumGe3s dag nid nd.u nd.v (swapAdjP nd.v s) s ge3s with
                | none => simp [hc1, hc2, hsc, hsg] at hvn
                | some pge3 =>
                  simp only [hc1, hc2, hsc, hsg] at hvn
                  rw [← hpu, ← hpv, ← packPerm_swapAdj v sf] at hc1 hsc
                  rw [← hpu, ← hpv, ← packPerm_swapAdj u sf, ← packPerm_swapAdj v sf] at hc2
                  rw [← hpu, ← hpv, ← packPerm_swapAdj v sf] at hsg
                  have hp1 := lookupPoly_sound hKL dag nid hih hc1
                  have hp2 := lookupPoly_sound hKL dag nid hih hc2
                  obtain ⟨Lcov, hLcov_map, hLcov_sum⟩ := sumCovs_sound hKL dag nid hih u v sf hvd covs pcov hsc
                  obtain ⟨Lge3, hLge3_map, hLge3_sum⟩ := sumGe3s_sound hKL dag nid hih u v sf hvd ge3s pge3 hsg
                  let vs := swapAdj v sf
                  let f : Perm 11 → Poly := fun z =>
                    if BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
                       (z.f ⟨s + 1, by omega⟩).val < (z.f ⟨s, by omega⟩).val then
                      polyScale (P z vs ((invLen vs - invLen z - 1) / 2))
                        (polyShift ((invLen v - invLen z) / 2) (P u z))
                    else polyZero
                  have hL_nodup : (Lcov ++ Lge3).Nodup := by
                    have hnd_nat : ((Lcov ++ Lge3).map packPerm).Nodup := by
                      rw [List.map_append, hLcov_map, hLge3_map]; exact nodupNat_sound hnodup
                    -- Nodup of map implies Nodup of list!
                    have hof_map : ∀ {α β : Type} {g : α → β} {l : List α}, (l.map g).Nodup → l.Nodup := by
                      intro α β g l; induction l with
                      | nil => intro _; simp
                      | cons a t iht =>
                        intro hm; simp only [List.map_cons, List.nodup_cons] at hm
                        rw [List.nodup_cons]
                        exact ⟨fun ha => hm.1 (List.mem_map.mpr ⟨a, ha, rfl⟩), iht hm.2⟩
                    exact hof_map hnd_nat
                  have hL_cov : ∀ z : Perm 11, f z ≠ polyZero → z ∈ Lcov ++ Lge3 := by
                    intro z hfz
                    have hcond : BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
                        (z.f ⟨s + 1, by omega⟩).val < (z.f ⟨s, by omega⟩).val := by
                      by_cases hc : BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
                          (z.f ⟨s + 1, by omega⟩).val < (z.f ⟨s, by omega⟩).val
                      · exact hc
                      · exact False.elim (hfz (by dsimp only [f]; rw [ite_neg' hc]))
                    have huz : BruhatLe u z := by
                      by_cases h : BruhatLe u z
                      · exact h
                      · apply False.elim (hfz ?_)
                        dsimp only [f]; rw [ite_pos' hcond, hKL.1 u z h, polyShift_zero]
                        apply poly_ext; intro k; simp [polyScale, polyZero]
                    have hmu_ne : P z vs ((invLen vs - invLen z - 1) / 2) ≠ 0 := by
                      intro h0; apply hfz
                      dsimp only [f]; rw [ite_pos' hcond, h0]
                      apply poly_ext; intro k; simp [polyScale, polyZero]
                    have hlen_uz := invLen_le_of_bruhatLe huz
                    have hlen_zvs := invLen_le_of_bruhatLe hcond.1
                    have hlen_lt : invLen z < invLen vs := by
                      by_cases he : invLen z = invLen vs
                      · exact False.elim (hcond.2.1 (eq_of_bruhatLe_of_len_eq hcond.1 he))
                      · omega
                    by_cases hgap1 : invLen z + 1 = invLen vs
                    · -- Cover case: packPerm z ∈ enumCovers!
                      have hmem := mem_enumCovers (s := sf) hcond.1 hgap1 hcond.2.2.2 huz
                      rw [← hpu, ← hpv, ← packPerm_swapAdj v sf] at hcovOK
                      have hany := List.all_eq_true.mp hcovOK (packPerm z) hmem
                      rcases List.any_eq_true.mp hany with ⟨zp, hzp_in, hzp_eq⟩
                      simp only [beq_iff_eq] at hzp_eq
                      rw [← hLcov_map] at hzp_in
                      rcases List.mem_map.mp hzp_in with ⟨z', hz'L, hz'p⟩
                      have : z' = z := packPerm_inj (hz'p.trans hzp_eq)
                      exact List.mem_append_left Lge3 (this ▸ hz'L)
                    · -- Ge3 case: invLen vs - invLen z ≥ 3!
                      have hgap3 : invLen vs - invLen z ≥ 3 := by omega
                      have hnot_lt : ¬ (invLenP (swapAdjP nd.v s) < invLenP nd.u + 3) := by
                        rw [← hpu, ← hpv, ← packPerm_swapAdj v sf, invLenP_packPerm vs, invLenP_packPerm u]
                        omega
                      simp only [hnot_lt, ite_false] at hge3OK
                      rw [← hpu, ← hpv, ← packPerm_swapAdj v sf, invLenP_packPerm u, invLenP_packPerm vs] at hge3OK
                      have hmem := mem_enumGe3Swar (u := u) (vs := vs) (z := z)
                        (reqDr := drMask (packPerm vs) ||| (1 <<< s)) (reqDl := dlMask (packPerm vs))
                        (lu := invLen u) (maxInv := invLen vs - 3) (wantPar := (invLen vs - 1) % 2)
                        huz hcond.1 hlen_uz (by omega) (by omega)
                        (fun k hk => by
                          -- Either k = s (from 1 <<< s) or k ∈ drMask vs!
                          have hbit : (drMask (packPerm vs) ||| (1 <<< s)).testBit k.val = true :=
                            (and_one_eq_one_iff _ _).mp hk
                          rw [Nat.testBit_or] at hbit
                          rcases Bool.or_eq_true_iff.mp hbit with h1 | h2
                          · have hk' : (((drMask (packPerm vs) >>> k.val) &&& 1) == 1) = true :=
                              (and_one_eq_one_iff _ _).mpr h1
                            have hvs_d := ((drMask_bit_iff vs k.val).mp hk').2.2
                            by_cases hzd : (z.f ⟨k.val + 1, by omega⟩).val < (z.f ⟨k.val, by omega⟩).val
                            · exact hzd
                            · have hne : (z.f ⟨k.val, by omega⟩).val ≠ (z.f ⟨k.val + 1, by omega⟩).val := by
                                intro e; have := congrArg z.inv (Fin.ext e); rw [z.left_inv, z.left_inv] at this
                                have := congrArg Fin.val this; dsimp at this; omega
                              exact False.elim (hmu_ne (mu_zero_of_missing_right_descent hKL hcond.1 hgap3 hcond.2.2.1 k hvs_d (by omega)))
                          · have hks : k.val = s := by
                              rw [Nat.testBit_shiftLeft] at h2
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                              by_cases he : k.val = s
                              · exact he
                              · have hpos : 1 ≤ k.val - s := by omega
                                have h0 : (1 : Nat).testBit (k.val - s) = false :=
                                  Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by omega : 0 < 2) hpos; omega)
                                rw [h0] at h2; cases h2.2
                            have hk_eq : k = sf := Fin.ext hks
                            subst hk_eq; exact hcond.2.2.2)
                        (fun k hk => by
                          obtain ⟨hk10, _, hvs_dl⟩ := (dlMask_bit_iff vs k).mp hk
                          refine ⟨hk10, hk10, ?_⟩
                          by_cases hzd : (z.inv ⟨k + 1, by omega⟩).val < (z.inv ⟨k, by omega⟩).val
                          · exact hzd
                          · have hne : (z.inv ⟨k, by omega⟩).val ≠ (z.inv ⟨k + 1, by omega⟩).val := by
                              intro e; have := congrArg z.f (Fin.ext e); rw [z.right_inv, z.right_inv] at this
                              have := congrArg Fin.val this; dsimp at this; omega
                            have hlt_z : (z.inv ⟨(⟨k, hk10⟩ : Fin 10).val, by omega⟩).val <
                                (z.inv ⟨(⟨k, hk10⟩ : Fin 10).val + 1, by omega⟩).val := by dsimp only; omega
                            exact False.elim (hmu_ne (mu_zero_of_missing_left_descent hKL hcond.1 hgap3 hcond.2.2.1 ⟨k, hk10⟩ hvs_dl hlt_z)))
                      have hany := List.all_eq_true.mp hge3OK (packPerm z) hmem
                      rcases List.any_eq_true.mp hany with ⟨zp, hzp_in, hzp_eq⟩
                      simp only [beq_iff_eq] at hzp_eq
                      rw [← hLge3_map] at hzp_in
                      rcases List.mem_map.mp hzp_in with ⟨z', hz'L, hz'p⟩
                      have : z' = z := packPerm_inj (hz'p.trans hzp_eq)
                      exact List.mem_append_right Lcov (this ▸ hz'L)
                  -- Combine via kl_right_recurrence + permSum_eq_listSum!
                  rw [kl_right_recurrence hKL v sf hvd u, mulCPrimeRight_eq]
                  have hud' : (u.f ⟨sf.val, by omega⟩).val > (u.f ⟨sf.val + 1, by omega⟩).val := hud
                  simp only [hud', ite_true]
                  rw [permSum_eq_listSum f (Lcov ++ Lge3) hL_nodup hL_cov]
                  have hfold_app : (Lcov ++ Lge3).foldl (fun acc z => polyAdd acc (f z)) polyZero =
                      polyAdd (Lcov.foldl (fun acc z => polyAdd acc (f z)) polyZero)
                              (Lge3.foldl (fun acc z => polyAdd acc (f z)) polyZero) := by
                    apply poly_ext; intro k
                    rw [foldl_polyAdd_apply, List.foldl_append, foldl_int_add_init',
                        polyAdd, foldl_polyAdd_apply, foldl_polyAdd_apply]; rfl
                  rw [hfold_app, ← hLcov_sum, ← hLge3_sum, hp1, hp2, polyAdd_comm,
                      ← polyOfList_shift, ← polyOfList_add, ← polyOfList_add, ← polyOfList_sub]
                  exact (polyEqL_sound hvn).symm
        · cases hvn
      · cases hvn

end PatternMinerB61
