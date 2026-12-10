module

public import Init
public import MathsConjectures.Problems.LiuMdsEvenAll.Spec
public import MathsConjectures.Problems.LiuMdsEvenAll.FieldAlgebra

@[expose] public section

namespace LiuMdsEvenAll.FieldTransport
open Spec
open LiuMdsEvenAll.FieldAlgebra

noncomputable def addPolyF2 : List Bool → List Bool → List Bool
  | [], qs => qs
  | ps, [] => ps
  | a :: ps, b :: qs => xor a b :: addPolyF2 ps qs

noncomputable def scalePolyF2 (c : Bool) : List Bool → List Bool
  | [] => []
  | a :: ps => (c && a) :: scalePolyF2 c ps

noncomputable def mulPolyF2 : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: ps, qs => addPolyF2 (scalePolyF2 a qs) (false :: mulPolyF2 ps qs)

def toKPoly {q : Nat} (K : F2Field q) (p : List Bool) : List (Fin q) :=
  p.map (fun b => if b then K.one else K.zero)

theorem toKPoly_add {q : Nat} (K : F2Field q) (p1 p2 : List Bool) :
    toKPoly K (addPolyF2 p1 p2) = addPoly K (toKPoly K p1) (toKPoly K p2) := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 <;> simp [addPolyF2, addPoly, toKPoly]
  | cons a ps ih =>
    cases p2 with
    | nil => simp [addPolyF2, addPoly, toKPoly]
    | cons b qs =>
      rw [addPolyF2, toKPoly, List.map_cons]
      have htail : List.map (fun b => if b = true then K.one else K.zero) (addPolyF2 ps qs) =
          addPoly K (toKPoly K ps) (toKPoly K qs) := ih qs
      rw [htail]
      simp only [toKPoly, List.map_cons, addPoly]
      congr 1
      cases a <;> cases b <;> simp [K.zero_add, add_zero, K.add_self]

theorem toKPoly_scale {q : Nat} (K : F2Field q) (c : Bool) (p : List Bool) :
    toKPoly K (scalePolyF2 c p) = scalePoly K (if c then K.one else K.zero) (toKPoly K p) := by
  induction p with
  | nil => simp [scalePolyF2, scalePoly, toKPoly]
  | cons a ps ih =>
    rw [scalePolyF2, toKPoly, List.map_cons]
    have htail : List.map (fun b => if b = true then K.one else K.zero) (scalePolyF2 c ps) =
        scalePoly K (if c = true then K.one else K.zero) (toKPoly K ps) := ih
    rw [htail]
    simp only [toKPoly, List.map_cons, scalePoly]
    congr 1
    cases c <;> cases a <;> simp [K.one_mul, mul_zero, zero_mul]

theorem toKPoly_mul {q : Nat} (K : F2Field q) (p1 p2 : List Bool) :
    toKPoly K (mulPolyF2 p1 p2) = mulPoly K (toKPoly K p1) (toKPoly K p2) := by
  induction p1 with
  | nil => simp [mulPolyF2, mulPoly, toKPoly]
  | cons a ps ih =>
    rw [mulPolyF2, toKPoly_add, toKPoly_scale]
    have h0 : toKPoly K (false :: mulPolyF2 ps p2) = K.zero :: toKPoly K (mulPolyF2 ps p2) := by
      simp [toKPoly]
    rw [h0, ih]
    rfl

def xPowPlusX (q : Nat) : List Bool :=
  false :: true :: List.replicate (q - 2) false ++ [true]

theorem eval_xPowPlusX {q : Nat} (K : F2Field q) (hq : 2 ≤ q) (x : Fin q) :
    eval K (toKPoly K (xPowPlusX q)) x = K.zero := by
  have hrep : ∀ k : Nat,
      eval K (toKPoly K (List.replicate k false ++ [true])) x = pow K x k := by
    intro k
    induction k with
    | zero =>
      simp [List.replicate_zero, toKPoly, eval_cons, eval_nil, mul_zero, add_zero, pow_zero]
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, toKPoly, List.map_cons,
        eval_cons, Bool.false_eq_true, ite_false] at ih ⊢
      rw [ih, K.zero_add, pow_succ]
  simp only [xPowPlusX, List.cons_append, toKPoly, List.map_cons,
    Bool.false_eq_true, ite_false, ite_true]
  rw [eval_cons, eval_cons]
  have htail := hrep (q - 2)
  simp only [toKPoly] at htail
  rw [htail, K.zero_add, K.left_distrib, mul_one, ← K.mul_assoc, ← pow_two, ← pow_add]
  have hexp : 2 + (q - 2) = q := by omega
  rw [hexp, pow_q_eq_self K (by omega), K.add_self]

private theorem isZeroPoly_false_of_mem_one {q : Nat} (K : F2Field q) :
    ∀ p : List (Fin q), K.one ∈ p → isZeroPoly K p = false
  | [], h => by simp at h
  | c :: cs, h => by
    simp only [List.mem_cons] at h
    simp only [isZeroPoly]
    rcases h with rfl | hcs
    · have hne : (K.one == K.zero) = false := by
        simp [K.zero_ne_one.symm]
      simp [hne]
    · simp [isZeroPoly_false_of_mem_one K cs hcs]

theorem exists_root_of_divides_xPowPlusX {q : Nat} (K : F2Field q) (hq : 2 ≤ q)
    (M Q : List Bool) (hmul : mulPolyF2 M Q = xPowPlusX q)
    (hQlen : Q.length ≤ q) (hQnz : Q.any id = true) :
    ∃ α : Fin q, eval K (toKPoly K M) α = K.zero := by
  apply Classical.byContradiction
  intro hno
  have hMne : ∀ α : Fin q, eval K (toKPoly K M) α ≠ K.zero := by
    intro α h0
    exact hno ⟨α, h0⟩
  have hQ_mem_one : K.one ∈ toKPoly K Q := by
    rw [List.any_eq_true] at hQnz
    rcases hQnz with ⟨b, hb, hbt⟩
    have hbt' : b = true := by simpa [id] using hbt
    subst hbt'
    rw [toKPoly, List.mem_map]
    exact ⟨true, hb, rfl⟩
  have hQ_nz : isZeroPoly K (toKPoly K Q) = false :=
    isZeroPoly_false_of_mem_one K (toKPoly K Q) hQ_mem_one
  have hQ_roots : ∀ x ∈ List.finRange q, eval K (toKPoly K Q) x = K.zero := by
    intro x _
    have hprod : K.mul (eval K (toKPoly K M) x) (eval K (toKPoly K Q) x) = K.zero := by
      rw [← eval_mulPoly, ← toKPoly_mul, hmul, eval_xPowPlusX K hq x]
    rcases (mul_eq_zero K).mp hprod with h1 | h2
    · exact absurd h1 (hMne x)
    · exact h2
  have hbound := root_bound K (toKPoly K Q).length (toKPoly K Q) (List.finRange q)
    rfl hQ_nz (List.nodup_finRange q) hQ_roots
  have hlen1 : (toKPoly K Q).length = Q.length := List.length_map _
  rw [List.length_finRange, hlen1] at hbound
  omega

-- Concrete BitVec m arithmetic and evaluation homomorphism

def bitsOf {m : Nat} (a : BitVec m) : List Bool :=
  (List.finRange m).map (fun i => a.getLsbD i.val)

def xtBV {m : Nat} (modMask a : BitVec m) : BitVec m :=
  (a <<< 1) ^^^ (if a.getLsbD (m - 1) then modMask else 0)

noncomputable def xtPow {m : Nat} (modMask a : BitVec m) : Nat → BitVec m
  | 0 => a
  | k + 1 => xtBV modMask (xtPow modMask a k)

noncomputable def mulBV {m : Nat} (modMask a b : BitVec m) : BitVec m :=
  (List.finRange m).foldr
    (fun i acc => (if b.getLsbD i.val then xtPow modMask a i.val else 0) ^^^ acc) 0

noncomputable def evalBV {m : Nat} (K : F2Field (2 ^ m)) (α : Fin (2 ^ m)) (a : BitVec m) : Fin (2 ^ m) :=
  eval K (toKPoly K (bitsOf a)) α

theorem eval_toKPoly_finRange {q : Nat} (K : F2Field q) (α : Fin q) :
    ∀ (k : Nat) (f : Nat → Bool),
      eval K (toKPoly K ((List.finRange k).map (fun i => f i.val))) α =
        sumFin K k (fun i => if f i.val then pow K α i.val else K.zero)
  | 0, f => rfl
  | k + 1, f => by
    have ih := eval_toKPoly_finRange K α k (fun j => f (j + 1))
    rw [List.finRange_succ, List.map_cons, toKPoly, List.map_cons, eval_cons]
    have hcomp : List.map (fun b => if b = true then K.one else K.zero)
        (List.map (fun i => f i.val) (List.map Fin.succ (List.finRange k))) =
        toKPoly K ((List.finRange k).map (fun i => f (i.val + 1))) := by
      rw [toKPoly, List.map_map, List.map_map, List.map_map]
      rfl
    rw [hcomp, ih]
    have hrhs : sumFin K (k + 1) (fun i => if f i.val = true then pow K α i.val else K.zero) =
        K.add (if f 0 = true then K.one else K.zero)
          (sumFin K k (fun i => if f (i.val + 1) = true then pow K α (i.val + 1) else K.zero)) := by
      rw [sumFin_eq_sumList, List.finRange_succ, sumList_cons, sumList_map, ← sumFin_eq_sumList]
      simp [pow_zero]
      rfl
    rw [hrhs]
    have hmul : K.mul α (sumFin K k (fun i => if f (i.val + 1) then pow K α i.val else K.zero)) =
        sumFin K k (fun i => if f (i.val + 1) then pow K α (i.val + 1) else K.zero) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro i
      by_cases hfi : f (i.val + 1) = true
      · simp [hfi, pow_succ]
      · have hff : f (i.val + 1) = false := by cases h : f (i.val + 1) <;> simp_all
        simp [hff, mul_zero]
    rw [hmul]
    rfl

theorem evalBV_eq_sumFin {m : Nat} (K : F2Field (2 ^ m)) (α : Fin (2 ^ m)) (a : BitVec m) :
    evalBV K α a = sumFin K m (fun i => if a.getLsbD i.val then pow K α i.val else K.zero) :=
  eval_toKPoly_finRange K α m (fun j => a.getLsbD j)

theorem evalBV_zero {m : Nat} (K : F2Field (2 ^ m)) (α : Fin (2 ^ m)) :
    evalBV K α (0 : BitVec m) = K.zero := by
  rw [evalBV_eq_sumFin]
  refine Eq.trans ?_ (sumList_zero K (List.finRange m))
  apply sumFin_congr
  intro i
  simp

theorem evalBV_zero_bv {m : Nat} (K : F2Field (2 ^ m)) (α : Fin (2 ^ m)) :
    evalBV K α (0#m) = K.zero := evalBV_zero K α

theorem evalBV_one {m : Nat} (hm : 1 ≤ m) (K : F2Field (2 ^ m)) (α : Fin (2 ^ m)) :
    evalBV K α (1 : BitVec m) = K.one := by
  rw [evalBV_eq_sumFin]
  let z : Fin m := ⟨0, hm⟩
  refine Eq.trans ?_ (sumFin_ite_single K z K.one)
  apply sumFin_congr
  intro i
  have h1 : (1 : BitVec m) = (1#m) := rfl
  rw [h1, BitVec.getLsbD_one]
  by_cases hi0 : i.val = 0
  · have hiz : i = z := Fin.ext hi0
    have hz0 : z.val = 0 := rfl
    have hm0 : 0 < m := hm
    rw [hiz]
    simp [hm0, hz0, pow_zero]
  · have hiz : i ≠ z := fun h => hi0 (congrArg Fin.val h)
    have hfalse : (decide (0 < m) && decide (i.val = 0)) = false := by simp [hi0]
    simp [hiz, hfalse]

theorem evalBV_xor {m : Nat} (K : F2Field (2 ^ m)) (α : Fin (2 ^ m)) (a b : BitVec m) :
    evalBV K α (a ^^^ b) = K.add (evalBV K α a) (evalBV K α b) := by
  rw [evalBV_eq_sumFin, evalBV_eq_sumFin, evalBV_eq_sumFin, ← sumFin_add]
  apply sumFin_congr
  intro i
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> simp [K.zero_add, add_zero, K.add_self]

theorem sumFin_succ_head {q : Nat} (K : F2Field q) (n : Nat) (f : Fin (n + 1) → Fin q) :
    sumFin K (n + 1) f = K.add (f 0) (sumFin K n (fun i => f i.succ)) := by
  rw [sumFin_eq_sumList, List.finRange_succ, sumList_cons, sumList_map]
  rfl

theorem sumFin_succ_last {q : Nat} (K : F2Field q) (n : Nat) (f : Fin (n + 1) → Fin q) :
    sumFin K (n + 1) f = K.add (sumFin K n (fun i => f i.castSucc)) (f (Fin.last n)) := by
  rw [sumFin_eq_sumList, List.finRange_succ_last]
  have happend : ∀ (l1 l2 : List (Fin (n + 1))),
      sumList K f (l1 ++ l2) = K.add (sumList K f l1) (sumList K f l2) := by
    intro l1 l2
    induction l1 with
    | nil => simp [sumList_nil, K.zero_add]
    | cons a as ih => simp only [List.cons_append, sumList_cons, ih, K.add_assoc]
  rw [happend, sumList_map]
  simp only [sumList_cons, sumList_nil, add_zero]
  rfl

private theorem sumFin_congr_eq {q : Nat} (K : F2Field q) {n1 n2 : Nat} (h : n1 = n2)
    (f1 : Fin n1 → Fin q) (f2 : Fin n2 → Fin q)
    (hf : ∀ i : Fin n1, f1 i = f2 ⟨i.val, h ▸ i.isLt⟩) :
    sumFin K n1 f1 = sumFin K n2 f2 := by
  subst h
  exact sumFin_congr K hf

private theorem eval_toKPoly_append_true {q : Nat} (K : F2Field q) (α : Fin q) :
    ∀ l : List Bool, eval K (toKPoly K (l ++ [true])) α =
      K.add (eval K (toKPoly K l) α) (pow K α l.length)
  | [] => by simp [toKPoly, eval_cons, eval_nil, mul_zero, add_zero, K.zero_add, pow_zero]
  | b :: bs => by
    have ih := eval_toKPoly_append_true K α bs
    simp only [List.cons_append, toKPoly, List.map_cons, eval_cons, List.length_cons] at ih ⊢
    rw [ih, K.left_distrib, ← K.add_assoc, pow_succ]

theorem evalBV_shiftLeft_one {m : Nat} (hm : 1 ≤ m) (K : F2Field (2 ^ m))
    (α : Fin (2 ^ m)) (a : BitVec m) :
    evalBV K α (a <<< 1) =
      sumFin K (m - 1) (fun i => if a.getLsbD i.val then pow K α (i.val + 1) else K.zero) := by
  rw [evalBV_eq_sumFin]
  have hm1 : m = (m - 1) + 1 := by omega
  let f : Fin ((m - 1) + 1) → Fin (2 ^ m) := fun j =>
    if (a <<< 1).getLsbD j.val then pow K α j.val else K.zero
  have hcast : sumFin K m (fun j => if (a <<< 1).getLsbD j.val then pow K α j.val else K.zero) =
      sumFin K ((m - 1) + 1) f := sumFin_congr_eq K hm1 _ _ (fun _ => rfl)
  rw [hcast, sumFin_succ_head]
  have h0 : f 0 = K.zero := by
    dsimp [f]
    simp
  rw [h0, K.zero_add]
  apply sumFin_congr
  intro i
  dsimp [f]
  have hlsb : (a <<< 1).getLsbD (i.val + 1) = a.getLsbD i.val := by
    rw [BitVec.getLsbD_shiftLeft]
    have hlt1 : i.val + 1 < m := by have := i.isLt; omega
    have hge1 : ¬ i.val + 1 < 1 := by omega
    simp only [hlt1, decide_true, hge1, decide_false, Bool.not_false, Bool.true_and,
      Nat.add_sub_cancel]
  exact congrArg (fun b : Bool => if b = true then pow K α (i.val + 1) else K.zero) hlsb

theorem evalBV_xtBV {m : Nat} (hm : 1 ≤ m) (K : F2Field (2 ^ m)) (α : Fin (2 ^ m))
    (modMask : BitVec m) (hroot : eval K (toKPoly K (bitsOf modMask ++ [true])) α = K.zero)
    (a : BitVec m) :
    evalBV K α (xtBV modMask a) = K.mul α (evalBV K α a) := by
  have hm1 : m = (m - 1) + 1 := by omega
  have hmod_pow : pow K α m = evalBV K α modMask := by
    rw [eval_toKPoly_append_true] at hroot
    have hlen : (bitsOf modMask).length = m := by simp [bitsOf]
    rw [hlen] at hroot
    exact ((add_eq_zero_iff K).mp hroot).symm
  dsimp [xtBV]
  rw [evalBV_xor, evalBV_shiftLeft_one hm]
  have hmul : K.mul α (evalBV K α a) =
      sumFin K m (fun i => if a.getLsbD i.val then pow K α (i.val + 1) else K.zero) := by
    rw [evalBV_eq_sumFin, ← sumFin_mul_left]
    apply sumFin_congr
    intro i
    cases a.getLsbD i.val
    · simp [mul_zero]
    · simp [pow_succ]
  let g : Fin ((m - 1) + 1) → Fin (2 ^ m) := fun i =>
    if a.getLsbD i.val then pow K α (i.val + 1) else K.zero
  have hsplit : sumFin K m (fun i => if a.getLsbD i.val then pow K α (i.val + 1) else K.zero) =
      sumFin K ((m - 1) + 1) g := sumFin_congr_eq K hm1 _ _ (fun _ => rfl)
  rw [hmul, hsplit, sumFin_succ_last]
  congr 1
  dsimp [g]
  have hm1' : (m - 1) + 1 = m := by omega
  by_cases ha : a.getLsbD (m - 1) = true
  · simp only [ha, ite_true, hm1', hmod_pow]
  · simp only [ha]
    exact evalBV_zero_bv K α

theorem evalBV_xtPow {m : Nat} (hm : 1 ≤ m) (K : F2Field (2 ^ m)) (α : Fin (2 ^ m))
    (modMask : BitVec m) (hroot : eval K (toKPoly K (bitsOf modMask ++ [true])) α = K.zero)
    (a : BitVec m) :
    ∀ k : Nat, evalBV K α (xtPow modMask a k) = K.mul (pow K α k) (evalBV K α a)
  | 0 => by simp [xtPow, pow_zero, K.one_mul]
  | k + 1 => by
    have ih := evalBV_xtPow hm K α modMask hroot a k
    simp only [xtPow]
    rw [evalBV_xtBV hm K α modMask hroot, ih, pow_succ, K.mul_assoc]

theorem evalBV_mulBV {m : Nat} (hm : 1 ≤ m) (K : F2Field (2 ^ m)) (α : Fin (2 ^ m))
    (modMask : BitVec m) (hroot : eval K (toKPoly K (bitsOf modMask ++ [true])) α = K.zero)
    (a b : BitVec m) :
    evalBV K α (mulBV modMask a b) = K.mul (evalBV K α a) (evalBV K α b) := by
  have hfold : ∀ (l : List (Fin m)) (f : Fin m → BitVec m),
      evalBV K α (l.foldr (fun i acc => f i ^^^ acc) 0) =
        sumList K (fun i => evalBV K α (f i)) l := by
    intro l f
    induction l with
    | nil =>
      rw [List.foldr_nil, sumList_nil]
      exact evalBV_zero_bv K α
    | cons x xs ih =>
      rw [List.foldr_cons, evalBV_xor, ih, sumList_cons]
  rw [mulBV, hfold, ← sumFin_eq_sumList]
  have hterm : sumFin K m (fun i =>
      evalBV K α (if b.getLsbD i.val then xtPow modMask a i.val else 0)) =
      sumFin K m (fun i =>
        K.mul (if b.getLsbD i.val then pow K α i.val else K.zero) (evalBV K α a)) := by
    apply sumFin_congr
    intro i
    cases b.getLsbD i.val
    · simp only [Bool.false_eq_true, ite_false]
      rw [evalBV_zero, zero_mul]
    · simp [evalBV_xtPow hm K α modMask hroot a i.val]
  rw [hterm, sumFin_mul_right, ← evalBV_eq_sumFin, K.mul_comm]

theorem evalBV_inj {m : Nat} (hm : 1 ≤ m) (K : F2Field (2 ^ m)) (α : Fin (2 ^ m))
    (modMask : BitVec m) (hroot : eval K (toKPoly K (bitsOf modMask ++ [true])) α = K.zero)
    (hinv : ∀ x : BitVec m, x ≠ 0 → ∃ y : BitVec m, mulBV modMask x y = 1)
    {a b : BitVec m} (hab : evalBV K α a = evalBV K α b) : a = b := by
  have hdiff0 : evalBV K α (a ^^^ b) = K.zero := by
    rw [evalBV_xor, hab, K.add_self]
  have hxor0 : a ^^^ b = 0 := by
    apply Classical.byContradiction
    intro hne
    rcases hinv (a ^^^ b) hne with ⟨y, hy⟩
    have h1 := congrArg (evalBV K α) hy
    rw [evalBV_mulBV hm K α modMask hroot, hdiff0, zero_mul, evalBV_one hm] at h1
    exact K.zero_ne_one h1
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hbit := congrArg (fun z : BitVec m => z.getLsbD i) hxor0
  have h0bv : (0 : BitVec m) = 0#m := rfl
  rw [BitVec.getLsbD_xor, h0bv, BitVec.getLsbD_zero] at hbit
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

theorem evalBV_surj {m : Nat} (hm : 1 ≤ m) (K : F2Field (2 ^ m)) (α : Fin (2 ^ m))
    (modMask : BitVec m) (hroot : eval K (toKPoly K (bitsOf modMask ++ [true])) α = K.zero)
    (hinv : ∀ x : BitVec m, x ≠ 0 → ∃ y : BitVec m, mulBV modMask x y = 1)
    (y : Fin (2 ^ m)) : ∃ a : BitVec m, evalBV K α a = y := by
  have hinj : ∀ x1 x2 : Fin (2 ^ m),
      evalBV K α (BitVec.ofFin x1) = evalBV K α (BitVec.ofFin x2) → x1 = x2 := by
    intro x1 x2 h
    have hbv := evalBV_inj hm K α modMask hroot hinv h
    have hfin := congrArg BitVec.toFin hbv
    simpa using hfin
  rcases inj_imp_surj_fin hinj y with ⟨x, hx⟩
  exact ⟨BitVec.ofFin x, hx⟩

-- Concrete BitVec code predicates and transport

noncomputable def sumBV {m : Nat} (n : Nat) (f : Fin n → BitVec m) : BitVec m :=
  (List.finRange n).foldr (fun j acc => f j ^^^ acc) 0

noncomputable def dotBV {m : Nat} (modMask : BitVec m) (G : Fin (2 ^ m + 2) → Fin 3 → BitVec m)
    (r1 r2 : Fin 3) : BitVec m :=
  sumBV (2 ^ m + 2) (fun j => mulBV modMask (G j r1) (G j r2))

abbrev OrthBV {m : Nat} (modMask : BitVec m) (G : Fin (2 ^ m + 2) → Fin 3 → BitVec m) : Prop :=
  ∀ r1 r2 : Fin 3, dotBV modMask G r1 r2 = 0

noncomputable def det3BV {m : Nat} (modMask : BitVec m) (a b c : Fin 3 → BitVec m) : BitVec m :=
  mulBV modMask (a 0) (mulBV modMask (b 1) (c 2) ^^^ mulBV modMask (b 2) (c 1)) ^^^
  (mulBV modMask (a 1) (mulBV modMask (b 2) (c 0) ^^^ mulBV modMask (b 0) (c 2)) ^^^
   mulBV modMask (a 2) (mulBV modMask (b 0) (c 1) ^^^ mulBV modMask (b 1) (c 0)))

abbrev ArcBV {m : Nat} (modMask : BitVec m) (G : Fin (2 ^ m + 2) → Fin 3 → BitVec m) : Prop :=
  ∀ i j k : Fin (2 ^ m + 2), i ≠ j → i ≠ k → j ≠ k → det3BV modMask (G i) (G j) (G k) ≠ 0

theorem evalBV_sumBV {m : Nat} (K : F2Field (2 ^ m)) (α : Fin (2 ^ m))
    (n : Nat) (f : Fin n → BitVec m) :
    evalBV K α (sumBV n f) = sumFin K n (fun j => evalBV K α (f j)) := by
  rw [sumBV, sumFin_eq_sumList]
  induction List.finRange n with
  | nil =>
    rw [List.foldr_nil, sumList_nil]
    exact evalBV_zero_bv K α
  | cons a as ih =>
    rw [List.foldr_cons, evalBV_xor, ih, sumList_cons]

theorem evalBV_det3BV {m : Nat} (hm : 1 ≤ m) (K : F2Field (2 ^ m)) (α : Fin (2 ^ m))
    (modMask : BitVec m) (hroot : eval K (toKPoly K (bitsOf modMask ++ [true])) α = K.zero)
    (a b c : Fin 3 → BitVec m) :
    evalBV K α (det3BV modMask a b c) =
      det3 K (fun r => evalBV K α (a r)) (fun r => evalBV K α (b r)) (fun r => evalBV K α (c r)) := by
  simp only [det3BV, det3, evalBV_xor, evalBV_mulBV hm K α modMask hroot]

theorem hasCode_of_bvCode {m : Nat} (hm : 2 ≤ m) (K : F2Field (2 ^ m))
    (modMask : BitVec m) (Q : List Bool)
    (hmul : mulPolyF2 (bitsOf modMask ++ [true]) Q = xPowPlusX (2 ^ m))
    (hQlen : Q.length ≤ 2 ^ m) (hQnz : Q.any id = true)
    (hinv : ∀ x : BitVec m, x ≠ 0 → ∃ y : BitVec m, mulBV modMask x y = 1)
    (G : Fin (2 ^ m + 2) → Fin 3 → BitVec m)
    (horth : OrthBV modMask G) (harc : ArcBV modMask G) :
    HasCode (2 ^ m) K := by
  have h2q : 2 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  rcases exists_root_of_divides_xPowPlusX K h2q (bitsOf modMask ++ [true]) Q hmul hQlen hQnz with
    ⟨α, hroot⟩
  let G' : Fin (2 ^ m + 2) → Fin 3 → Fin (2 ^ m) := fun j r => evalBV K α (G j r)
  refine ⟨G', ?_, ?_⟩
  · intro r1 r2
    have hd : dot K G' r1 r2 = evalBV K α (dotBV modMask G r1 r2) := by
      dsimp [dot, dotBV, G']
      rw [evalBV_sumBV]
      apply sumFin_congr
      intro j
      rw [evalBV_mulBV (by omega) K α modMask hroot]
    rw [hd, horth r1 r2, evalBV_zero]
  · intro i j k hij hik hjk
    have hd : det3 K (G' i) (G' j) (G' k) = evalBV K α (det3BV modMask (G i) (G j) (G k)) :=
      (evalBV_det3BV (by omega) K α modMask hroot (G i) (G j) (G k)).symm
    rw [hd]
    intro h0
    have hzero : evalBV K α (det3BV modMask (G i) (G j) (G k)) = evalBV K α 0 :=
      h0.trans (evalBV_zero K α).symm
    exact harc i j k hij hik hjk (evalBV_inj (by omega) K α modMask hroot hinv hzero)

noncomputable def bvFieldOfHom {m : Nat} (hm : 2 ≤ m) (K : F2Field (2 ^ m))
    (modMask : BitVec m) (invBV : BitVec m → BitVec m) (Q : List Bool)
    (hmul : mulPolyF2 (bitsOf modMask ++ [true]) Q = xPowPlusX (2 ^ m))
    (hQlen : Q.length ≤ 2 ^ m) (hQnz : Q.any id = true)
    (hinv : ∀ x : BitVec m, x ≠ 0 → mulBV modMask x (invBV x) = 1) :
    { K_bv : F2Field (2 ^ m) //
      K_bv.zero = (0 : BitVec m).toFin ∧
      K_bv.one = (1 : BitVec m).toFin ∧
      (∀ a b : BitVec m, K_bv.add a.toFin b.toFin = (a ^^^ b).toFin) ∧
      (∀ a b : BitVec m, K_bv.mul a.toFin b.toFin = (mulBV modMask a b).toFin) ∧
      (∀ a : BitVec m, K_bv.inv a.toFin = (invBV a).toFin) ∧
      (HasCode (2 ^ m) K ↔ HasCode (2 ^ m) K_bv) } := by
  have hm1 : 1 ≤ m := by omega
  have h2q : 2 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have hroot_ex := exists_root_of_divides_xPowPlusX K h2q (bitsOf modMask ++ [true]) Q hmul hQlen hQnz
  let α := Classical.choose hroot_ex
  have hroot : eval K (toKPoly K (bitsOf modMask ++ [true])) α = K.zero :=
    Classical.choose_spec hroot_ex
  have hinv_ex : ∀ x : BitVec m, x ≠ 0 → ∃ y, mulBV modMask x y = 1 := fun x hx => ⟨invBV x, hinv x hx⟩
  have hinj : ∀ a b : BitVec m, evalBV K α a = evalBV K α b → a = b :=
    fun a b h => evalBV_inj hm1 K α modMask hroot hinv_ex h
  have hsurj : ∀ y : Fin (2 ^ m), ∃ a : BitVec m, evalBV K α a = y :=
    fun y => evalBV_surj hm1 K α modMask hroot hinv_ex y
  let f : Fin (2 ^ m) → Fin (2 ^ m) := fun x => evalBV K α (BitVec.ofFin x)
  have hf_inj : ∀ x1 x2, f x1 = f x2 → x1 = x2 := by
    intro x1 x2 h
    have hbv := hinj _ _ h
    simpa using congrArg BitVec.toFin hbv
  let K_bv : F2Field (2 ^ m) := {
    zero := (0 : BitVec m).toFin
    one := (1 : BitVec m).toFin
    add := fun x y => (BitVec.ofFin x ^^^ BitVec.ofFin y).toFin
    mul := fun x y => (mulBV modMask (BitVec.ofFin x) (BitVec.ofFin y)).toFin
    inv := fun x => (invBV (BitVec.ofFin x)).toFin
    zero_ne_one := by
      intro h
      have h1 : evalBV K α 0 = evalBV K α 1 := by
        have hbv := congrArg BitVec.ofFin h
        simp only [BitVec.ofFin_toFin] at hbv
        rw [hbv]
      rw [evalBV_zero, evalBV_one hm1] at h1
      exact K.zero_ne_one h1
    add_assoc := fun a b c => by
      apply hf_inj
      dsimp only [f]
      rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin, evalBV_xor, evalBV_xor,
          evalBV_xor, evalBV_xor, K.add_assoc]
    add_comm := fun a b => by
      apply hf_inj
      dsimp only [f]
      rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin, evalBV_xor, evalBV_xor, K.add_comm]
    zero_add := fun a => by
      apply hf_inj
      dsimp only [f]
      rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin, evalBV_xor, evalBV_zero, K.zero_add]
    add_self := fun a => by
      apply hf_inj
      dsimp only [f]
      rw [BitVec.ofFin_toFin, evalBV_xor, evalBV_zero, K.add_self]
    mul_assoc := fun a b c => by
      apply hf_inj
      dsimp only [f]
      rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin,
          evalBV_mulBV hm1 K α modMask hroot, evalBV_mulBV hm1 K α modMask hroot,
          evalBV_mulBV hm1 K α modMask hroot, evalBV_mulBV hm1 K α modMask hroot, K.mul_assoc]
    mul_comm := fun a b => by
      apply hf_inj
      dsimp only [f]
      rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin,
          evalBV_mulBV hm1 K α modMask hroot, evalBV_mulBV hm1 K α modMask hroot, K.mul_comm]
    one_mul := fun a => by
      apply hf_inj
      dsimp only [f]
      rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin,
          evalBV_mulBV hm1 K α modMask hroot, evalBV_one hm1, K.one_mul]
    left_distrib := fun a b c => by
      apply hf_inj
      dsimp only [f]
      rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin, BitVec.ofFin_toFin,
          evalBV_mulBV hm1 K α modMask hroot, evalBV_xor, evalBV_xor,
          evalBV_mulBV hm1 K α modMask hroot, evalBV_mulBV hm1 K α modMask hroot, K.left_distrib]
    mul_inv_cancel := fun a ha => by
      apply hf_inj
      have ha_bv : BitVec.ofFin a ≠ 0 := by
        intro h0
        apply ha
        have := congrArg BitVec.toFin h0
        simpa using this
      dsimp only [f]
      rw [BitVec.ofFin_toFin, BitVec.ofFin_toFin, hinv _ ha_bv]
  }
  refine ⟨K_bv, rfl, rfl, fun a b => rfl, fun a b => rfl, fun a => rfl, ?_⟩
  constructor
  · rintro ⟨G, horth, harc⟩
    let ψ : Fin (2 ^ m) → Fin (2 ^ m) := fun y => (Classical.choose (hsurj y)).toFin
    have hψ_spec : ∀ y, evalBV K α (BitVec.ofFin (ψ y)) = y := by
      intro y
      simp only [ψ, BitVec.ofFin_toFin]
      exact Classical.choose_spec (hsurj y)
    have hψ_inj : ∀ y1 y2, ψ y1 = ψ y2 → y1 = y2 := by
      intro y1 y2 h
      rw [← hψ_spec y1, ← hψ_spec y2, h]
    have hψ_zero : ψ K.zero = K_bv.zero := by
      apply hf_inj
      dsimp [f]
      rw [hψ_spec, show K_bv.zero = (0 : BitVec m).toFin from rfl, BitVec.ofFin_toFin, evalBV_zero]
    have hψ_add : ∀ y1 y2, ψ (K.add y1 y2) = K_bv.add (ψ y1) (ψ y2) := by
      intro y1 y2
      apply hf_inj
      dsimp [f, K_bv]
      rw [hψ_spec, BitVec.ofFin_toFin, evalBV_xor, hψ_spec, hψ_spec]
    have hψ_mul : ∀ y1 y2, ψ (K.mul y1 y2) = K_bv.mul (ψ y1) (ψ y2) := by
      intro y1 y2
      apply hf_inj
      dsimp [f, K_bv]
      rw [hψ_spec, BitVec.ofFin_toFin, evalBV_mulBV hm1 K α modMask hroot, hψ_spec, hψ_spec]
    have hψ_sumFin : ∀ (n : Nat) (g : Fin n → Fin (2 ^ m)),
        ψ (sumFin K n g) = sumFin K_bv n (fun j => ψ (g j)) := by
      intro n g
      rw [sumFin_eq_sumList, sumFin_eq_sumList]
      induction List.finRange n with
      | nil => simp [sumList_nil, hψ_zero]
      | cons x xs ih => simp [sumList_cons, hψ_add, ih]
    let G' : Fin (2 ^ m + 2) → Fin 3 → Fin (2 ^ m) := fun j r => ψ (G j r)
    refine ⟨G', ?_, ?_⟩
    · intro r1 r2
      have hd : dot K_bv G' r1 r2 = ψ (dot K G r1 r2) := by
        dsimp [dot, G']
        rw [hψ_sumFin]
        apply sumFin_congr
        intro j
        rw [hψ_mul]
      rw [hd, horth r1 r2, hψ_zero]
    · intro i j k hij hik hjk
      have hd : det3 K_bv (G' i) (G' j) (G' k) = ψ (det3 K (G i) (G j) (G k)) := by
        simp only [det3, G', hψ_add, hψ_mul]
      rw [hd]
      intro h0
      rw [← hψ_zero] at h0
      exact harc i j k hij hik hjk (hψ_inj _ _ h0)
  · rintro ⟨G, horth, harc⟩
    have hf_zero : f K_bv.zero = K.zero := by
      dsimp [f]; rw [show K_bv.zero = (0 : BitVec m).toFin from rfl, BitVec.ofFin_toFin, evalBV_zero]
    have hf_add : ∀ x1 x2, f (K_bv.add x1 x2) = K.add (f x1) (f x2) := by
      intro x1 x2; dsimp [f, K_bv]; rw [BitVec.ofFin_toFin, evalBV_xor]
    have hf_mul : ∀ x1 x2, f (K_bv.mul x1 x2) = K.mul (f x1) (f x2) := by
      intro x1 x2; dsimp [f, K_bv]; rw [BitVec.ofFin_toFin, evalBV_mulBV hm1 K α modMask hroot]
    have hf_sumFin : ∀ (n : Nat) (g : Fin n → Fin (2 ^ m)),
        f (sumFin K_bv n g) = sumFin K n (fun j => f (g j)) := by
      intro n g
      rw [sumFin_eq_sumList, sumFin_eq_sumList]
      induction List.finRange n with
      | nil => simp [sumList_nil, hf_zero]
      | cons x xs ih => simp [sumList_cons, hf_add, ih]
    let G' : Fin (2 ^ m + 2) → Fin 3 → Fin (2 ^ m) := fun j r => f (G j r)
    refine ⟨G', ?_, ?_⟩
    · intro r1 r2
      have hd : dot K G' r1 r2 = f (dot K_bv G r1 r2) := by
        dsimp [dot, G']
        rw [hf_sumFin]
        apply sumFin_congr
        intro j
        rw [hf_mul]
      rw [hd, horth r1 r2, hf_zero]
    · intro i j k hij hik hjk
      have hd : det3 K (G' i) (G' j) (G' k) = f (det3 K_bv (G i) (G j) (G k)) := by
        simp only [det3, G', hf_add, hf_mul]
      rw [hd]
      intro h0
      rw [← hf_zero] at h0
      exact harc i j k hij hik hjk (hf_inj _ _ h0)

end LiuMdsEvenAll.FieldTransport
