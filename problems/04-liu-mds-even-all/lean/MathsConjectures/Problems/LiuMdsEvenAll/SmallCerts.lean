module

public import Init
public import MathsConjectures.Problems.LiuMdsEvenAll.Spec
public import MathsConjectures.Problems.LiuMdsEvenAll.FieldAlgebra
public import MathsConjectures.Problems.LiuMdsEvenAll.FieldTransport

@[expose] public section

namespace LiuMdsEvenAll.SmallCerts
open Spec
open LiuMdsEvenAll.FieldAlgebra
open LiuMdsEvenAll.FieldTransport

private theorem inj_on_of_nodup_map {α β : Type} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    f x ≠ f y := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hxa
    · rcases hy with rfl | hya
      · exact absurd rfl hne
      · intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map.mpr ⟨y, hya, rfl⟩
    · rcases hy with rfl | hya
      · intro heq
        apply hnd.1
        rw [← heq]
        exact List.mem_map.mpr ⟨x, hxa, rfl⟩
      · exact ih hnd.2 hxa hya

private theorem sumFin_bv_eq {m : Nat} (K_bv : F2Field (2 ^ m))
    (h0 : K_bv.zero = (0 : BitVec m).toFin)
    (hadd : ∀ a b : BitVec m, K_bv.add a.toFin b.toFin = (a ^^^ b).toFin)
    (n : Nat) (f : Fin n → BitVec m) :
    sumFin K_bv n (fun j => (f j).toFin) = (sumBV n f).toFin := by
  rw [sumFin_eq_sumList, sumBV]
  induction List.finRange n with
  | nil =>
    rw [List.foldr_nil, sumList_nil, h0]
  | cons a as ih =>
    rw [List.foldr_cons, sumList_cons, ih, hadd]

private noncomputable def nodupMask : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, mask => !mask.testBit x && nodupMask xs (mask ||| (1 <<< x))

private theorem nodupMask_ok (l : List Nat) (mask : Nat)
    (h : nodupMask l mask = true) :
    l.Nodup ∧ ∀ y ∈ l, mask.testBit y = false := by
  induction l generalizing mask with
  | nil => exact ⟨List.nodup_nil, fun _ hy => nomatch hy⟩
  | cons x xs ih =>
    simp only [nodupMask, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases ih (mask ||| (1 <<< x)) h.2 with ⟨hnd, hxs⟩
    refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
    · intro hx
      have hfalse := hxs x hx
      have hbit1 : Nat.testBit 1 0 = true := rfl
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hbit1] at hfalse
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact h.1
      · have hfalse := hxs y hy
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at hfalse
        exact hfalse.1

private theorem nodup_map_of_nodupMask {α : Type} {l : List α} {f : α → Nat}
    (h : nodupMask (l.map f) 0 = true) :
    (l.map f).Nodup :=
  (nodupMask_ok (l.map f) 0 h).1

private theorem hasCode_of_subiaco_nat {m : Nat} (hm : 2 ≤ m) (K : F2Field (2 ^ m))
    (modMask : BitVec m)
    (mulN : Nat → Nat → Nat)
    (invFn : Nat → Nat)
    (ysFn : Nat → Nat)
    (scFn : Nat → Nat)
    (Q : List Bool)
    (hmul_toNat : ∀ a b : BitVec m, (mulBV modMask a b).toNat = mulN a.toNat b.toNat)
    (hmul_poly : mulPolyF2 (bitsOf modMask ++ [true]) Q = xPowPlusX (2 ^ m))
    (hQlen : Q.length ≤ 2 ^ m) (hQnz : Q.any id = true)
    (hinv_lt : (List.finRange (2 ^ m)).all (fun x => invFn x.val < 2 ^ m) = true)
    (hinv_all : (List.finRange (2 ^ m)).all (fun x => x.val == 0 || mulN x.val (invFn x.val) == 1) = true)
    (hsc_lt : (List.finRange (2 ^ m + 2)).all (fun j => scFn j.val < 2 ^ m) = true)
    (hsc_nz : (List.finRange (2 ^ m + 2)).all (fun j => scFn j.val != 0) = true)
    (hys_lt : (List.finRange (2 ^ m)).all (fun i => ysFn i.val < 2 ^ m) = true)
    (hys_nd : nodupMask ((List.finRange (2 ^ m)).map (fun i => ysFn i.val)) 0 = true)
    (hslopes_nd : (List.finRange (2 ^ m)).all (fun i =>
      nodupMask (((List.finRange (2 ^ m)).filter (fun j => j != i)).map (fun j =>
        mulN (ysFn j.val ^^^ ysFn i.val) (invFn (j.val ^^^ i.val)))) 0) = true)
    (horth_bv : (List.finRange 3).all (fun r1 => (List.finRange 3).all (fun r2 =>
      let colN : Nat → Fin 3 → Nat := fun j r =>
        if j < 2 ^ m then mulN (scFn j) (match r with | 0 => 1 | 1 => j | 2 => ysFn j)
        else if j = 2 ^ m then mulN (scFn (2 ^ m)) (match r with | 0 => 0 | 1 => 1 | 2 => 0)
        else mulN (scFn (2 ^ m + 1)) (match r with | 0 => 0 | 1 => 0 | 2 => 1)
      ((List.finRange (2 ^ m + 2)).foldr (fun j acc => mulN (colN j.val r1) (colN j.val r2) ^^^ acc) 0) == 0)) = true) :
    HasCode (2 ^ m) K := by
  have hmul_eq : ∀ a b : BitVec m, mulBV modMask a b = BitVec.ofNat m (mulN a.toNat b.toNat) := by
    intro a b
    apply BitVec.eq_of_toNat_eq
    have hto := hmul_toNat a b
    have hlt : mulN a.toNat b.toNat < 2 ^ m := hto ▸ (mulBV modMask a b).isLt
    rw [hto, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  let invBV : BitVec m → BitVec m := fun x => BitVec.ofNat m (invFn x.toNat)
  have hinv_fin : ∀ x : BitVec m, x ≠ 0 → mulBV modMask x (invBV x) = 1 := by
    intro x hx
    have hlt := (List.all_eq_true.mp hinv_lt) x.toFin (List.mem_finRange x.toFin)
    have hmem := (List.all_eq_true.mp hinv_all) x.toFin (List.mem_finRange x.toFin)
    simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with h0 | h1
    · exfalso; apply hx; exact BitVec.eq_of_toNat_eq (by simpa using h0)
    · apply BitVec.eq_of_toNat_eq
      dsimp [invBV]
      rw [hmul_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt)]
      have heq1 : mulN x.toNat (invFn x.toNat) = 1 := by simpa using h1
      rw [heq1]
      have h2qm : 1 < 2 ^ m := by
        have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
        omega
      change 1 = (BitVec.ofNat m 1).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2qm]
  rcases bvFieldOfHom hm K modMask invBV Q hmul_poly hQlen hQnz hinv_fin with
    ⟨K_bv, hz, h1, hadd, hmul_bv, hinv_bv, hiff⟩
  rw [hiff]
  let ysBV : Fin (2 ^ m) → BitVec m := fun i => BitVec.ofNat m (ysFn i.val)
  let scBV : Fin (2 ^ m + 2) → BitVec m := fun j => BitVec.ofNat m (scFn j.val)
  let xFn : Fin (2 ^ m) → Fin (2 ^ m) := fun i => i
  let yFn : Fin (2 ^ m) → Fin (2 ^ m) := fun i => (ysBV i).toFin
  let sFn : Fin (2 ^ m) → Fin (2 ^ m) := fun i => (scBV ⟨i.val, by omega⟩).toFin
  let s1 : Fin (2 ^ m) := (scBV ⟨2 ^ m, by omega⟩).toFin
  let s2 : Fin (2 ^ m) := (scBV ⟨2 ^ m + 1, by omega⟩).toFin
  have hscBV_nz : ∀ j : Fin (2 ^ m + 2), scBV j ≠ 0 := by
    intro j h0
    have hlt := (List.all_eq_true.mp hsc_lt) j (List.mem_finRange j)
    have hnz := (List.all_eq_true.mp hsc_nz) j (List.mem_finRange j)
    have hto := congrArg BitVec.toNat h0
    dsimp [scBV] at hto
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt)] at hto
    simp only [BitVec.toNat_zero, bne_iff_ne, ne_eq] at hto hnz
    exact hnz hto
  have htoFin_nz : ∀ a : BitVec m, a ≠ 0 → a.toFin ≠ K_bv.zero := by
    intro a ha h0
    apply ha
    rw [hz] at h0
    exact BitVec.eq_of_toFin_eq h0
  have hs : ∀ i : Fin (2 ^ m), sFn i ≠ K_bv.zero :=
    fun i => htoFin_nz _ (hscBV_nz ⟨i.val, by omega⟩)
  have hs1 : s1 ≠ K_bv.zero := htoFin_nz _ (hscBV_nz ⟨2 ^ m, by omega⟩)
  have hs2 : s2 ≠ K_bv.zero := htoFin_nz _ (hscBV_nz ⟨2 ^ m + 1, by omega⟩)
  have hx : ∀ i j : Fin (2 ^ m), xFn i = xFn j → i = j := fun _ _ h => h
  have hy : ∀ i j : Fin (2 ^ m), yFn i = yFn j → i = j := by
    intro i j hij
    apply Classical.byContradiction
    intro hne
    have hbv : ysBV i = ysBV j := BitVec.eq_of_toFin_eq hij
    have hto := congrArg BitVec.toNat hbv
    have hlti := (List.all_eq_true.mp hys_lt) i (List.mem_finRange i)
    have hltj := (List.all_eq_true.mp hys_lt) j (List.mem_finRange j)
    dsimp [ysBV] at hto
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by simpa using hlti), Nat.mod_eq_of_lt (by simpa using hltj)] at hto
    exact inj_on_of_nodup_map (nodup_map_of_nodupMask hys_nd)
      (List.mem_finRange i) (List.mem_finRange j) hne hto
  have hslopes : ∀ i j k : Fin (2 ^ m), i ≠ j → i ≠ k → j ≠ k →
      K_bv.mul (K_bv.add (yFn j) (yFn i)) (K_bv.inv (K_bv.add (xFn j) (xFn i))) ≠
      K_bv.mul (K_bv.add (yFn k) (yFn i)) (K_bv.inv (K_bv.add (xFn k) (xFn i))) := by
    intro i j k hij hik hjk
    have hind : (((List.finRange (2 ^ m)).filter (fun t => t != i)).map (fun t =>
        mulN (ysFn t.val ^^^ ysFn i.val) (invFn (t.val ^^^ i.val)))).Nodup := by
      have h := (List.all_eq_true.mp hslopes_nd) i (List.mem_finRange i)
      exact nodup_map_of_nodupMask (by simpa using h)
    have hj_mem : j ∈ (List.finRange (2 ^ m)).filter (fun t => t != i) := by
      simp [List.mem_filter, List.mem_finRange, hij.symm]
    have hk_mem : k ∈ (List.finRange (2 ^ m)).filter (fun t => t != i) := by
      simp [List.mem_filter, List.mem_finRange, hik.symm]
    have hne_nat := inj_on_of_nodup_map hind hj_mem hk_mem hjk
    have hslope_bv : ∀ t : Fin (2 ^ m),
        K_bv.mul (K_bv.add (yFn t) (yFn i)) (K_bv.inv (K_bv.add (xFn t) (xFn i))) =
          (mulBV modMask (ysBV t ^^^ ysBV i) (invBV (BitVec.ofFin t ^^^ BitVec.ofFin i))).toFin := by
      intro t
      dsimp [xFn, yFn]
      have hxt : t = (BitVec.ofFin t).toFin := rfl
      have hxi : i = (BitVec.ofFin i).toFin := rfl
      rw [hadd, hxt, hxi, hadd, hinv_bv, hmul_bv]
    have hslope_toNat : ∀ t : Fin (2 ^ m),
        (mulBV modMask (ysBV t ^^^ ysBV i) (invBV (BitVec.ofFin t ^^^ BitVec.ofFin i))).toNat =
          mulN (ysFn t.val ^^^ ysFn i.val) (invFn (t.val ^^^ i.val)) := by
      intro t
      have hlt_t := (List.all_eq_true.mp hys_lt) t (List.mem_finRange t)
      have hlt_i := (List.all_eq_true.mp hys_lt) i (List.mem_finRange i)
      have hlt_inv := (List.all_eq_true.mp hinv_lt)
        (BitVec.ofFin t ^^^ BitVec.ofFin i).toFin (List.mem_finRange _)
      have hxor_y : (ysBV t ^^^ ysBV i).toNat = ysFn t.val ^^^ ysFn i.val := by
        simp only [ysBV, BitVec.toNat_xor, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by simpa using hlt_t), Nat.mod_eq_of_lt (by simpa using hlt_i)]
      have hxor_x : (BitVec.ofFin t ^^^ BitVec.ofFin i).toNat = t.val ^^^ i.val := by
        rw [BitVec.toNat_xor]; rfl
      rw [hmul_toNat, hxor_y]
      dsimp [invBV]
      rw [BitVec.toNat_ofNat]
      try rw [hxor_x]
      have hlt_inv' : invFn (t.val ^^^ i.val) < 2 ^ m := by
        have h := hlt_inv
        simp only [decide_eq_true_eq] at h
        have hv : (BitVec.ofFin t ^^^ BitVec.ofFin i).toFin.val = t.val ^^^ i.val := hxor_x
        rw [hv] at h
        exact h
      rw [Nat.mod_eq_of_lt hlt_inv']
    rw [hslope_bv j, hslope_bv k]
    intro heq
    have hbv := BitVec.eq_of_toFin_eq heq
    have hto := congrArg BitVec.toNat hbv
    rw [hslope_toNat j, hslope_toNat k] at hto
    exact hne_nat hto
  let affCol : Fin (2 ^ m) → Fin 3 → Fin (2 ^ m) := fun i r =>
    K_bv.mul (sFn i) (match r with | 0 => K_bv.one | 1 => xFn i | 2 => yFn i)
  let inf1 : Fin 3 → Fin (2 ^ m) := fun r =>
    K_bv.mul s1 (match r with | 0 => K_bv.zero | 1 => K_bv.one | 2 => K_bv.zero)
  let inf2 : Fin 3 → Fin (2 ^ m) := fun r =>
    K_bv.mul s2 (match r with | 0 => K_bv.zero | 1 => K_bv.zero | 2 => K_bv.one)
  let G : Fin (2 ^ m + 2) → Fin 3 → Fin (2 ^ m) := fun j =>
    if h : j.val < 2 ^ m then affCol ⟨j.val, h⟩
    else if j.val = 2 ^ m then inf1 else inf2
  refine ⟨G, ?_, arc_of_affine_and_slopes K_bv xFn yFn sFn s1 s2 hs hs1 hs2 hx hy hslopes⟩
  let colBV : Fin (2 ^ m + 2) → Fin 3 → BitVec m := fun j r =>
    if hj : j.val < 2 ^ m then
      mulBV modMask (scBV j) (match r with | 0 => 1 | 1 => BitVec.ofFin ⟨j.val, hj⟩ | 2 => ysBV ⟨j.val, hj⟩)
    else if j.val = 2 ^ m then
      mulBV modMask (scBV ⟨2 ^ m, by omega⟩) (match r with | 0 => 0 | 1 => 1 | 2 => 0)
    else
      mulBV modMask (scBV ⟨2 ^ m + 1, by omega⟩) (match r with | 0 => 0 | 1 => 0 | 2 => 1)
  have hG_bv : ∀ j r, G j r = (colBV j r).toFin := by
    intro j r
    by_cases hj : j.val < 2 ^ m
    · simp only [G, dite_eq_left hj, colBV, affCol, sFn, xFn, yFn]
      rw [← hmul_bv]
      have hsc_idx : (⟨j.val, by omega⟩ : Fin (2 ^ m + 2)) = j := Fin.ext rfl
      rw [hsc_idx]
      congr 1
      rcases r with ⟨r, hr⟩
      match r with
      | 0 => exact h1
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => omega
    · by_cases hjq : j.val = 2 ^ m
      · simp only [G, dite_eq_right hj, ite_eq_left hjq, colBV, inf1, s1]
        rw [← hmul_bv]
        congr 1
        rcases r with ⟨r, hr⟩
        match r with
        | 0 => exact hz
        | 1 => exact h1
        | 2 => exact hz
        | _ + 3 => omega
      · simp only [G, dite_eq_right hj, ite_eq_right hjq, colBV, inf2, s2]
        rw [← hmul_bv]
        congr 1
        rcases r with ⟨r, hr⟩
        match r with
        | 0 => exact hz
        | 1 => exact hz
        | 2 => exact h1
        | _ + 3 => omega
  have hcol_toNat : ∀ j r, (colBV j r).toNat =
      (let colN : Nat → Fin 3 → Nat := fun j r =>
        if j < 2 ^ m then mulN (scFn j) (match r with | 0 => 1 | 1 => j | 2 => ysFn j)
        else if j = 2 ^ m then mulN (scFn (2 ^ m)) (match r with | 0 => 0 | 1 => 1 | 2 => 0)
        else mulN (scFn (2 ^ m + 1)) (match r with | 0 => 0 | 1 => 0 | 2 => 1)
      colN j.val r) := by
    intro j r
    have h2qm : 1 < 2 ^ m := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      omega
    have h1t : (BitVec.ofNat m 1).toNat = 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2qm]
    have h0t : (BitVec.ofNat m 0).toNat = 0 := BitVec.toNat_zero
    by_cases hj : j.val < 2 ^ m
    · simp only [colBV, dite_eq_left hj, hj, ite_true, hmul_toNat]
      have hlt_s := (List.all_eq_true.mp hsc_lt) j (List.mem_finRange j)
      have hlt_y := (List.all_eq_true.mp hys_lt) ⟨j.val, hj⟩ (List.mem_finRange _)
      dsimp [scBV, ysBV]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt_s)]
      rcases r with ⟨r, hr⟩
      match r with
      | 0 => change mulN _ (BitVec.ofNat m 1).toNat = _; rw [h1t]
      | 1 => rfl
      | 2 => rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt_y)]
      | _ + 3 => omega
    · by_cases hjq : j.val = 2 ^ m
      · simp only [colBV, dite_eq_right hj, hjq, ite_true, hmul_toNat, Nat.lt_irrefl, ite_false]
        have hlt_s := (List.all_eq_true.mp hsc_lt) ⟨2 ^ m, by omega⟩ (List.mem_finRange _)
        dsimp [scBV]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt_s)]
        rcases r with ⟨r, hr⟩
        match r with
        | 0 => change mulN _ (BitVec.ofNat m 0).toNat = _; rw [h0t]
        | 1 => change mulN _ (BitVec.ofNat m 1).toNat = _; rw [h1t]
        | 2 => change mulN _ (BitVec.ofNat m 0).toNat = _; rw [h0t]
        | _ + 3 => omega
      · simp only [colBV, dite_eq_right hj, hj, hjq, ite_false, hmul_toNat]
        have hlt_s := (List.all_eq_true.mp hsc_lt) ⟨2 ^ m + 1, by omega⟩ (List.mem_finRange _)
        dsimp [scBV]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt_s)]
        rcases r with ⟨r, hr⟩
        match r with
        | 0 => change mulN _ (BitVec.ofNat m 0).toNat = _; rw [h0t]
        | 1 => change mulN _ (BitVec.ofNat m 0).toNat = _; rw [h0t]
        | 2 => change mulN _ (BitVec.ofNat m 1).toNat = _; rw [h1t]
        | _ + 3 => omega
  intro r1 r2
  have hd : dot K_bv G r1 r2 = (dotBV modMask colBV r1 r2).toFin := by
    dsimp [dot, dotBV]
    have hmul_congr : ∀ j : Fin (2 ^ m + 2),
        K_bv.mul (G j r1) (G j r2) = (mulBV modMask (colBV j r1) (colBV j r2)).toFin := by
      intro j
      rw [hG_bv j r1, hG_bv j r2, hmul_bv]
    rw [sumFin_congr K_bv hmul_congr, sumFin_bv_eq K_bv hz hadd]
  have hfold_nat : (dotBV modMask colBV r1 r2).toNat =
      let colN : Nat → Fin 3 → Nat := fun j r =>
        if j < 2 ^ m then mulN (scFn j) (match r with | 0 => 1 | 1 => j | 2 => ysFn j)
        else if j = 2 ^ m then mulN (scFn (2 ^ m)) (match r with | 0 => 0 | 1 => 1 | 2 => 0)
        else mulN (scFn (2 ^ m + 1)) (match r with | 0 => 0 | 1 => 0 | 2 => 1)
      ((List.finRange (2 ^ m + 2)).foldr (fun j acc => mulN (colN j.val r1) (colN j.val r2) ^^^ acc) 0) := by
    dsimp [dotBV, sumBV]
    induction List.finRange (2 ^ m + 2) with
    | nil => rfl
    | cons a as ih =>
      rw [List.foldr_cons, List.foldr_cons, BitVec.toNat_xor, ih, hmul_toNat, hcol_toNat a r1, hcol_toNat a r2]
  have horth_eq : dotBV modMask colBV r1 r2 = 0 := by
    apply BitVec.eq_of_toNat_eq
    have h1 := (List.all_eq_true.mp horth_bv) r1 (List.mem_finRange r1)
    have h2 := (List.all_eq_true.mp h1) r2 (List.mem_finRange r2)
    have hz_nat :
        ((List.finRange (2 ^ m + 2)).foldr (fun j acc =>
          mulN (if j.val < 2 ^ m then mulN (scFn j.val) (match r1 with | 0 => 1 | 1 => j.val | 2 => ysFn j.val)
            else if j.val = 2 ^ m then mulN (scFn (2 ^ m)) (match r1 with | 0 => 0 | 1 => 1 | 2 => 0)
            else mulN (scFn (2 ^ m + 1)) (match r1 with | 0 => 0 | 1 => 0 | 2 => 1))
            (if j.val < 2 ^ m then mulN (scFn j.val) (match r2 with | 0 => 1 | 1 => j.val | 2 => ysFn j.val)
            else if j.val = 2 ^ m then mulN (scFn (2 ^ m)) (match r2 with | 0 => 0 | 1 => 1 | 2 => 0)
            else mulN (scFn (2 ^ m + 1)) (match r2 with | 0 => 0 | 1 => 0 | 2 => 1)) ^^^ acc) 0) = 0 := by
      simpa using h2
    rw [hfold_nat, hz_nat]
    rfl
  rw [hd, horth_eq, hz]

-- m = 4 (q = 16, mod 0x13 = X^4 + X + 1)
private def Q4 : List Bool :=
  [false, true, true, true, true, false, true, false, true, true, false, false, true]

private noncomputable def step4 (x : Nat) : Nat :=
  let x1 := x <<< 1
  if 16 ≤ x1 then x1 ^^^ 0x13 else x1

private noncomputable def mul4Nat (a b : Nat) : Nat :=
  let x1 := step4 a
  let x2 := step4 x1
  let x3 := step4 x2
  (if b &&& 1 != 0 then a else 0) ^^^
  ((if b &&& 2 != 0 then x1 else 0) ^^^
  ((if b &&& 4 != 0 then x2 else 0) ^^^
   (if b &&& 8 != 0 then x3 else 0)))

private theorem mulBV4_all :
    (List.finRange 16).all (fun a : Fin 16 => (List.finRange 16).all (fun b : Fin 16 =>
      (mulBV (BitVec.ofNat 4 3) (BitVec.ofFin a) (BitVec.ofFin b)).toNat == mul4Nat a.val b.val)) = true := by
  decide

private theorem mulBV4_toNat (a b : BitVec 4) :
    (mulBV (BitVec.ofNat 4 3) a b).toNat = mul4Nat a.toNat b.toNat := by
  have h1 := (List.all_eq_true.mp mulBV4_all) a.toFin (List.mem_finRange a.toFin)
  have h2 := (List.all_eq_true.mp h1) b.toFin (List.mem_finRange b.toFin)
  simpa using h2

private noncomputable def invFn4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 9 | 3 => 14 | 4 => 13 | 5 => 11 | 6 => 7 | 7 => 6
  | 8 => 15 | 9 => 2 | 10 => 12 | 11 => 5 | 12 => 10 | 13 => 4 | 14 => 3 | _ => 8

private noncomputable def ysFn16 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 9 | 3 => 6 | 4 => 7 | 5 => 4 | 6 => 14 | 7 => 12
  | 8 => 11 | 9 => 13 | 10 => 15 | 11 => 10 | 12 => 8 | 13 => 5 | 14 => 2 | _ => 3

private noncomputable def scFn16 : Nat → Nat
  | 0 => 14 | 1 => 8 | 2 => 8 | 3 => 14 | 4 => 4 | 5 => 4 | 6 => 7 | 7 => 10
  | 8 => 10 | 9 => 3 | 10 => 6 | 11 => 2 | 12 => 10 | 13 => 1 | 14 => 6 | 15 => 13
  | 16 => 14 | _ => 8

theorem hasCode_16 (K : F2Field (2 ^ 4)) : HasCode (2 ^ 4) K :=
  hasCode_of_subiaco_nat (by decide) K (BitVec.ofNat 4 3) mul4Nat invFn4 ysFn16 scFn16 Q4
    mulBV4_toNat (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- m = 6 (q = 64, mod 0x43 = X^6 + X + 1)
private def Q6 : List Bool :=
  [false, true, true, true, true, true, true, false, true, false, true, false, true, true,
   false, false, true, true, false, true, true, true, false, true, true, false, true, false,
   false, true, false, false, true, true, true, false, false, false, true, false, true, true,
   true, true, false, false, true, false, true, false, false, false, true, true, false, false,
   false, false, true]

private noncomputable def step6 (x : Nat) : Nat :=
  let x1 := x <<< 1
  if 64 ≤ x1 then x1 ^^^ 0x43 else x1

private noncomputable def mul6Nat (a b : Nat) : Nat :=
  let x1 := step6 a
  let x2 := step6 x1
  let x3 := step6 x2
  let x4 := step6 x3
  let x5 := step6 x4
  (if b &&& 1 != 0 then a else 0) ^^^
  ((if b &&& 2 != 0 then x1 else 0) ^^^
  ((if b &&& 4 != 0 then x2 else 0) ^^^
  ((if b &&& 8 != 0 then x3 else 0) ^^^
  ((if b &&& 16 != 0 then x4 else 0) ^^^
   (if b &&& 32 != 0 then x5 else 0)))))

private theorem xtBV6_all :
    (List.finRange 64).all (fun x : Fin 64 =>
      (xtBV (BitVec.ofNat 6 3) (BitVec.ofFin x)).toNat == step6 x.val) = true := by
  decide

private theorem xtBV6_toNat (x : BitVec 6) :
    (xtBV (BitVec.ofNat 6 3) x).toNat = step6 x.toNat := by
  have h := (List.all_eq_true.mp xtBV6_all) x.toFin (List.mem_finRange x.toFin)
  simpa using h

private theorem getLsbD6_all (b : BitVec 6) :
    b.getLsbD 0 = (b.toNat &&& 1 != 0) ∧
    b.getLsbD 1 = (b.toNat &&& 2 != 0) ∧
    b.getLsbD 2 = (b.toNat &&& 4 != 0) ∧
    b.getLsbD 3 = (b.toNat &&& 8 != 0) ∧
    b.getLsbD 4 = (b.toNat &&& 16 != 0) ∧
    b.getLsbD 5 = (b.toNat &&& 32 != 0) := by
  have h0 : (List.finRange 64).all (fun x : Fin 64 =>
      let bx : BitVec 6 := BitVec.ofFin x
      (bx.getLsbD 0 == (x.val &&& 1 != 0)) &&
      (bx.getLsbD 1 == (x.val &&& 2 != 0)) &&
      (bx.getLsbD 2 == (x.val &&& 4 != 0)) &&
      (bx.getLsbD 3 == (x.val &&& 8 != 0)) &&
      (bx.getLsbD 4 == (x.val &&& 16 != 0)) &&
      (bx.getLsbD 5 == (x.val &&& 32 != 0))) = true := by decide
  have hx := (List.all_eq_true.mp h0) b.toFin (List.mem_finRange b.toFin)
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  rcases hx with ⟨⟨⟨⟨⟨h0b, h1b⟩, h2b⟩, h3b⟩, h4b⟩, h5b⟩
  exact ⟨by simpa using h0b, by simpa using h1b, by simpa using h2b,
    by simpa using h3b, by simpa using h4b, by simpa using h5b⟩

private theorem mulBV6_toNat (a b : BitVec 6) :
    (mulBV (BitVec.ofNat 6 3) a b).toNat = mul6Nat a.toNat b.toNat := by
  rcases getLsbD6_all b with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
  have h0t : (0 : BitVec 6).toNat = 0 := BitVec.toNat_zero
  have hfold : mulBV (BitVec.ofNat 6 3) a b =
      (if b.getLsbD 0 then xtPow (BitVec.ofNat 6 3) a 0 else 0) ^^^
      ((if b.getLsbD 1 then xtPow (BitVec.ofNat 6 3) a 1 else 0) ^^^
      ((if b.getLsbD 2 then xtPow (BitVec.ofNat 6 3) a 2 else 0) ^^^
      ((if b.getLsbD 3 then xtPow (BitVec.ofNat 6 3) a 3 else 0) ^^^
      ((if b.getLsbD 4 then xtPow (BitVec.ofNat 6 3) a 4 else 0) ^^^
      ((if b.getLsbD 5 then xtPow (BitVec.ofNat 6 3) a 5 else 0) ^^^ (0 : BitVec 6)))))) := rfl
  rw [hfold]
  simp only [BitVec.toNat_xor, h0t, Nat.xor_zero, hb0, hb1, hb2, hb3, hb4, hb5]
  have hf : ∀ (c : Bool) (t : BitVec 6),
      (if c = true then t else (0 : BitVec 6)).toNat = if c = true then t.toNat else 0 := by
    intro c t; cases c <;> simp
  simp only [hf, xtPow, xtBV6_toNat]
  rfl

private noncomputable def invList6 : List Nat :=
  [0, 1, 33, 62, 49, 43, 31, 44, 57, 37, 52, 28, 46, 40, 22, 25,
   61, 54, 51, 39, 26, 35, 14, 24, 23, 15, 20, 34, 11, 53, 45, 6,
   63, 2, 27, 21, 56, 9, 50, 19, 13, 47, 48, 5, 7, 30, 12, 41,
   42, 4, 38, 18, 10, 29, 17, 60, 36, 8, 59, 58, 55, 16, 3, 32]

private noncomputable def ysList64 : List Nat :=
  [0, 1, 20, 44, 57, 15, 7, 12, 52, 48, 28, 43, 51, 59, 9, 56,
   61, 6, 58, 4, 27, 18, 32, 34, 36, 35, 17, 14, 19, 47, 38, 30,
   42, 10, 21, 45, 11, 29, 31, 26, 22, 55, 62, 3, 25, 49, 53, 60,
   16, 63, 54, 24, 40, 33, 50, 8, 2, 39, 23, 5, 41, 46, 37, 13]

private noncomputable def scList64 : List Nat :=
  [57, 47, 47, 10, 56, 62, 28, 18, 55, 54, 31, 44, 58, 52, 9, 25,
   13, 61, 58, 34, 55, 34, 33, 17, 53, 35, 41, 63, 56, 27, 11, 50,
   30, 21, 17, 60, 9, 11, 31, 52, 58, 1, 48, 3, 16, 10, 47, 8,
   49, 47, 5, 24, 44, 17, 11, 35, 9, 41, 29, 31, 59, 25, 12, 32, 19, 38]

private noncomputable def invFn6 (x : Nat) : Nat := invList6[x]!
private noncomputable def ysFn64 (x : Nat) : Nat := ysList64[x]!
private noncomputable def scFn64 (x : Nat) : Nat := scList64[x]!

set_option maxHeartbeats 0 in
theorem hasCode_64 (K : F2Field (2 ^ 6)) : HasCode (2 ^ 6) K :=
  hasCode_of_subiaco_nat (by decide) K (BitVec.ofNat 6 3) mul6Nat invFn6 ysFn64 scFn64 Q6
    mulBV6_toNat (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end LiuMdsEvenAll.SmallCerts
