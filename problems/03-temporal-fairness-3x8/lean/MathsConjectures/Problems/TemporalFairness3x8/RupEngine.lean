module

public import Init
public import MathsConjectures.Problems.TemporalFairness3x8.Spec

@[expose] public section

namespace TF3x8

/-! ## 1. 7-bit subset arithmetic and perturbed additive costs -/

noncomputable def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_succ (k : Nat) : pow2 (k + 1) = 2 * pow2 k := rfl

theorem pow2_pos (k : Nat) : 0 < pow2 k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow2_succ]; omega

noncomputable def bitIn (m k : Nat) : Bool :=
  (m / pow2 k) % 2 == 1

noncomputable def buildMaskAux (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => buildMaskAux p n + (if p n then pow2 n else 0)

theorem buildMaskAux_lt (p : Nat → Bool) (n : Nat) : buildMaskAux p n < pow2 n := by
  induction n with
  | zero => simp [buildMaskAux, pow2]
  | succ n ih =>
    simp only [buildMaskAux, pow2_succ]
    split <;> omega

theorem pow2_mul_div (k n : Nat) (hkn : k < n) (hn : n < 7) :
    ∃ q, pow2 n = pow2 k * (2 * q) := by
  have h1 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  have h2 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  try omega
  all_goals first
    | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨4, by decide⟩
    | exact ⟨8, by decide⟩ | exact ⟨16, by decide⟩ | exact ⟨32, by decide⟩

theorem pow2_mono (a b : Nat) (hab : a ≤ b) : pow2 a ≤ pow2 b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pow2_succ]; omega

theorem bitIn_buildMaskAux (p : Nat → Bool) (n k : Nat) (_hk : k < 7) (hn : n ≤ 7) :
    bitIn (buildMaskAux p n) k = (decide (k < n) && p k) := by
  induction n with
  | zero => simp [buildMaskAux, bitIn]
  | succ n ih =>
    simp only [buildMaskAux]
    have hlt := buildMaskAux_lt p n
    by_cases hkn : k < n
    · obtain ⟨q, hq⟩ := pow2_mul_div k n hkn (by omega)
      have hbit : bitIn (buildMaskAux p n + if p n = true then pow2 n else 0) k =
          bitIn (buildMaskAux p n) k := by
        unfold bitIn
        by_cases hpn : p n = true
        · simp only [hpn, ite_true]
          have hpk := pow2_pos k
          rw [hq, Nat.add_mul_div_left _ _ hpk]
          have hmod : (buildMaskAux p n / pow2 k + 2 * q) % 2 = buildMaskAux p n / pow2 k % 2 := by omega
          rw [hmod]
        · simp [hpn]
      rw [hbit, ih (by omega)]
      simp [hkn, show k < n + 1 by omega]
    · by_cases hkeq : k = n
      · subst hkeq
        have hpk := pow2_pos k
        unfold bitIn
        by_cases hp : p k = true
        · simp only [hp, ite_true]
          have hdiv0 : buildMaskAux p k / pow2 k = 0 := Nat.div_eq_of_lt hlt
          have hdiv1 : (buildMaskAux p k + pow2 k) / pow2 k = 1 := by
            have := Nat.add_mul_div_left (buildMaskAux p k) 1 hpk
            simpa [hdiv0] using this
          simp [hdiv1]
        · have hpf : p k = false := by cases hx : p k <;> simp [hx] at hp ⊢
          have hdiv0 : buildMaskAux p k / pow2 k = 0 := Nat.div_eq_of_lt hlt
          simp [hpf, hdiv0]
      · have hle : pow2 (n + 1) ≤ pow2 k := pow2_mono (n + 1) k (by omega)
        have hlt2 : buildMaskAux p n + (if p n = true then pow2 n else 0) < pow2 k := by
          have hpow : pow2 (n + 1) = 2 * pow2 n := rfl
          split <;> omega
        unfold bitIn
        have hdiv : (buildMaskAux p n + (if p n = true then pow2 n else 0)) / pow2 k = 0 :=
          Nat.div_eq_of_lt hlt2
        simp [hdiv, show ¬ k < n + 1 by omega]

noncomputable def maskDiff (a b : Nat) : Nat :=
  buildMaskAux (fun k => bitIn a k && !bitIn b k) 7

noncomputable def maskInter (a b : Nat) : Nat :=
  buildMaskAux (fun k => bitIn a k && bitIn b k) 7

noncomputable def subsetSumAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => subsetSumAux f k m + (if bitIn m k then f k else 0)

noncomputable def subsetSum (f : Nat → Nat) (m : Nat) : Nat :=
  subsetSumAux f 7 m

noncomputable def pertRow (row : Fin 8 → Nat) (k : Nat) : Nat :=
  if h : k < 7 then 256 * row ⟨k, by omega⟩ + pow2 k else 0

noncomputable def rawRow (row : Fin 8 → Nat) (k : Nat) : Nat :=
  if h : k < 7 then row ⟨k, by omega⟩ else 0

theorem maskDiff_lt (a b : Nat) : maskDiff a b < 128 :=
  buildMaskAux_lt _ 7

theorem bitIn_maskDiff (a b k : Nat) (hk : k < 7) :
    bitIn (maskDiff a b) k = (bitIn a k && !bitIn b k) := by
  unfold maskDiff
  rw [bitIn_buildMaskAux _ 7 k hk (Nat.le_refl 7)]
  simp [hk]

theorem bitIn_maskInter (a b k : Nat) (hk : k < 7) :
    bitIn (maskInter a b) k = (bitIn a k && bitIn b k) := by
  unfold maskInter
  rw [bitIn_buildMaskAux _ 7 k hk (Nat.le_refl 7)]
  simp [hk]

theorem subsetSum_pow2_eq (m : Fin 128) : subsetSum pow2 m.val = m.val := by
  revert m
  decide +kernel

theorem subsetSum_split (f : Nat → Nat) (a b : Nat) :
    subsetSum f a = subsetSum f (maskDiff a b) + subsetSum f (maskInter a b) := by
  unfold subsetSum
  suffices ∀ n, n ≤ 7 → subsetSumAux f n a =
      subsetSumAux f n (maskDiff a b) + subsetSumAux f n (maskInter a b) from this 7 (Nat.le_refl 7)
  intro n hn
  induction n with
  | zero => simp [subsetSumAux]
  | succ n ih =>
    simp only [subsetSumAux]
    rw [ih (by omega), bitIn_maskDiff a b n (by omega), bitIn_maskInter a b n (by omega)]
    cases bitIn a n <;> cases bitIn b n <;> simp <;> omega

theorem maskInter_comm (a b : Nat) : maskInter a b = maskInter b a := by
  unfold maskInter
  suffices ∀ n, buildMaskAux (fun k => bitIn a k && bitIn b k) n =
      buildMaskAux (fun k => bitIn b k && bitIn a k) n from this 7
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [buildMaskAux, ih, Bool.and_comm]

theorem subsetSum_gt_iff_diff (f : Nat → Nat) (a b : Nat) :
    (subsetSum f a > subsetSum f b) ↔
    (subsetSum f (maskDiff a b) > subsetSum f (maskDiff b a)) := by
  have h1 := subsetSum_split f a b
  have h2 := subsetSum_split f b a
  rw [maskInter_comm b a] at h2
  omega

theorem subsetSum_zero (f : Nat → Nat) : subsetSum f 0 = 0 := by
  simp [subsetSum, subsetSumAux, bitIn, pow2]

theorem subsetSum_le_of_diff_zero (f : Nat → Nat) (a b : Nat)
    (h0 : maskDiff a b = 0) : subsetSum f a ≤ subsetSum f b := by
  have h1 := subsetSum_split f a b
  have h2 := subsetSum_split f b a
  rw [h0, subsetSum_zero] at h1
  rw [maskInter_comm b a] at h2
  omega

theorem subsetSum_pertRow (row : Fin 8 → Nat) (m : Nat) (hm : m < 128) :
    subsetSum (pertRow row) m = 256 * subsetSum (rawRow row) m + m := by
  have haux : ∀ n, n ≤ 7 →
      subsetSumAux (pertRow row) n m =
      256 * subsetSumAux (rawRow row) n m + subsetSumAux pow2 n m := by
    intro n hn
    induction n with
    | zero => simp [subsetSumAux]
    | succ n ih =>
      simp only [subsetSumAux]
      rw [ih (by omega)]
      have hn7 : n < 7 := by omega
      cases bitIn m n
      · simp
      · simp [pertRow, rawRow, hn7]; omega
  have h7 := haux 7 (Nat.le_refl 7)
  have hp := subsetSum_pow2_eq ⟨m, hm⟩
  dsimp only [subsetSum] at hp ⊢
  omega

theorem subsetSum_pert_ne (row : Fin 8 → Nat) (a b : Nat) (ha : a < 128) (hb : b < 128)
    (hne : a ≠ b) : subsetSum (pertRow row) a ≠ subsetSum (pertRow row) b := by
  rw [subsetSum_pertRow row a ha, subsetSum_pertRow row b hb]
  omega

theorem subsetSum_pert_gt_of_raw_gt (row : Fin 8 → Nat) (a b : Nat) (ha : a < 128) (hb : b < 128)
    (hgt : subsetSum (rawRow row) a > subsetSum (rawRow row) b) :
    subsetSum (pertRow row) a > subsetSum (pertRow row) b := by
  rw [subsetSum_pertRow row a ha, subsetSum_pertRow row b hb]
  omega

theorem subsetSum_singleton (f : Nat → Nat) (k : Nat) (hk : k < 7) :
    subsetSum f (pow2 k) = f k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [subsetSum, subsetSumAux, bitIn, pow2]

/-! ## 2. Immutable binary-tree clause & variable storage + RUP checker -/

inductive CTree where
  | empty : CTree
  | leaf (cl : List Nat) : CTree
  | node (l r : CTree) : CTree

noncomputable def CTree.get : Nat → CTree → Nat → List Nat
  | 0, .leaf cl, _ => cl
  | d + 1, .node l r, k =>
      if k % 2 = 0 then CTree.get d l (k / 2) else CTree.get d r (k / 2)
  | _, _, _ => []

inductive VarDef where
  | cmp (agent : Nat) (a b : Nat)
  | fail (lits : List Nat)

noncomputable def listEqNat : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && listEqNat xs ys
  | _, _ => false

noncomputable def varDefEq : VarDef → VarDef → Bool
  | .cmp a1 x1 y1, .cmp a2 x2 y2 => (a1 == a2) && (x1 == x2) && (y1 == y2)
  | .fail l1, .fail l2 => listEqNat l1 l2
  | _, _ => false

noncomputable def isCmp (ag x y : Nat) : Option VarDef → Bool
  | some (.cmp a b c) => (a == ag) && (b == x) && (c == y)
  | _ => false

theorem isCmp_iff (ag x y : Nat) (ov : Option VarDef) :
    isCmp ag x y ov = true ↔ ov = some (.cmp ag x y) := by
  cases ov with
  | none => simp [isCmp]
  | some v =>
    cases v with
    | fail _ => simp [isCmp]
    | cmp a b c =>
      simp only [isCmp, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
      · intro h; injection h with h1; injection h1 with h2 h3 h4; exact ⟨⟨h2, h3⟩, h4⟩

inductive VTree where
  | empty : VTree
  | leaf (vd : VarDef) : VTree
  | node (l r : VTree) : VTree

noncomputable def VTree.get : Nat → VTree → Nat → Option VarDef
  | 0, .leaf vd, _ => some vd
  | d + 1, .node l r, k =>
      if k % 2 = 0 then VTree.get d l (k / 2) else VTree.get d r (k / 2)
  | _, _, _ => none

noncomputable def negLit (l : Nat) : Nat :=
  if l % 2 = 0 then l + 1 else l - 1

noncomputable def evalLit (env : Nat → Bool) (l : Nat) : Bool :=
  if l % 2 = 1 then env (l / 2) else !(env (l / 2))

theorem evalLit_negLit (env : Nat → Bool) (l : Nat) :
    evalLit env (negLit l) = !(evalLit env l) := by
  unfold evalLit negLit
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : l % 2 = 1 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : (l - 1) / 2 = l / 2 := by omega
    simp [h1, h2, h3]

noncomputable def clauseSat (env : Nat → Bool) : List Nat → Bool
  | [] => false
  | l :: ls => evalLit env l || clauseSat env ls

theorem clauseSat_of_mem {env : Nat → Bool} {cl : List Nat} {l : Nat}
    (hm : l ∈ cl) (he : evalLit env l = true) : clauseSat env cl = true := by
  induction cl with
  | nil => cases hm
  | cons x xs ih =>
    simp only [clauseSat, Bool.or_eq_true]
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact Or.inl he
    | inr h => exact Or.inr (ih h)

theorem clauseSat_false_all {env : Nat → Bool} {cl : List Nat}
    (hf : clauseSat env cl = false) : ∀ l ∈ cl, evalLit env l = false := by
  induction cl with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    simp only [clauseSat, Bool.or_eq_false_iff] at hf
    intro l hm
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact hf.1
    | inr h => exact ih hf.2 l h

noncomputable def listMemNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x == y then true else listMemNat x ys

theorem listMemNat_iff (x : Nat) (xs : List Nat) : listMemNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [listMemNat]
  | cons y ys ih =>
    simp only [listMemNat, List.mem_cons]
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := beq_eq_false_iff_ne.mpr h
      simp [hb, ih, h]

inductive ScanRes where
  | conflict
  | unit (u : Nat)
  | other

noncomputable def scanClauseAux (assump : List Nat) : List Nat → Option Nat → ScanRes
  | [], none => .conflict
  | [], some u => .unit u
  | l :: rest, acc =>
      if listMemNat (negLit l) assump then
        scanClauseAux assump rest acc
      else
        match acc with
        | none => scanClauseAux assump rest (some l)
        | some _ => .other

theorem scanClauseAux_sound (env : Nat → Bool) (assump : List Nat)
    (ha : ∀ x ∈ assump, evalLit env x = true) (cl : List Nat) (acc : Option Nat) :
    (scanClauseAux assump cl acc = .conflict →
      acc = none ∧ clauseSat env cl = false) ∧
    (∀ u, scanClauseAux assump cl acc = .unit u →
      (acc = none ∧ (clauseSat env cl = true → evalLit env u = true)) ∨
      (acc = some u ∧ clauseSat env cl = false)) := by
  induction cl generalizing acc with
  | nil =>
    cases acc with
    | none => simp [scanClauseAux, clauseSat]
    | some v => simp [scanClauseAux, clauseSat]
  | cons l rest ih =>
    simp only [scanClauseAux]
    by_cases hm : listMemNat (negLit l) assump = true
    · simp only [hm, ite_true]
      have hmem : negLit l ∈ assump := (listMemNat_iff _ _).mp hm
      have hnl : evalLit env (negLit l) = true := ha _ hmem
      have hlf : evalLit env l = false := by
        rw [evalLit_negLit] at hnl
        cases hx : evalLit env l <;> simp [hx] at hnl ⊢
      have ⟨h1, h2⟩ := ih acc
      refine ⟨fun hc => ?_, fun u hu => ?_⟩
      · have ⟨ha0, hrf⟩ := h1 hc
        exact ⟨ha0, by simp [clauseSat, hlf, hrf]⟩
      · cases h2 u hu with
        | inl h =>
          refine Or.inl ⟨h.1, fun hs => h.2 ?_⟩
          simp [clauseSat, hlf] at hs
          exact hs
        | inr h =>
          exact Or.inr ⟨h.1, by simp [clauseSat, hlf, h.2]⟩
    · have hmf : listMemNat (negLit l) assump = false := by
        cases hx : listMemNat (negLit l) assump <;> simp [hx] at hm ⊢
      simp only [hmf, Bool.false_eq_true, ite_false]
      cases acc with
      | none =>
        have ⟨h1, h2⟩ := ih (some l)
        constructor
        · intro hc
          have ⟨habs, _⟩ := h1 hc
          cases habs
        · intro u hu
          cases h2 u hu with
          | inl h => cases h.1
          | inr h =>
            injection h.1 with hlu
            subst hlu
            refine Or.inl ⟨rfl, fun hs => ?_⟩
            simp [clauseSat, h.2] at hs
            exact hs
      | some v =>
        simp

noncomputable def checkHints (depth : Nat) (tree : CTree) (cid : Nat) :
    List Nat → List Nat → Bool
  | _, [] => false
  | assump, h :: hs =>
      if h < cid then
        match scanClauseAux assump (CTree.get depth tree h) none with
        | .conflict => hs.isEmpty
        | .unit u => checkHints depth tree cid (u :: assump) hs
        | .other => false
      else false

theorem checkHints_sound (env : Nat → Bool) (depth : Nat) (tree : CTree) (cid : Nat)
    (hprev : ∀ k < cid, clauseSat env (CTree.get depth tree k) = true) :
    ∀ (hs assump : List Nat),
      (∀ x ∈ assump, evalLit env x = true) →
      checkHints depth tree cid assump hs = true → False := by
  intro hs
  induction hs with
  | nil => intro _ _ h; simp [checkHints] at h
  | cons h hs ih =>
    intro assump ha hchk
    unfold checkHints at hchk
    by_cases hlt : h < cid
    · simp only [hlt, ite_true] at hchk
      have hsat : clauseSat env (CTree.get depth tree h) = true := hprev h hlt
      have hsc := scanClauseAux_sound env assump ha (CTree.get depth tree h) none
      cases hres : scanClauseAux assump (CTree.get depth tree h) none with
      | conflict =>
        have ⟨_, hf⟩ := hsc.1 hres
        rw [hsat] at hf
        cases hf
      | unit u =>
        rw [hres] at hchk
        have hu : evalLit env u = true := by
          cases hsc.2 u hres with
          | inl h1 => exact h1.2 hsat
          | inr h2 => cases h2.1
        apply ih (u :: assump) _ hchk
        intro x hx
        cases List.mem_cons.mp hx with
        | inl heq => subst heq; exact hu
        | inr hmem => exact ha x hmem
      | other =>
        rw [hres] at hchk
        cases hchk
    · simp only [hlt, ite_false] at hchk
      cases hchk

noncomputable def negClause : List Nat → List Nat
  | [] => []
  | l :: ls => negLit l :: negClause ls

theorem negClause_sound (env : Nat → Bool) (cl : List Nat) (hf : clauseSat env cl = false) :
    ∀ x ∈ negClause cl, evalLit env x = true := by
  induction cl with
  | nil => intro _ hm; cases hm
  | cons l ls ih =>
    simp only [clauseSat, Bool.or_eq_false_iff] at hf
    intro x hm
    cases List.mem_cons.mp hm with
    | inl h =>
      subst h
      rw [evalLit_negLit, hf.1]
      rfl
    | inr h => exact ih hf.2 x h

noncomputable def checkSteps (depth : Nat) (tree : CTree) : Nat → List (List Nat) → Bool
  | _, [] => true
  | cid, hints :: rest =>
      if checkHints depth tree cid (negClause (CTree.get depth tree cid)) hints then
        checkSteps depth tree (cid + 1) rest
      else false

theorem checkSteps_sound (env : Nat → Bool) (depth : Nat) (tree : CTree) :
    ∀ (steps : List (List Nat)) (base : Nat),
      (∀ k < base, clauseSat env (CTree.get depth tree k) = true) →
      checkSteps depth tree base steps = true →
      ∀ k < base + steps.length, clauseSat env (CTree.get depth tree k) = true := by
  intro steps
  induction steps with
  | nil =>
    intro base hbase _ k hk
    exact hbase k (by simpa using hk)
  | cons hints rest ih =>
    intro base hbase hchk k hk
    unfold checkSteps at hchk
    by_cases h1 : checkHints depth tree base (negClause (CTree.get depth tree base)) hints = true
    · simp only [h1, ite_true] at hchk
      have hbase_sat : clauseSat env (CTree.get depth tree base) = true := by
        cases hsat : clauseSat env (CTree.get depth tree base)
        · exact False.elim (checkHints_sound env depth tree base hbase hints
            (negClause (CTree.get depth tree base)) (negClause_sound env _ hsat) h1)
        · rfl
      have hnext : ∀ j < base + 1, clauseSat env (CTree.get depth tree j) = true := by
        intro j hj
        by_cases hjeq : j = base
        · subst hjeq; exact hbase_sat
        · exact hbase j (by omega)
      exact ih (base + 1) hnext hchk k (by simp at hk; omega)
    · simp only [h1] at hchk
      cases hchk

theorem rup_refute (env : Nat → Bool) (depth : Nat) (tree : CTree)
    (base : Nat) (steps : List (List Nat))
    (hpos : 0 < steps.length)
    (hbase : ∀ k < base, clauseSat env (CTree.get depth tree k) = true)
    (hchk : checkSteps depth tree base steps = true)
    (hempty : CTree.get depth tree (base + steps.length - 1) = []) : False := by
  have hsat := checkSteps_sound env depth tree steps base hbase hchk
    (base + steps.length - 1) (by omega)
  rw [hempty] at hsat
  simp [clauseSat] at hsat

/-! ## 3. Semantic valuation and base-clause certificate verification -/

noncomputable def evalCmp (c : Fin 3 → Fin 8 → Nat) (agent a b : Nat) : Bool :=
  if h : agent < 3 then
    decide (subsetSum (pertRow (c ⟨agent, h⟩)) a > subsetSum (pertRow (c ⟨agent, h⟩)) b)
  else false

noncomputable def evalCmpLit (c : Fin 3 → Fin 8 → Nat) (vDepth : Nat) (vtree : VTree) (l : Nat) : Bool :=
  match VTree.get vDepth vtree (l / 2) with
  | some (.cmp ag a b) =>
      let v := evalCmp c ag a b
      if l % 2 = 1 then v else !v
  | _ => false

noncomputable def listAllBool (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => if p x then listAllBool p xs else false

theorem listAllBool_iff (p : Nat → Bool) (xs : List Nat) :
    listAllBool p xs = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [listAllBool]
  | cons y ys ih =>
    simp only [listAllBool, List.mem_cons]
    cases hpy : p y
    · simp only [Bool.false_eq_true, ite_false, false_iff]
      intro hall
      have h1 := hall y (Or.inl rfl)
      rw [hpy] at h1
      cases h1
    · simp only [ite_true, ih]
      constructor
      · intro h x hx
        cases hx with
        | inl heq => subst heq; exact hpy
        | inr hmem => exact h x hmem
      · intro h x hx
        exact h x (Or.inr hx)

noncomputable def listAnyBool (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => if p x then true else listAnyBool p xs

theorem listAnyBool_iff (p : Nat → Bool) (xs : List Nat) :
    listAnyBool p xs = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [listAnyBool]
  | cons y ys ih =>
    simp only [listAnyBool, List.mem_cons]
    cases hpy : p y
    · simp only [Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨x, hx, hpx⟩; exact ⟨x, Or.inr hx, hpx⟩
      · rintro ⟨x, rfl | hx, hpx⟩
        · rw [hpy] at hpx; cases hpx
        · exact ⟨x, hx, hpx⟩
    · simp only [ite_true, true_iff]
      exact ⟨y, Or.inl rfl, hpy⟩

noncomputable def evalVar (c : Fin 3 → Fin 8 → Nat) (vDepth : Nat) (vtree : VTree) (v : Nat) : Bool :=
  match VTree.get vDepth vtree v with
  | some (.cmp ag a b) => evalCmp c ag a b
  | some (.fail lits) => listAllBool (evalCmpLit c vDepth vtree) lits
  | none => false

theorem evalLit_cmp_eq (c : Fin 3 → Fin 8 → Nat) (vDepth : Nat) (vtree : VTree)
    (l ag a b : Nat) (hv : VTree.get vDepth vtree (l / 2) = some (.cmp ag a b)) :
    evalLit (evalVar c vDepth vtree) l = evalCmpLit c vDepth vtree l := by
  unfold evalLit evalVar evalCmpLit
  rw [hv]

noncomputable def litMatchesGt (vDepth : Nat) (vtree : VTree) (ag x y l : Nat) : Bool :=
  let x' := maskDiff x y
  let y' := maskDiff y x
  if x' > y' then
    (l % 2 == 1) && isCmp ag x' y' (VTree.get vDepth vtree (l / 2))
  else if y' > x' then
    (l % 2 == 0) && isCmp ag y' x' (VTree.get vDepth vtree (l / 2))
  else false

theorem litMatchesGt_sound (c : Fin 3 → Fin 8 → Nat) (vDepth : Nat) (vtree : VTree)
    (ag x y l : Nat) (hag : ag < 3)
    (hm : litMatchesGt vDepth vtree ag x y l = true) :
    (evalLit (evalVar c vDepth vtree) l = true ↔
     subsetSum (pertRow (c ⟨ag, hag⟩)) x > subsetSum (pertRow (c ⟨ag, hag⟩)) y) := by
  unfold litMatchesGt at hm
  dsimp only at hm
  have hx' : maskDiff x y < 128 := maskDiff_lt x y
  have hy' : maskDiff y x < 128 := maskDiff_lt y x
  rw [subsetSum_gt_iff_diff (pertRow (c ⟨ag, hag⟩)) x y]
  by_cases hgt : maskDiff x y > maskDiff y x
  · simp only [hgt, ite_true, Bool.and_eq_true, beq_iff_eq, isCmp_iff] at hm
    obtain ⟨hmod, hv⟩ := hm
    unfold evalLit evalVar
    rw [hv, hmod]
    simp [evalCmp, hag]
  · simp only [hgt, ite_false] at hm
    by_cases hlt : maskDiff y x > maskDiff x y
    · simp only [hlt, ite_true, Bool.and_eq_true, beq_iff_eq, isCmp_iff] at hm
      obtain ⟨hmod, hv⟩ := hm
      unfold evalLit evalVar
      rw [hv]
      have hne1 : ¬ (l % 2 = 1) := by omega
      simp only [hne1, ite_false, evalCmp, hag, dite_true, Bool.not_eq_true', decide_eq_false_iff_not]
      have hneq := subsetSum_pert_ne (c ⟨ag, hag⟩) (maskDiff x y) (maskDiff y x) hx' hy' (by omega)
      omega
    · simp [hlt] at hm

theorem litMatchesGt_evalCmpLit_sound (c : Fin 3 → Fin 8 → Nat) (vDepth : Nat) (vtree : VTree)
    (ag x y l : Nat) (hag : ag < 3)
    (hm : litMatchesGt vDepth vtree ag x y l = true) :
    (evalCmpLit c vDepth vtree l = true ↔
     subsetSum (pertRow (c ⟨ag, hag⟩)) x > subsetSum (pertRow (c ⟨ag, hag⟩)) y) := by
  have h1 := litMatchesGt_sound c vDepth vtree ag x y l hag hm
  unfold litMatchesGt at hm
  dsimp only at hm
  by_cases hgt : maskDiff x y > maskDiff y x
  · simp only [hgt, ite_true, Bool.and_eq_true, beq_iff_eq, isCmp_iff] at hm
    rw [← evalLit_cmp_eq c vDepth vtree l ag (maskDiff x y) (maskDiff y x) hm.2]
    exact h1
  · simp only [hgt, ite_false] at hm
    by_cases hlt : maskDiff y x > maskDiff x y
    · simp only [hlt, ite_true, Bool.and_eq_true, beq_iff_eq, isCmp_iff] at hm
      rw [← evalLit_cmp_eq c vDepth vtree l ag (maskDiff y x) (maskDiff x y) hm.2]
      exact h1
    · simp [hlt] at hm

/-! ### Linking `bundleCost` and `ownMax` to 7-bit subset sums -/

noncomputable def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetNat xs n

noncomputable def allocOfList (w : List Nat) : Fin 8 → Fin 3 := fun k =>
  let v := listGetNat w k.val
  if h : v < 3 then ⟨v, h⟩ else ⟨0, by decide⟩

noncomputable def maskOf (w : List Nat) (ag t : Nat) : Nat :=
  buildMaskAux (fun k => listGetNat w k == ag) t

theorem maskOf_lt (w : List Nat) (ag t : Nat) (ht : t ≤ 7) : maskOf w ag t < 128 := by
  unfold maskOf
  have h1 := buildMaskAux_lt (fun k => listGetNat w k == ag) t
  have h2 := pow2_mono t 7 ht
  have h3 : pow2 7 = 128 := by decide
  omega

theorem bitIn_maskOf (w : List Nat) (ag t k : Nat) (hk : k < 7) (ht : t ≤ 7) :
    bitIn (maskOf w ag t) k = (decide (k < t) && (listGetNat w k == ag)) :=
  bitIn_buildMaskAux _ t k hk ht

theorem bundleCost_eq_subsetSum (c : Fin 3 → Fin 8 → Nat) (w : List Nat)
    (hw : ∀ k < 8, listGetNat w k < 3) (i owner : Fin 3) (t : Nat) (ht : t ≤ 7) :
    Spec.bundleCost 8 c (allocOfList w) i owner t =
    subsetSum (rawRow (c i)) (maskOf w owner.val t) := by
  have haux : ∀ n ≤ 7,
      subsetSumAux (rawRow (c i)) n (maskOf w owner.val t) =
      Spec.bundleCost 8 c (allocOfList w) i owner (Nat.min n t) := by
    intro n hn
    induction n with
    | zero => simp [subsetSumAux, Spec.bundleCost]
    | succ n ih =>
      simp only [subsetSumAux]
      rw [ih (by omega), bitIn_maskOf w owner.val t n (by omega) ht]
      by_cases hnt : n < t
      · have hmin1 : Nat.min (n + 1) t = n + 1 := Nat.min_eq_left (by omega)
        have hmin2 : Nat.min n t = n := Nat.min_eq_left (by omega)
        rw [hmin1, hmin2]
        simp only [Spec.bundleCost]
        have hn8 : n < 8 := by omega
        have hn7 : n < 7 := by omega
        have hwn : listGetNat w n < 3 := hw n hn8
        simp only [hnt, decide_true, Bool.true_and, hn8, dite_true, rawRow, hn7, allocOfList, hwn]
        by_cases heq : listGetNat w n = owner.val
        · simp [heq]
        · have hfne : (⟨listGetNat w n, hwn⟩ : Fin 3) ≠ owner := fun h => heq (congrArg Fin.val h)
          have hbf : (listGetNat w n == owner.val) = false := beq_eq_false_iff_ne.mpr heq
          simp [hbf, hfne]
      · have hmin1 : Nat.min (n + 1) t = t := Nat.min_eq_right (by omega)
        have hmin2 : Nat.min n t = t := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2]
        simp [hnt]
  have h7 := haux 7 (Nat.le_refl 7)
  have hmin : Nat.min 7 t = t := Nat.min_eq_right ht
  rw [hmin] at h7
  exact h7.symm

theorem subsetSum_eraseBit (f : Nat → Nat) (m d : Nat) (hm : m < 128) (hd : d < 7)
    (hbit : bitIn m d = true) :
    subsetSum f (m - pow2 d) + f d = subsetSum f m := by
  have hsub : maskDiff m (pow2 d) = m - pow2 d := by
    have hfin : ∀ m : Fin 128, ∀ d : Fin 7, bitIn m.val d.val = true →
        maskDiff m.val (pow2 d.val) = m.val - pow2 d.val := by decide +kernel
    exact hfin ⟨m, hm⟩ ⟨d, hd⟩ hbit
  have hinter : maskInter m (pow2 d) = pow2 d := by
    have hfin : ∀ m : Fin 128, ∀ d : Fin 7, bitIn m.val d.val = true →
        maskInter m.val (pow2 d.val) = pow2 d.val := by decide +kernel
    exact hfin ⟨m, hm⟩ ⟨d, hd⟩ hbit
  have hsp := subsetSum_split f m (pow2 d)
  rw [hsub, hinter, subsetSum_singleton f d hd] at hsp
  exact hsp.symm

theorem ownMax_ge_of_assigned (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (i : Fin 3) (t d : Nat) (hdt : d < t) (ht : t ≤ 8) (ha : a ⟨d, by omega⟩ = i) :
    c i ⟨d, by omega⟩ ≤ Spec.ownMax 8 c a i t := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [Spec.ownMax]
    by_cases hdeq : d = t
    · subst hdeq
      have hd8 : d < 8 := by omega
      simp only [hd8, dite_true, ha, ite_true]
      exact Nat.le_max_right _ _
    · have h1 := ih (by omega) (by omega) ha
      exact Nat.le_trans h1 (Nat.le_max_left _ _)

theorem bundleCost_mono_t (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (i owner : Fin 3) (t : Nat) :
    Spec.bundleCost 8 c a i owner t ≤ Spec.bundleCost 8 c a i owner (t + 1) := by
  simp only [Spec.bundleCost]
  omega

theorem bundleCost_other_eq (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (i owner : Fin 3) (t : Nat) (ht : t < 8) (hne : a ⟨t, ht⟩ ≠ owner) :
    Spec.bundleCost 8 c a i owner (t + 1) = Spec.bundleCost 8 c a i owner t := by
  simp [Spec.bundleCost, ht, hne]

theorem ownMax_other_eq (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (i : Fin 3) (t : Nat) (ht : t < 8) (hne : a ⟨t, ht⟩ ≠ i) :
    Spec.ownMax 8 c a i (t + 1) = Spec.ownMax 8 c a i t := by
  simp [Spec.ownMax, ht, hne]

theorem le_three_tef1_step (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (h01 : a ⟨0, by decide⟩ ≠ a ⟨1, by decide⟩)
    (h02 : a ⟨0, by decide⟩ ≠ a ⟨2, by decide⟩)
    (h12 : a ⟨1, by decide⟩ ≠ a ⟨2, by decide⟩)
    (t : Nat) (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (i j : Fin 3) :
    Spec.bundleCost 8 c a i i t - Spec.ownMax 8 c a i t ≤ Spec.bundleCost 8 c a i j t := by
  have htc : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases htc with rfl | rfl | rfl
  · simp only [Spec.bundleCost, Spec.ownMax, show (0 : Nat) < 8 by decide, dite_true]
    by_cases h0 : a 0 = i <;> simp [h0]
  · simp only [Spec.bundleCost, Spec.ownMax,
      show (0 : Nat) < 8 by decide, show (1 : Nat) < 8 by decide, dite_true]
    by_cases h0 : a 0 = i <;> by_cases h1 : a 1 = i
    · exact False.elim (h01 (h0.trans h1.symm))
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
  · simp only [Spec.bundleCost, Spec.ownMax,
      show (0 : Nat) < 8 by decide, show (1 : Nat) < 8 by decide, show (2 : Nat) < 8 by decide, dite_true]
    by_cases h0 : a 0 = i <;>
    by_cases h1 : a 1 = i <;>
    by_cases h2 : a 2 = i
    · exact False.elim (h01 (h0.trans h1.symm))
    · exact False.elim (h01 (h0.trans h1.symm))
    · exact False.elim (h02 (h0.trans h2.symm))
    · simp [h0, h1, h2]
    · exact False.elim (h12 (h1.trans h2.symm))
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]

theorem exists_min_violation (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (h01 : a ⟨0, by decide⟩ ≠ a ⟨1, by decide⟩)
    (h02 : a ⟨0, by decide⟩ ≠ a ⟨2, by decide⟩)
    (h12 : a ⟨1, by decide⟩ ≠ a ⟨2, by decide⟩)
    (hfail : ¬ Spec.IsTEF1 8 c a) :
    ∃ (t : Nat) (_ht3 : 3 ≤ t) (ht8 : t < 8) (j : Fin 3), a ⟨t, ht8⟩ ≠ j ∧
      Spec.bundleCost 8 c a (a ⟨t, ht8⟩) (a ⟨t, ht8⟩) (t + 1) -
        Spec.ownMax 8 c a (a ⟨t, ht8⟩) (t + 1) >
      Spec.bundleCost 8 c a (a ⟨t, ht8⟩) j t := by
  have hex : ∃ t, 1 ≤ t ∧ t ≤ 8 ∧ ∃ i j : Fin 3, i ≠ j ∧
      Spec.bundleCost 8 c a i i t - Spec.ownMax 8 c a i t > Spec.bundleCost 8 c a i j t := by
    apply Classical.byContradiction
    intro hno
    apply hfail
    intro t ht1 ht8 i j hij
    apply Classical.byContradiction
    intro hgt
    exact hno ⟨t, ht1, ht8, i, j, hij, by omega⟩
  have hmin : ∀ n, n ≤ 8 →
      (∃ t, 1 ≤ t ∧ t ≤ n ∧ ∃ i j : Fin 3, i ≠ j ∧
        Spec.bundleCost 8 c a i i t - Spec.ownMax 8 c a i t > Spec.bundleCost 8 c a i j t) →
      ∃ (t : Nat) (_ht3 : 3 ≤ t) (ht8 : t < 8) (j : Fin 3), a ⟨t, ht8⟩ ≠ j ∧
        Spec.bundleCost 8 c a (a ⟨t, ht8⟩) (a ⟨t, ht8⟩) (t + 1) -
          Spec.ownMax 8 c a (a ⟨t, ht8⟩) (t + 1) >
        Spec.bundleCost 8 c a (a ⟨t, ht8⟩) j t := by
    intro n
    induction n with
    | zero => rintro _ ⟨t, ht1, ht0, _⟩; omega
    | succ n ih =>
      intro hn8 hcur
      by_cases hprev : ∃ t, 1 ≤ t ∧ t ≤ n ∧ ∃ i j : Fin 3, i ≠ j ∧
          Spec.bundleCost 8 c a i i t - Spec.ownMax 8 c a i t > Spec.bundleCost 8 c a i j t
      · exact ih (by omega) hprev
      · rcases hcur with ⟨t, ht1, htle, i, j, hij, hgt⟩
        have hteq : t = n + 1 := by
          by_cases hlt : t ≤ n
          · exact False.elim (hprev ⟨t, ht1, hlt, i, j, hij, hgt⟩)
          · omega
        subst hteq
        have hn3 : 3 ≤ n := by
          by_cases hsmall : n + 1 ≤ 3
          · have hok := le_three_tef1_step c a h01 h02 h12 (n + 1) ht1 hsmall i j
            omega
          · omega
        have hn_lt8 : n < 8 := by omega
        have hi_eq : a ⟨n, hn_lt8⟩ = i := by
          apply Classical.byContradiction
          intro hne
          have hbc := bundleCost_other_eq c a i i n hn_lt8 hne
          have hom := ownMax_other_eq c a i n hn_lt8 hne
          have hmo := bundleCost_mono_t c a i j n
          rw [hbc, hom] at hgt
          exact hprev ⟨n, by omega, Nat.le_refl n, i, j, hij, by omega⟩
        have hne_j : a ⟨n, hn_lt8⟩ ≠ j := by rw [hi_eq]; exact hij
        have hbcj := bundleCost_other_eq c a i j n hn_lt8 hne_j
        rw [hbcj] at hgt
        refine ⟨n, hn3, hn_lt8, j, hne_j, ?_⟩
        simpa [hi_eq] using hgt
  exact hmin 8 (Nat.le_refl 8) hex

/-! ## 4. Base-clause certificate checker and soundness -/

abbrev CaseRows := (Nat × Nat × Nat) × (Nat × Nat × Nat) × (Nat × Nat × Nat)

noncomputable def rowOf (rows : CaseRows) (i : Nat) : Nat × Nat × Nat :=
  match i with
  | 0 => rows.1
  | 1 => rows.2.1
  | _ => rows.2.2

def CaseOrdered (c : Fin 3 → Fin 8 → Nat) (rows : CaseRows) : Prop :=
  ∀ i : Fin 3,
    let (a, b, d) := rowOf rows i.val
    a < 3 ∧ b < 3 ∧ d < 3 ∧
    pertRow (c i) a < pertRow (c i) b ∧ pertRow (c i) b < pertRow (c i) d

inductive BaseReason where
  | sym (ag : Nat) (which : Bool)
  | transPos (ag a b d : Nat)
  | transNeg (ag a b d : Nat)
  | failDef (v l : Nat)
  | allocFail (w : List Nat)

noncomputable def checkSymClause (rows : CaseRows) (vDepth : Nat) (vtree : VTree)
    (ag : Nat) (which : Bool) (cl : List Nat) : Bool :=
  if ag < 3 then
    let (a, b, d) := rowOf rows ag
    let (x, y) := if which then (b, d) else (a, b)
    x < 3 && y < 3 &&
    listAnyBool (fun l => litMatchesGt vDepth vtree ag (pow2 x) (pow2 y) (negLit l)) cl
  else false

noncomputable def pairPosOk (vDepth : Nat) (vtree : VTree) (ag p q : Nat) (cl : List Nat) : Bool :=
  (maskDiff p q == 0) || listAnyBool (fun l => litMatchesGt vDepth vtree ag p q l) cl

noncomputable def pairNegOk (vDepth : Nat) (vtree : VTree) (ag p q : Nat) (cl : List Nat) : Bool :=
  (maskDiff q p == 0) || listAnyBool (fun l => litMatchesGt vDepth vtree ag p q (negLit l)) cl

noncomputable def checkTransPos (vDepth : Nat) (vtree : VTree)
    (ag a b d : Nat) (cl : List Nat) : Bool :=
  (ag < 3) && (a < 128) && (b < 128) && (d < 128) &&
  (a != b) && (b != d) && (d != a) &&
  pairPosOk vDepth vtree ag a b cl &&
  pairPosOk vDepth vtree ag b d cl &&
  pairPosOk vDepth vtree ag d a cl

noncomputable def checkTransNeg (vDepth : Nat) (vtree : VTree)
    (ag a b d : Nat) (cl : List Nat) : Bool :=
  (ag < 3) && (a < 128) && (b < 128) && (d < 128) &&
  (a != b) && (b != d) && (d != a) &&
  pairNegOk vDepth vtree ag a b cl &&
  pairNegOk vDepth vtree ag b d cl &&
  pairNegOk vDepth vtree ag d a cl

noncomputable def checkFailDef (vDepth : Nat) (vtree : VTree) (v l : Nat) (cl : List Nat) : Bool :=
  listMemNat (2 * v) cl && listMemNat l cl &&
  match VTree.get vDepth vtree v with
  | some (.fail lits) => listMemNat l lits
  | _ => false

noncomputable def dropsOfMaskAux (m : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
      let rest := dropsOfMaskAux m k
      if bitIn m k then k :: rest else rest

noncomputable def checkDropLit (vDepth : Nat) (vtree : VTree)
    (ag own rival : Nat) (drops : List Nat) (l : Nat) : Bool :=
  listAnyBool (fun dr =>
    let lhs := if dr == 7 then own else own - pow2 dr
    litMatchesGt vDepth vtree ag lhs rival l) drops

noncomputable def checkFailTriple (vDepth : Nat) (vtree : VTree) (w : List Nat)
    (t j : Nat) (cl : List Nat) : Bool :=
  let ag := listGetNat w t
  if ag == j then true
  else
    let own := if t == 7 then maskOf w ag 7 else maskOf w ag (t + 1)
    let rival := maskOf w j t
    let drops : List Nat := if t == 7 then [7] else dropsOfMaskAux own 7
    let anySubset := listAnyBool (fun dr =>
      let lhs := if dr == 7 then own else own - pow2 dr
      maskDiff lhs rival == 0) drops
    if anySubset then true
    else
      listAnyBool (fun clLit =>
        (clLit % 2 == 1) &&
        match VTree.get vDepth vtree (clLit / 2) with
        | some (.fail lits) => listAllBool (checkDropLit vDepth vtree ag own rival drops) lits
        | _ => false) cl

noncomputable def checkAllocFail (vDepth : Nat) (vtree : VTree) (w : List Nat) (cl : List Nat) : Bool :=
  (w.length == 8) &&
  listAllBool (fun x => decide (x < 3)) w &&
  (listGetNat w 0 != listGetNat w 1) &&
  (listGetNat w 0 != listGetNat w 2) &&
  (listGetNat w 1 != listGetNat w 2) &&
  listAllBool (fun t =>
    listAllBool (fun j => checkFailTriple vDepth vtree w t j cl) [0, 1, 2]) [3, 4, 5, 6, 7]

noncomputable def checkBaseReason (rows : CaseRows) (vDepth : Nat) (vtree : VTree)
    (r : BaseReason) (cl : List Nat) : Bool :=
  match r with
  | .sym ag which => checkSymClause rows vDepth vtree ag which cl
  | .transPos ag a b d => checkTransPos vDepth vtree ag a b d cl
  | .transNeg ag a b d => checkTransNeg vDepth vtree ag a b d cl
  | .failDef v l => checkFailDef vDepth vtree v l cl
  | .allocFail w => checkAllocFail vDepth vtree w cl

noncomputable def checkBaseList (rows : CaseRows) (cDepth vDepth : Nat)
    (ctree : CTree) (vtree : VTree) : Nat → List BaseReason → Bool
  | _, [] => true
  | idx, r :: rs =>
      if checkBaseReason rows vDepth vtree r (CTree.get cDepth ctree idx) then
        checkBaseList rows cDepth vDepth ctree vtree (idx + 1) rs
      else false

def Distinct012 (a : Fin 8 → Fin 3) : Prop :=
  a ⟨0, by decide⟩ ≠ a ⟨1, by decide⟩ ∧
  a ⟨0, by decide⟩ ≠ a ⟨2, by decide⟩ ∧
  a ⟨1, by decide⟩ ≠ a ⟨2, by decide⟩

theorem listGetNat_lt_of_all (w : List Nat) (h : listAllBool (fun x => decide (x < 3)) w = true)
    (k : Nat) (hk : k < w.length) : listGetNat w k < 3 := by
  induction w generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [listAllBool] at h
    cases hx : decide (x < 3)
    · simp only [hx, Bool.false_eq_true, ite_false] at h
    · simp only [hx, ite_true] at h
      cases k with
      | zero => exact of_decide_eq_true hx
      | succ k => exact ih h k (by simp at hk; omega)

theorem mem_dropsOfMaskAux (m n dr : Nat) :
    dr ∈ dropsOfMaskAux m n → dr < n ∧ bitIn m dr = true := by
  induction n with
  | zero => intro hm; simp [dropsOfMaskAux] at hm
  | succ n ih =>
    intro hm
    simp only [dropsOfMaskAux] at hm
    cases hb : bitIn m n
    · simp only [hb, Bool.false_eq_true, ite_false] at hm
      have ⟨h1, h2⟩ := ih hm
      exact ⟨by omega, h2⟩
    · simp only [hb, ite_true, List.mem_cons] at hm
      cases hm with
      | inl heq => subst heq; exact ⟨by omega, hb⟩
      | inr hmem =>
        have ⟨h1, h2⟩ := ih hmem
        exact ⟨by omega, h2⟩

theorem checkBaseReason_sound (c : Fin 3 → Fin 8 → Nat) (rows : CaseRows)
    (hord : CaseOrdered c rows) (hno : ∀ a : Fin 8 → Fin 3, Distinct012 a → ¬ Spec.IsTEF1 8 c a)
    (vDepth : Nat) (vtree : VTree) (r : BaseReason) (cl : List Nat)
    (hchk : checkBaseReason rows vDepth vtree r cl = true) :
    clauseSat (evalVar c vDepth vtree) cl = true := by
  cases r with
  | sym ag which =>
    unfold checkBaseReason checkSymClause at hchk
    by_cases hag : ag < 3
    · have hord_ag := hord ⟨ag, hag⟩
      cases which
      · simp only [hag, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨hx3, hy3⟩, hany⟩ := hchk
        obtain ⟨l, hlmem, hmatch⟩ := (listAnyBool_iff _ _).mp hany
        have hiff := litMatchesGt_sound c vDepth vtree ag _ _ (negLit l) hag hmatch
        rw [subsetSum_singleton _ _ (by omega), subsetSum_singleton _ _ (by omega)] at hiff
        have hlt : pertRow (c ⟨ag, hag⟩) (rowOf rows ag).1 < pertRow (c ⟨ag, hag⟩) (rowOf rows ag).2.1 :=
          hord_ag.2.2.2.1
        have hnlf : evalLit (evalVar c vDepth vtree) (negLit l) = false := by
          cases hv : evalLit (evalVar c vDepth vtree) (negLit l)
          · rfl
          · exact False.elim (Nat.lt_asymm hlt (hiff.mp hv))
        have hlt_true : evalLit (evalVar c vDepth vtree) l = true := by
          rw [evalLit_negLit] at hnlf
          cases hv : evalLit (evalVar c vDepth vtree) l <;> simp [hv] at hnlf ⊢
        exact clauseSat_of_mem hlmem hlt_true
      · simp only [hag, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨hx3, hy3⟩, hany⟩ := hchk
        obtain ⟨l, hlmem, hmatch⟩ := (listAnyBool_iff _ _).mp hany
        have hiff := litMatchesGt_sound c vDepth vtree ag _ _ (negLit l) hag hmatch
        rw [subsetSum_singleton _ _ (by omega), subsetSum_singleton _ _ (by omega)] at hiff
        have hlt : pertRow (c ⟨ag, hag⟩) (rowOf rows ag).2.1 < pertRow (c ⟨ag, hag⟩) (rowOf rows ag).2.2 :=
          hord_ag.2.2.2.2
        have hnlf : evalLit (evalVar c vDepth vtree) (negLit l) = false := by
          cases hv : evalLit (evalVar c vDepth vtree) (negLit l)
          · rfl
          · exact False.elim (Nat.lt_asymm hlt (hiff.mp hv))
        have hlt_true : evalLit (evalVar c vDepth vtree) l = true := by
          rw [evalLit_negLit] at hnlf
          cases hv : evalLit (evalVar c vDepth vtree) l <;> simp [hv] at hnlf ⊢
        exact clauseSat_of_mem hlmem hlt_true
    · simp [hag] at hchk
  | transPos ag a b d =>
    unfold checkBaseReason checkTransPos at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hag, ha⟩, hb⟩, hd⟩, hab⟩, hbd⟩, hda⟩, hp1⟩, hp2⟩, hp3⟩ := hchk
    cases hsat : clauseSat (evalVar c vDepth vtree) cl
    · exfalso
      have hallf := clauseSat_false_all hsat
      have hle : ∀ p q, pairPosOk vDepth vtree ag p q cl = true →
          subsetSum (pertRow (c ⟨ag, hag⟩)) p ≤ subsetSum (pertRow (c ⟨ag, hag⟩)) q := by
        intro p q hok
        unfold pairPosOk at hok
        simp only [Bool.or_eq_true, beq_iff_eq] at hok
        cases hok with
        | inl h0 => exact subsetSum_le_of_diff_zero _ p q h0
        | inr hany =>
          obtain ⟨l, hlmem, hmatch⟩ := (listAnyBool_iff _ _).mp hany
          have hiff := litMatchesGt_sound c vDepth vtree ag p q l hag hmatch
          have hlf := hallf l hlmem
          by_cases hgt : subsetSum (pertRow (c ⟨ag, hag⟩)) p > subsetSum (pertRow (c ⟨ag, hag⟩)) q
          · have hlt := hiff.mpr hgt; rw [hlf] at hlt; cases hlt
          · omega
      have h1 := hle a b hp1
      have h2 := hle b d hp2
      have h3 := hle d a hp3
      have hne := subsetSum_pert_ne (c ⟨ag, hag⟩) a b ha hb hab
      omega
    · rfl
  | transNeg ag a b d =>
    unfold checkBaseReason checkTransNeg at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hag, ha⟩, hb⟩, hd⟩, hab⟩, hbd⟩, hda⟩, hn1⟩, hn2⟩, hn3⟩ := hchk
    cases hsat : clauseSat (evalVar c vDepth vtree) cl
    · exfalso
      have hallf := clauseSat_false_all hsat
      have hgt : ∀ p q, p < 128 → q < 128 → p ≠ q → pairNegOk vDepth vtree ag p q cl = true →
          subsetSum (pertRow (c ⟨ag, hag⟩)) p > subsetSum (pertRow (c ⟨ag, hag⟩)) q := by
        intro p q hp hq hpq hok
        unfold pairNegOk at hok
        simp only [Bool.or_eq_true, beq_iff_eq] at hok
        cases hok with
        | inl h0 =>
          have hle := subsetSum_le_of_diff_zero (pertRow (c ⟨ag, hag⟩)) q p h0
          have hne := subsetSum_pert_ne (c ⟨ag, hag⟩) p q hp hq hpq
          omega
        | inr hany =>
          obtain ⟨l, hlmem, hmatch⟩ := (listAnyBool_iff _ _).mp hany
          have hiff := litMatchesGt_sound c vDepth vtree ag p q (negLit l) hag hmatch
          have hlf := hallf l hlmem
          have hnt : evalLit (evalVar c vDepth vtree) (negLit l) = true := by
            rw [evalLit_negLit, hlf]; rfl
          exact hiff.mp hnt
      have h1 := hgt a b ha hb hab hn1
      have h2 := hgt b d hb hd hbd hn2
      have h3 := hgt d a hd ha hda hn3
      omega
    · rfl
  | failDef v l =>
    unfold checkBaseReason checkFailDef at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hm1, hm2⟩, hvchk⟩ := hchk
    have hmem1 : 2 * v ∈ cl := (listMemNat_iff _ _).mp hm1
    have hmem2 : l ∈ cl := (listMemNat_iff _ _).mp hm2
    cases hvg : VTree.get vDepth vtree v with
    | none => rw [hvg] at hvchk; cases hvchk
    | some vd =>
      cases vd with
      | cmp _ _ _ => rw [hvg] at hvchk; cases hvchk
      | fail lits =>
        rw [hvg] at hvchk
        have hlmem : l ∈ lits := (listMemNat_iff _ _).mp hvchk
        cases hev : evalVar c vDepth vtree v
        · apply clauseSat_of_mem hmem1
          unfold evalLit
          have hd0 : 2 * v / 2 = v := by omega
          simp [hd0, hev]
        · have hall : listAllBool (evalCmpLit c vDepth vtree) lits = true := by
            unfold evalVar at hev; rw [hvg] at hev; exact hev
          have hclit : evalCmpLit c vDepth vtree l = true :=
            (listAllBool_iff _ _).mp hall l hlmem
          have hlit : evalLit (evalVar c vDepth vtree) l = true := by
            unfold evalCmpLit at hclit
            cases hgl : VTree.get vDepth vtree (l / 2) with
            | none => rw [hgl] at hclit; cases hclit
            | some vd2 =>
              cases vd2 with
              | cmp ag a b =>
                rw [evalLit_cmp_eq c vDepth vtree l ag a b hgl]
                unfold evalCmpLit; rw [hgl]; rw [hgl] at hclit; exact hclit
              | fail _ => rw [hgl] at hclit; cases hclit
          exact clauseSat_of_mem hmem2 hlit
  | allocFail w =>
    unfold checkBaseReason checkAllocFail at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
    obtain ⟨⟨⟨⟨⟨hlen, hallw⟩, h01n⟩, h02n⟩, h12n⟩, htriples⟩ := hchk
    have hwlt : ∀ k < 8, listGetNat w k < 3 := fun k hk =>
      listGetNat_lt_of_all w hallw k (by omega)
    let a : Fin 8 → Fin 3 := allocOfList w
    have ha01 : a ⟨0, by decide⟩ ≠ a ⟨1, by decide⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      have h0 := hwlt 0 (by decide)
      have h1 := hwlt 1 (by decide)
      simp only [a, allocOfList, h0, h1, dite_true] at hv
      exact h01n hv
    have ha02 : a ⟨0, by decide⟩ ≠ a ⟨2, by decide⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      have h0 := hwlt 0 (by decide)
      have h2 := hwlt 2 (by decide)
      simp only [a, allocOfList, h0, h2, dite_true] at hv
      exact h02n hv
    have ha12 : a ⟨1, by decide⟩ ≠ a ⟨2, by decide⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      have h1 := hwlt 1 (by decide)
      have h2 := hwlt 2 (by decide)
      simp only [a, allocOfList, h1, h2, dite_true] at hv
      exact h12n hv
    obtain ⟨t, ht3, ht8, j, hnej, hviol⟩ :=
      exists_min_violation c a ha01 ha02 ha12 (hno a ⟨ha01, ha02, ha12⟩)
    have htmem : t ∈ ([3, 4, 5, 6, 7] : List Nat) := by
      have : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    have hjmem : j.val ∈ ([0, 1, 2] : List Nat) := by
      have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases this with h | h | h <;> rw [h] <;> decide
    have htr := (listAllBool_iff _ _).mp
      ((listAllBool_iff _ _).mp htriples t htmem) j.val hjmem
    have hwt : listGetNat w t < 3 := hwlt t ht8
    have hagi : a ⟨t, ht8⟩ = ⟨listGetNat w t, hwt⟩ := by
      simp [a, allocOfList, hwt]
    have hag_ne_j : listGetNat w t ≠ j.val := by
      intro heq
      exact hnej (by rw [hagi]; exact Fin.ext heq)
    have hne_beq : (listGetNat w t == j.val) = false := beq_eq_false_iff_ne.mpr hag_ne_j
    unfold checkFailTriple at htr
    simp only [hne_beq, Bool.false_eq_true, ite_false] at htr
    let ag := listGetNat w t
    let own := if t == 7 then maskOf w ag 7 else maskOf w ag (t + 1)
    let rival := maskOf w j.val t
    let drops : List Nat := if t == 7 then [7] else dropsOfMaskAux own 7
    have hown_lt : own < 128 := by
      dsimp only [own]
      split
      · exact maskOf_lt w ag 7 (Nat.le_refl 7)
      · rename_i hne7
        have ht6 : t + 1 ≤ 7 := by
          have : t ≠ 7 := by intro h; subst h; simp at hne7
          omega
        exact maskOf_lt w ag (t + 1) ht6
    have hrival_lt : rival < 128 := maskOf_lt w j.val t (by omega)
    have hdrop_gt : ∀ dr ∈ drops,
        (if dr == 7 then own else own - pow2 dr) < 128 ∧
        subsetSum (rawRow (c ⟨ag, hwt⟩)) (if dr == 7 then own else own - pow2 dr) >
        subsetSum (rawRow (c ⟨ag, hwt⟩)) rival := by
      intro dr hdr
      rw [hagi] at hviol
      by_cases ht7 : t = 7
      · subst ht7
        simp only [drops, beq_self_eq_true, ite_true, List.mem_singleton] at hdr
        subst hdr
        simp only [beq_self_eq_true, ite_true]
        refine ⟨hown_lt, ?_⟩
        have hbc_own : Spec.bundleCost 8 c (allocOfList w) ⟨ag, hwt⟩ ⟨ag, hwt⟩ 8 =
            Spec.bundleCost 8 c (allocOfList w) ⟨ag, hwt⟩ ⟨ag, hwt⟩ 7 + c ⟨ag, hwt⟩ ⟨7, by decide⟩ := by
          change Spec.bundleCost 8 c (allocOfList w) ⟨ag, hwt⟩ ⟨ag, hwt⟩ (7 + 1) = _
          rw [Spec.bundleCost]
          have h7 : allocOfList w ⟨7, by decide⟩ = ⟨ag, hwt⟩ := hagi
          simp only [show (7 : Nat) < 8 by decide, dite_true, h7, ite_true]
        have hom_ge : c ⟨ag, hwt⟩ ⟨7, by decide⟩ ≤ Spec.ownMax 8 c (allocOfList w) ⟨ag, hwt⟩ 8 :=
          ownMax_ge_of_assigned c (allocOfList w) ⟨ag, hwt⟩ 8 7 (by decide) (by decide) hagi
        have hbc_l := bundleCost_eq_subsetSum c w hwlt ⟨ag, hwt⟩ ⟨ag, hwt⟩ 7 (Nat.le_refl 7)
        have hbc_r := bundleCost_eq_subsetSum c w hwlt ⟨ag, hwt⟩ j 7 (Nat.le_refl 7)
        have hown_eq : own = maskOf w ag 7 := by simp [own]
        rw [hown_eq, ← hbc_l]
        dsimp only [rival]
        rw [← hbc_r]
        have hviol' : Spec.bundleCost 8 c (allocOfList w) ⟨ag, hwt⟩ ⟨ag, hwt⟩ 8 -
            Spec.ownMax 8 c (allocOfList w) ⟨ag, hwt⟩ 8 >
            Spec.bundleCost 8 c (allocOfList w) ⟨ag, hwt⟩ j 7 := hviol
        omega
      · have ht7f : (t == 7) = false := beq_eq_false_iff_ne.mpr ht7
        simp only [drops, ht7f, Bool.false_eq_true, ite_false] at hdr
        have ⟨hdr7, hbit⟩ := mem_dropsOfMaskAux own 7 dr hdr
        have hdrne7 : (dr == 7) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hdrne7, Bool.false_eq_true, ite_false]
        refine ⟨by omega, ?_⟩
        have hown_eq : own = maskOf w ag (t + 1) := by simp [own, ht7f]
        have ht1_le7 : t + 1 ≤ 7 := by omega
        have hbit_mask := bitIn_maskOf w ag (t + 1) dr hdr7 ht1_le7
        rw [hown_eq, hbit_mask] at hbit
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbit
        obtain ⟨hdr_lt, hwdr⟩ := hbit
        have hadr : allocOfList w ⟨dr, by omega⟩ = ⟨ag, hwt⟩ := by
          have hwd3 : listGetNat w dr < 3 := hwlt dr (by omega)
          simp only [allocOfList, hwd3, dite_true]
          exact Fin.ext hwdr
        have hom_ge : c ⟨ag, hwt⟩ ⟨dr, by omega⟩ ≤ Spec.ownMax 8 c (allocOfList w) ⟨ag, hwt⟩ (t + 1) :=
          ownMax_ge_of_assigned c (allocOfList w) ⟨ag, hwt⟩ (t + 1) dr hdr_lt (by omega) hadr
        have hbc_l := bundleCost_eq_subsetSum c w hwlt ⟨ag, hwt⟩ ⟨ag, hwt⟩ (t + 1) ht1_le7
        have hbc_r := bundleCost_eq_subsetSum c w hwlt ⟨ag, hwt⟩ j t (by omega)
        have herase := subsetSum_eraseBit (rawRow (c ⟨ag, hwt⟩)) own dr hown_lt hdr7
          (by rw [hown_eq, hbit_mask]; simp [hdr_lt, hwdr])
        have hraw_dr : rawRow (c ⟨ag, hwt⟩) dr = c ⟨ag, hwt⟩ ⟨dr, by omega⟩ := by
          simp [rawRow, hdr7]
        rw [hraw_dr] at herase
        have hown_bc : subsetSum (rawRow (c ⟨ag, hwt⟩)) own =
            Spec.bundleCost 8 c (allocOfList w) ⟨ag, hwt⟩ ⟨ag, hwt⟩ (t + 1) := by
          rw [hown_eq]; exact hbc_l.symm
        dsimp only [rival]
        rw [← hbc_r]
        have hviol' : Spec.bundleCost 8 c (allocOfList w) ⟨ag, hwt⟩ ⟨ag, hwt⟩ (t + 1) -
            Spec.ownMax 8 c (allocOfList w) ⟨ag, hwt⟩ (t + 1) >
            Spec.bundleCost 8 c (allocOfList w) ⟨ag, hwt⟩ j t := hviol
        omega
    have hno_sub : listAnyBool (fun dr =>
        let lhs := if dr == 7 then own else own - pow2 dr
        maskDiff lhs rival == 0) drops = false := by
      cases hsub : listAnyBool (fun dr =>
          let lhs := if dr == 7 then own else own - pow2 dr
          maskDiff lhs rival == 0) drops
      · rfl
      · exfalso
        obtain ⟨dr, hdr, h0⟩ := (listAnyBool_iff _ _).mp hsub
        have h0' : maskDiff (if dr == 7 then own else own - pow2 dr) rival = 0 := beq_iff_eq.mp h0
        have ⟨_, hgt⟩ := hdrop_gt dr hdr
        have hle := subsetSum_le_of_diff_zero (rawRow (c ⟨ag, hwt⟩))
          (if dr == 7 then own else own - pow2 dr) rival h0'
        omega
    change (if listAnyBool (fun dr =>
        let lhs := if dr == 7 then own else own - pow2 dr
        maskDiff lhs rival == 0) drops then true else _) = true at htr
    rw [hno_sub] at htr
    simp only [Bool.false_eq_true, ite_false] at htr
    obtain ⟨clLit, hclmem, hlit_ok⟩ := (listAnyBool_iff _ _).mp htr
    have hodd : clLit % 2 = 1 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hlit_ok).1
    have hmatch_v := (Bool.and_eq_true _ _ |>.mp hlit_ok).2
    cases hvg : VTree.get vDepth vtree (clLit / 2) with
    | none => rw [hvg] at hmatch_v; cases hmatch_v
    | some vd =>
      cases vd with
      | cmp _ _ _ => rw [hvg] at hmatch_v; cases hmatch_v
      | fail lits =>
        rw [hvg] at hmatch_v
        apply clauseSat_of_mem hclmem
        unfold evalLit evalVar
        simp only [hodd, ite_true, hvg]
        apply (listAllBool_iff _ _).mpr
        intro l hl
        have hdl := (listAllBool_iff _ _).mp hmatch_v l hl
        obtain ⟨dr, hdr, hmg⟩ := (listAnyBool_iff _ _).mp hdl
        have ⟨hlhs_lt, hgt_raw⟩ := hdrop_gt dr hdr
        have hgt_pert := subsetSum_pert_gt_of_raw_gt (c ⟨ag, hwt⟩) _ rival hlhs_lt hrival_lt hgt_raw
        exact (litMatchesGt_evalCmpLit_sound c vDepth vtree ag _ rival l hwt hmg).mpr hgt_pert

theorem checkBaseList_sound (c : Fin 3 → Fin 8 → Nat) (rows : CaseRows)
    (hord : CaseOrdered c rows) (hno : ∀ a : Fin 8 → Fin 3, Distinct012 a → ¬ Spec.IsTEF1 8 c a)
    (cDepth vDepth : Nat) (ctree : CTree) (vtree : VTree) :
    ∀ (rs : List BaseReason) (idx : Nat),
      checkBaseList rows cDepth vDepth ctree vtree idx rs = true →
      ∀ k, idx ≤ k → k < idx + rs.length →
        clauseSat (evalVar c vDepth vtree) (CTree.get cDepth ctree k) = true := by
  intro rs
  induction rs with
  | nil => intro idx _ k h1 h2; simp at h2; omega
  | cons r rs ih =>
    intro idx hchk k h1 h2
    unfold checkBaseList at hchk
    by_cases hr : checkBaseReason rows vDepth vtree r (CTree.get cDepth ctree idx) = true
    · simp only [hr, ite_true] at hchk
      by_cases hkeq : k = idx
      · subst hkeq
        exact checkBaseReason_sound c rows hord hno vDepth vtree r _ hr
      · exact ih (idx + 1) hchk k (by omega) (by simp at h2; omega)
    · simp only [hr] at hchk
      cases hchk

theorem case_refute_distinct (c : Fin 3 → Fin 8 → Nat) (rows : CaseRows)
    (hord : CaseOrdered c rows)
    (cDepth vDepth : Nat) (ctree : CTree) (vtree : VTree)
    (baseReasons : List BaseReason) (steps : List (List Nat))
    (hpos : 0 < steps.length)
    (hbase : checkBaseList rows cDepth vDepth ctree vtree 0 baseReasons = true)
    (hrup : checkSteps cDepth ctree baseReasons.length steps = true)
    (hempty : CTree.get cDepth ctree (baseReasons.length + steps.length - 1) = []) :
    ∃ a : Fin 8 → Fin 3, Distinct012 a ∧ Spec.IsTEF1 8 c a := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ a : Fin 8 → Fin 3, Distinct012 a → ¬ Spec.IsTEF1 8 c a :=
    fun a hd ha => hno ⟨a, hd, ha⟩
  have hbase_sat : ∀ k < baseReasons.length,
      clauseSat (evalVar c vDepth vtree) (CTree.get cDepth ctree k) = true := fun k hk =>
    checkBaseList_sound c rows hord hno' cDepth vDepth ctree vtree baseReasons 0 hbase k
      (Nat.zero_le _) (by simpa using hk)
  exact rup_refute (evalVar c vDepth vtree) cDepth ctree baseReasons.length steps
    hpos hbase_sat hrup hempty

/-! ## 5. Exact `S_3 × S_3` symmetry reduction + tie-breaking bridge to the 10 canonical cases -/

noncomputable def strictCost (c : Fin 3 → Fin 8 → Nat) (i : Fin 3) (k : Fin 8) : Nat :=
  8 * c i k + (if k.val < 3 then k.val else 0)

noncomputable def errBound : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | _ => 3

theorem bundleCost_strict_bounds (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (i owner : Fin 3) (t : Nat) :
    8 * Spec.bundleCost 8 c a i owner t ≤ Spec.bundleCost 8 (strictCost c) a i owner t ∧
    Spec.bundleCost 8 (strictCost c) a i owner t ≤
      8 * Spec.bundleCost 8 c a i owner t + 3 := by
  have haux : ∀ n,
      8 * Spec.bundleCost 8 c a i owner n ≤ Spec.bundleCost 8 (strictCost c) a i owner n ∧
      Spec.bundleCost 8 (strictCost c) a i owner n ≤
        8 * Spec.bundleCost 8 c a i owner n + errBound n := by
    intro n
    induction n with
    | zero => simp [Spec.bundleCost, errBound]
    | succ n ih =>
      simp only [Spec.bundleCost]
      have ⟨h1, h2⟩ := ih
      have herr : errBound n + (if n < 3 then n else 0) ≤ errBound (n + 1) ∧
          errBound n ≤ errBound (n + 1) := by
        have : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
        rcases this with rfl | rfl | rfl | hn3
        · decide
        · decide
        · decide
        · have hnot : ¬ (n < 3) := by omega
          have he1 : errBound n = 3 := by
            match n, hn3 with | m + 3, _ => rfl
          have he2 : errBound (n + 1) = 3 := by
            match n, hn3 with | m + 3, _ => rfl
          simp [hnot, he1, he2]
      by_cases hn8 : n < 8
      · simp only [hn8, dite_true]
        by_cases ha : a ⟨n, hn8⟩ = owner
        · simp only [ha, ite_true, strictCost]
          omega
        · simp only [ha, ite_false]
          omega
      · simp only [hn8, dite_false]
        omega
  have ⟨h1, h2⟩ := haux t
  have heb : errBound t ≤ 3 := by
    cases t with
    | zero => decide
    | succ t => cases t with | zero => decide | succ t => cases t with | zero => decide | succ _ => simp [errBound]
  exact ⟨h1, by omega⟩

theorem ownMax_strict_bounds (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (i : Fin 3) (t : Nat) :
    8 * Spec.ownMax 8 c a i t ≤ Spec.ownMax 8 (strictCost c) a i t ∧
    Spec.ownMax 8 (strictCost c) a i t ≤ 8 * Spec.ownMax 8 c a i t + 2 := by
  induction t with
  | zero => simp [Spec.ownMax]
  | succ t ih =>
    simp only [Spec.ownMax]
    have ⟨h1, h2⟩ := ih
    by_cases ht8 : t < 8
    · simp only [ht8, dite_true]
      by_cases ha : a ⟨t, ht8⟩ = i
      · simp only [ha, ite_true, strictCost]
        by_cases ht3 : t < 3
        · simp only [ht3, ite_true, Nat.max_def]
          split <;> split <;> omega
        · simp only [ht3, ite_false, Nat.max_def]
          split <;> split <;> omega
      · simp only [ha, ite_false]
        simp only [Nat.max_def]
        split <;> split <;> omega
    · simp only [ht8, dite_false]
      simp only [Nat.max_def]
      split <;> split <;> omega

theorem tef1_of_strict (c : Fin 3 → Fin 8 → Nat) (a : Fin 8 → Fin 3)
    (hs : Spec.IsTEF1 8 (strictCost c) a) : Spec.IsTEF1 8 c a := by
  intro t ht1 ht8 i j hij
  have h := hs t ht1 ht8 i j hij
  have ⟨hbi1, _⟩ := bundleCost_strict_bounds c a i i t
  have ⟨_, hbj2⟩ := bundleCost_strict_bounds c a i j t
  have ⟨_, hom2⟩ := ownMax_strict_bounds c a i t
  omega

theorem agent_perm_tef1 (c : Fin 3 → Fin 8 → Nat) (p pinv : Fin 3 → Fin 3)
    (hl : ∀ i, pinv (p i) = i) (hr : ∀ i, p (pinv i) = i)
    (h : ∃ a : Fin 8 → Fin 3, Distinct012 a ∧ Spec.IsTEF1 8 (fun i k => c (p i) k) a) :
    ∃ a : Fin 8 → Fin 3, Distinct012 a ∧ Spec.IsTEF1 8 c a := by
  rcases h with ⟨a, hdist, ha⟩
  have hinj : ∀ x y, p x = p y → x = y := fun x y hxy => by
    have := congrArg pinv hxy; rw [hl, hl] at this; exact this
  refine ⟨fun k => p (a k), ⟨fun h => hdist.1 (hinj _ _ h),
    fun h => hdist.2.1 (hinj _ _ h), fun h => hdist.2.2 (hinj _ _ h)⟩, ?_⟩
  have hbc : ∀ t i owner,
      Spec.bundleCost 8 c (fun k => p (a k)) i owner t =
      Spec.bundleCost 8 (fun i' k => c (p i') k) a (pinv i) (pinv owner) t := by
    intro t i owner
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Spec.bundleCost]
      rw [ih]
      by_cases ht : t < 8
      · simp only [ht, dite_true]
        by_cases heq : a ⟨t, ht⟩ = pinv owner
        · simp [heq, hr]
        · have heq2 : p (a ⟨t, ht⟩) ≠ owner := fun h2 =>
            heq (by have := congrArg pinv h2; rw [hl] at this; exact this)
          simp [heq, heq2]
      · simp [ht]
  have hom : ∀ t i,
      Spec.ownMax 8 c (fun k => p (a k)) i t =
      Spec.ownMax 8 (fun i' k => c (p i') k) a (pinv i) t := by
    intro t i
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Spec.ownMax]
      rw [ih]
      by_cases ht : t < 8
      · simp only [ht, dite_true]
        by_cases heq : a ⟨t, ht⟩ = pinv i
        · simp [heq, hr]
        · have heq2 : p (a ⟨t, ht⟩) ≠ i := fun h2 =>
            heq (by have := congrArg pinv h2; rw [hl] at this; exact this)
          simp [heq, heq2]
      · simp [ht]
  intro t ht1 ht8 i j hij
  rw [hbc t i i, hbc t i j, hom t i]
  have hne : pinv i ≠ pinv j := fun h2 =>
    hij (by have := congrArg p h2; rw [hr, hr] at this; exact this)
  exact ha t ht1 ht8 (pinv i) (pinv j) hne

noncomputable def liftFirst3 (q : Fin 3 → Fin 3) (k : Fin 8) : Fin 8 :=
  if h : k.val < 3 then ⟨(q ⟨k.val, h⟩).val, by omega⟩ else k

theorem chore_perm_tef1_distinct (c : Fin 3 → Fin 8 → Nat) (q qinv : Fin 3 → Fin 3)
    (hl : ∀ x, qinv (q x) = x) (hr : ∀ x, q (qinv x) = x)
    (h : ∃ a : Fin 8 → Fin 3, Distinct012 a ∧ Spec.IsTEF1 8 (fun i k => c i (liftFirst3 q k)) a) :
    ∃ a : Fin 8 → Fin 3, Distinct012 a ∧ Spec.IsTEF1 8 c a := by
  rcases h with ⟨a, hdist, ha⟩
  let a' : Fin 8 → Fin 3 := fun k => a (liftFirst3 qinv k)
  have hqinv_inj : ∀ x y : Fin 3, qinv x = qinv y → x = y := fun x y hxy => by
    have := congrArg q hxy; rw [hr, hr] at this; exact this
  have hq_inj : ∀ x y : Fin 3, q x = q y → x = y := fun x y hxy => by
    have := congrArg qinv hxy; rw [hl, hl] at this; exact this
  have hdist3 : ∀ x y : Fin 3, x ≠ y → a ⟨x.val, by omega⟩ ≠ a ⟨y.val, by omega⟩ := by
    intro x y hxy
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hdist.1
    · exact hdist.2.1
    · exact hdist.1.symm
    · exact False.elim (hxy rfl)
    · exact hdist.2.2
    · exact hdist.2.1.symm
    · exact hdist.2.2.symm
    · exact False.elim (hxy rfl)
  have hdist' : Distinct012 a' := by
    refine ⟨?_, ?_, ?_⟩
    · exact hdist3 (qinv 0) (qinv 1) (fun h => by have := hqinv_inj _ _ h; cases this)
    · exact hdist3 (qinv 0) (qinv 2) (fun h => by have := hqinv_inj _ _ h; cases this)
    · exact hdist3 (qinv 1) (qinv 2) (fun h => by have := hqinv_inj _ _ h; cases this)
  have hsum3 : ∀ (f : Fin 3 → Nat), f (q 0) + f (q 1) + f (q 2) = f 0 + f 1 + f 2 := by
    intro f
    have h0 : q 0 = 0 ∨ q 0 = 1 ∨ q 0 = 2 := by omega
    have h1 : q 1 = 0 ∨ q 1 = 1 ∨ q 1 = 2 := by omega
    have h2 : q 2 = 0 ∨ q 2 = 1 ∨ q 2 = 2 := by omega
    rcases h0 with e0 | e0 | e0 <;> rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2
    all_goals try (exfalso; first
      | exact (by decide : (0 : Fin 3) ≠ 1) (hq_inj 0 1 (e0.trans e1.symm))
      | exact (by decide : (0 : Fin 3) ≠ 2) (hq_inj 0 2 (e0.trans e2.symm))
      | exact (by decide : (1 : Fin 3) ≠ 2) (hq_inj 1 2 (e1.trans e2.symm)))
    all_goals (rw [e0, e1, e2]; try omega)
  have hmax3 : ∀ (f : Fin 3 → Nat),
      Nat.max (Nat.max (f (q 0)) (f (q 1))) (f (q 2)) =
      Nat.max (Nat.max (f 0) (f 1)) (f 2) := by
    intro f
    have h0 : q 0 = 0 ∨ q 0 = 1 ∨ q 0 = 2 := by omega
    have h1 : q 1 = 0 ∨ q 1 = 1 ∨ q 1 = 2 := by omega
    have h2 : q 2 = 0 ∨ q 2 = 1 ∨ q 2 = 2 := by omega
    rcases h0 with e0 | e0 | e0 <;> rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2
    all_goals try (exfalso; first
      | exact (by decide : (0 : Fin 3) ≠ 1) (hq_inj 0 1 (e0.trans e1.symm))
      | exact (by decide : (0 : Fin 3) ≠ 2) (hq_inj 0 2 (e0.trans e2.symm))
      | exact (by decide : (1 : Fin 3) ≠ 2) (hq_inj 1 2 (e1.trans e2.symm)))
    all_goals rw [e0, e1, e2]
    · simp only [Nat.max_assoc, Nat.max_comm (f 2) (f 1)]
    · simp only [Nat.max_comm (f 1) (f 0)]
    · simp only [Nat.max_comm (Nat.max (f 1) (f 2)) (f 0), ← Nat.max_assoc]
    · simp only [Nat.max_comm (f 2) (f 0), Nat.max_assoc, Nat.max_comm (f 2) (f 1)]
    · simp only [Nat.max_comm (f 2) (f 1), Nat.max_comm (Nat.max (f 1) (f 2)) (f 0), ← Nat.max_assoc]
  have hbc3 : ∀ i owner,
      Spec.bundleCost 8 c a' i owner 3 =
      Spec.bundleCost 8 (fun i' k => c i' (liftFirst3 q k)) a i owner 3 := by
    intro i owner
    let f : Fin 3 → Nat := fun x =>
      if a ⟨(qinv x).val, by omega⟩ = owner then c i ⟨x.val, by omega⟩ else 0
    have hlhs : Spec.bundleCost 8 c a' i owner 3 = f 0 + f 1 + f 2 := by
      simp [Spec.bundleCost, a', f, liftFirst3]
    have hrhs : Spec.bundleCost 8 (fun i' k => c i' (liftFirst3 q k)) a i owner 3 =
        f (q 0) + f (q 1) + f (q 2) := by
      simp [Spec.bundleCost, f, liftFirst3, hl]
    rw [hlhs, hrhs, hsum3 f]
  have hom3 : ∀ i,
      Spec.ownMax 8 c a' i 3 =
      Spec.ownMax 8 (fun i' k => c i' (liftFirst3 q k)) a i 3 := by
    intro i
    let f : Fin 3 → Nat := fun x =>
      if a ⟨(qinv x).val, by omega⟩ = i then c i ⟨x.val, by omega⟩ else 0
    have hlhs : Spec.ownMax 8 c a' i 3 = Nat.max (Nat.max (f 0) (f 1)) (f 2) := by
      simp [Spec.ownMax, a', f, liftFirst3]
    have hrhs : Spec.ownMax 8 (fun i' k => c i' (liftFirst3 q k)) a i 3 =
        Nat.max (Nat.max (f (q 0)) (f (q 1))) (f (q 2)) := by
      simp [Spec.ownMax, f, liftFirst3, hl]
    rw [hlhs, hrhs, hmax3 f]
  have hbc_ge3 : ∀ t, 3 ≤ t → ∀ i owner,
      Spec.bundleCost 8 c a' i owner t =
      Spec.bundleCost 8 (fun i' k => c i' (liftFirst3 q k)) a i owner t := by
    intro t ht i owner
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht3 : t = 2
      · subst ht3; exact hbc3 i owner
      · simp only [Spec.bundleCost]
        rw [ih (by omega)]
        have hnot3 : ¬ (t < 3) := by omega
        by_cases ht8 : t < 8
        · simp [ht8, a', liftFirst3, hnot3]
        · simp [ht8]
  have hom_ge3 : ∀ t, 3 ≤ t → ∀ i,
      Spec.ownMax 8 c a' i t =
      Spec.ownMax 8 (fun i' k => c i' (liftFirst3 q k)) a i t := by
    intro t ht i
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht3 : t = 2
      · subst ht3; exact hom3 i
      · simp only [Spec.ownMax]
        rw [ih (by omega)]
        have hnot3 : ¬ (t < 3) := by omega
        by_cases ht8 : t < 8
        · simp [ht8, a', liftFirst3, hnot3]
        · simp [ht8]
  refine ⟨a', hdist', ?_⟩
  intro t ht1 ht8 i j hij
  by_cases ht3 : t ≤ 3
  · exact le_three_tef1_step c a' hdist'.1 hdist'.2.1 hdist'.2.2 t ht1 ht3 i j
  · rw [hbc_ge3 t (by omega) i i, hbc_ge3 t (by omega) i j, hom_ge3 t (by omega) i]
    exact ha t ht1 ht8 i j hij

theorem pertRow_lt_of_lt (row : Fin 8 → Nat) (a b : Nat) (ha : a < 3) (hb : b < 3)
    (h : row ⟨a, by omega⟩ < row ⟨b, by omega⟩) :
    pertRow row a < pertRow row b := by
  have ha7 : a < 7 := by omega
  have hb7 : b < 7 := by omega
  have hpa : pow2 a ≤ 4 := by
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hpb : pow2 b ≤ 4 := by
    have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  simp only [pertRow, ha7, hb7, dite_true]
  omega

noncomputable def perm3 (idx : Fin 6) : Fin 3 → Fin 3 :=
  match idx.val with
  | 0 => fun x => x
  | 1 => fun x => match x.val with | 0 => 0 | 1 => 2 | _ => 1
  | 2 => fun x => match x.val with | 0 => 1 | 1 => 0 | _ => 2
  | 3 => fun x => match x.val with | 0 => 1 | 1 => 2 | _ => 0
  | 4 => fun x => match x.val with | 0 => 2 | 1 => 0 | _ => 1
  | _ => fun x => match x.val with | 0 => 2 | 1 => 1 | _ => 0

noncomputable def perm3Inv (idx : Fin 6) : Fin 3 → Fin 3 :=
  match idx.val with
  | 0 => perm3 ⟨0, by decide⟩
  | 1 => perm3 ⟨1, by decide⟩
  | 2 => perm3 ⟨2, by decide⟩
  | 3 => perm3 ⟨4, by decide⟩
  | 4 => perm3 ⟨3, by decide⟩
  | _ => perm3 ⟨5, by decide⟩

theorem perm3_left_inv (idx : Fin 6) (x : Fin 3) : perm3Inv idx (perm3 idx x) = x := by
  revert idx x; decide

theorem perm3_right_inv (idx : Fin 6) (x : Fin 3) : perm3 idx (perm3Inv idx x) = x := by
  revert idx x; decide

noncomputable def canonRows (idx : Fin 10) : CaseRows :=
  match idx.val with
  | 0 => ((0, 1, 2), (0, 1, 2), (0, 1, 2))
  | 1 => ((0, 1, 2), (0, 1, 2), (0, 2, 1))
  | 2 => ((0, 1, 2), (0, 1, 2), (1, 0, 2))
  | 3 => ((0, 1, 2), (0, 1, 2), (1, 2, 0))
  | 4 => ((0, 1, 2), (0, 1, 2), (2, 0, 1))
  | 5 => ((0, 1, 2), (0, 1, 2), (2, 1, 0))
  | 6 => ((0, 1, 2), (0, 2, 1), (1, 0, 2))
  | 7 => ((0, 1, 2), (0, 2, 1), (1, 2, 0))
  | 8 => ((0, 1, 2), (1, 0, 2), (2, 0, 1))
  | _ => ((0, 1, 2), (1, 2, 0), (2, 0, 1))

theorem exists_strict_perm (f : Fin 3 → Nat)
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    ∃ r : Fin 6, f (perm3 r 0) < f (perm3 r 1) ∧ f (perm3 r 1) < f (perm3 r 2) := by
  by_cases a : f 0 < f 1
  · by_cases b : f 1 < f 2
    · exact ⟨⟨0, by decide⟩, by simpa [perm3] using a, by simpa [perm3] using b⟩
    · by_cases c : f 0 < f 2
      · exact ⟨⟨1, by decide⟩, by simpa [perm3] using c, by simp [perm3]; omega⟩
      · exact ⟨⟨4, by decide⟩, by simp [perm3]; omega, by simpa [perm3] using a⟩
  · by_cases b : f 0 < f 2
    · exact ⟨⟨2, by decide⟩, by simp [perm3]; omega, by simpa [perm3] using b⟩
    · by_cases c : f 1 < f 2
      · exact ⟨⟨3, by decide⟩, by simpa [perm3] using c, by simp [perm3]; omega⟩
      · exact ⟨⟨5, by decide⟩, by simp [perm3]; omega, by simp [perm3]; omega⟩

noncomputable def tripleMatchesCanon (r0 r1 r2 p q : Fin 6) (k : Fin 10) : Bool :=
  let rOf : Fin 3 → Fin 6 := fun i => match i.val with | 0 => r0 | 1 => r1 | _ => r2
  let rows := canonRows k
  let checkRow (i : Fin 3) : Bool :=
    let (a, b, d) := rowOf rows i.val
    let ri := rOf (perm3 p i)
    (perm3 q ⟨a % 3, Nat.mod_lt _ (by decide)⟩ == perm3 ri 0) &&
    (perm3 q ⟨b % 3, Nat.mod_lt _ (by decide)⟩ == perm3 ri 1) &&
    (perm3 q ⟨d % 3, Nat.mod_lt _ (by decide)⟩ == perm3 ri 2)
  checkRow 0 && checkRow 1 && checkRow 2

noncomputable def findCanon (r0 r1 r2 : Fin 6) : Fin 6 × Fin 6 × Fin 10 :=
  let qs : List (Fin 6) := [r0, r1, r2]
  let ps := List.finRange 6
  let ks := List.finRange 10
  match qs.findSome? fun q =>
    ps.findSome? fun p =>
      ks.findSome? fun k =>
        if tripleMatchesCanon r0 r1 r2 p q k then some (p, q, k) else none with
  | some res => res
  | none => (0, 0, 0)

theorem findCanon_ok :
    ∀ r0 r1 r2 : Fin 6,
      let res := findCanon r0 r1 r2
      tripleMatchesCanon r0 r1 r2 res.1 res.2.1 res.2.2 = true := by
  decide +kernel

theorem every_triple_reduces :
    ∀ r0 r1 r2 : Fin 6, ∃ p q : Fin 6, ∃ k : Fin 10, tripleMatchesCanon r0 r1 r2 p q k = true := by
  intro r0 r1 r2
  exact ⟨(findCanon r0 r1 r2).1, (findCanon r0 r1 r2).2.1, (findCanon r0 r1 r2).2.2,
    findCanon_ok r0 r1 r2⟩

theorem symmetry_dispatch (c : Fin 3 → Fin 8 → Nat)
    (hcases : ∀ (k : Fin 10) (c' : Fin 3 → Fin 8 → Nat),
      CaseOrdered c' (canonRows k) →
      ∃ a : Fin 8 → Fin 3, Distinct012 a ∧ Spec.IsTEF1 8 c' a) :
    ∃ a : Fin 8 → Fin 3, Spec.IsTEF1 8 c a := by
  suffices ∃ a : Fin 8 → Fin 3, Distinct012 a ∧ Spec.IsTEF1 8 (strictCost c) a by
    rcases this with ⟨a, _, ha⟩
    exact ⟨a, tef1_of_strict c a ha⟩
  let cs := strictCost c
  have hne : ∀ i : Fin 3, cs i ⟨0, by decide⟩ ≠ cs i ⟨1, by decide⟩ ∧
      cs i ⟨0, by decide⟩ ≠ cs i ⟨2, by decide⟩ ∧
      cs i ⟨1, by decide⟩ ≠ cs i ⟨2, by decide⟩ := by
    intro i; simp [cs, strictCost]; omega
  obtain ⟨r0, hr0a, hr0b⟩ := exists_strict_perm (fun x : Fin 3 => cs 0 ⟨x.val, by omega⟩)
    (hne 0).1 (hne 0).2.1 (hne 0).2.2
  obtain ⟨r1, hr1a, hr1b⟩ := exists_strict_perm (fun x : Fin 3 => cs 1 ⟨x.val, by omega⟩)
    (hne 1).1 (hne 1).2.1 (hne 1).2.2
  obtain ⟨r2, hr2a, hr2b⟩ := exists_strict_perm (fun x : Fin 3 => cs 2 ⟨x.val, by omega⟩)
    (hne 2).1 (hne 2).2.1 (hne 2).2.2
  obtain ⟨p, q, k, hmatch⟩ := every_triple_reduces r0 r1 r2
  apply agent_perm_tef1 cs (perm3 p) (perm3Inv p) (perm3_left_inv p) (perm3_right_inv p)
  apply chore_perm_tef1_distinct (fun i m => cs (perm3 p i) m) (perm3 q) (perm3Inv q)
    (perm3_left_inv q) (perm3_right_inv q)
  apply hcases k
  have hcanon_lt : ∀ (k : Fin 10) (i : Fin 3),
      let (a, b, d) := rowOf (canonRows k) i.val
      a < 3 ∧ b < 3 ∧ d < 3 := by
    decide
  intro i
  have ⟨ha3, hb3, hd3⟩ := hcanon_lt k i
  unfold tripleMatchesCanon at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  let ri := match (perm3 p i).val with | 0 => r0 | 1 => r1 | _ => r2
  have hi_match :
      perm3 q ⟨(rowOf (canonRows k) i.val).1 % 3, Nat.mod_lt _ (by decide)⟩ = perm3 ri 0 ∧
      perm3 q ⟨(rowOf (canonRows k) i.val).2.1 % 3, Nat.mod_lt _ (by decide)⟩ = perm3 ri 1 ∧
      perm3 q ⟨(rowOf (canonRows k) i.val).2.2 % 3, Nat.mod_lt _ (by decide)⟩ = perm3 ri 2 := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact ⟨hmatch.1.1.1.1, hmatch.1.1.1.2, hmatch.1.1.2⟩
    · exact ⟨hmatch.1.2.1.1, hmatch.1.2.1.2, hmatch.1.2.2⟩
    · exact ⟨hmatch.2.1.1, hmatch.2.1.2, hmatch.2.2⟩
  have hlift : ∀ x (hx : x < 3),
      liftFirst3 (perm3 q) ⟨x, by omega⟩ =
      ⟨(perm3 q ⟨x % 3, Nat.mod_lt _ (by decide)⟩).val, by omega⟩ := by
    intro x hx
    unfold liftFirst3
    simp only [hx, dite_true]
    apply Fin.ext
    dsimp only
    have hfin : (⟨x, hx⟩ : Fin 3) = ⟨x % 3, Nat.mod_lt _ (by decide)⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hx).symm
    exact congrArg (fun y => (perm3 q y).val) hfin
  have hpi_lt : cs (perm3 p i) ⟨(perm3 ri 0).val, by omega⟩ < cs (perm3 p i) ⟨(perm3 ri 1).val, by omega⟩ ∧
      cs (perm3 p i) ⟨(perm3 ri 1).val, by omega⟩ < cs (perm3 p i) ⟨(perm3 ri 2).val, by omega⟩ := by
    have hpi : perm3 p i = 0 ∨ perm3 p i = 1 ∨ perm3 p i = 2 := by omega
    rcases hpi with hp | hp | hp
    · simp only [ri, hp]; exact ⟨hr0a, hr0b⟩
    · simp only [ri, hp]; exact ⟨hr1a, hr1b⟩
    · simp only [ri, hp]; exact ⟨hr2a, hr2b⟩
  dsimp only [rowOf] at hi_match
  have hf0 : liftFirst3 (perm3 q) ⟨(rowOf (canonRows k) i.val).1, Nat.lt_trans ha3 (by decide)⟩ =
      ⟨(perm3 ri 0).val, by omega⟩ := by
    dsimp only [rowOf]; rw [hlift _ ha3]; exact Fin.ext (congrArg (Fin.val : Fin 3 → Nat) hi_match.1)
  have hf1 : liftFirst3 (perm3 q) ⟨(rowOf (canonRows k) i.val).2.1, Nat.lt_trans hb3 (by decide)⟩ =
      ⟨(perm3 ri 1).val, by omega⟩ := by
    dsimp only [rowOf]; rw [hlift _ hb3]; exact Fin.ext (congrArg (Fin.val : Fin 3 → Nat) hi_match.2.1)
  have hf2 : liftFirst3 (perm3 q) ⟨(rowOf (canonRows k) i.val).2.2, Nat.lt_trans hd3 (by decide)⟩ =
      ⟨(perm3 ri 2).val, by omega⟩ := by
    dsimp only [rowOf]; rw [hlift _ hd3]; exact Fin.ext (congrArg (Fin.val : Fin 3 → Nat) hi_match.2.2)
  refine ⟨ha3, hb3, hd3, ?_, ?_⟩
  · apply pertRow_lt_of_lt _ _ _ ha3 hb3
    change cs (perm3 p i) (liftFirst3 (perm3 q) ⟨(rowOf (canonRows k) i.val).1, Nat.lt_trans ha3 (by decide)⟩) <
      cs (perm3 p i) (liftFirst3 (perm3 q) ⟨(rowOf (canonRows k) i.val).2.1, Nat.lt_trans hb3 (by decide)⟩)
    rw [hf0, hf1]
    exact hpi_lt.1
  · apply pertRow_lt_of_lt _ _ _ hb3 hd3
    change cs (perm3 p i) (liftFirst3 (perm3 q) ⟨(rowOf (canonRows k) i.val).2.1, Nat.lt_trans hb3 (by decide)⟩) <
      cs (perm3 p i) (liftFirst3 (perm3 q) ⟨(rowOf (canonRows k) i.val).2.2, Nat.lt_trans hd3 (by decide)⟩)
    rw [hf1, hf2]
    exact hpi_lt.2

end TF3x8
