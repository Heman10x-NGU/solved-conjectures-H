module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.Recurrence

@[expose] public section

namespace BGP52

/-- Deduplicate a list while preserving membership. -/
noncomputable def dedup {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let d := dedup xs
      if d.any (· == x) then d else x :: d

theorem mem_dedup {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α} :
    a ∈ dedup xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
      simp only [dedup]
      cases hany : (dedup xs).any (· == x)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      · simp only [↓reduceIte, List.mem_cons]
        have hx : x ∈ dedup xs := by
          rcases List.any_eq_true.mp hany with ⟨y, hy, hyeq⟩
          rw [eq_of_beq hyeq] at hy
          exact hy
        constructor
        · intro ha; exact Or.inr (ih.mp ha)
        · rintro (rfl | ha)
          · exact hx
          · exact ih.mpr ha

theorem nodup_dedup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
      simp only [dedup]
      cases hany : (dedup xs).any (· == x)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro hx
        have ht : (dedup xs).any (· == x) = true :=
          List.any_eq_true.mpr ⟨x, hx, beq_self_eq_true x⟩
        rw [ht] at hany
        cases hany
      · simp only [↓reduceIte]
        exact ih

theorem sum_map_zero {α : Type} (xs : List α) : (xs.map (fun _ => 0)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem sumUp_zero_fn (n : Nat) : sumUp (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumUp, ih]

theorem sum_map_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_add]

theorem sum_map_filter_eq_sum_ite {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum = (xs.map (fun x => if p x then f x else 0)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p a <;> simp [ih]

theorem filter_split_bool {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter q).length =
      (xs.filter (fun x => (!p x) && q x)).length + (xs.filter (fun x => p x && q x)).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]
      cases hp : p a <;> cases hq : q a <;> simp [ih] <;> omega

theorem allWords_split_sum (L a b : Nat) (f : List Nat → Nat) :
    ((Spec.allWords L (a + b)).map f).sum =
      ((Spec.allWords L a).map (fun u => ((Spec.allWords L b).map (fun v => f (u ++ v))).sum)).sum := by
  induction a generalizing f with
  | zero => simp [Spec.allWords]
  | succ a ih =>
      have hlen : a + 1 + b = (a + b) + 1 := by omega
      rw [hlen]
      simp only [Spec.allWords]
      rw [list_sum_map_flatMap, list_sum_map_flatMap]
      apply sum_map_congr
      intro x _
      rw [List.map_map, List.map_map]
      exact ih (fun w => f (x :: w))

theorem replicate_succ_append (n : Nat) :
    List.replicate (n + 1) 0 = List.replicate n 0 ++ [0] := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change 0 :: List.replicate (k + 1) 0 = (0 :: List.replicate k 0) ++ [0]
      rw [List.cons_append, ih]

theorem sum_map_group_by {α β : Type} [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (f : α → β) (w : β → Nat)
    (hnd : ys.Nodup) (hcov : ∀ x ∈ xs, 0 < w (f x) → f x ∈ ys) :
    (xs.map (fun x => w (f x))).sum =
      (ys.map (fun y => (xs.filter (fun x => f x == y)).length * w y)).sum := by
  have hsingle : ∀ (zs : List β) (b : β), zs.Nodup →
      (zs.map (fun y => if b == y then w y else 0)).sum = if b ∈ zs then w b else 0 := by
    intro zs b hndz
    induction zs with
    | nil => simp
    | cons z zs ih =>
        rw [List.nodup_cons] at hndz
        simp only [List.map_cons, List.sum_cons]
        rw [ih hndz.2]
        by_cases hbz : b = z
        · subst hbz
          have hnot : b ∉ zs := hndz.1
          simp [hnot]
        · have hbf : (b == z) = false := beq_false_of_ne hbz
          have hmem : (b ∈ z :: zs) ↔ (b ∈ zs) := by simp [hbz]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          by_cases hbzs : b ∈ zs
          · have h1 := hmem.mpr hbzs
            simp only [hbzs, h1, ↓reduceIte]
          · have h1 : b ∉ z :: zs := fun h => hbzs (hmem.mp h)
            simp only [hbzs, h1, ↓reduceIte]
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, Nat.zero_mul]
      exact (sum_map_zero ys).symm
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun x hx hw => hcov x (by simp [hx]) hw)]
      have hstep :
          (ys.map (fun y => ((a :: as).filter (fun x => f x == y)).length * w y)).sum =
          (ys.map (fun y => if f a == y then w y else 0)).sum +
          (ys.map (fun y => (as.filter (fun x => f x == y)).length * w y)).sum := by
        rw [← sum_map_add]
        apply sum_map_congr
        intro y _
        simp only [List.filter_cons]
        cases hfa : (f a == y)
        · simp
        · simp [Nat.add_mul, Nat.add_comm]
      rw [hstep, hsingle ys (f a) hnd]
      by_cases hw0 : w (f a) = 0
      · by_cases hm : f a ∈ ys <;> simp [hm, hw0]
      · have hm : f a ∈ ys := hcov a (by simp) (by omega)
        simp [hm]

theorem ballot_pos (r : Nat) : ∀ g, g ≤ r → 0 < ballot r g := by
  induction r with
  | zero =>
      intro g hg
      have hg0 : g = 0 := by omega
      subst g
      simp [ballot]
  | succ r ih =>
      intro g _
      simp only [ballot]
      have hle : ∀ m, ballot r 0 ≤ sumUp (fun q => ballot r q) (m + 1) := by
        intro m
        induction m with
        | zero => simp [sumUp]
        | succ m ihm => rw [sumUp_succ]; omega
      have h0 := ih 0 (Nat.zero_le r)
      have h1 := hle (Nat.min g r)
      omega

theorem sumUp_mul_right (f : Nat → Nat) (c n : Nat) :
    sumUp (fun i => f i * c) n = sumUp f n * c := by
  induction n with
  | zero => simp [sumUp]
  | succ k ih => simp only [sumUp, ih, Nat.add_mul]

theorem sumUp_extend_zero (f : Nat → Nat) {m n : Nat} (hmn : m ≤ n) :
    sumUp f m = sumUp (fun i => if i < m then f i else 0) n := by
  induction n with
  | zero =>
      have hm0 : m = 0 := by omega
      subst m; rfl
  | succ k ih =>
      by_cases hmk : m ≤ k
      · rw [sumUp_succ, ← ih hmk]
        have hnot : ¬ (k < m) := by omega
        simp [hnot]
      · have hmeq : m = k + 1 := by omega
        subst m
        rw [sumUp_succ, sumUp_succ]
        have hlt : k < k + 1 := Nat.lt_succ_self k
        simp only [hlt, ↓reduceIte]
        congr 1
        apply sumUp_congr
        intro i hi
        have hi' : i < k + 1 := by omega
        simp [hi']

/-! ### Properties of `Spec.targetPerm` -/

theorem length_targetPerm (n k : Nat) (hkn : k ≤ n) :
    (Spec.targetPerm n k).length = n := by
  simp only [Spec.targetPerm, List.length_append, List.length_map, List.length_range]
  omega

theorem getD_targetPerm (n k i : Nat) (hkn : k ≤ n) (hi : i < n) :
    (Spec.targetPerm n k).getD i 0 = if i < k then i + 1 else n - (i - k) := by
  change ((Spec.targetPerm n k)[i]?).getD 0 = _
  simp only [Spec.targetPerm]
  by_cases hik : i < k
  · rw [List.getElem?_append_left (by simp [hik])]
    simp [hik]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range]
    have hlt : i - k < n - k := by omega
    simp [hik, hlt]

theorem validBoard_targetPerm (n k : Nat) (hkn : k ≤ n) :
    ValidBoard n n (Spec.targetPerm n k) := by
  refine ⟨length_targetPerm n k hkn, ?_, ?_⟩
  · intro i hi
    rw [getD_targetPerm n k i hkn hi]
    split <;> omega
  · intro c hc1 hcn
    by_cases hck : c ≤ k
    · refine ⟨c - 1, by omega, ?_, ?_⟩
      · rw [getD_targetPerm n k (c - 1) hkn (by omega)]
        have hlt : c - 1 < k := by omega
        simp only [hlt, ↓reduceIte]; omega
      · intro q hq hbq
        rw [getD_targetPerm n k q hkn hq] at hbq
        by_cases hqk : q < k
        · simp only [hqk, ↓reduceIte] at hbq; omega
        · simp only [hqk, ↓reduceIte] at hbq; omega
    · refine ⟨k + (n - c), by omega, ?_, ?_⟩
      · rw [getD_targetPerm n k (k + (n - c)) hkn (by omega)]
        have hnot : ¬ (k + (n - c) < k) := by omega
        simp only [hnot, ↓reduceIte]; omega
      · intro q hq hbq
        rw [getD_targetPerm n k q hkn hq] at hbq
        by_cases hqk : q < k
        · simp only [hqk, ↓reduceIte] at hbq; omega
        · simp only [hqk, ↓reduceIte] at hbq; omega

theorem dropShift_targetPerm (n k j : Nat) (hjk : j ≤ k) (hkn : k ≤ n) :
    dropShift j (Spec.targetPerm n k) = Spec.targetPerm (n - j) (k - j) := by
  apply list_ext_getD _ _ (by rw [length_dropShift, length_targetPerm n k hkn, length_targetPerm (n - j) (k - j) (by omega)])
  intro i hi
  rw [length_dropShift, length_targetPerm n k hkn] at hi
  rw [getD_dropShift, getD_targetPerm n k (j + i) hkn (by omega),
      getD_targetPerm (n - j) (k - j) i (by omega) hi]
  by_cases hik : i < k - j
  · have hlt : j + i < k := by omega
    simp only [hlt, hik, ↓reduceIte]
    have hbf : (j + i + 1 == 0) = false := beq_false_of_ne (by omega)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
  · have hnot : ¬ (j + i < k) := by omega
    simp only [hnot, hik, ↓reduceIte]
    have hne : n - (j + i - k) ≠ 0 := by omega
    have hbf : (n - (j + i - k) == 0) = false := beq_false_of_ne hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Reachable boards and `outcomeCount` decomposition -/

/-- Deduplicated list of all reachable `r`-boards of length `L`. -/
noncomputable def allBoards (L r : Nat) : List (List Nat) :=
  dedup ((Spec.allWords L r).map (Spec.backRunAux (List.replicate L 0) 1))

theorem nodup_allBoards (L r : Nat) : (allBoards L r).Nodup :=
  nodup_dedup _

theorem mem_allBoards_of_partialCount_pos {L r : Nat} {B : List Nat}
    (h : 0 < partialCount L r B) : B ∈ allBoards L r := by
  unfold partialCount at h
  have hne : (Spec.allWords L r).filter (fun w => Spec.backRunAux (List.replicate L 0) 1 w == B) ≠ [] := by
    intro heq; rw [heq] at h; simp at h
  cases hf : (Spec.allWords L r).filter (fun w => Spec.backRunAux (List.replicate L 0) 1 w == B) with
  | nil => exact False.elim (hne hf)
  | cons w _ =>
      have hmem : w ∈ (Spec.allWords L r).filter (fun w => Spec.backRunAux (List.replicate L 0) 1 w == B) := by
        rw [hf]; simp
      rcases List.mem_filter.mp hmem with ⟨hw, hbeq⟩
      rw [allBoards, mem_dedup, List.mem_map]
      exact ⟨w, hw, eq_of_beq hbeq⟩

theorem validBoard_of_mem_allBoards {L r : Nat} {B : List Nat} (hr : r ≤ L)
    (hB : B ∈ allBoards L r) : ValidBoard L r B := by
  rw [allBoards, mem_dedup, List.mem_map] at hB
  rcases hB with ⟨w, hw, rfl⟩
  rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
  have hv := validBoard_backRunAux (validBoard_replicate_zero L) w hwin (by omega)
  simpa [hwlen] using hv

theorem exists_ext_of_extCount_pos {L r : Nat} {B pi : List Nat}
    (h : 0 < extCount L r B pi) :
    ∃ s ∈ Spec.allWords L (L - r), Spec.backRunAux B (r + 1) s = pi := by
  unfold extCount at h
  have hne : (Spec.allWords L (L - r)).filter (fun s => Spec.backRunAux B (r + 1) s == pi) ≠ [] := by
    intro heq; rw [heq] at h; simp at h
  cases hf : (Spec.allWords L (L - r)).filter (fun s => Spec.backRunAux B (r + 1) s == pi) with
  | nil => exact False.elim (hne hf)
  | cons s _ =>
      have hmem : s ∈ (Spec.allWords L (L - r)).filter (fun s => Spec.backRunAux B (r + 1) s == pi) := by
        rw [hf]; simp
      rcases List.mem_filter.mp hmem with ⟨hs, hbeq⟩
      exact ⟨s, hs, eq_of_beq hbeq⟩

theorem prefixId_of_extCount_targetPerm_pos {L r : Nat} {B : List Nat}
    (hB : ValidBoard L r B) (hr : r ≤ L)
    (hpos : 0 < extCount L r B (Spec.targetPerm L r)) : PrefixId B := by
  rcases exists_ext_of_extCount_pos hpos with ⟨s, hs, hrun⟩
  rcases mem_allWords.mp hs with ⟨_, hsin⟩
  exact (prefixId_and_suffix_ge_of_ext hB
    (fun q hq => by rw [getD_targetPerm L r q hr (by omega)]; simp [hq])
    hrun hsin).1

theorem outcomeCount_eq_sum_allBoards (L r : Nat) (hr : r ≤ L) (pi : List Nat) :
    Spec.outcomeCount L pi =
      ((allBoards L r).map (fun B => partialCount L r B * extCount L r B pi)).sum := by
  unfold Spec.outcomeCount Spec.backOutcome
  have hlen : r + (L - r) = L := by omega
  have hsplit_w : Spec.allWords L L = Spec.allWords L (r + (L - r)) := by rw [hlen]
  rw [hsplit_w]
  rw [allWords_split_filter L r (L - r) (fun w => Spec.backRunAux (List.replicate L 0) 1 w == pi)]
  have hinner : ∀ u ∈ Spec.allWords L r,
      ((Spec.allWords L (L - r)).filter (fun v => Spec.backRunAux (List.replicate L 0) 1 (u ++ v) == pi)).length =
      extCount L r (Spec.backRunAux (List.replicate L 0) 1 u) pi := by
    intro u hu
    rcases mem_allWords.mp hu with ⟨hulen, _⟩
    unfold extCount
    congr 1
    apply List.filter_congr
    intro v _
    rw [backRunAux_append, hulen, Nat.add_comm 1 r]
  rw [sum_map_congr hinner]
  rw [sum_map_group_by (Spec.allWords L r) (allBoards L r)
    (Spec.backRunAux (List.replicate L 0) 1) (fun B => extCount L r B pi) (nodup_allBoards L r)]
  · rfl
  · intro u hu _
    rw [allBoards, mem_dedup, List.mem_map]
    exact ⟨u, hu, rfl⟩

/-! ### Helper lemmas for Case 1 (`w[k] ≠ n`) -/

theorem backStep_last_of_lt {n r pref : Nat} {b : List Nat}
    (hb : ValidBoard (n + 1) r b) (hr : r < n) (hpref : pref < n) :
    (Spec.backStep b (r + 1) pref).getD n 0 = b.getD n 0 := by
  have hblen : b.length = n + 1 := hb.1
  have hfz : firstZero b ≤ r := firstZero_le_r hb
  have hget := getD_eq_getElem?_some b pref (by omega)
  cases hval : b.getD pref 0 with
  | zero =>
      rw [hval] at hget
      rw [backStep_zero hget, getD_set_ne _ _ _ _ (by omega)]
  | succ old' =>
      rw [hval] at hget
      rw [backStep_succ hget]
      have hfz1 : firstZero (b.set pref (r + 1)) = firstZero b :=
        firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)
      rw [hfz1, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]

theorem backRunAux_getD_last_eq {n r c : Nat} {b s : List Nat}
    (hb : ValidBoard (n + 1) r b) (hlen : r + s.length ≤ n)
    (hs : ∀ a ∈ s, a < n + 1)
    (heq : (Spec.backRunAux b (r + 1) s).getD n 0 = c)
    (hne : c ≠ b.getD n 0) :
    ∃ idx, idx < s.length ∧ s.getD idx 0 = n ∧ c = r + 1 + idx := by
  induction s generalizing r b with
  | nil =>
      simp [Spec.backRunAux] at heq
      exact False.elim (hne heq.symm)
  | cons pref rest ih =>
      simp only [Spec.backRunAux, List.length_cons] at hlen heq ⊢
      have hpref_lt : pref < n + 1 := hs pref (by simp)
      have hb1 := validBoard_backStep hb (by omega) hpref_lt
      by_cases hc1 : c = (Spec.backStep b (r + 1) pref).getD n 0
      · by_cases hpn : pref < n
        · have hsame := backStep_last_of_lt hb (by omega) hpn
          rw [hsame] at hc1
          exact False.elim (hne hc1)
        · have hpeq : pref = n := by omega
          subst pref
          have hval := backStep_getD_pref (b := b) (car := r + 1) (pref := n) (by omega) (by rw [hb.1]; omega)
          rw [hval] at hc1
          exact ⟨0, by omega, by simp, by omega⟩
      · rcases ih hb1 (by omega) (fun a ha => hs a (by simp [ha])) heq hc1 with ⟨idx, hidx, hsidx, hcidx⟩
        exact ⟨idx + 1, by omega, by simpa using hsidx, by omega⟩

theorem firstZero_append_of_lt {b c : List Nat} (hlt : firstZero b < b.length) :
    firstZero (b ++ c) = firstZero b := by
  apply firstZero_eq_of_spec
  · intro q hq
    change ((b ++ c)[q]?).getD 0 ≠ 0
    rw [List.getElem?_append_left (by omega)]
    exact getD_lt_firstZero b hq
  · simp; omega
  · change ((b ++ c)[firstZero b]?).getD 0 = 0
    rw [List.getElem?_append_left hlt]
    exact getD_firstZero b hlt

theorem backStep_append_const {n r pref v : Nat} {b : List Nat}
    (hb : ValidBoard n r b) (hr : r < n) (hpref : pref < n) :
    Spec.backStep (b ++ [v]) (r + 1) pref = Spec.backStep b (r + 1) pref ++ [v] := by
  have hblen : b.length = n := hb.1
  have hfz : firstZero b < n := firstZero_lt_of_valid hb hr
  have hgetb := getD_eq_getElem?_some b pref (by omega)
  have hgetbc : (b ++ [v])[pref]? = some (b.getD pref 0) := by
    rw [List.getElem?_append_left (by omega)]; exact hgetb
  cases hval : b.getD pref 0 with
  | zero =>
      rw [hval] at hgetb hgetbc
      rw [backStep_zero hgetb, backStep_zero hgetbc, List.set_append_left _ _ (by omega)]
  | succ old' =>
      rw [hval] at hgetb hgetbc
      rw [backStep_succ hgetb, backStep_succ hgetbc]
      rw [List.set_append_left _ _ (by omega)]
      have hfz1 : firstZero (b.set pref (r + 1)) = firstZero b :=
        firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)
      have hfz2 : firstZero (b.set pref (r + 1) ++ [v]) = firstZero (b.set pref (r + 1)) :=
        firstZero_append_of_lt (by simp [hfz1, hblen]; exact hfz)
      rw [hfz2, List.set_append_left _ _ (by simp [hfz1, hblen]; exact hfz)]

theorem backRunAux_append_zero {n r : Nat} {b u : List Nat}
    (hb : ValidBoard n r b) (hlen : r + u.length ≤ n) (hu : ∀ a ∈ u, a < n) :
    Spec.backRunAux (b ++ [0]) (r + 1) u = Spec.backRunAux b (r + 1) u ++ [0] := by
  induction u generalizing r b with
  | nil => rfl
  | cons a as ih =>
      simp only [Spec.backRunAux, List.length_cons] at hlen ⊢
      have ha : a < n := hu a (by simp)
      rw [backStep_append_const hb (by omega) ha]
      exact ih (validBoard_backStep hb (by omega) ha) (by omega) (fun x hx => hu x (by simp [hx]))

theorem firstZero_full_valid {n : Nat} {b : List Nat} (hb : ValidBoard n n b) :
    firstZero b = n := by
  have hle : firstZero b ≤ n := by rw [← hb.1]; exact firstZero_le_length b
  by_cases hlt : firstZero b < n
  · exfalso
    have hz := getD_firstZero b (by rw [hb.1]; exact hlt)
    have hcount : ∀ m, m ≤ n →
        ((List.range n).filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ m))).length ≥ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          rcases hb.2.2 (m + 1) (by omega) hm with ⟨p, hp, hbp, _⟩
          have hsub : ∀ xs : List Nat,
              (xs.filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ m + 1))).length =
              (xs.filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ m))).length +
              (xs.filter (fun i => decide (b.getD i 0 = m + 1))).length := by
            intro xs
            induction xs with
            | nil => simp
            | cons a as ihas =>
                simp only [List.filter_cons]
                by_cases h1 : 1 ≤ b.getD a 0 ∧ b.getD a 0 ≤ m
                · have h2 : 1 ≤ b.getD a 0 ∧ b.getD a 0 ≤ m + 1 := by omega
                  have h3 : ¬ (b.getD a 0 = m + 1) := by omega
                  rw [decide_eq_true h2, decide_eq_true h1, decide_eq_false h3]
                  simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
                · by_cases h3 : b.getD a 0 = m + 1
                  · have h2 : 1 ≤ b.getD a 0 ∧ b.getD a 0 ≤ m + 1 := by omega
                    rw [decide_eq_true h2, decide_eq_false h1, decide_eq_true h3]
                    simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
                  · have h2 : ¬ (1 ≤ b.getD a 0 ∧ b.getD a 0 ≤ m + 1) := by omega
                    rw [decide_eq_false h2, decide_eq_false h1, decide_eq_false h3]
                    simp only [Bool.false_eq_true, ↓reduceIte]; exact ihas
          have hmem : p ∈ (List.range n).filter (fun i => decide (b.getD i 0 = m + 1)) := by
            rw [List.mem_filter]
            exact ⟨by simpa using hp, decide_eq_true hbp⟩
          have hpos : 0 < ((List.range n).filter (fun i => decide (b.getD i 0 = m + 1))).length := by
            cases hf : (List.range n).filter (fun i => decide (b.getD i 0 = m + 1)) with
            | nil => rw [hf] at hmem; simp at hmem
            | cons _ _ => simp
          have ih' := ih (by omega)
          rw [hsub (List.range n)]
          omega
    have hge := hcount n (Nat.le_refl n)
    have hlt_len : ((List.range n).filter (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ n))).length < n := by
      have hmem : firstZero b ∈ List.range n := by simpa using hlt
      rcases List.append_of_mem hmem with ⟨xs1, xs2, heq⟩
      have hlen_eq : (List.range n).length = xs1.length + 1 + xs2.length := by
        rw [heq]; simp; omega
      rw [List.length_range] at hlen_eq
      rw [heq, List.filter_append, List.filter_cons]
      have hf : decide (1 ≤ b.getD (firstZero b) 0 ∧ b.getD (firstZero b) 0 ≤ n) = false := by
        apply decide_eq_false; omega
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_append]
      have h1 := List.length_filter_le (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ n)) xs1
      have h2 := List.length_filter_le (fun i => decide (1 ≤ b.getD i 0 ∧ b.getD i 0 ≤ n)) xs2
      omega
    omega
  · omega

theorem backStep_full_append_zero {n k : Nat} {b0 : List Nat}
    (hb0 : ValidBoard n n b0) (hkn : k < n) :
    Spec.backStep (b0 ++ [0]) (n + 1) k = (b0.set k (n + 1)) ++ [b0.getD k 0] := by
  have hblen : b0.length = n := hb0.1
  have hfz0 : firstZero b0 = n := firstZero_full_valid hb0
  have hbk_ne : b0.getD k 0 ≠ 0 := getD_lt_firstZero b0 (by omega)
  cases hval : b0.getD k 0 with
  | zero => exact False.elim (hbk_ne hval)
  | succ old' =>
      have hget : (b0 ++ [0])[k]? = some (old' + 1) := by
        rw [List.getElem?_append_left (by omega), getD_eq_getElem?_some b0 k (by omega), hval]
      rw [backStep_succ hget, List.set_append_left _ _ (by omega)]
      have hfz1 : firstZero (b0.set k (n + 1) ++ [0]) = n := by
        apply firstZero_eq_of_spec
        · intro q hq
          change ((b0.set k (n + 1) ++ [0])[q]?).getD 0 ≠ 0
          rw [List.getElem?_append_left (by simp [hblen]; exact hq)]
          change (b0.set k (n + 1)).getD q 0 ≠ 0
          by_cases hqk : q = k
          · subst q; rw [getD_set_eq _ _ _ (by omega)]; omega
          · rw [getD_set_ne _ _ _ _ hqk]; exact getD_lt_firstZero b0 (by omega)
        · simp [hblen]
        · change ((b0.set k (n + 1) ++ [0])[n]?).getD 0 = 0
          rw [List.getElem?_append_right (by simp [hblen])]
          simp [hblen]
      rw [hfz1, List.set_append_right _ _ (by simp [hblen])]
      simp [hblen]

theorem case1_count (k n : Nat) (hkn : k + 1 < n) :
    ((Spec.allWords (n + 1) (n + 1)).filter (fun w =>
      (!decide (w.getD k 0 = n)) && (Spec.backOutcome (n + 1) w == Spec.targetPerm (n + 1) k))).length =
    Spec.outcomeCount n (Spec.targetPerm n (k + 1)) := by
  unfold Spec.outcomeCount
  have htp_step :
      (Spec.targetPerm n (k + 1)).set k (n + 1) ++ [(Spec.targetPerm n (k + 1)).getD k 0] =
      Spec.targetPerm (n + 1) k := by
    apply list_ext_getD _ _ (by
      simp [length_targetPerm n (k + 1) (by omega), length_targetPerm (n + 1) k (by omega)])
    intro i hi
    simp only [List.length_append, List.length_set, length_targetPerm n (k + 1) (by omega),
      List.length_singleton] at hi
    rw [getD_targetPerm (n + 1) k i (by omega) hi]
    by_cases hin : i < n
    · change (((Spec.targetPerm n (k + 1)).set k (n + 1) ++ [(Spec.targetPerm n (k + 1)).getD k 0])[i]?).getD 0 = _
      rw [List.getElem?_append_left (by simp [length_targetPerm n (k + 1) (by omega)]; exact hin)]
      change ((Spec.targetPerm n (k + 1)).set k (n + 1)).getD i 0 = _
      by_cases hik : i = k
      · subst i
        rw [getD_set_eq _ _ _ (by rw [length_targetPerm n (k + 1) (by omega)]; omega)]
        simp
      · rw [getD_set_ne _ _ _ _ hik, getD_targetPerm n (k + 1) i (by omega) hin]
        by_cases hlt : i < k
        · have hlt2 : i < k + 1 := by omega
          simp only [hlt, hlt2, ↓reduceIte]
        · have hnot2 : ¬ (i < k + 1) := by omega
          simp only [hlt, hnot2, ↓reduceIte]; omega
    · have hieq : i = n := by omega
      subst i
      change (((Spec.targetPerm n (k + 1)).set k (n + 1) ++ [(Spec.targetPerm n (k + 1)).getD k 0])[n]?).getD 0 = _
      rw [List.getElem?_append_right (by simp [length_targetPerm n (k + 1) (by omega)])]
      simp only [List.length_set, length_targetPerm n (k + 1) (by omega), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      rw [getD_targetPerm n (k + 1) k (by omega) (by omega)]
      have hlt1 : k < k + 1 := Nat.lt_succ_self k
      have hnot2 : ¬ (n < k) := by omega
      simp only [hlt1, hnot2, ↓reduceIte]; omega
  apply nodup_filter_card_eq
    (Spec.allWords (n + 1) (n + 1)) (Spec.allWords n n)
    (fun w => (!decide (w.getD k 0 = n)) && (Spec.backOutcome (n + 1) w == Spec.targetPerm (n + 1) k))
    (fun u => Spec.backOutcome n u == Spec.targetPerm n (k + 1))
    (fun w => w.take n) (fun u => u ++ [k])
    (nodup_allWords (n + 1) (n + 1)) (nodup_allWords n n)
  · intro w hw hp
    rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hp
    rcases hp with ⟨hwk_ne, hout⟩
    let u := w.take n
    let last := w.getD n 0
    have hulen : u.length = n := by simp [u, hwlen]
    have hsplit : w = u ++ [last] := by
      apply list_ext_getD _ _ (by simp [u, hwlen])
      intro i hi
      rw [hwlen] at hi
      by_cases hin : i < n
      · change w.getD i 0 = ((w.take n ++ [last])[i]?).getD 0
        rw [List.getElem?_append_left (by simp [hwlen]; exact hin)]
        simp [List.getD, List.getElem?_take_of_lt hin]
      · have hieq : i = n := by omega
        subst i
        change w.getD n 0 = ((w.take n ++ [last])[n]?).getD 0
        rw [List.getElem?_append_right (by simp [hwlen])]
        simp [hwlen, last]
    have huin : ∀ a ∈ u, a < n + 1 := fun a ha => hwin a (by rw [hsplit]; simp [ha])
    have hlast_lt : last < n + 1 := hwin last (by rw [hsplit]; simp)
    have h_uk : u.getD k 0 = w.getD k 0 := by
      change (w.take n).getD k 0 = w.getD k 0
      simp [List.getD, List.getElem?_take_of_lt (by omega : k < n)]
    let b := Spec.backRunAux (List.replicate (n + 1) 0) 1 u
    have hvb : ValidBoard (n + 1) n b := by
      have h1 := validBoard_backRunAux (validBoard_replicate_zero (n + 1)) u huin (by omega)
      simpa [hulen] using h1
    have hstep_eq : Spec.backStep b (n + 1) last = Spec.targetPerm (n + 1) k := by
      unfold Spec.backOutcome at hout
      rw [hsplit, backRunAux_append, hulen, Nat.add_comm 1 n] at hout
      simpa [Spec.backRunAux, b] using hout
    have htp_v := validBoard_targetPerm (n + 1) k (by omega)
    have htp_k : (Spec.targetPerm (n + 1) k).getD k 0 = n + 1 := by
      rw [getD_targetPerm (n + 1) k k (by omega) (by omega)]; simp
    have hlast_eq : last = k :=
      ((backStep_eq_iff hvb htp_v (Nat.lt_succ_self n) hlast_lt (by omega) htp_k).mp hstep_eq).1
    have hbn_zero : b.getD n 0 = 0 := by
      by_cases h0 : b.getD n 0 = 0
      · exact h0
      · exfalso
        have hfz_lt : firstZero b < n := by
          have h1 := firstZero_le_r hvb
          by_cases heq : firstZero b = n
          · have hz := getD_firstZero b (by rw [hvb.1]; omega)
            rw [heq] at hz; exact False.elim (h0 hz)
          · omega
        have hbn_unch : (Spec.backStep b (n + 1) last).getD n 0 = b.getD n 0 := by
          rw [hlast_eq]
          have hget := getD_eq_getElem?_some b k (by rw [hvb.1]; omega)
          cases hvk : b.getD k 0 with
          | zero =>
              rw [hvk] at hget
              rw [backStep_zero hget, getD_set_ne _ _ _ _ (by omega)]
          | succ old' =>
              rw [hvk] at hget
              rw [backStep_succ hget]
              have hfz1 : firstZero (b.set k (n + 1)) = firstZero b :=
                firstZero_set_nonzero b k (n + 1) (by rw [hvb.1]; omega) (by rw [hvk]; omega) (by omega)
              rw [hfz1, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
        rw [hstep_eq, getD_targetPerm (n + 1) k n (by omega) (by omega)] at hbn_unch
        have hnot : ¬ (n < k) := by omega
        simp only [hnot, ↓reduceIte] at hbn_unch
        have hbn_eq : b.getD n 0 = k + 1 := by omega
        have hrep_n : (List.replicate (n + 1) 0).getD n 0 = 0 := by simp [List.getD]
        rcases backRunAux_getD_last_eq (validBoard_replicate_zero (n + 1)) (by omega) huin hbn_eq (by omega) with
          ⟨idx, hidx, huidx, hce⟩
        have hidx_eq : idx = k := by omega
        subst idx
        rw [h_uk] at huidx
        exact hwk_ne huidx
    have hu_lt_n : ∀ a ∈ u, a < n := by
      intro a ha
      have ha1 := huin a ha
      by_cases han : a = n
      · subst a
        have hgt := backRunAux_mem_pref_gt ha (b := List.replicate (n + 1) 0) (r := 0) (by simp)
        change 0 < b.getD n 0 at hgt
        omega
      · omega
    have hb_eq : b = Spec.backOutcome n u ++ [0] := by
      unfold Spec.backOutcome
      change Spec.backRunAux (List.replicate (n + 1) 0) 1 u = _
      rw [replicate_succ_append]
      exact backRunAux_append_zero (validBoard_replicate_zero n) (by omega) hu_lt_n
    let b0 := Spec.backOutcome n u
    have hvb0 : ValidBoard n n b0 := by
      have h1 := validBoard_backRunAux (validBoard_replicate_zero n) u hu_lt_n (by omega)
      simpa [hulen, b0, Spec.backOutcome] using h1
    rw [hb_eq, hlast_eq, backStep_full_append_zero hvb0 (by omega)] at hstep_eq
    have hb0_eq : b0 = Spec.targetPerm n (k + 1) := by
      apply list_ext_getD _ _ (by rw [hvb0.1, length_targetPerm n (k + 1) (by omega)])
      intro i hi
      rw [hvb0.1] at hi
      rw [getD_targetPerm n (k + 1) i (by omega) hi]
      by_cases hik : i = k
      · subst i
        have hlt1 : k < k + 1 := Nat.lt_succ_self k
        simp only [hlt1, ↓reduceIte]
        have hn_eq : (b0.set k (n + 1) ++ [b0.getD k 0]).getD n 0 = (Spec.targetPerm (n + 1) k).getD n 0 := by
          rw [hstep_eq]
        have hlhs : (b0.set k (n + 1) ++ [b0.getD k 0]).getD n 0 = b0.getD k 0 := by
          change ((b0.set k (n + 1) ++ [b0.getD k 0])[n]?).getD 0 = b0.getD k 0
          rw [List.getElem?_append_right (by simp [hvb0.1])]
          simp [hvb0.1]
        rw [hlhs, getD_targetPerm (n + 1) k n (by omega) (by omega)] at hn_eq
        have hnot : ¬ (n < k) := by omega
        simp only [hnot, ↓reduceIte] at hn_eq
        omega
      · have hi_eq : (b0.set k (n + 1) ++ [b0.getD k 0]).getD i 0 = (Spec.targetPerm (n + 1) k).getD i 0 := by
          rw [hstep_eq]
        have hlhs : (b0.set k (n + 1) ++ [b0.getD k 0]).getD i 0 = b0.getD i 0 := by
          change ((b0.set k (n + 1) ++ [b0.getD k 0])[i]?).getD 0 = b0.getD i 0
          rw [List.getElem?_append_left (by simp [hvb0.1]; exact hi)]
          exact getD_set_ne b0 k i (n + 1) hik
        rw [hlhs, getD_targetPerm (n + 1) k i (by omega) (by omega)] at hi_eq
        by_cases hlt : i < k
        · have hlt2 : i < k + 1 := by omega
          simp only [hlt, hlt2, ↓reduceIte] at hi_eq ⊢; exact hi_eq
        · have hnot2 : ¬ (i < k + 1) := by omega
          simp only [hlt, hnot2, ↓reduceIte] at hi_eq ⊢; omega
    refine ⟨mem_allWords.mpr ⟨hulen, hu_lt_n⟩, beq_iff_eq.mpr hb0_eq, ?_⟩
    rw [← hlast_eq]; exact hsplit.symm
  · intro u hu hbeq
    rcases mem_allWords.mp hu with ⟨hulen, huin⟩
    have hout : Spec.backOutcome n u = Spec.targetPerm n (k + 1) := eq_of_beq hbeq
    refine ⟨mem_allWords.mpr ⟨by simp [hulen], ?_⟩, ?_, ?_⟩
    · intro a ha
      simp at ha
      rcases ha with h1 | rfl
      · have := huin a h1; omega
      · omega
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
      constructor
      · have hget : (u ++ [k]).getD k 0 = u.getD k 0 := by
          change ((u ++ [k])[k]?).getD 0 = u.getD k 0
          rw [List.getElem?_append_left (by omega)]
          rfl
        rw [hget]
        have hmem : u.getD k 0 ∈ u := by
          have hs := getD_eq_getElem?_some u k (by omega)
          exact List.mem_of_getElem? hs
        have := huin _ hmem
        omega
      · unfold Spec.backOutcome
        rw [backRunAux_append, hulen, Nat.add_comm 1 n, replicate_succ_append,
            backRunAux_append_zero (validBoard_replicate_zero n) (by omega) huin]
        change Spec.backStep (Spec.backOutcome n u ++ [0]) (n + 1) k = Spec.targetPerm (n + 1) k
        rw [hout, backStep_full_append_zero (validBoard_targetPerm n (k + 1) (by omega)) (by omega)]
        exact htp_step
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-! ### Helper lemmas for Case 2 (`w[k] = n`) -/

/-- Shift car labels strictly above `k` up by `1`. -/
def shiftAbove (k x : Nat) : Nat :=
  if x ≤ k then x else x + 1

theorem shiftAbove_inj (k x y : Nat) (h : shiftAbove k x = shiftAbove k y) : x = y := by
  unfold shiftAbove at h
  by_cases hx : x ≤ k <;> by_cases hy : y ≤ k <;> simp [hx, hy] at h <;> omega

theorem shiftAbove_eq_zero_iff (k x : Nat) : shiftAbove k x = 0 ↔ x = 0 := by
  unfold shiftAbove
  by_cases hx : x ≤ k
  · simp [hx]
  · simp [hx]; omega

theorem firstZero_map_shiftAbove (k : Nat) (b : List Nat) :
    firstZero (b.map (shiftAbove k)) = firstZero b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      by_cases hx : x = 0
      · subst x
        have h0 : shiftAbove k 0 = 0 := (shiftAbove_eq_zero_iff k 0).mpr rfl
        rw [h0, firstZero_cons_zero, firstZero_cons_zero]
      · have hne : shiftAbove k x ≠ 0 := fun h => hx ((shiftAbove_eq_zero_iff k x).mp h)
        rw [firstZero_cons_ne_zero hx, firstZero_cons_ne_zero hne, ih]

theorem backStep_shiftAbove_append {n k r pref : Nat} {b : List Nat}
    (hb : ValidBoard n r b) (hkr : k ≤ r) (hr : r < n) (hpref : pref < n) :
    Spec.backStep (b.map (shiftAbove k) ++ [k + 1]) (r + 2) pref =
      (Spec.backStep b (r + 1) pref).map (shiftAbove k) ++ [k + 1] := by
  have hblen : b.length = n := hb.1
  have hfz : firstZero b < n := firstZero_lt_of_valid hb hr
  have hgetb := getD_eq_getElem?_some b pref (by omega)
  have hgetm : (b.map (shiftAbove k) ++ [k + 1])[pref]? = some (shiftAbove k (b.getD pref 0)) := by
    rw [List.getElem?_append_left (by simp [hblen]; exact hpref), List.getElem?_map, hgetb]
    rfl
  have hcar : shiftAbove k (r + 1) = r + 2 := by
    unfold shiftAbove
    have hnot : ¬ (r + 1 ≤ k) := by omega
    simp [hnot]
  cases hval : b.getD pref 0 with
  | zero =>
      rw [hval] at hgetb hgetm
      have h0 : shiftAbove k 0 = 0 := (shiftAbove_eq_zero_iff k 0).mpr rfl
      rw [h0] at hgetm
      rw [backStep_zero hgetb, backStep_zero hgetm, List.set_append_left _ _ (by simp [hblen]; exact hpref)]
      congr 1
      apply list_ext_getD _ _ (by simp)
      intro i hi
      simp [hblen] at hi
      by_cases hip : i = pref
      · subst i
        rw [getD_set_eq _ _ _ (by simp [hblen]; exact hpref)]
        change r + 2 = (((b.set pref (r + 1)).map (shiftAbove k))[pref]?).getD 0
        rw [List.getElem?_map, getD_eq_getElem?_some _ pref (by simp [hblen]; exact hpref),
            getD_set_eq _ _ _ (by omega)]
        simpa using hcar.symm
      · rw [getD_set_ne _ _ _ _ hip]
        change ((b.map (shiftAbove k))[i]?).getD 0 = (((b.set pref (r + 1)).map (shiftAbove k))[i]?).getD 0
        rw [List.getElem?_map, List.getElem?_map,
            getD_eq_getElem?_some b i (by omega),
            getD_eq_getElem?_some (b.set pref (r + 1)) i (by simp [hblen]; exact hi),
            getD_set_ne _ _ _ _ hip]
  | succ old' =>
      rw [hval] at hgetb hgetm
      cases hsh : shiftAbove k (old' + 1) with
      | zero =>
          have := (shiftAbove_eq_zero_iff k (old' + 1)).mp hsh
          omega
      | succ old2' =>
          rw [hsh] at hgetm
          rw [backStep_succ hgetb, backStep_succ hgetm]
          rw [List.set_append_left _ _ (by simp [hblen]; exact hpref)]
          have hset_eq : (b.map (shiftAbove k)).set pref (r + 2) = (b.set pref (r + 1)).map (shiftAbove k) := by
            apply list_ext_getD _ _ (by simp)
            intro i hi
            simp [hblen] at hi
            by_cases hip : i = pref
            · subst i
              rw [getD_set_eq _ _ _ (by simp [hblen]; exact hpref)]
              change r + 2 = (((b.set pref (r + 1)).map (shiftAbove k))[pref]?).getD 0
              rw [List.getElem?_map, getD_eq_getElem?_some _ pref (by simp [hblen]; exact hpref),
                  getD_set_eq _ _ _ (by omega)]
              simpa using hcar.symm
            · rw [getD_set_ne _ _ _ _ hip]
              change ((b.map (shiftAbove k))[i]?).getD 0 = (((b.set pref (r + 1)).map (shiftAbove k))[i]?).getD 0
              rw [List.getElem?_map, List.getElem?_map,
                  getD_eq_getElem?_some b i (by omega),
                  getD_eq_getElem?_some (b.set pref (r + 1)) i (by simp [hblen]; exact hi),
                  getD_set_ne _ _ _ _ hip]
          rw [hset_eq]
          have hfz1 : firstZero (b.set pref (r + 1)) = firstZero b :=
            firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)
          have hfz_m : firstZero ((b.set pref (r + 1)).map (shiftAbove k)) = firstZero b := by
            rw [firstZero_map_shiftAbove, hfz1]
          have hfz2 : firstZero ((b.set pref (r + 1)).map (shiftAbove k) ++ [k + 1]) = firstZero b := by
            rw [firstZero_append_of_lt (by rw [hfz_m, List.length_map, List.length_set, hblen]; exact hfz), hfz_m]
          rw [hfz1, hfz2, List.set_append_left _ _ (by simp [hblen]; exact hfz)]
          congr 1
          apply list_ext_getD _ _ (by simp)
          intro i hi
          simp [hblen] at hi
          by_cases hifz : i = firstZero b
          · subst i
            rw [getD_set_eq _ _ _ (by simp [hblen]; exact hfz)]
            change old2' + 1 = ((((b.set pref (r + 1)).set (firstZero b) (old' + 1)).map (shiftAbove k))[firstZero b]?).getD 0
            rw [List.getElem?_map, getD_eq_getElem?_some _ (firstZero b) (by simp [hblen]; exact hfz),
                getD_set_eq _ _ _ (by simp [hblen]; exact hfz)]
            simpa using hsh.symm
          · rw [getD_set_ne _ _ _ _ hifz]
            change (((b.set pref (r + 1)).map (shiftAbove k))[i]?).getD 0 =
              ((((b.set pref (r + 1)).set (firstZero b) (old' + 1)).map (shiftAbove k))[i]?).getD 0
            rw [List.getElem?_map, List.getElem?_map,
                getD_eq_getElem?_some _ i (by simp [hblen]; exact hi),
                getD_eq_getElem?_some _ i (by simp [hblen]; exact hi),
                getD_set_ne _ _ _ _ hifz]

theorem backRunAux_shiftAbove_append {n k r : Nat} {b s : List Nat}
    (hb : ValidBoard n r b) (hkr : k ≤ r) (hlen : r + s.length ≤ n) (hs : ∀ a ∈ s, a < n) :
    Spec.backRunAux (b.map (shiftAbove k) ++ [k + 1]) (r + 2) s =
      (Spec.backRunAux b (r + 1) s).map (shiftAbove k) ++ [k + 1] := by
  induction s generalizing r b with
  | nil => rfl
  | cons a as ih =>
      simp only [Spec.backRunAux, List.length_cons] at hlen ⊢
      have ha : a < n := hs a (by simp)
      rw [backStep_shiftAbove_append hb hkr (by omega) ha]
      exact ih (validBoard_backStep hb (by omega) ha) (by omega) (by omega) (fun x hx => hs x (by simp [hx]))

theorem map_shiftAbove_id {n k : Nat} {B0 : List Nat} (hB0 : ValidBoard n k B0) :
    B0.map (shiftAbove k) = B0 := by
  apply list_ext_getD _ _ (by simp)
  intro i hi
  simp only [List.length_map, hB0.1] at hi
  change ((B0.map (shiftAbove k))[i]?).getD 0 = B0.getD i 0
  rw [List.getElem?_map, getD_eq_getElem?_some B0 i (by rw [hB0.1]; exact hi)]
  have hle := hB0.2.1 i hi
  simp only [Option.map_some, Option.getD_some, shiftAbove, hle, ↓reduceIte]

theorem map_shiftAbove_targetPerm (n k : Nat) (hkn : k ≤ n) :
    (Spec.targetPerm n k).map (shiftAbove k) ++ [k + 1] = Spec.targetPerm (n + 1) k := by
  apply list_ext_getD _ _ (by
    simp [length_targetPerm n k hkn, length_targetPerm (n + 1) k (by omega)])
  intro i hi
  simp only [List.length_append, List.length_map, length_targetPerm n k hkn, List.length_singleton] at hi
  rw [getD_targetPerm (n + 1) k i (by omega) hi]
  by_cases hin : i < n
  · change (((Spec.targetPerm n k).map (shiftAbove k) ++ [k + 1])[i]?).getD 0 = _
    rw [List.getElem?_append_left (by simp [length_targetPerm n k hkn]; exact hin),
        List.getElem?_map,
        getD_eq_getElem?_some (Spec.targetPerm n k) i (by rw [length_targetPerm n k hkn]; exact hin)]
    simp only [Option.map_some, Option.getD_some]
    rw [getD_targetPerm n k i hkn hin]
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte, shiftAbove]
      have hle : i + 1 ≤ k := by omega
      simp [hle]
    · simp only [hik, ↓reduceIte, shiftAbove]
      have hnot : ¬ (n - (i - k) ≤ k) := by omega
      simp only [hnot, ↓reduceIte]; omega
  · have hieq : i = n := by omega
    subst i
    change (((Spec.targetPerm n k).map (shiftAbove k) ++ [k + 1])[n]?).getD 0 = _
    rw [List.getElem?_append_right (by simp [length_targetPerm n k hkn])]
    simp only [List.length_map, length_targetPerm n k hkn, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    have hnot : ¬ (n < k) := by omega
    simp only [hnot, ↓reduceIte]; omega

theorem validBoard_take_of_last {n k : Nat} {B1 : List Nat}
    (hB1 : ValidBoard (n + 1) (k + 1) B1) (hlast : B1.getD n 0 = k + 1) :
    ValidBoard n k (B1.take n) ∧ B1 = B1.take n ++ [k + 1] := by
  have hB1len : B1.length = n + 1 := hB1.1
  have hget_take : ∀ i, i < n → (B1.take n).getD i 0 = B1.getD i 0 := by
    intro i hi
    simp [List.getD, List.getElem?_take_of_lt hi]
  have hsplit : B1 = B1.take n ++ [k + 1] := by
    apply list_ext_getD _ _ (by simp [hB1len])
    intro i hi
    rw [hB1len] at hi
    by_cases hin : i < n
    · change B1.getD i 0 = ((B1.take n ++ [k + 1])[i]?).getD 0
      rw [List.getElem?_append_left (by simp [hB1len]; exact hin)]
      exact (hget_take i hin).symm
    · have hieq : i = n := by omega
      subst i
      change B1.getD n 0 = ((B1.take n ++ [k + 1])[n]?).getD 0
      rw [hlast, List.getElem?_append_right (by simp [hB1len])]
      simp [hB1len]
  refine ⟨⟨by simp [hB1len], ?_, ?_⟩, hsplit⟩
  · intro i hi
    rw [hget_take i hi]
    have hle := hB1.2.1 i (by omega)
    have hne : B1.getD i 0 ≠ k + 1 := by
      intro heq
      rcases hB1.2.2 (k + 1) (by omega) (Nat.le_refl _) with ⟨_, _, _, huniq⟩
      have := (huniq i (by omega) heq).trans (huniq n (by omega) hlast).symm
      omega
    omega
  · intro c hc1 hck
    rcases hB1.2.2 c hc1 (by omega) with ⟨p, hp, hBp, huniq⟩
    have hplt : p < n := by
      by_cases hpn : p = n
      · subst p; rw [hlast] at hBp; omega
      · omega
    refine ⟨p, hplt, by rw [hget_take p hplt]; exact hBp, ?_⟩
    intro q hq hbq
    rw [hget_take q hq] at hbq
    exact huniq q (by omega) hbq

theorem validBoard_append_last {n k : Nat} {B0 : List Nat}
    (hB0 : ValidBoard n k B0) :
    ValidBoard (n + 1) (k + 1) (B0 ++ [k + 1]) := by
  have hB0len : B0.length = n := hB0.1
  have hget_lt : ∀ i, i < n → (B0 ++ [k + 1]).getD i 0 = B0.getD i 0 := by
    intro i hi
    change ((B0 ++ [k + 1])[i]?).getD 0 = B0.getD i 0
    rw [List.getElem?_append_left (by omega)]
    rfl
  have hget_n : (B0 ++ [k + 1]).getD n 0 = k + 1 := by
    change ((B0 ++ [k + 1])[n]?).getD 0 = k + 1
    rw [List.getElem?_append_right (by omega)]
    simp [hB0len]
  refine ⟨by simp [hB0len], ?_, ?_⟩
  · intro i hi
    by_cases hin : i < n
    · rw [hget_lt i hin]; have := hB0.2.1 i hin; omega
    · have hieq : i = n := by omega
      subst i; rw [hget_n]; omega
  · intro c hc1 hck
    by_cases hceq : c = k + 1
    · subst c
      refine ⟨n, by omega, hget_n, ?_⟩
      intro q hq hbq
      by_cases hqn : q < n
      · rw [hget_lt q hqn] at hbq; have := hB0.2.1 q hqn; omega
      · omega
    · rcases hB0.2.2 c hc1 (by omega) with ⟨p, hp, hBp, huniq⟩
      refine ⟨p, by omega, by rw [hget_lt p hp]; exact hBp, ?_⟩
      intro q hq hbq
      by_cases hqn : q < n
      · rw [hget_lt q hqn] at hbq; exact huniq q hqn hbq
      · have hqeq : q = n := by omega
        subst q; rw [hget_n] at hbq; omega

theorem partialCount_append_last {n k : Nat} {B0 : List Nat}
    (hB0 : ValidBoard n k B0) (hkn : k < n) :
    ((Spec.allWords (n + 1) k).filter (fun u =>
      Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n]) == B0 ++ [k + 1])).length =
    partialCount (n + 1) (k + 1) (B0 ++ [k + 1]) := by
  have hB1 := validBoard_append_last hB0
  have hB1n : (B0 ++ [k + 1]).getD n 0 = k + 1 := by
    change ((B0 ++ [k + 1])[n]?).getD 0 = k + 1
    rw [List.getElem?_append_right (by rw [hB0.1]; exact Nat.le_refl n)]
    simp [hB0.1]
  unfold partialCount
  apply nodup_filter_card_eq
    (Spec.allWords (n + 1) k) (Spec.allWords (n + 1) (k + 1))
    (fun u => Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n]) == B0 ++ [k + 1])
    (fun w => Spec.backRunAux (List.replicate (n + 1) 0) 1 w == B0 ++ [k + 1])
    (fun u => u ++ [n]) (fun w => w.take k)
    (nodup_allWords (n + 1) k) (nodup_allWords (n + 1) (k + 1))
  · intro u hu hbeq
    rcases mem_allWords.mp hu with ⟨hulen, huin⟩
    refine ⟨mem_allWords.mpr ⟨by simp [hulen], ?_⟩, hbeq, ?_⟩
    · intro a ha
      simp at ha
      rcases ha with h1 | rfl
      · exact huin a h1
      · omega
    · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · intro w hw hbeq
    rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
    have hrun : Spec.backRunAux (List.replicate (n + 1) 0) 1 w = B0 ++ [k + 1] := eq_of_beq hbeq
    let u := w.take k
    let last := w.getD k 0
    have hulen : u.length = k := by simp [u, hwlen]
    have hsplit : w = u ++ [last] := by
      apply list_ext_getD _ _ (by simp [u, hwlen])
      intro i hi
      rw [hwlen] at hi
      by_cases hik : i < k
      · change w.getD i 0 = ((w.take k ++ [last])[i]?).getD 0
        rw [List.getElem?_append_left (by simp [hwlen]; exact hik)]
        simp [List.getD, List.getElem?_take_of_lt hik]
      · have hieq : i = k := by omega
        subst i
        change w.getD k 0 = ((w.take k ++ [last])[k]?).getD 0
        rw [List.getElem?_append_right (by simp [hwlen])]
        simp [hwlen, last]
    have huin : ∀ a ∈ u, a < n + 1 := fun a ha => hwin a (by rw [hsplit]; simp [ha])
    have hlast_lt : last < n + 1 := hwin last (by rw [hsplit]; simp)
    have hvu : ValidBoard (n + 1) k (Spec.backRunAux (List.replicate (n + 1) 0) 1 u) := by
      have h1 := validBoard_backRunAux (validBoard_replicate_zero (n + 1)) u huin (by omega)
      simpa [hulen] using h1
    have hstep : Spec.backStep (Spec.backRunAux (List.replicate (n + 1) 0) 1 u) (k + 1) last = B0 ++ [k + 1] := by
      rw [hsplit, backRunAux_append, hulen, Nat.add_comm 1 k] at hrun
      simpa [Spec.backRunAux] using hrun
    have hlast_eq : last = n :=
      ((backStep_eq_iff hvu hB1 (by omega) hlast_lt (by omega) hB1n).mp hstep).1
    rw [hlast_eq] at hsplit
    refine ⟨mem_allWords.mpr ⟨hulen, huin⟩, ?_, hsplit.symm⟩
    rw [← hsplit]; exact hbeq

theorem case2_count (k n : Nat) (hkn : k + 1 < n) :
    ((Spec.allWords (n + 1) (n + 1)).filter (fun w =>
      decide (w.getD k 0 = n) && (Spec.backOutcome (n + 1) w == Spec.targetPerm (n + 1) k))).length =
    sumUp (fun j => catalan j * Spec.outcomeCount (n - j) (Spec.targetPerm (n - j) (k - j))) (k + 1) := by
  have hlen_split : (k + 1) + (n - k) = n + 1 := by omega
  -- Step 1: Split w = (u ++ [n]) ++ s
  have hstep1 :
      ((Spec.allWords (n + 1) (n + 1)).filter (fun w =>
        decide (w.getD k 0 = n) && (Spec.backOutcome (n + 1) w == Spec.targetPerm (n + 1) k))).length =
      ((Spec.allWords (n + 1) k).map (fun u =>
        extCount n k ((Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n])).take n) (Spec.targetPerm n k))).sum := by
    have hsplit_w : Spec.allWords (n + 1) (n + 1) = Spec.allWords (n + 1) ((k + 1) + (n - k)) := by
      rw [hlen_split]
    rw [hsplit_w, allWords_split_filter (n + 1) (k + 1) (n - k), allWords_split_sum (n + 1) k 1]
    apply sum_map_congr
    intro u hu
    rcases mem_allWords.mp hu with ⟨hulen, huin⟩
    have h1sum :
        ((Spec.allWords (n + 1) 1).map (fun v =>
          ((Spec.allWords (n + 1) (n - k)).filter (fun s =>
            decide (((u ++ v) ++ s).getD k 0 = n) &&
            (Spec.backOutcome (n + 1) ((u ++ v) ++ s) == Spec.targetPerm (n + 1) k))).length)).sum =
        ((List.range (n + 1)).map (fun a =>
          ((Spec.allWords (n + 1) (n - k)).filter (fun s =>
            decide (((u ++ [a]) ++ s).getD k 0 = n) &&
            (Spec.backOutcome (n + 1) ((u ++ [a]) ++ s) == Spec.targetPerm (n + 1) k))).length)).sum := by
      simp only [Spec.allWords]
      rw [list_sum_map_flatMap]
      apply sum_map_congr
      intro a _
      simp
    rw [h1sum]
    have honlyn :
        ((List.range (n + 1)).map (fun a =>
          ((Spec.allWords (n + 1) (n - k)).filter (fun s =>
            decide (((u ++ [a]) ++ s).getD k 0 = n) &&
            (Spec.backOutcome (n + 1) ((u ++ [a]) ++ s) == Spec.targetPerm (n + 1) k))).length)).sum =
        ((Spec.allWords (n + 1) (n - k)).filter (fun s =>
          Spec.backOutcome (n + 1) ((u ++ [n]) ++ s) == Spec.targetPerm (n + 1) k)).length := by
      rw [List.range_succ, List.map_append, List.sum_append]
      have hzero :
          ((List.range n).map (fun a =>
            ((Spec.allWords (n + 1) (n - k)).filter (fun s =>
              decide (((u ++ [a]) ++ s).getD k 0 = n) &&
              (Spec.backOutcome (n + 1) ((u ++ [a]) ++ s) == Spec.targetPerm (n + 1) k))).length)).sum = 0 := by
        have hcz : ∀ a ∈ List.range n,
            ((Spec.allWords (n + 1) (n - k)).filter (fun s =>
              decide (((u ++ [a]) ++ s).getD k 0 = n) &&
              (Spec.backOutcome (n + 1) ((u ++ [a]) ++ s) == Spec.targetPerm (n + 1) k))).length = 0 := by
          intro a ha
          have halt : a < n := by simpa using ha
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro s _
          have hget : ((u ++ [a]) ++ s).getD k 0 = a := by
            change (((u ++ [a]) ++ s)[k]?).getD 0 = a
            rw [List.getElem?_append_left (by simp [hulen]), List.getElem?_append_right (by omega)]
            simp [hulen]
          rw [hget]
          have hne : ¬ (a = n) := by omega
          simp [hne]
        rw [sum_map_congr hcz, sum_map_zero]
      rw [hzero, Nat.zero_add]
      simp only [List.map_singleton, List.sum_singleton]
      congr 1
      apply List.filter_congr
      intro s _
      have hget : ((u ++ [n]) ++ s).getD k 0 = n := by
        change (((u ++ [n]) ++ s)[k]?).getD 0 = n
        rw [List.getElem?_append_left (by simp [hulen]), List.getElem?_append_right (by omega)]
        simp [hulen]
      rw [hget]; simp
    rw [honlyn]
    let B1 := Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n])
    have hB1_v : ValidBoard (n + 1) (k + 1) B1 := by
      have h1 := validBoard_backRunAux (validBoard_replicate_zero (n + 1)) (u ++ [n])
        (fun a ha => by simp at ha; rcases ha with h | rfl; exact huin a h; omega)
        (by simp [hulen]; omega)
      simpa [hulen, B1] using h1
    have hB1_last : B1.getD n 0 = k + 1 := by
      have h1 : B1 = Spec.backStep (Spec.backRunAux (List.replicate (n + 1) 0) 1 u) (k + 1) n := by
        simp only [B1, backRunAux_append, hulen, Nat.add_comm 1 k, Spec.backRunAux]
      rw [h1]
      have hlenu : (Spec.backRunAux (List.replicate (n + 1) 0) 1 u).length = n + 1 := by
        rw [length_backRunAux, List.length_replicate]
      exact backStep_getD_pref (by omega) (by omega)
    rcases validBoard_take_of_last hB1_v hB1_last with ⟨hB0_v, hB1_eq⟩
    let B0 := B1.take n
    unfold extCount
    apply nodup_filter_card_eq
      (Spec.allWords (n + 1) (n - k)) (Spec.allWords n (n - k))
      (fun s => Spec.backOutcome (n + 1) ((u ++ [n]) ++ s) == Spec.targetPerm (n + 1) k)
      (fun s => Spec.backRunAux B0 (k + 1) s == Spec.targetPerm n k)
      id id (nodup_allWords (n + 1) (n - k)) (nodup_allWords n (n - k))
    · intro s hs hbeq
      rcases mem_allWords.mp hs with ⟨hslen, hsin⟩
      have hrun : Spec.backRunAux B1 (k + 2) s = Spec.targetPerm (n + 1) k := by
        have h1 := eq_of_beq hbeq
        unfold Spec.backOutcome at h1
        rw [backRunAux_append] at h1
        have hl : 1 + (u ++ [n]).length = k + 2 := by simp [hulen]; omega
        rw [hl] at h1
        exact h1
      have hs_lt : ∀ a ∈ s, a < n := by
        intro a ha
        have ha1 := hsin a ha
        by_cases han : a = n
        · subst a
          have hgt := backRunAux_mem_pref_gt ha (b := B1) (r := k + 1) (by rw [hB1_v.1]; omega)
          rw [hrun, getD_targetPerm (n + 1) k n (by omega) (by omega)] at hgt
          have hnot : ¬ (n < k) := by omega
          simp only [hnot, ↓reduceIte] at hgt
          omega
        · omega
      have hcomm : Spec.backRunAux B1 (k + 2) s = (Spec.backRunAux B0 (k + 1) s).map (shiftAbove k) ++ [k + 1] := by
        rw [hB1_eq]
        have hmid := map_shiftAbove_id hB0_v
        have h1 := backRunAux_shiftAbove_append hB0_v (Nat.le_refl k) (by omega) hs_lt
        rw [hmid] at h1
        exact h1
      rw [hcomm, ← map_shiftAbove_targetPerm n k (by omega)] at hrun
      have hmap_eq : (Spec.backRunAux B0 (k + 1) s).map (shiftAbove k) = (Spec.targetPerm n k).map (shiftAbove k) :=
        List.append_inj_left' hrun rfl
      have heq_b0 : Spec.backRunAux B0 (k + 1) s = Spec.targetPerm n k := by
        apply list_ext_getD _ _ (by
          have h1 := congrArg List.length hmap_eq
          simp at h1; exact h1)
        intro i hi
        have hlen1 : (Spec.backRunAux B0 (k + 1) s).length = n := by rw [length_backRunAux, hB0_v.1]
        have hlen2 : (Spec.targetPerm n k).length = n := length_targetPerm n k (by omega)
        rw [hlen1] at hi
        have hg : ((Spec.backRunAux B0 (k + 1) s).map (shiftAbove k)).getD i 0 =
            ((Spec.targetPerm n k).map (shiftAbove k)).getD i 0 := by rw [hmap_eq]
        change (((Spec.backRunAux B0 (k + 1) s).map (shiftAbove k))[i]?).getD 0 =
          (((Spec.targetPerm n k).map (shiftAbove k))[i]?).getD 0 at hg
        rw [List.getElem?_map, List.getElem?_map,
            getD_eq_getElem?_some _ i (by omega),
            getD_eq_getElem?_some _ i (by omega)] at hg
        exact shiftAbove_inj k _ _ hg
      exact ⟨mem_allWords.mpr ⟨hslen, hs_lt⟩, beq_iff_eq.mpr heq_b0, rfl⟩
    · intro s hs hbeq
      rcases mem_allWords.mp hs with ⟨hslen, hsin⟩
      have hrun0 : Spec.backRunAux B0 (k + 1) s = Spec.targetPerm n k := eq_of_beq hbeq
      have hcomm : Spec.backRunAux B1 (k + 2) s = (Spec.backRunAux B0 (k + 1) s).map (shiftAbove k) ++ [k + 1] := by
        rw [hB1_eq]
        have hmid := map_shiftAbove_id hB0_v
        have h1 := backRunAux_shiftAbove_append hB0_v (Nat.le_refl k) (by omega) hsin
        rw [hmid] at h1
        exact h1
      refine ⟨mem_allWords.mpr ⟨hslen, fun a ha => by have := hsin a ha; omega⟩, ?_, rfl⟩
      apply beq_iff_eq.mpr
      unfold Spec.backOutcome
      rw [backRunAux_append]
      have hl : 1 + (u ++ [n]).length = k + 2 := by simp [hulen]; omega
      rw [hl]
      change Spec.backRunAux B1 (k + 2) s = Spec.targetPerm (n + 1) k
      rw [hcomm, hrun0, map_shiftAbove_targetPerm n k (by omega)]
  rw [hstep1]
  -- Step 2: Group by B0 ∈ allBoards n k
  have hgroup := sum_map_group_by
    (Spec.allWords (n + 1) k) (allBoards n k)
    (fun u => (Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n])).take n)
    (fun B0 => extCount n k B0 (Spec.targetPerm n k))
    (nodup_allBoards n k) (by
      intro u hu hpos
      rcases mem_allWords.mp hu with ⟨hulen, huin⟩
      let B1 := Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n])
      have hB1_v : ValidBoard (n + 1) (k + 1) B1 := by
        have h1 := validBoard_backRunAux (validBoard_replicate_zero (n + 1)) (u ++ [n])
          (fun a ha => by simp at ha; rcases ha with h | rfl; exact huin a h; omega)
          (by simp [hulen]; omega)
        simpa [hulen, B1] using h1
      have hB1_last : B1.getD n 0 = k + 1 := by
        have h1 : B1 = Spec.backStep (Spec.backRunAux (List.replicate (n + 1) 0) 1 u) (k + 1) n := by
          simp only [B1, backRunAux_append, hulen, Nat.add_comm 1 k, Spec.backRunAux]
        rw [h1]
        have hlenu : (Spec.backRunAux (List.replicate (n + 1) 0) 1 u).length = n + 1 := by
          rw [length_backRunAux, List.length_replicate]
        exact backStep_getD_pref (by omega) (by omega)
      have hB0_v := (validBoard_take_of_last hB1_v hB1_last).1
      have hpre0 := prefixId_of_extCount_targetPerm_pos hB0_v (by omega) hpos
      have hpc : partialCount n k (B1.take n) = ballot k (firstZero (B1.take n)) :=
        partialCount_prefixId k n (B1.take n) hB0_v (by omega) hpre0
      have hpc_pos : 0 < partialCount n k (B1.take n) := by
        rw [hpc]; exact ballot_pos k (firstZero (B1.take n)) (firstZero_le_r hB0_v)
      exact mem_allBoards_of_partialCount_pos hpc_pos)
  rw [hgroup]
  -- Step 3: Replace filter length by ballot convolution for each B0 ∈ allBoards n k
  have hterm : ∀ B0 ∈ allBoards n k,
      ((Spec.allWords (n + 1) k).filter (fun u =>
        (Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n])).take n == B0)).length *
      extCount n k B0 (Spec.targetPerm n k) =
      sumUp (fun j =>
        if j ≤ firstZero B0 then
          catalan j * (ballot (k - j) (firstZero B0 - j) * extCount n k B0 (Spec.targetPerm n k))
        else 0) (k + 1) := by
    intro B0 hB0_mem
    have hB0_v : ValidBoard n k B0 := validBoard_of_mem_allBoards (by omega) hB0_mem
    by_cases hext : extCount n k B0 (Spec.targetPerm n k) = 0
    · rw [hext, Nat.mul_zero]
      have hz : sumUp (fun j =>
          if j ≤ firstZero B0 then catalan j * (ballot (k - j) (firstZero B0 - j) * 0) else 0) (k + 1) =
          sumUp (fun _ => 0) (k + 1) := by
        apply sumUp_congr; intro j _; split <;> simp
      rw [hz, sumUp_zero_fn]
    · have hpos : 0 < extCount n k B0 (Spec.targetPerm n k) := by omega
      have hpre0 : PrefixId B0 := prefixId_of_extCount_targetPerm_pos hB0_v (by omega) hpos
      have hfilt_eq :
          ((Spec.allWords (n + 1) k).filter (fun u =>
            (Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n])).take n == B0)).length =
          partialCount (n + 1) (k + 1) (B0 ++ [k + 1]) := by
        rw [← partialCount_append_last hB0_v (by omega)]
        congr 1
        apply List.filter_congr
        intro u hu
        rcases mem_allWords.mp hu with ⟨hulen, huin⟩
        let B1 := Spec.backRunAux (List.replicate (n + 1) 0) 1 (u ++ [n])
        have hB1_v : ValidBoard (n + 1) (k + 1) B1 := by
          have h1 := validBoard_backRunAux (validBoard_replicate_zero (n + 1)) (u ++ [n])
            (fun a ha => by simp at ha; rcases ha with h | rfl; exact huin a h; omega)
            (by simp [hulen]; omega)
          simpa [hulen, B1] using h1
        have hB1_last : B1.getD n 0 = k + 1 := by
          have h1 : B1 = Spec.backStep (Spec.backRunAux (List.replicate (n + 1) 0) 1 u) (k + 1) n := by
            simp only [B1, backRunAux_append, hulen, Nat.add_comm 1 k, Spec.backRunAux]
          rw [h1]
          have hlenu : (Spec.backRunAux (List.replicate (n + 1) 0) 1 u).length = n + 1 := by
            rw [length_backRunAux, List.length_replicate]
          exact backStep_getD_pref (by omega) (by omega)
        have hB1_eq := (validBoard_take_of_last hB1_v hB1_last).2
        change (B1.take n == B0) = (B1 == B0 ++ [k + 1])
        by_cases h1 : B1.take n = B0
        · have h2 : B1 = B0 ++ [k + 1] := by rw [← h1]; exact hB1_eq
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h2 : B1 ≠ B0 ++ [k + 1] := by
            intro heq; apply h1
            rw [heq, List.take_append_of_le_length (by rw [hB0_v.1]; exact Nat.le_refl n),
                List.take_of_length_le (by rw [hB0_v.1]; exact Nat.le_refl n)]
          rw [beq_false_of_ne h1, beq_false_of_ne h2]
      rw [hfilt_eq]
      have hfz_lt : firstZero B0 < B0.length := by rw [hB0_v.1]; exact firstZero_lt_of_valid hB0_v (by omega)
      have hfz1 : firstZero (B0 ++ [k + 1]) = firstZero B0 := firstZero_append_of_lt hfz_lt
      have hpre1 : PrefixId (B0 ++ [k + 1]) := by
        intro q hq
        rw [hfz1] at hq
        change ((B0 ++ [k + 1])[q]?).getD 0 = q + 1
        rw [List.getElem?_append_left (by omega)]
        exact hpre0 q hq
      have hpc1 : partialCount (n + 1) (k + 1) (B0 ++ [k + 1]) = ballot (k + 1) (firstZero B0) := by
        rw [partialCount_prefixId (k + 1) (n + 1) (B0 ++ [k + 1]) (validBoard_append_last hB0_v) (by omega) hpre1, hfz1]
      rw [hpc1, ballot_catalan_conv k (firstZero B0) (firstZero_le_r hB0_v), ← sumUp_mul_right]
      rw [sumUp_extend_zero _ (by have := firstZero_le_r hB0_v; omega : firstZero B0 + 1 ≤ k + 1)]
      apply sumUp_congr
      intro j _
      by_cases hj : j ≤ firstZero B0
      · have hjlt : j < firstZero B0 + 1 := by omega
        simp only [hj, hjlt, ↓reduceIte, Nat.mul_assoc]
      · have hjnot : ¬ (j < firstZero B0 + 1) := by omega
        simp only [hj, hjnot, ↓reduceIte]
  rw [sum_map_congr hterm, sum_map_sumUp]
  -- Step 4: For each j ≤ k, pull out catalan j and apply Suffix-Shift Bijection!
  apply sumUp_congr
  intro j hj
  have hjk : j ≤ k := by omega
  have hpull :
      ((allBoards n k).map (fun B0 =>
        if j ≤ firstZero B0 then
          catalan j * (ballot (k - j) (firstZero B0 - j) * extCount n k B0 (Spec.targetPerm n k))
        else 0)).sum =
      catalan j * ((allBoards n k).map (fun B0 =>
        if j ≤ firstZero B0 then
          ballot (k - j) (firstZero B0 - j) * extCount n k B0 (Spec.targetPerm n k)
        else 0)).sum := by
    rw [← sum_map_mul_left]
    apply sum_map_congr
    intro B0 _
    split <;> simp
  rw [hpull]
  congr 1
  -- Step 5: Bijection between good boards of (n, k) with firstZero ≥ j and good boards of (n - j, k - j)
  let pL : List Nat → Bool := fun B0 =>
    decide (j ≤ firstZero B0 ∧ 0 < extCount n k B0 (Spec.targetPerm n k))
  let pR : List Nat → Bool := fun B' =>
    decide (0 < extCount (n - j) (k - j) B' (Spec.targetPerm (n - j) (k - j)))
  have hlhs_filt :
      ((allBoards n k).map (fun B0 =>
        if j ≤ firstZero B0 then
          ballot (k - j) (firstZero B0 - j) * extCount n k B0 (Spec.targetPerm n k)
        else 0)).sum =
      (((allBoards n k).filter pL).map (fun B0 =>
        ballot (k - j) (firstZero B0 - j) * extCount n k B0 (Spec.targetPerm n k))).sum := by
    rw [sum_map_filter_eq_sum_ite]
    apply sum_map_congr
    intro B0 _
    simp only [pL]
    by_cases h1 : j ≤ firstZero B0
    · by_cases h2 : 0 < extCount n k B0 (Spec.targetPerm n k)
      · have h12 : j ≤ firstZero B0 ∧ 0 < extCount n k B0 (Spec.targetPerm n k) := ⟨h1, h2⟩
        simp [h1, h12]
      · have h0 : extCount n k B0 (Spec.targetPerm n k) = 0 := by omega
        simp [h1, h0]
    · simp [h1]
  have hrhs_filt :
      Spec.outcomeCount (n - j) (Spec.targetPerm (n - j) (k - j)) =
      (((allBoards (n - j) (k - j)).filter pR).map (fun B' =>
        partialCount (n - j) (k - j) B' * extCount (n - j) (k - j) B' (Spec.targetPerm (n - j) (k - j)))).sum := by
    rw [outcomeCount_eq_sum_allBoards (n - j) (k - j) (by omega), sum_map_filter_eq_sum_ite]
    apply sum_map_congr
    intro B' _
    simp only [pR]
    by_cases h2 : 0 < extCount (n - j) (k - j) B' (Spec.targetPerm (n - j) (k - j))
    · simp [h2]
    · have h0 : extCount (n - j) (k - j) B' (Spec.targetPerm (n - j) (k - j)) = 0 := by omega
      simp [h0]
  rw [hlhs_filt, hrhs_filt]
  apply nodup_sum_bijection
    ((allBoards n k).filter pL) ((allBoards (n - j) (k - j)).filter pR)
    (fun B0 => ballot (k - j) (firstZero B0 - j) * extCount n k B0 (Spec.targetPerm n k))
    (fun B' => partialCount (n - j) (k - j) B' * extCount (n - j) (k - j) B' (Spec.targetPerm (n - j) (k - j)))
    (dropShift j) (prependShift j)
    (nodup_filter pL (nodup_allBoards n k)) (nodup_filter pR (nodup_allBoards (n - j) (k - j)))
  · intro B0 hB0
    rcases List.mem_filter.mp hB0 with ⟨hB0_mem, hpL⟩
    simp only [pL, decide_eq_true_eq] at hpL
    rcases hpL with ⟨hj_fz, hpos⟩
    have hB0_v := validBoard_of_mem_allBoards (by omega) hB0_mem
    have hpre0 := prefixId_of_extCount_targetPerm_pos hB0_v (by omega) hpos
    rcases dropShift_validBoard hB0_v hpre0 hj_fz with ⟨hds_v, hds_pre⟩
    have hfz_ds : firstZero (dropShift j B0) = firstZero B0 - j := by
      have hgt : ∀ i, j ≤ i → i < B0.length → B0.getD i 0 = 0 ∨ j < B0.getD i 0 := by
        intro i hi hiL
        rw [hB0_v.1] at hiL
        by_cases h0 : B0.getD i 0 = 0
        · left; exact h0
        · right
          by_cases hle : B0.getD i 0 ≤ j
          · exfalso
            let c := B0.getD i 0
            rcases hB0_v.2.2 c (by omega) (hB0_v.2.1 i hiL) with ⟨_, _, _, huniq⟩
            have hprev : B0.getD (c - 1) 0 = c := by have := hpre0 (c - 1) (by omega); omega
            have hi_eq := (huniq i hiL rfl).trans (huniq (c - 1) (by omega) hprev).symm
            omega
          · omega
      exact firstZero_dropShift hj_fz hgt
    have hext_eq : extCount n k B0 (Spec.targetPerm n k) =
        extCount (n - j) (k - j) (dropShift j B0) (Spec.targetPerm (n - j) (k - j)) := by
      rw [← dropShift_targetPerm n k j hjk (by omega)]
      exact extCount_dropShift hB0_v (validBoard_targetPerm n k (by omega)) (by omega) hpre0 hj_fz
        (fun q hq => by rw [getD_targetPerm n k q (by omega) (by omega)]; simp [hq])
    have hpc_ds : partialCount (n - j) (k - j) (dropShift j B0) = ballot (k - j) (firstZero B0 - j) := by
      rw [partialCount_prefixId (k - j) (n - j) (dropShift j B0) hds_v (by omega) hds_pre, hfz_ds]
    have hmem_ds : dropShift j B0 ∈ allBoards (n - j) (k - j) := by
      apply mem_allBoards_of_partialCount_pos
      rw [hpc_ds]
      exact ballot_pos (k - j) (firstZero B0 - j) (by have := firstZero_le_r hB0_v; omega)
    refine ⟨List.mem_filter.mpr ⟨hmem_ds, by simp only [pR, decide_eq_true_eq]; omega⟩,
            prependShift_dropShift hB0_v hpre0 hj_fz, ?_⟩
    rw [hpc_ds, hext_eq]
  · intro B' hB'
    rcases List.mem_filter.mp hB' with ⟨hB'_mem, hpR⟩
    simp only [pR, decide_eq_true_eq] at hpR
    have hB'_v := validBoard_of_mem_allBoards (by omega) hB'_mem
    have hpre' := prefixId_of_extCount_targetPerm_pos hB'_v (by omega) hpR
    rcases prependShift_validBoard (j := j) hB'_v hpre' with ⟨hps_v, hps_pre, hps_fz⟩
    have hn_eq : j + (n - j) = n := by omega
    have hk_eq : j + (k - j) = k := by omega
    rw [hn_eq, hk_eq] at hps_v
    have hj_fz : j ≤ firstZero (prependShift j B') := by omega
    have hpc_ps : partialCount n k (prependShift j B') = ballot k (firstZero (prependShift j B')) :=
      partialCount_prefixId k n (prependShift j B') hps_v (by omega) hps_pre
    have hmem_ps : prependShift j B' ∈ allBoards n k := by
      apply mem_allBoards_of_partialCount_pos
      rw [hpc_ps]
      exact ballot_pos k (firstZero (prependShift j B')) (firstZero_le_r hps_v)
    have hext_eq : extCount n k (prependShift j B') (Spec.targetPerm n k) =
        extCount (n - j) (k - j) B' (Spec.targetPerm (n - j) (k - j)) := by
      have h1 := extCount_dropShift hps_v (validBoard_targetPerm n k (by omega)) (by omega) hps_pre hj_fz
        (fun q hq => by rw [getD_targetPerm n k q (by omega) (by omega)]; simp [hq])
      rw [dropShift_prependShift, dropShift_targetPerm n k j hjk (by omega)] at h1
      exact h1
    refine ⟨List.mem_filter.mpr ⟨hmem_ps, by simp only [pL, decide_eq_true_eq]; exact ⟨hj_fz, by omega⟩⟩,
            dropShift_prependShift j B'⟩

/-- **Catalan-Ballot Recurrence for Backgammon Parking Permutations**:
for every `k` and `n` with `k + 1 < n`:
`Q^{(k)}_{n+1} = Q^{(k+1)}_n + ∑_{j=0}^{k} C_j * Q^{(k-j)}_{n-j}`. -/
theorem outcomeCount_recurrence (k n : Nat) (hkn : k + 1 < n) :
    Spec.outcomeCount (n + 1) (Spec.targetPerm (n + 1) k) =
      Spec.outcomeCount n (Spec.targetPerm n (k + 1)) +
      sumUp (fun j => catalan j * Spec.outcomeCount (n - j) (Spec.targetPerm (n - j) (k - j))) (k + 1) := by
  change ((Spec.allWords (n + 1) (n + 1)).filter (fun w =>
    Spec.backOutcome (n + 1) w == Spec.targetPerm (n + 1) k)).length = _
  rw [filter_split_bool (Spec.allWords (n + 1) (n + 1))
    (fun w => decide (w.getD k 0 = n))
    (fun w => Spec.backOutcome (n + 1) w == Spec.targetPerm (n + 1) k)]
  rw [case1_count k n hkn, case2_count k n hkn]

end BGP52
