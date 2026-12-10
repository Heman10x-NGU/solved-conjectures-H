module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.CatalanRec

@[expose] public section

namespace BGP52

/-! ### Longest distinct prefix length and `revCount` -/

/-- Helper computing the length of the longest initial prefix of `w` with pairwise distinct
elements none of which appear in `seen`. -/
noncomputable def distinctPrefixAux (seen : List Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => if seen.contains a then 0 else 1 + distinctPrefixAux (a :: seen) rest

/-- Length of the longest initial sequence of distinct preferences in `w`. -/
noncomputable def distinctPrefixLen (w : List Nat) : Nat :=
  distinctPrefixAux [] w

/-- Number of backgammon parking functions of length `n` yielding the reverse permutation
`Spec.targetPerm n 0 = [n, n-1, ..., 1]` whose longest initial sequence of distinct preferences
has length `k`. -/
noncomputable def revCount (n k : Nat) : Nat :=
  ((Spec.allWords n n).filter (fun w =>
    (Spec.backOutcome n w == Spec.targetPerm n 0) && (distinctPrefixLen w == k))).length

theorem revCount_1_1 : revCount 1 1 = 1 := by decide +kernel
theorem revCount_2_1 : revCount 2 1 = 1 := by decide +kernel
theorem revCount_2_2 : revCount 2 2 = 1 := by decide +kernel

/-! ### List helper -/

theorem list_reverse_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs a, P xs → P (xs ++ [a])) : ∀ xs, P xs := by
  have hsplit : ∀ (a : α) (as : List α), ∃ xs b, a :: as = xs ++ [b] ∧ xs.length = as.length := by
    intro a as
    induction as generalizing a with
    | nil => exact ⟨[], a, rfl, rfl⟩
    | cons c cs ih =>
        rcases ih c with ⟨xs, b, heq, hlen⟩
        exact ⟨a :: xs, b, by rw [heq]; rfl, by simp [hlen]⟩
  intro xs
  have h : ∀ n (l : List α), l.length = n → P l := by
    intro n
    induction n with
    | zero =>
        intro l hl
        cases l with
        | nil => exact hnil
        | cons _ _ => simp at hl
    | succ n ih =>
        intro l hl
        cases l with
        | nil => simp at hl
        | cons a as =>
            rcases hsplit a as with ⟨ys, b, heq, hylen⟩
            rw [heq]
            exact hsnoc ys b (ih ys (by simp at hl; omega))
  exact h xs.length xs rfl

/-! ### Basic properties of `distinctPrefixLen` -/

theorem distinctPrefixAux_le (seen w : List Nat) : distinctPrefixAux seen w ≤ w.length := by
  induction w generalizing seen with
  | nil => simp [distinctPrefixAux]
  | cons a rest ih =>
      simp only [distinctPrefixAux, List.length_cons]
      split
      · omega
      · have := ih (a :: seen); omega

theorem distinctPrefixLen_le (w : List Nat) : distinctPrefixLen w ≤ w.length :=
  distinctPrefixAux_le [] w

theorem distinctPrefixLen_pos {w : List Nat} (hw : 0 < w.length) : 0 < distinctPrefixLen w := by
  cases w with
  | nil => simp at hw
  | cons a rest =>
      simp [distinctPrefixLen, distinctPrefixAux]
      omega

theorem distinctPrefixAux_eq_iff (seen w : List Nat) (d : Nat) :
    distinctPrefixAux seen w = d ↔
      d ≤ w.length ∧
      (w.take d).Nodup ∧
      (∀ x ∈ w.take d, x ∉ seen) ∧
      (d = w.length ∨ w.getD d 0 ∈ seen ∨ w.getD d 0 ∈ w.take d) := by
  induction w generalizing seen d with
  | nil =>
      simp only [distinctPrefixAux, List.length_nil, List.take_nil, List.nodup_nil,
        List.not_mem_nil]
      constructor
      · intro h; subst h; exact ⟨Nat.le_refl 0, trivial, fun _ hf => False.elim hf, Or.inl rfl⟩
      · rintro ⟨hd, _⟩; omega
  | cons a rest ih =>
      simp only [distinctPrefixAux, List.length_cons]
      by_cases ha : a ∈ seen
      · have hcont : seen.contains a = true := List.contains_iff_mem.mpr ha
        simp only [hcont, ↓reduceIte]
        constructor
        · intro hd; subst hd
          refine ⟨Nat.zero_le _, by simp, by simp, Or.inr (Or.inl ?_)⟩
          simpa using ha
        · rintro ⟨_, _, hfresh, _⟩
          cases d with
          | zero => rfl
          | succ d' =>
              exfalso
              exact hfresh a (by simp) ha
      · have hcont : seen.contains a = false := by
          cases hc : seen.contains a with
          | false => rfl
          | true => exact False.elim (ha (List.contains_iff_mem.mp hc))
        simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hd
          cases d with
          | zero => omega
          | succ d' =>
              have hsub : distinctPrefixAux (a :: seen) rest = d' := by omega
              rcases (ih (a :: seen) d').mp hsub with ⟨hd', hnd, hfresh, hend⟩
              refine ⟨by omega, ?_, ?_, ?_⟩
              · rw [List.take_succ_cons, List.nodup_cons]
                exact ⟨fun hm => hfresh a hm (by simp), hnd⟩
              · intro x hx
                rw [List.take_succ_cons, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact ha
                · intro hxs
                  exact hfresh x hx' (by simp [hxs])
              · rcases hend with hlen | hmem | htake
                · left; omega
                · simp only [List.mem_cons] at hmem
                  rcases hmem with heq | hxs
                  · right; right
                    rw [List.take_succ_cons, List.mem_cons]
                    left; simpa using heq
                  · right; left; simpa using hxs
                · right; right
                  rw [List.take_succ_cons, List.mem_cons]
                  right; simpa using htake
        · rintro ⟨hd, hnd, hfresh, hend⟩
          cases d with
          | zero =>
              exfalso
              rcases hend with h0 | hmem | htake
              · omega
              · exact ha (by simpa using hmem)
              · simp at htake
          | succ d' =>
              rw [List.take_succ_cons, List.nodup_cons] at hnd
              have hsub : distinctPrefixAux (a :: seen) rest = d' := by
                rw [ih (a :: seen) d']
                refine ⟨by omega, hnd.2, ?_, ?_⟩
                · intro x hx hxs
                  simp only [List.mem_cons] at hxs
                  rcases hxs with rfl | hxs'
                  · exact hnd.1 hx
                  · exact hfresh x (by rw [List.take_succ_cons]; simp [hx]) hxs'
                · rcases hend with hlen | hmem | htake
                  · left; omega
                  · right; left
                    rw [List.mem_cons]
                    exact Or.inr (by simpa using hmem)
                  · rw [List.take_succ_cons, List.mem_cons] at htake
                    rcases htake with heq | hx'
                    · right; left
                      rw [List.mem_cons]
                      exact Or.inl (by simpa using heq)
                    · right; right; simpa using hx'
              omega

theorem distinctPrefixLen_eq_iff (w : List Nat) (d : Nat) :
    distinctPrefixLen w = d ↔
      d ≤ w.length ∧ (w.take d).Nodup ∧ (d = w.length ∨ w.getD d 0 ∈ w.take d) := by
  unfold distinctPrefixLen
  rw [distinctPrefixAux_eq_iff]
  simp

theorem distinctPrefixLen_ge_iff (w : List Nat) (k : Nat) :
    k ≤ distinctPrefixLen w ↔ k ≤ w.length ∧ (w.take k).Nodup := by
  constructor
  · intro h
    rcases (distinctPrefixLen_eq_iff w (distinctPrefixLen w)).mp rfl with ⟨hlen, hnd, _⟩
    refine ⟨by omega, ?_⟩
    have htake : w.take k = (w.take (distinctPrefixLen w)).take k := by
      rw [List.take_take, Nat.min_eq_left h]
    rw [htake]
    exact List.Nodup.sublist (List.take_sublist k _) hnd
  · rintro ⟨hkw, hnd⟩
    by_cases hlt : distinctPrefixLen w < k
    · exfalso
      rcases (distinctPrefixLen_eq_iff w (distinctPrefixLen w)).mp rfl with ⟨hlen, _, hend⟩
      rcases hend with heq | hmem
      · omega
      · let d := distinctPrefixLen w
        have htake_eq : w.take (d + 1) = w.take d ++ [w.getD d 0] := by
          have hd_lt : d < w.length := by omega
          have hget : w[d]? = some (w.getD d 0) := getD_eq_getElem?_some w d hd_lt
          rw [List.take_add_one, hget]; simp
        have hnd1 : (w.take (d + 1)).Nodup := by
          have hsub : w.take (d + 1) = (w.take k).take (d + 1) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [hsub]
          exact List.Nodup.sublist (List.take_sublist _ _) hnd
        rw [htake_eq, List.nodup_append] at hnd1
        exact hnd1.2.2 (w.getD d 0) hmem (w.getD d 0) (by simp) rfl
    · omega

theorem distinctPrefixAux_map_inj {f : Nat → Nat} (hinj : ∀ x y, f x = f y → x = y)
    (seen w : List Nat) :
    distinctPrefixAux (seen.map f) (w.map f) = distinctPrefixAux seen w := by
  induction w generalizing seen with
  | nil => simp [distinctPrefixAux]
  | cons a rest ih =>
      simp only [List.map_cons, distinctPrefixAux]
      have hiff : (seen.map f).contains (f a) = seen.contains a := by
        cases h1 : seen.contains a with
        | true =>
            have hm : a ∈ seen := List.contains_iff_mem.mp h1
            exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨a, hm, rfl⟩)
        | false =>
            cases h2 : (seen.map f).contains (f a) with
            | false => rfl
            | true =>
                exfalso
                rcases List.mem_map.mp (List.contains_iff_mem.mp h2) with ⟨x, hx, hfx⟩
                have hxa : x = a := hinj x a hfx
                subst hxa
                have := List.contains_iff_mem.mpr hx
                rw [this] at h1; cases h1
      rw [hiff]
      cases seen.contains a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := ih (a :: seen)
        simp only [List.map_cons] at this
        rw [this]
      · simp

theorem distinctPrefixLen_map_add1 (w : List Nat) :
    distinctPrefixLen (w.map (· + 1)) = distinctPrefixLen w :=
  distinctPrefixAux_map_inj (fun _ _ h => by omega) [] w

theorem distinctPrefixLen_cons_fresh {a : Nat} {u : List Nat} (ha : a ∉ u) :
    distinctPrefixLen (a :: u) = 1 + distinctPrefixLen u := by
  rcases (distinctPrefixLen_eq_iff u (distinctPrefixLen u)).mp rfl with ⟨hlen, hnd, hend⟩
  rw [distinctPrefixLen_eq_iff]
  have hcomm : 1 + distinctPrefixLen u = distinctPrefixLen u + 1 := Nat.add_comm 1 _
  rw [hcomm]
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [List.take_succ_cons, List.nodup_cons]
    exact ⟨fun hm => ha (List.mem_of_mem_take hm), hnd⟩
  · rcases hend with heq | hmem
    · left; simp; omega
    · right
      rw [List.take_succ_cons, List.mem_cons]
      right; simpa using hmem

theorem distinctPrefixLen_zero_mid_zero {mid : List Nat} (h0 : 0 ∉ mid) :
    distinctPrefixLen (0 :: (mid ++ [0])) = 1 + distinctPrefixLen mid := by
  let d := distinctPrefixLen mid
  rcases (distinctPrefixLen_eq_iff mid d).mp rfl with ⟨hlen, hnd, hend⟩
  rw [distinctPrefixLen_eq_iff]
  have hcomm : 1 + d = d + 1 := Nat.add_comm 1 d
  rw [hcomm]
  have htake : (0 :: (mid ++ [0])).take (d + 1) = 0 :: mid.take d := by
    rw [List.take_succ_cons, List.take_append_of_le_length hlen]
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [htake, List.nodup_cons]
    exact ⟨fun hm => h0 (List.mem_of_mem_take hm), hnd⟩
  · right
    rw [htake, List.mem_cons]
    rcases hend with heq | hmem
    · left
      change ((0 :: (mid ++ [0]))[d + 1]?).getD 0 = 0
      rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
      simp [heq]
    · right
      have hget : (0 :: (mid ++ [0])).getD (d + 1) 0 = mid.getD d 0 := by
        have hlt : d < mid.length := by
          by_cases h : d < mid.length
          · exact h
          · exfalso
            have hge : mid.length ≤ d := by omega
            have h0eq : mid.getD d 0 = 0 := by
              simp [List.getD, List.getElem?_eq_none hge]
            rw [h0eq] at hmem
            exact h0 (List.mem_of_mem_take hmem)
        change ((0 :: (mid ++ [0]))[d + 1]?).getD 0 = mid.getD d 0
        rw [List.getElem?_cons_succ, List.getElem?_append_left hlt]
        rfl
      rw [hget]; exact hmem

theorem distinctPrefixLen_case3 {mid : List Nat} {k : Nat}
    (hk2 : 2 ≤ k) (hkd : k ≤ distinctPrefixLen mid) :
    distinctPrefixLen (mid.getD (k - 1) 0 :: (mid ++ [0])) = k := by
  rcases (distinctPrefixLen_ge_iff mid k).mp hkd with ⟨hkm, hnd⟩
  rw [distinctPrefixLen_eq_iff]
  have hk_eq : (k - 1) + 1 = k := by omega
  have htake_k : mid.take k = mid.take (k - 1) ++ [mid.getD (k - 1) 0] := by
    rw [← hk_eq, List.take_add_one, getD_eq_getElem?_some mid (k - 1) (by omega)]
    simp
  rw [htake_k, List.nodup_append] at hnd
  have htake_w : (mid.getD (k - 1) 0 :: (mid ++ [0])).take k =
      mid.getD (k - 1) 0 :: mid.take (k - 1) := by
    rw [← hk_eq, List.take_succ_cons, List.take_append_of_le_length (by omega)]
    simp
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [htake_w, List.nodup_cons]
    refine ⟨?_, hnd.1⟩
    intro hm
    exact hnd.2.2 (mid.getD (k - 1) 0) hm (mid.getD (k - 1) 0) (by simp) rfl
  · right
    rw [htake_w, List.mem_cons]
    left
    change ((mid.getD (k - 1) 0 :: (mid ++ [0]))[k]?).getD 0 = mid.getD (k - 1) 0
    rw [← hk_eq, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
    rfl

theorem distinctPrefixLen_eq_one_iff (a b : Nat) (rest : List Nat) :
    distinctPrefixLen (a :: b :: rest) = 1 ↔ a = b := by
  simp only [distinctPrefixLen, distinctPrefixAux, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  by_cases hab : a = b
  · subst b; simp
  · simp [hab, Ne.symm hab]

/-! ### Stratification counting helpers -/

theorem length_filter_eq_sumUp_of_bounds {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat)
    (lo len : Nat) (hb : ∀ x ∈ xs, p x = true → lo ≤ f x ∧ f x < lo + len) :
    (xs.filter p).length =
      sumUp (fun j => (xs.filter (fun x => p x && (f x == lo + j))).length) len := by
  induction xs with
  | nil =>
      simp only [List.filter_nil, List.length_nil]
      exact (sumUp_zero_fn len).symm
  | cons a as ih =>
      simp only [List.filter_cons]
      have hsub := ih (fun x hx hpx => hb x (by simp [hx]) hpx)
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          exact hsub
      | true =>
          simp only [↓reduceIte, Bool.true_and, List.length_cons]
          rcases hb a (by simp) hpa with ⟨hlo, hhi⟩
          rw [hsub]
          have hstep : ∀ m,
              sumUp (fun j => (if (f a == lo + j) = true then 1 else 0) +
                (as.filter (fun x => p x && (f x == lo + j))).length) m =
              (if f a < lo + m then 1 else 0) +
              sumUp (fun j => (as.filter (fun x => p x && (f x == lo + j))).length) m := by
            intro m
            induction m with
            | zero => simp [sumUp, hlo]
            | succ m ihm =>
                rw [sumUp_succ, sumUp_succ, ihm]
                by_cases hlt : f a < lo + m
                · have hlt2 : f a < lo + (m + 1) := by omega
                  have hne : (f a == lo + m) = false := beq_false_of_ne (by omega)
                  simp [hlt, hlt2, hne]; omega
                · by_cases heq : f a = lo + m
                  · have hlt2 : f a < lo + (m + 1) := by omega
                    have hbt : (f a == lo + m) = true := beq_iff_eq.mpr heq
                    simp [hlt, hlt2, hbt]; omega
                  · have hnot2 : ¬ (f a < lo + (m + 1)) := by omega
                    have hne : (f a == lo + m) = false := beq_false_of_ne (by omega)
                    simp [hlt, hnot2, hne]
          have hcongr :
              sumUp (fun j => (if (f a == lo + j) = true then a :: as.filter (fun x => p x && (f x == lo + j))
                else as.filter (fun x => p x && (f x == lo + j))).length) len =
              sumUp (fun j => (if (f a == lo + j) = true then 1 else 0) +
                (as.filter (fun x => p x && (f x == lo + j))).length) len := by
            apply sumUp_congr
            intro j _
            cases (f a == lo + j) with
            | false => simp
            | true => simp; omega
          rw [hcongr, hstep len]
          simp [hhi]; omega

theorem outcomeCount_zero_eq_sum_revCount (n : Nat) (hn : 0 < n) :
    Spec.outcomeCount n (Spec.targetPerm n 0) = sumUp (fun i => revCount n (i + 1)) n := by
  unfold Spec.outcomeCount revCount
  have h := length_filter_eq_sumUp_of_bounds (Spec.allWords n n)
    (fun w => Spec.backOutcome n w == Spec.targetPerm n 0) distinctPrefixLen 1 n (by
      intro w hw _
      rcases mem_allWords.mp hw with ⟨hwlen, _⟩
      have hpos := distinctPrefixLen_pos (by omega : 0 < w.length)
      have hle := distinctPrefixLen_le w
      omega)
  rw [h]
  apply sumUp_congr
  intro i _
  have heq : 1 + i = i + 1 := by omega
  rw [heq]

/-! ### Pattern Invariant (Lemma 3.14 / `lem:nobumptwice`) -/

/-- A board `b` has a forbidden pattern if there are indices `i < j < k < firstZero b`
forming either a `231`-pattern (`b[k] < b[i] < b[j]`) or a `312`-pattern (`b[j] < b[k] < b[i]`). -/
noncomputable def HasForbiddenPattern (b : List Nat) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < firstZero b ∧
    ((b.getD k 0 < b.getD i 0 ∧ b.getD i 0 < b.getD j 0) ∨
     (b.getD j 0 < b.getD k 0 ∧ b.getD k 0 < b.getD i 0))

theorem firstZero_backStep_ge {n r pref : Nat} {b : List Nat}
    (hb : ValidBoard n r b) (hr : r < n) (hpref : pref < n) :
    firstZero b ≤ firstZero (Spec.backStep b (r + 1) pref) := by
  have hblen : b.length = n := hb.1
  have hget := getD_eq_getElem?_some b pref (by omega)
  cases hval : b.getD pref 0 with
  | zero =>
      rw [hval] at hget
      rw [backStep_zero hget]
      by_cases hle : firstZero b ≤ firstZero (b.set pref (r + 1))
      · exact hle
      · exfalso
        have hlt : firstZero (b.set pref (r + 1)) < firstZero b := by omega
        have hlt_len : firstZero (b.set pref (r + 1)) < (b.set pref (r + 1)).length := by
          have := firstZero_le_length b; simp; omega
        have hz := getD_firstZero (b.set pref (r + 1)) hlt_len
        by_cases hp : firstZero (b.set pref (r + 1)) = pref
        · rw [hp, getD_set_eq _ _ _ (by omega)] at hz; omega
        · rw [getD_set_ne _ _ _ _ hp] at hz
          exact getD_lt_firstZero b hlt hz
  | succ old' =>
      rw [hval] at hget
      rw [backStep_succ hget]
      have hfz1 : firstZero (b.set pref (r + 1)) = firstZero b :=
        firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)
      rw [hfz1]
      have hfz_lt : firstZero b < n := firstZero_lt_of_valid hb hr
      by_cases hle : firstZero b ≤ firstZero ((b.set pref (r + 1)).set (firstZero b) (old' + 1))
      · exact hle
      · exfalso
        have hlt : firstZero ((b.set pref (r + 1)).set (firstZero b) (old' + 1)) < firstZero b := by omega
        have hz := getD_firstZero ((b.set pref (r + 1)).set (firstZero b) (old' + 1)) (by simp [hblen]; omega)
        rw [getD_set_ne _ _ _ _ (by omega)] at hz
        by_cases hp : firstZero ((b.set pref (r + 1)).set (firstZero b) (old' + 1)) = pref
        · rw [hp, getD_set_eq _ _ _ (by omega)] at hz; omega
        · rw [getD_set_ne _ _ _ _ hp] at hz
          exact getD_lt_firstZero b hlt hz

theorem firstZero_backStep_gt_of_occ {n r pref : Nat} {b : List Nat}
    (hb : ValidBoard n r b) (hr : r < n) (hpref : pref < n) (hocc : b.getD pref 0 ≠ 0) :
    firstZero b < firstZero (Spec.backStep b (r + 1) pref) := by
  have hge := firstZero_backStep_ge hb hr hpref
  have hblen : b.length = n := hb.1
  have hfz_lt : firstZero b < n := firstZero_lt_of_valid hb hr
  cases Nat.lt_or_eq_of_le hge with
  | inl hlt => exact hlt
  | inr heq =>
      exfalso
      have hget := getD_eq_getElem?_some b pref (by omega)
      cases hval : b.getD pref 0 with
      | zero => exact hocc hval
      | succ old' =>
          rw [hval] at hget
          have hstep : Spec.backStep b (r + 1) pref = (b.set pref (r + 1)).set (firstZero b) (old' + 1) := by
            rw [backStep_succ hget, firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)]
          have hz := getD_firstZero (Spec.backStep b (r + 1) pref) (by rw [length_backStep, hblen]; omega)
          rw [← heq, hstep, getD_set_eq _ _ _ (by simp [hblen]; exact hfz_lt)] at hz
          omega

theorem hasForbiddenPattern_backStep {n r pref : Nat} {b : List Nat}
    (hb : ValidBoard n r b) (hr : r < n) (hpref : pref < n)
    (hpat : HasForbiddenPattern b) :
    HasForbiddenPattern (Spec.backStep b (r + 1) pref) := by
  rcases hpat with ⟨i, j, k, hij, hjk, hkfz, horder⟩
  have hblen : b.length = n := hb.1
  have hfz_le_n : firstZero b ≤ n := by rw [← hblen]; exact firstZero_le_length b
  have hfz_ge : firstZero b ≤ firstZero (Spec.backStep b (r + 1) pref) :=
    firstZero_backStep_ge hb hr hpref
  let b' := Spec.backStep b (r + 1) pref
  by_cases htouch : pref = i ∨ pref = j ∨ pref = k
  · have hocc : b.getD pref 0 ≠ 0 := by
      apply getD_lt_firstZero b
      rcases htouch with hpi | hpj | hpk <;> omega
    have hfz_gt : firstZero b < firstZero b' := firstZero_backStep_gt_of_occ hb hr hpref hocc
    have hfz_lt : firstZero b < n := firstZero_lt_of_valid hb hr
    have hget := getD_eq_getElem?_some b pref (by omega)
    cases hval : b.getD pref 0 with
    | zero => exact False.elim (hocc hval)
    | succ old' =>
        rw [hval] at hget
        have hb'_eq : b' = (b.set pref (r + 1)).set (firstZero b) (old' + 1) := by
          simp only [b', backStep_succ hget]
          rw [firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)]
        have hget_fz : b'.getD (firstZero b) 0 = b.getD pref 0 := by
          rw [hb'_eq, getD_set_eq _ _ _ (by simp [hblen]; exact hfz_lt), hval]
        have hget_pref : b'.getD pref 0 = r + 1 := by
          have hne : pref ≠ firstZero b := by rcases htouch with hpi | hpj | hpk <;> omega
          rw [hb'_eq, getD_set_ne _ _ _ _ hne, getD_set_eq _ _ _ (by omega)]
        have hget_other : ∀ q, q < firstZero b → q ≠ pref → b'.getD q 0 = b.getD q 0 := by
          intro q hq hqne
          rw [hb'_eq, getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hqne]
        have hbi_le : b.getD i 0 ≤ r := hb.2.1 i (by omega)
        have hbj_le : b.getD j 0 ≤ r := hb.2.1 j (by omega)
        have hbk_le : b.getD k 0 ≤ r := hb.2.1 k (by omega)
        rcases horder with ⟨hki, hij_v⟩ | ⟨hjk_v, hki⟩
        · -- 231 pattern: b[k] < b[i] < b[j]
          rcases htouch with hpi | hpj | hpk
          · subst pref
            refine ⟨j, k, firstZero b, hjk, hkfz, hfz_gt, Or.inr ?_⟩
            rw [hget_other j (by omega) (by omega), hget_other k hkfz (by omega), hget_fz]
            omega
          · subst pref
            refine ⟨i, j, k, hij, hjk, by omega, Or.inl ?_⟩
            rw [hget_other i (by omega) (by omega), hget_pref, hget_other k hkfz (by omega)]
            omega
          · subst pref
            refine ⟨i, j, firstZero b, hij, by omega, hfz_gt, Or.inl ?_⟩
            rw [hget_other i (by omega) (by omega), hget_other j (by omega) (by omega), hget_fz]
            omega
        · -- 312 pattern: b[j] < b[k] < b[i]
          rcases htouch with hpi | hpj | hpk
          · subst pref
            refine ⟨i, j, k, hij, hjk, by omega, Or.inr ?_⟩
            rw [hget_pref, hget_other j (by omega) (by omega), hget_other k hkfz (by omega)]
            omega
          · subst pref
            refine ⟨i, j, k, hij, hjk, by omega, Or.inl ?_⟩
            rw [hget_other i (by omega) (by omega), hget_pref, hget_other k hkfz (by omega)]
            omega
          · subst pref
            refine ⟨i, j, firstZero b, hij, by omega, hfz_gt, Or.inr ?_⟩
            rw [hget_other i (by omega) (by omega), hget_other j (by omega) (by omega), hget_fz]
            omega
  · -- pref ∉ {i, j, k}: b' agrees with b on {i, j, k}
    have hsame : ∀ q, q < firstZero b → q ≠ pref → b'.getD q 0 = b.getD q 0 := by
      intro q hq hqne
      have hget := getD_eq_getElem?_some b pref (by omega)
      cases hval : b.getD pref 0 with
      | zero =>
          rw [hval] at hget
          simp only [b', backStep_zero hget]
          exact getD_set_ne _ _ _ _ hqne
      | succ old' =>
          rw [hval] at hget
          simp only [b', backStep_succ hget]
          rw [firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)]
          rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hqne]
    refine ⟨i, j, k, hij, hjk, by omega, ?_⟩
    rw [hsame i (by omega) (by omega), hsame j (by omega) (by omega), hsame k hkfz (by omega)]
    exact horder

theorem hasForbiddenPattern_backRunAux {n r : Nat} {b s : List Nat}
    (hb : ValidBoard n r b) (hlen : r + s.length ≤ n) (hs : ∀ a ∈ s, a < n)
    (hpat : HasForbiddenPattern b) :
    HasForbiddenPattern (Spec.backRunAux b (r + 1) s) := by
  induction s generalizing r b with
  | nil => exact hpat
  | cons a as ih =>
      simp only [Spec.backRunAux, List.length_cons] at hlen ⊢
      have ha : a < n := hs a (by simp)
      exact ih (validBoard_backStep hb (by omega) ha) (by omega)
        (fun x hx => hs x (by simp [hx])) (hasForbiddenPattern_backStep hb (by omega) ha hpat)

theorem not_hasForbiddenPattern_targetPerm_zero (n : Nat) :
    ¬ HasForbiddenPattern (Spec.targetPerm n 0) := by
  rintro ⟨i, j, k, hij, hjk, hkfz, horder⟩
  have hlen : (Spec.targetPerm n 0).length = n := length_targetPerm n 0 (Nat.zero_le n)
  have hfz_le : firstZero (Spec.targetPerm n 0) ≤ n := by
    have h1 := firstZero_le_length (Spec.targetPerm n 0); omega
  rw [getD_targetPerm n 0 i (Nat.zero_le n) (by omega),
      getD_targetPerm n 0 j (Nat.zero_le n) (by omega),
      getD_targetPerm n 0 k (Nat.zero_le n) (by omega)] at horder
  simp at horder
  omega

theorem not_hasForbiddenPattern_of_reach_rev {n r : Nat} {b s : List Nat}
    (hb : ValidBoard n r b) (hlen : r + s.length ≤ n) (hs : ∀ a ∈ s, a < n)
    (hreach : Spec.backRunAux b (r + 1) s = Spec.targetPerm n 0) :
    ¬ HasForbiddenPattern b := by
  intro hpat
  have h := hasForbiddenPattern_backRunAux hb hlen hs hpat
  rw [hreach] at h
  exact not_hasForbiddenPattern_targetPerm_zero n h

/-- Core consequence of Lemma 3.14: if car `1` is parked at a spot `g` with `0 < g < n - 1`
and no empty spots before `g` (`g < firstZero b`), then `b` can never reach `targetPerm n 0`. -/
theorem car1_at_pos_lt_firstZero_impossible {n r g : Nat} {b s : List Nat}
    (hb : ValidBoard n r b) (hr : r < n) (hg0 : 0 < g) (hgn : g < n - 1)
    (hgfz : g < firstZero b) (hbg : b.getD g 0 = 1)
    (hslen : r + s.length = n) (hs : ∀ a ∈ s, a < n)
    (hreach : Spec.backRunAux b (r + 1) s = Spec.targetPerm n 0) : False := by
  induction s generalizing r b with
  | nil =>
      simp at hslen; omega
  | cons pref rest ih =>
      simp only [Spec.backRunAux, List.length_cons] at hslen hreach
      have hpref : pref < n := hs pref (by simp)
      have hb1 := validBoard_backStep hb hr hpref
      have hblen : b.length = n := hb.1
      by_cases hpg : pref = g
      · subst pref
        have hfz_lt : firstZero b < n := firstZero_lt_of_valid hb hr
        have hfz_gt : firstZero b < firstZero (Spec.backStep b (r + 1) g) :=
          firstZero_backStep_gt_of_occ hb hr hpref (by omega)
        have hget : b[g]? = some 1 := by
          rw [getD_eq_getElem?_some b g (by omega), hbg]
        have hstep : Spec.backStep b (r + 1) g = (b.set g (r + 1)).set (firstZero b) 1 := by
          rw [backStep_succ hget, firstZero_set_nonzero b g (r + 1) (by omega) (by omega) (by omega)]
        have hb0_ne0 : b.getD 0 0 ≠ 0 := getD_lt_firstZero b (by omega)
        have hb0_ne1 : b.getD 0 0 ≠ 1 := by
          intro h1
          rcases hb.2.2 1 (by omega) (by
            have hle := hb.2.1 g (by omega); omega) with ⟨p, _, _, huniq⟩
          have := (huniq 0 (by omega) h1).trans (huniq g (by omega) hbg).symm
          omega
        have hb0_le : b.getD 0 0 ≤ r := hb.2.1 0 (by omega)
        have hpat : HasForbiddenPattern (Spec.backStep b (r + 1) g) := by
          refine ⟨0, g, firstZero b, hg0, hgfz, hfz_gt, Or.inl ?_⟩
          rw [hstep, getD_set_eq _ _ _ (by simp [hblen]; exact hfz_lt),
              getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
              getD_set_ne _ _ _ _ (by omega), getD_set_eq _ _ _ (by omega)]
          omega
        exact not_hasForbiddenPattern_of_reach_rev hb1 (by omega)
          (fun a ha => hs a (by simp [ha])) hreach hpat
      · have hfz_ge : firstZero b ≤ firstZero (Spec.backStep b (r + 1) pref) :=
          firstZero_backStep_ge hb hr hpref
        have hb1g : (Spec.backStep b (r + 1) pref).getD g 0 = 1 := by
          have hget := getD_eq_getElem?_some b pref (by omega)
          cases hval : b.getD pref 0 with
          | zero =>
              rw [hval] at hget
              rw [backStep_zero hget, getD_set_ne _ _ _ _ (Ne.symm hpg), hbg]
          | succ old' =>
              rw [hval] at hget
              rw [backStep_succ hget, firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)]
              rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (Ne.symm hpg), hbg]
        by_cases hfin : r + 1 = n
        · have hrest_nil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => simp at hslen; omega
          subst rest
          simp only [Spec.backRunAux] at hreach
          rw [hreach, getD_targetPerm n 0 g (Nat.zero_le n) (by omega)] at hb1g
          simp at hb1g; omega
        · exact ih hb1 (by omega) (by omega) hb1g (by omega)
            (fun a ha => hs a (by simp [ha])) hreach

/-! ### Board simulation helpers: `wrapMiddle` and no-bump prefix -/

/-- Embed an `m`-spot board into an `(m + 2)`-spot board with car `1` at spot `0`,
all car labels shifted up by `1` in spots `1..m`, and spot `m + 1` empty (`0`). -/
def wrapMiddle (b : List Nat) : List Nat :=
  1 :: (b.map (fun x => if x == 0 then 0 else x + 1) ++ [0])

theorem length_wrapMiddle (b : List Nat) : (wrapMiddle b).length = b.length + 2 := by
  simp [wrapMiddle]

theorem getD_wrapMiddle_zero (b : List Nat) : (wrapMiddle b).getD 0 0 = 1 := by
  simp [wrapMiddle]

theorem getD_wrapMiddle_mid (b : List Nat) (i : Nat) (hi : i < b.length) :
    (wrapMiddle b).getD (i + 1) 0 =
      let x := b.getD i 0
      if x == 0 then 0 else x + 1 := by
  change ((1 :: (b.map (fun x => if x == 0 then 0 else x + 1) ++ [0]))[i + 1]?).getD 0 = _
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp; exact hi),
      List.getElem?_map, getD_eq_getElem?_some b i hi]
  rfl

theorem getD_wrapMiddle_last (b : List Nat) : (wrapMiddle b).getD (b.length + 1) 0 = 0 := by
  change ((1 :: (b.map (fun x => if x == 0 then 0 else x + 1) ++ [0]))[b.length + 1]?).getD 0 = 0
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

theorem firstZero_wrapMiddle {b : List Nat} (hlt : firstZero b < b.length) :
    firstZero (wrapMiddle b) = firstZero b + 1 := by
  apply firstZero_eq_of_spec
  · intro q hq
    cases q with
    | zero => rw [getD_wrapMiddle_zero]; omega
    | succ q' =>
        rw [getD_wrapMiddle_mid b q' (by omega)]
        have hne := getD_lt_firstZero b (q := q') (by omega)
        have hbf : (b.getD q' 0 == 0) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [length_wrapMiddle]; omega
  · rw [getD_wrapMiddle_mid b (firstZero b) hlt, getD_firstZero b hlt]; simp

theorem firstZero_wrapMiddle_full {m : Nat} {b : List Nat} (hb : ValidBoard m m b) :
    firstZero (wrapMiddle b) = m + 1 := by
  have hfz : firstZero b = m := firstZero_full_valid hb
  apply firstZero_eq_of_spec
  · intro q hq
    cases q with
    | zero => rw [getD_wrapMiddle_zero]; omega
    | succ q' =>
        rw [getD_wrapMiddle_mid b q' (by rw [hb.1]; omega)]
        have hne := getD_lt_firstZero b (q := q') (by omega)
        have hbf : (b.getD q' 0 == 0) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [length_wrapMiddle, hb.1]; omega
  · rw [← hb.1, getD_wrapMiddle_last]

theorem backStep_wrapMiddle {m r pref : Nat} {b : List Nat}
    (hb : ValidBoard m r b) (hr : r < m) (hpref : pref < m) :
    Spec.backStep (wrapMiddle b) (r + 2) (pref + 1) = wrapMiddle (Spec.backStep b (r + 1) pref) := by
  have hblen : b.length = m := hb.1
  have hfz : firstZero b < m := firstZero_lt_of_valid hb hr
  have hgetb := getD_eq_getElem?_some b pref (by omega)
  have hgetw : (wrapMiddle b)[pref + 1]? = some (if b.getD pref 0 == 0 then 0 else b.getD pref 0 + 1) := by
    rw [getD_eq_getElem?_some (wrapMiddle b) (pref + 1) (by rw [length_wrapMiddle, hblen]; omega),
        getD_wrapMiddle_mid b pref (by omega)]
  cases hval : b.getD pref 0 with
  | zero =>
      rw [hval] at hgetb hgetw
      simp only [beq_self_eq_true, ↓reduceIte] at hgetw
      rw [backStep_zero hgetb, backStep_zero hgetw]
      apply list_ext_getD _ _ (by simp [length_wrapMiddle, hblen])
      intro i hi
      simp only [List.length_set, length_wrapMiddle, hblen] at hi
      cases i with
      | zero =>
          rw [getD_set_ne _ _ _ _ (by omega), getD_wrapMiddle_zero, getD_wrapMiddle_zero]
      | succ i' =>
          by_cases him : i' < m
          · rw [getD_wrapMiddle_mid _ i' (by simp [hblen]; exact him)]
            by_cases hip : i' = pref
            · subst i'
              rw [getD_set_eq _ _ _ (by rw [length_wrapMiddle, hblen]; omega),
                  getD_set_eq _ _ _ (by omega)]
              have hbf : (r + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hip,
                  getD_wrapMiddle_mid b i' (by omega)]
          · have hieq : i' = m := by omega
            subst i'
            rw [getD_set_ne _ _ _ _ (by omega), ← hblen, getD_wrapMiddle_last]
            have hlen_s : (b.set pref (r + 1)).length = b.length := by simp
            rw [← hlen_s, getD_wrapMiddle_last]
  | succ old' =>
      rw [hval] at hgetb hgetw
      have hbf_old : (old' + 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [hbf_old, Bool.false_eq_true, ↓reduceIte] at hgetw
      rw [backStep_succ hgetb, backStep_succ hgetw]
      have hfz1 : firstZero (b.set pref (r + 1)) = firstZero b :=
        firstZero_set_nonzero b pref (r + 1) (by omega) (by rw [hval]; omega) (by omega)
      have hfz_w : firstZero (wrapMiddle b) = firstZero b + 1 :=
        firstZero_wrapMiddle (by omega)
      have hfz2 : firstZero ((wrapMiddle b).set (pref + 1) (r + 2)) = firstZero b + 1 := by
        rw [firstZero_set_nonzero (wrapMiddle b) (pref + 1) (r + 2)
          (by rw [length_wrapMiddle, hblen]; omega)
          (by rw [getD_wrapMiddle_mid b pref (by omega), hval]; dsimp only; rw [hbf_old]; simp)
          (by omega), hfz_w]
      rw [hfz1, hfz2]
      apply list_ext_getD _ _ (by simp [length_wrapMiddle, hblen])
      intro i hi
      simp only [List.length_set, length_wrapMiddle, hblen] at hi
      cases i with
      | zero =>
          rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
              getD_wrapMiddle_zero, getD_wrapMiddle_zero]
      | succ i' =>
          by_cases him : i' < m
          · rw [getD_wrapMiddle_mid _ i' (by simp [hblen]; exact him)]
            by_cases hifz : i' = firstZero b
            · subst i'
              rw [getD_set_eq _ _ _ (by simp [length_wrapMiddle, hblen]; omega),
                  getD_set_eq _ _ _ (by simp [hblen]; omega)]
              simp only [hbf_old, Bool.false_eq_true, ↓reduceIte]
            · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hifz]
              by_cases hip : i' = pref
              · subst i'
                rw [getD_set_eq _ _ _ (by rw [length_wrapMiddle, hblen]; omega),
                    getD_set_eq _ _ _ (by omega)]
                have hbf : (r + 1 == 0) = false := beq_false_of_ne (by omega)
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ hip,
                    getD_wrapMiddle_mid b i' (by omega)]
          · have hieq : i' = m := by omega
            subst i'
            rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
                ← hblen, getD_wrapMiddle_last]
            have hlen_s : ((b.set pref (r + 1)).set (firstZero b) (old' + 1)).length = b.length := by simp
            rw [← hlen_s, getD_wrapMiddle_last]

theorem backRunAux_wrapMiddle {m r : Nat} {b s : List Nat}
    (hb : ValidBoard m r b) (hlen : r + s.length ≤ m) (hs : ∀ a ∈ s, a < m) :
    Spec.backRunAux (wrapMiddle b) (r + 2) (s.map (· + 1)) =
      wrapMiddle (Spec.backRunAux b (r + 1) s) := by
  induction s generalizing r b with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, Spec.backRunAux, List.length_cons] at hlen ⊢
      have ha : a < m := hs a (by simp)
      rw [backStep_wrapMiddle hb (by omega) ha]
      exact ih (validBoard_backStep hb (by omega) ha) (by omega) (fun x hx => hs x (by simp [hx]))

theorem backStep_wrapMiddle_final {m : Nat} {b0 : List Nat} (hb0 : ValidBoard m m b0) :
    Spec.backStep (wrapMiddle b0) (m + 2) 0 =
      (m + 2) :: (b0.map (fun x => if x == 0 then 0 else x + 1) ++ [1]) := by
  have hfz : firstZero (wrapMiddle b0) = m + 1 := firstZero_wrapMiddle_full hb0
  have hget : (wrapMiddle b0)[0]? = some 1 := by simp [wrapMiddle]
  rw [backStep_succ hget]
  have hfz1 : firstZero ((wrapMiddle b0).set 0 (m + 2)) = m + 1 := by
    rw [firstZero_set_nonzero (wrapMiddle b0) 0 (m + 2) (by rw [length_wrapMiddle]; omega)
      (by rw [getD_wrapMiddle_zero]; omega) (by omega), hfz]
  rw [hfz1]
  apply list_ext_getD _ _ (by simp [length_wrapMiddle, hb0.1])
  intro i hi
  simp only [List.length_set, length_wrapMiddle, hb0.1] at hi
  cases i with
  | zero =>
      rw [getD_set_ne _ _ _ _ (by omega), getD_set_eq _ _ _ (by rw [length_wrapMiddle]; omega)]
      simp
  | succ i' =>
      by_cases him : i' < m
      · rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega),
            getD_wrapMiddle_mid b0 i' (by rw [hb0.1]; exact him)]
        change _ = (((m + 2) :: (b0.map (fun x => if x == 0 then 0 else x + 1) ++ [1]))[i' + 1]?).getD 0
        rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp [hb0.1]; exact him),
            List.getElem?_map, getD_eq_getElem?_some b0 i' (by rw [hb0.1]; exact him)]
        rfl
      · have hieq : i' = m := by omega
        subst i'
        rw [getD_set_eq _ _ _ (by simp [length_wrapMiddle, hb0.1])]
        change 1 = (((m + 2) :: (b0.map (fun x => if x == 0 then 0 else x + 1) ++ [1]))[m + 1]?).getD 0
        rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp [hb0.1])]
        simp [hb0.1]

theorem wrapMiddle_final_eq_targetPerm_iff {m : Nat} {b0 : List Nat} (hb0 : ValidBoard m m b0) :
    Spec.backStep (wrapMiddle b0) (m + 2) 0 = Spec.targetPerm (m + 2) 0 ↔
      b0 = Spec.targetPerm m 0 := by
  rw [backStep_wrapMiddle_final hb0]
  have hfz0 : firstZero b0 = m := firstZero_full_valid hb0
  constructor
  · intro heq
    apply list_ext_getD _ _ (by rw [hb0.1, length_targetPerm m 0 (Nat.zero_le m)])
    intro i hi
    rw [hb0.1] at hi
    have hg : (((m + 2) :: (b0.map (fun x => if x == 0 then 0 else x + 1) ++ [1])).getD (i + 1) 0) =
        (Spec.targetPerm (m + 2) 0).getD (i + 1) 0 := by rw [heq]
    have hlhs : (((m + 2) :: (b0.map (fun x => if x == 0 then 0 else x + 1) ++ [1])).getD (i + 1) 0) =
        b0.getD i 0 + 1 := by
      change (((m + 2) :: (b0.map (fun x => if x == 0 then 0 else x + 1) ++ [1]))[i + 1]?).getD 0 = _
      rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp [hb0.1]; exact hi),
          List.getElem?_map, getD_eq_getElem?_some b0 i (by rw [hb0.1]; exact hi)]
      have hne : b0.getD i 0 ≠ 0 := getD_lt_firstZero b0 (by omega)
      have hbf : (b0.getD i 0 == 0) = false := beq_false_of_ne hne
      simp only [Option.map_some, Option.getD_some, hbf, Bool.false_eq_true, ↓reduceIte]
    rw [hlhs, getD_targetPerm (m + 2) 0 (i + 1) (Nat.zero_le _) (by omega)] at hg
    rw [getD_targetPerm m 0 i (Nat.zero_le _) hi]
    simp at hg ⊢; omega
  · intro hb0_eq
    subst hb0_eq
    apply list_ext_getD _ _ (by
      simp [length_targetPerm m 0 (Nat.zero_le m), length_targetPerm (m + 2) 0 (Nat.zero_le _)])
    intro i hi
    simp only [List.length_cons, List.length_append, List.length_map,
      length_targetPerm m 0 (Nat.zero_le m), List.length_nil] at hi
    rw [getD_targetPerm (m + 2) 0 i (Nat.zero_le _) (by omega)]
    cases i with
    | zero => simp
    | succ i' =>
        by_cases him : i' < m
        · change (((m + 2) :: ((Spec.targetPerm m 0).map (fun x => if x == 0 then 0 else x + 1) ++ [1]))[i' + 1]?).getD 0 = _
          rw [List.getElem?_cons_succ,
              List.getElem?_append_left (by simp [length_targetPerm m 0 (Nat.zero_le m)]; exact him),
              List.getElem?_map,
              getD_eq_getElem?_some _ i' (by rw [length_targetPerm m 0 (Nat.zero_le m)]; exact him),
              getD_targetPerm m 0 i' (Nat.zero_le m) him]
          have hbf : (m - i' == 0) = false := beq_false_of_ne (by omega)
          simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Option.map_some, Option.getD_some,
            hbf, Bool.false_eq_true]
          omega
        · have hieq : i' = m := by omega
          subst i'
          change (((m + 2) :: ((Spec.targetPerm m 0).map (fun x => if x == 0 then 0 else x + 1) ++ [1]))[m + 1]?).getD 0 = _
          rw [List.getElem?_cons_succ,
              List.getElem?_append_right (by simp [length_targetPerm m 0 (Nat.zero_le m)])]
          simp [length_targetPerm m 0 (Nat.zero_le m)]

/-- If `u` has length `r ≤ n` with entries `< n` and `firstZero (backRunAux (replicate n 0) 1 u) = 0`,
then `0 ∉ u`, `u.Nodup`, and every `i < u.length` has car `i + 1` sitting at spot `u[i]`,
while all other spots are `0`. -/
theorem no_bump_of_firstZero_zero {n : Nat} (u : List Nat)
    (hlen : u.length ≤ n) (hu : ∀ a ∈ u, a < n)
    (hfz : firstZero (Spec.backRunAux (List.replicate n 0) 1 u) = 0) :
    (∀ a ∈ u, 0 < a) ∧ u.Nodup ∧
    (∀ i, i < u.length → (Spec.backRunAux (List.replicate n 0) 1 u).getD (u.getD i 0) 0 = i + 1) ∧
    (∀ q, q < n → q ∉ u → (Spec.backRunAux (List.replicate n 0) 1 u).getD q 0 = 0) := by
  induction u using list_reverse_ind with
  | hnil =>
      refine ⟨by simp, List.nodup_nil, by simp, ?_⟩
      intro q hq _
      simp [Spec.backRunAux, List.getD, hq]
  | hsnoc u' a ih =>
      simp only [List.length_append, List.length_singleton] at hlen
      have hu' : ∀ x ∈ u', x < n := fun x hx => hu x (by simp [hx])
      have ha : a < n := hu a (by simp)
      let b' := Spec.backRunAux (List.replicate n 0) 1 u'
      have hb'v : ValidBoard n u'.length b' := by
        have h1 := validBoard_backRunAux (validBoard_replicate_zero n) u' hu' (by omega)
        simpa [b'] using h1
      have hstep : Spec.backRunAux (List.replicate n 0) 1 (u' ++ [a]) = Spec.backStep b' (u'.length + 1) a := by
        rw [backRunAux_append, Nat.add_comm 1 u'.length]; rfl
      rw [hstep] at hfz ⊢
      have hba_zero : b'.getD a 0 = 0 := by
        by_cases h0 : b'.getD a 0 = 0
        · exact h0
        · exfalso
          have hgt := firstZero_backStep_gt_of_occ hb'v (by omega) ha h0
          omega
      have hget : b'[a]? = some 0 := by
        rw [getD_eq_getElem?_some b' a (by rw [hb'v.1]; exact ha), hba_zero]
      have hset : Spec.backStep b' (u'.length + 1) a = b'.set a (u'.length + 1) :=
        backStep_zero hget
      rw [hset] at hfz ⊢
      have ha_pos : 0 < a := by
        by_cases h0 : a = 0
        · subst a
          have hz := getD_firstZero (b'.set 0 (u'.length + 1)) (by simp [hb'v.1]; omega)
          rw [hfz, getD_set_eq _ _ _ (by rw [hb'v.1]; omega)] at hz
          omega
        · omega
      have hfz' : firstZero b' = 0 := by
        have hz := getD_firstZero (b'.set a (u'.length + 1)) (by simp [hb'v.1]; omega)
        rw [hfz, getD_set_ne _ _ _ _ (by omega)] at hz
        apply firstZero_eq_of_spec
        · intro q hq; omega
        · rw [hb'v.1]; omega
        · exact hz
      rcases ih (by omega) hu' hfz' with ⟨hpos', hnd', hocc', hzero'⟩
      have ha_not_mem : a ∉ u' := by
        intro hm
        rcases List.getElem_of_mem hm with ⟨i, hi, hget_i⟩
        have h1 := hocc' i hi
        have h2 : u'.getD i 0 = a := by simp [List.getD, hi, hget_i]
        rw [h2] at h1
        change b'.getD a 0 = i + 1 at h1
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        simp at hx
        rcases hx with hx' | rfl
        · exact hpos' x hx'
        · exact ha_pos
      · rw [List.nodup_append]
        refine ⟨hnd', by simp, ?_⟩
        intro x hx y hy hxy
        simp at hy; subst hy; subst hxy
        exact ha_not_mem hx
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < u'.length
        · have hget_i : (u' ++ [a]).getD i 0 = u'.getD i 0 := by
            change ((u' ++ [a])[i]?).getD 0 = u'.getD i 0
            rw [List.getElem?_append_left hlt]; rfl
          rw [hget_i]
          have hne : u'.getD i 0 ≠ a := by
            intro heq
            have hm : a ∈ u' := by
              rw [← heq]
              exact List.mem_of_getElem? (getD_eq_getElem?_some u' i hlt)
            exact ha_not_mem hm
          rw [getD_set_ne _ _ _ _ hne]
          exact hocc' i hlt
        · have hieq : i = u'.length := by omega
          subst i
          have hget_i : (u' ++ [a]).getD u'.length 0 = a := by
            change ((u' ++ [a])[u'.length]?).getD 0 = a
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          rw [hget_i, getD_set_eq _ _ _ (by rw [hb'v.1]; exact ha)]
      · intro q hq hqnot
        simp at hqnot
        rw [getD_set_ne _ _ _ _ hqnot.2]
        exact hzero' q hq hqnot.1

/-- Conversely, running a `Nodup` list `u` of length `r ≤ m` with entries `< m` on an empty
`m`-board puts car `i + 1` at spot `u[i]` and `0` elsewhere. -/
theorem backRunAux_nodup_exact {m : Nat} (u : List Nat) (hu : ∀ a ∈ u, a < m) (hnd : u.Nodup) :
    (∀ i, i < u.length → (Spec.backRunAux (List.replicate m 0) 1 u).getD (u.getD i 0) 0 = i + 1) ∧
    (∀ q, q < m → q ∉ u → (Spec.backRunAux (List.replicate m 0) 1 u).getD q 0 = 0) := by
  induction u using list_reverse_ind with
  | hnil =>
      refine ⟨by simp, ?_⟩
      intro q hq _
      simp [Spec.backRunAux, List.getD, hq]
  | hsnoc u' a ih =>
      have hu' : ∀ x ∈ u', x < m := fun x hx => hu x (by simp [hx])
      have ha : a < m := hu a (by simp)
      rw [List.nodup_append] at hnd
      have ha_not : a ∉ u' := fun hm => hnd.2.2 a hm a (by simp) rfl
      rcases ih hu' hnd.1 with ⟨hocc', hzero'⟩
      let b' := Spec.backRunAux (List.replicate m 0) 1 u'
      have hb'len : b'.length = m := by rw [length_backRunAux, List.length_replicate]
      have hba0 : b'.getD a 0 = 0 := hzero' a ha ha_not
      have hstep : Spec.backRunAux (List.replicate m 0) 1 (u' ++ [a]) = b'.set a (u'.length + 1) := by
        rw [backRunAux_append, Nat.add_comm 1 u'.length]
        change Spec.backStep b' (u'.length + 1) a = _
        have hget : b'[a]? = some 0 := by rw [getD_eq_getElem?_some b' a (by omega), hba0]
        exact backStep_zero hget
      rw [hstep]
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < u'.length
        · have hget_i : (u' ++ [a]).getD i 0 = u'.getD i 0 := by
            change ((u' ++ [a])[i]?).getD 0 = u'.getD i 0
            rw [List.getElem?_append_left hlt]; rfl
          rw [hget_i]
          have hne : u'.getD i 0 ≠ a := by
            intro heq
            exact ha_not (heq ▸ List.mem_of_getElem? (getD_eq_getElem?_some u' i hlt))
          rw [getD_set_ne _ _ _ _ hne]
          exact hocc' i hlt
        · have hieq : i = u'.length := by omega
          subst i
          have hget_i : (u' ++ [a]).getD u'.length 0 = a := by
            change ((u' ++ [a])[u'.length]?).getD 0 = a
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          rw [hget_i, getD_set_eq _ _ _ (by omega)]
      · intro q hq hqnot
        simp at hqnot
        rw [getD_set_ne _ _ _ _ hqnot.2]
        exact hzero' q hq hqnot.1

/-! ### Structural lemmas for words yielding `targetPerm n 0` -/

theorem last_pref_eq_zero {n : Nat} (hn : 1 ≤ n) {w : List Nat}
    (hw : w ∈ Spec.allWords n n) (hout : Spec.backOutcome n w = Spec.targetPerm n 0) :
    w.getD (n - 1) 0 = 0 := by
  rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
  let u := w.take (n - 1)
  let last := w.getD (n - 1) 0
  have hulen : u.length = n - 1 := by simp [u, hwlen]
  have hsplit : w = u ++ [last] := by
    apply list_ext_getD _ _ (by simp [u, hwlen]; omega)
    intro i hi
    rw [hwlen] at hi
    by_cases hlt : i < n - 1
    · change w.getD i 0 = ((w.take (n - 1) ++ [last])[i]?).getD 0
      rw [List.getElem?_append_left (by simp [hwlen]; exact hlt)]
      simp [List.getD, List.getElem?_take_of_lt hlt]
    · have hieq : i = n - 1 := by omega
      subst i
      change w.getD (n - 1) 0 = ((w.take (n - 1) ++ [last])[n - 1]?).getD 0
      rw [List.getElem?_append_right (by simp [hwlen])]
      simp [hwlen, last]
  have hlast_lt : last < n := hwin last (by rw [hsplit]; simp)
  have hval : (Spec.backOutcome n w).getD last 0 = n := by
    unfold Spec.backOutcome
    rw [hsplit, backRunAux_append, hulen]
    have heq : 1 + (n - 1) = n := by omega
    rw [heq]
    change (Spec.backStep (Spec.backRunAux (List.replicate n 0) 1 u) n last).getD last 0 = n
    exact backStep_getD_pref (by omega) (by rw [length_backRunAux, List.length_replicate]; exact hlast_lt)
  rw [hout, getD_targetPerm n 0 last (Nat.zero_le n) hlast_lt] at hval
  simp at hval; omega

/-- If `b` has car `1` at spot `0`, `r < n`, and `s` reaches `targetPerm n 0` from `b`,
then no element of `s.take (n - 1 - r)` is `0` or `n - 1`. -/
theorem mid_prefs_in_range_of_car1_at_zero {n r : Nat} (hn : 3 ≤ n) {b s : List Nat}
    (hb : ValidBoard n r b) (hr : 1 ≤ r) (hrn : r < n) (hb0 : b.getD 0 0 = 1)
    (hslen : r + s.length = n) (hs : ∀ a ∈ s, a < n)
    (hreach : Spec.backRunAux b (r + 1) s = Spec.targetPerm n 0) :
    ∀ a ∈ s.take (n - 1 - r), 0 < a ∧ a < n - 1 := by
  have hno0 : ∀ (r' : Nat) (b' s' : List Nat),
      ValidBoard n r' b' → 1 ≤ r' → r' < n → b'.getD 0 0 = 1 →
      r' + s'.length = n → (∀ a ∈ s', a < n) →
      Spec.backRunAux b' (r' + 1) s' = Spec.targetPerm n 0 →
      ∀ a ∈ s'.take (n - 1 - r'), 0 < a := by
    intro r' b' s'
    induction s' generalizing r' b' with
    | nil => intro _ _ _ _ _ _ _ a ha; simp at ha
    | cons pref rest ih =>
        intro hb' hr1' hrn' hb0' hslen' hs' hreach' a ha
        by_cases hfin : r' = n - 1
        · have hz : n - 1 - r' = 0 := by omega
          rw [hz] at ha; simp at ha
        · have hsub : n - 1 - r' = (n - 1 - (r' + 1)) + 1 := by omega
          rw [hsub, List.take_succ_cons, List.mem_cons] at ha
          have hpref_lt : pref < n := hs' pref (by simp)
          have hpref_pos : 0 < pref := by
            by_cases hp0 : pref = 0
            · subst pref
              exfalso
              have hfz_pos : 0 < firstZero b' := by
                by_cases h0 : firstZero b' = 0
                · have hz := getD_firstZero b' (by rw [hb'.1]; omega)
                  rw [h0] at hz; omega
                · omega
              have hfz_lt : firstZero b' < n - 1 := by
                have := firstZero_le_r hb'; omega
              have hget : b'[0]? = some 1 := by
                rw [getD_eq_getElem?_some b' 0 (by rw [hb'.1]; omega), hb0']
              have hstep : Spec.backStep b' (r' + 1) 0 = (b'.set 0 (r' + 1)).set (firstZero b') 1 := by
                rw [backStep_succ hget, firstZero_set_nonzero b' 0 (r' + 1) (by rw [hb'.1]; omega) (by omega) (by omega)]
              have hfz_gt := firstZero_backStep_gt_of_occ hb' hrn' hpref_lt (by omega)
              have hb1g : (Spec.backStep b' (r' + 1) 0).getD (firstZero b') 0 = 1 := by
                rw [hstep, getD_set_eq _ _ _ (by simp [hb'.1]; omega)]
              simp only [Spec.backRunAux, List.length_cons] at hslen' hreach'
              exact car1_at_pos_lt_firstZero_impossible
                (validBoard_backStep hb' hrn' hpref_lt) (by omega) hfz_pos hfz_lt hfz_gt hb1g
                (by omega) (fun x hx => hs' x (by simp [hx])) hreach'
            · omega
          rcases ha with rfl | hrest
          · exact hpref_pos
          · simp only [Spec.backRunAux, List.length_cons] at hslen' hreach'
            have hb1' := validBoard_backStep hb' hrn' hpref_lt
            have hb10 : (Spec.backStep b' (r' + 1) pref).getD 0 0 = 1 := by
              have hget := getD_eq_getElem?_some b' pref (by rw [hb'.1]; omega)
              have hfz_pos : 0 < firstZero b' := by
                by_cases h0 : firstZero b' = 0
                · have hz := getD_firstZero b' (by rw [hb'.1]; omega)
                  rw [h0] at hz; omega
                · omega
              cases hval : b'.getD pref 0 with
              | zero =>
                  rw [hval] at hget
                  rw [backStep_zero hget, getD_set_ne _ _ _ _ (by omega), hb0']
              | succ old' =>
                  rw [hval] at hget
                  rw [backStep_succ hget, firstZero_set_nonzero b' pref (r' + 1) (by rw [hb'.1]; omega) (by rw [hval]; omega) (by omega)]
                  rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega), hb0']
            exact ih (r' + 1) (Spec.backStep b' (r' + 1) pref) hb1' (by omega) (by omega) hb10
              (by omega) (fun x hx => hs' x (by simp [hx])) hreach' a hrest
  have hno_last : ∀ a ∈ s.take (n - 1 - r), a < n - 1 := by
    intro a ha
    have ha_lt : a < n := hs a (List.mem_of_mem_take ha)
    by_cases heq : a = n - 1
    · subst a
      exfalso
      let s1 := s.take (n - 1 - r)
      let last := s.getD (n - 1 - r) 0
      have hs1_len : s1.length = n - 1 - r := by simp [s1]; omega
      have hsplit : s = s1 ++ [last] := by
        apply list_ext_getD _ _ (by simp [s1]; omega)
        intro i hi
        by_cases hlt : i < n - 1 - r
        · change s.getD i 0 = ((s1 ++ [last])[i]?).getD 0
          rw [List.getElem?_append_left (by omega)]
          simp [s1, List.getD, List.getElem?_take_of_lt hlt]
        · have hieq : i = n - 1 - r := by omega
          subst i
          change s.getD (n - 1 - r) 0 = ((s1 ++ [last])[n - 1 - r]?).getD 0
          rw [List.getElem?_append_right (by omega)]
          simp [hs1_len, last]
      let b_pre := Spec.backRunAux b (r + 1) s1
      have hvb_pre : ValidBoard n (n - 1) b_pre := by
        have h1 := validBoard_backRunAux hb s1 (fun x hx => hs x (List.mem_of_mem_take hx)) (by omega)
        have h2 : r + s1.length = n - 1 := by omega
        rw [h2] at h1; exact h1
      have hb_pre_gt : r < b_pre.getD (n - 1) 0 :=
        backRunAux_mem_pref_gt ha (b := b) (r := r) (by rw [hb.1]; omega)
      have hfz_lt : firstZero b_pre < n - 1 := by
        have hle := firstZero_le_r hvb_pre
        by_cases heq_fz : firstZero b_pre = n - 1
        · have hz := getD_firstZero b_pre (by rw [hvb_pre.1]; omega)
          rw [heq_fz] at hz; omega
        · omega
      have hstep_final : Spec.backStep b_pre n last = Spec.targetPerm n 0 := by
        rw [hsplit, backRunAux_append] at hreach
        have heq_r : r + 1 + s1.length = n := by omega
        rw [heq_r] at hreach
        exact hreach
      have hlast_lt : last < n := hs last (by rw [hsplit]; simp)
      have hlast_zero : last = 0 := by
        have hval := backStep_getD_pref (b := b_pre) (car := n) (pref := last) (by omega) (by rw [hvb_pre.1]; exact hlast_lt)
        rw [hstep_final, getD_targetPerm n 0 last (Nat.zero_le n) hlast_lt] at hval
        simp at hval; omega
      rw [hlast_zero] at hstep_final
      have hunch : (Spec.backStep b_pre n 0).getD (n - 1) 0 = b_pre.getD (n - 1) 0 := by
        have hget := getD_eq_getElem?_some b_pre 0 (by rw [hvb_pre.1]; omega)
        cases hval : b_pre.getD 0 0 with
        | zero =>
            rw [hval] at hget
            rw [backStep_zero hget, getD_set_ne _ _ _ _ (by omega)]
        | succ old' =>
            rw [hval] at hget
            rw [backStep_succ hget, firstZero_set_nonzero b_pre 0 n (by rw [hvb_pre.1]; omega) (by rw [hval]; omega) (by omega)]
            rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
      rw [hstep_final, getD_targetPerm n 0 (n - 1) (Nat.zero_le n) (by omega)] at hunch
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hunch
      omega
    · omega
  intro a ha
  exact ⟨hno0 r b s hb hr hrn hb0 hslen hs hreach a ha, hno_last a ha⟩

/-- When `0 < w[0] < n - 1` and `backOutcome n w = targetPerm n 0`, let `k = distinctPrefixLen w`.
Then `1 ≤ k ≤ n - 2`, `w[k] = w[0]`, `w[n - 1] = 0`, and all entries of `(w.tail).take (n - 2)`
lie in `{1, ..., n - 2}`. -/
theorem case3_structure {n : Nat} (hn : 3 ≤ n) {w : List Nat}
    (hw : w ∈ Spec.allWords n n) (hout : Spec.backOutcome n w = Spec.targetPerm n 0)
    (hw0_pos : 0 < w.getD 0 0) (hw0_lt : w.getD 0 0 < n - 1) :
    let k := distinctPrefixLen w
    1 ≤ k ∧ k ≤ n - 2 ∧
    w.getD k 0 = w.getD 0 0 ∧
    w.getD (n - 1) 0 = 0 ∧
    (∀ a ∈ (w.tail).take (n - 2), 0 < a ∧ a < n - 1) ∧
    (k ≤ distinctPrefixLen ((w.tail).take (n - 2))) := by
  rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
  let p := w.getD 0 0
  have hp_lt : p < n := by omega
  have hlast0 : w.getD (n - 1) 0 = 0 := last_pref_eq_zero (by omega) hw hout
  have hex_rep : ∃ m, 1 ≤ m ∧ m ≤ n - 2 ∧ w.getD m 0 = p := by
    by_cases h : ∃ m, 1 ≤ m ∧ m ≤ n - 2 ∧ w.getD m 0 = p
    · exact h
    · exfalso
      have hstay : ∀ (t : Nat), 1 ≤ t → t ≤ n →
          (Spec.backRunAux (List.replicate n 0) 1 (w.take t)).getD p 0 = 1 := by
        intro t ht1 htn
        induction t with
        | zero => omega
        | succ t ih =>
            by_cases ht0 : t = 0
            · subst t
              have htake1 : w.take 1 = [p] := by
                cases w with
                | nil => simp at hwlen; omega
                | cons a _ => rfl
              rw [htake1]
              simp only [Spec.backRunAux]
              have h0 : (List.replicate n 0)[p]? = some 0 := by simp [hp_lt]
              rw [backStep_zero h0, getD_set_eq _ _ _ (by simp; omega)]
            · have hprev := ih (by omega) (by omega)
              have htake_s : w.take (t + 1) = w.take t ++ [w.getD t 0] := by
                rw [List.take_add_one, getD_eq_getElem?_some w t (by omega)]; simp
              rw [htake_s, backRunAux_append]
              have hlen_t : (w.take t).length = t := by simp [hwlen]; omega
              rw [hlen_t, Nat.add_comm 1 t]
              change (Spec.backStep (Spec.backRunAux (List.replicate n 0) 1 (w.take t)) (t + 1) (w.getD t 0)).getD p 0 = 1
              let bt := Spec.backRunAux (List.replicate n 0) 1 (w.take t)
              have hbt_p : bt.getD p 0 = 1 := hprev
              have hbt_v : ValidBoard n t bt := by
                have h1 := validBoard_backRunAux (validBoard_replicate_zero n) (w.take t)
                  (fun a ha => hwin a (List.mem_of_mem_take ha)) (by omega)
                simpa [hlen_t, bt] using h1
              have hwt_lt : w.getD t 0 < n := hwin _ (List.mem_of_getElem? (getD_eq_getElem?_some w t (by omega)))
              have hwt_ne_p : w.getD t 0 ≠ p := by
                by_cases htn1 : t = n - 1
                · rw [htn1, hlast0]; omega
                · intro heq; exact h ⟨t, by omega, by omega, heq⟩
              have hget := getD_eq_getElem?_some bt (w.getD t 0) (by rw [hbt_v.1]; exact hwt_lt)
              cases hval : bt.getD (w.getD t 0) 0 with
              | zero =>
                  rw [hval] at hget
                  rw [backStep_zero hget, getD_set_ne _ _ _ _ (Ne.symm hwt_ne_p), hbt_p]
              | succ old' =>
                  rw [hval] at hget
                  rw [backStep_succ hget, firstZero_set_nonzero bt (w.getD t 0) (t + 1)
                    (by rw [hbt_v.1]; exact hwt_lt) (by rw [hval]; omega) (by omega)]
                  have hfz_ne_p : firstZero bt ≠ p := by
                    intro heq
                    have hfz_lt : firstZero bt < bt.length := by
                      rw [hbt_v.1]; exact firstZero_lt_of_valid hbt_v (by omega)
                    have hz := getD_firstZero bt hfz_lt
                    rw [heq] at hz; omega
                  rw [getD_set_ne _ _ _ _ (Ne.symm hfz_ne_p), getD_set_ne _ _ _ _ (Ne.symm hwt_ne_p), hbt_p]
      have hend := hstay n (by omega) (Nat.le_refl n)
      rw [List.take_of_length_le (by omega)] at hend
      change (Spec.backOutcome n w).getD p 0 = 1 at hend
      rw [hout, getD_targetPerm n 0 p (Nat.zero_le n) hp_lt] at hend
      simp at hend; omega
  have hex_min : ∃ m, 1 ≤ m ∧ m ≤ n - 2 ∧ w.getD m 0 = p ∧ ∀ j, 1 ≤ j → j < m → w.getD j 0 ≠ p := by
    have hfind : ∀ B, (∃ m, 1 ≤ m ∧ m ≤ B ∧ w.getD m 0 = p) →
        ∃ m, 1 ≤ m ∧ m ≤ B ∧ w.getD m 0 = p ∧ ∀ j, 1 ≤ j → j < m → w.getD j 0 ≠ p := by
      intro B
      induction B with
      | zero => rintro ⟨m, h1, h2, _⟩; omega
      | succ B ih =>
          rintro ⟨m, h1, h2, hm⟩
          by_cases hex' : ∃ m', 1 ≤ m' ∧ m' ≤ B ∧ w.getD m' 0 = p
          · rcases ih hex' with ⟨m', hm1, hm2, hmeq, hmin⟩
            exact ⟨m', hm1, by omega, hmeq, hmin⟩
          · refine ⟨B + 1, by omega, Nat.le_refl _, ?_, ?_⟩
            · have hmeq : m = B + 1 := by
                by_cases hle : m ≤ B
                · exact False.elim (hex' ⟨m, h1, hle, hm⟩)
                · omega
              rw [← hmeq]; exact hm
            · intro j hj1 hjl heq
              exact hex' ⟨j, hj1, by omega, heq⟩
    exact hfind (n - 2) hex_rep
  rcases hex_min with ⟨m, hm1, hmn2, hwm_eq, hmin⟩
  have hbm_p : (Spec.backRunAux (List.replicate n 0) 1 (w.take m)).getD p 0 = 1 := by
    have hstay : ∀ t, 1 ≤ t → t ≤ m →
        (Spec.backRunAux (List.replicate n 0) 1 (w.take t)).getD p 0 = 1 := by
      intro t ht1 htm
      induction t with
      | zero => omega
      | succ t ih =>
          by_cases ht0 : t = 0
          · subst t
            have htake1 : w.take 1 = [p] := by
              cases w with
              | nil => simp at hwlen; omega
              | cons a _ => rfl
            rw [htake1]
            simp only [Spec.backRunAux]
            have h0 : (List.replicate n 0)[p]? = some 0 := by simp [hp_lt]
            rw [backStep_zero h0, getD_set_eq _ _ _ (by simp; omega)]
          · have hprev := ih (by omega) (by omega)
            have htake_s : w.take (t + 1) = w.take t ++ [w.getD t 0] := by
              rw [List.take_add_one, getD_eq_getElem?_some w t (by omega)]; simp
            rw [htake_s, backRunAux_append]
            have hlen_t : (w.take t).length = t := by simp [hwlen]; omega
            rw [hlen_t, Nat.add_comm 1 t]
            let bt := Spec.backRunAux (List.replicate n 0) 1 (w.take t)
            have hbt_p : bt.getD p 0 = 1 := hprev
            have hbt_v : ValidBoard n t bt := by
              have h1 := validBoard_backRunAux (validBoard_replicate_zero n) (w.take t)
                (fun a ha => hwin a (List.mem_of_mem_take ha)) (by omega)
              simpa [hlen_t, bt] using h1
            have hwt_lt : w.getD t 0 < n := hwin _ (List.mem_of_getElem? (getD_eq_getElem?_some w t (by omega)))
            have hwt_ne_p : w.getD t 0 ≠ p := hmin t (by omega) (by omega)
            have hget := getD_eq_getElem?_some bt (w.getD t 0) (by rw [hbt_v.1]; exact hwt_lt)
            change (Spec.backStep bt (t + 1) (w.getD t 0)).getD p 0 = 1
            cases hval : bt.getD (w.getD t 0) 0 with
            | zero =>
                rw [hval] at hget
                rw [backStep_zero hget, getD_set_ne _ _ _ _ (Ne.symm hwt_ne_p), hbt_p]
            | succ old' =>
                rw [hval] at hget
                rw [backStep_succ hget, firstZero_set_nonzero bt (w.getD t 0) (t + 1)
                  (by rw [hbt_v.1]; exact hwt_lt) (by rw [hval]; omega) (by omega)]
                have hfz_ne_p : firstZero bt ≠ p := by
                  intro heq
                  have hfz_lt : firstZero bt < bt.length := by
                    rw [hbt_v.1]; exact firstZero_lt_of_valid hbt_v (by omega)
                  have hz := getD_firstZero bt hfz_lt
                  rw [heq] at hz; omega
                rw [getD_set_ne _ _ _ _ (Ne.symm hfz_ne_p), getD_set_ne _ _ _ _ (Ne.symm hwt_ne_p), hbt_p]
    exact hstay m hm1 (Nat.le_refl m)
  let bm := Spec.backRunAux (List.replicate n 0) 1 (w.take m)
  have hbm_p' : bm.getD p 0 = 1 := hbm_p
  have hbm_v : ValidBoard n m bm := by
    have h1 := validBoard_backRunAux (validBoard_replicate_zero n) (w.take m)
      (fun a ha => hwin a (List.mem_of_mem_take ha)) (by simp [hwlen]; omega)
    have hlen_m : (w.take m).length = m := by simp [hwlen]; omega
    simpa [hlen_m, bm] using h1
  have hsplit_m : w = w.take m ++ [p] ++ w.drop (m + 1) := by
    have h1 : w = w.take (m + 1) ++ w.drop (m + 1) := (List.take_append_drop (m + 1) w).symm
    have h2 : w.take (m + 1) = w.take m ++ [p] := by
      rw [List.take_add_one, getD_eq_getElem?_some w m (by omega), hwm_eq]; simp
    rw [← h2]; exact h1
  have hreach_m1 : Spec.backRunAux (Spec.backStep bm (m + 1) p) (m + 2) (w.drop (m + 1)) = Spec.targetPerm n 0 := by
    unfold Spec.backOutcome at hout
    rw [hsplit_m, List.append_assoc, backRunAux_append] at hout
    have hlen_m : (w.take m).length = m := by simp [hwlen]; omega
    rw [hlen_m, Nat.add_comm 1 m] at hout
    simpa [Spec.backRunAux, bm] using hout
  have hget_bm : bm[p]? = some 1 := by
    rw [getD_eq_getElem?_some bm p (by rw [hbm_v.1]; exact hp_lt), hbm_p']
  have hstep_m1 : Spec.backStep bm (m + 1) p = (bm.set p (m + 1)).set (firstZero bm) 1 := by
    rw [backStep_succ hget_bm, firstZero_set_nonzero bm p (m + 1) (by rw [hbm_v.1]; exact hp_lt) (by omega) (by omega)]
  have hfz_bm_zero : firstZero bm = 0 := by
    by_cases h0 : firstZero bm = 0
    · exact h0
    · exfalso
      have hfz_lt : firstZero bm < n - 1 := by
        have := firstZero_le_r hbm_v; omega
      have hfz_gt := firstZero_backStep_gt_of_occ hbm_v (by omega) hp_lt (by omega : bm.getD p 0 ≠ 0)
      have hb1_val : (Spec.backStep bm (m + 1) p).getD (firstZero bm) 0 = 1 := by
        rw [hstep_m1, getD_set_eq _ _ _ (by simp [hbm_v.1]; omega)]
      exact car1_at_pos_lt_firstZero_impossible
        (validBoard_backStep hbm_v (by omega) hp_lt) (by omega) (by omega) hfz_lt hfz_gt hb1_val
        (by simp [hwlen]; omega) (fun a ha => hwin a (List.mem_of_mem_drop ha)) hreach_m1
  rcases no_bump_of_firstZero_zero (w.take m) (by simp [hwlen]; omega)
    (fun a ha => hwin a (List.mem_of_mem_take ha)) hfz_bm_zero with ⟨hpos_m, hnd_m, _, _⟩
  have hdpl_eq : distinctPrefixLen w = m := by
    rw [distinctPrefixLen_eq_iff]
    refine ⟨by omega, hnd_m, Or.inr ?_⟩
    rw [hwm_eq]
    have h0_mem : p ∈ w.take m := by
      have hget0 : (w.take m)[0]? = some p := by
        rw [List.getElem?_take_of_lt (by omega)]
        exact getD_eq_getElem?_some w 0 (by omega)
      exact List.mem_of_getElem? hget0
    exact h0_mem
  have hbm1_0 : (Spec.backStep bm (m + 1) p).getD 0 0 = 1 := by
    rw [hstep_m1, hfz_bm_zero, getD_set_eq _ _ _ (by simp [hbm_v.1]; omega)]
  have hmid_after := mid_prefs_in_range_of_car1_at_zero hn
    (validBoard_backStep hbm_v (by omega) hp_lt) (by omega) (by omega) hbm1_0
    (by simp [hwlen]; omega) (fun a ha => hwin a (List.mem_of_mem_drop ha)) hreach_m1
  have hno_last_before : ∀ a ∈ (w.take m).tail, a < n - 1 := by
    intro a ha
    have ha_lt : a < n := hwin a (List.mem_of_mem_take (List.mem_of_mem_tail ha))
    by_cases heq : a = n - 1
    · subst a
      exfalso
      let u := w.take (n - 1)
      have hulen : u.length = n - 1 := by simp [u, hwlen]
      have hu_eq : u = w.take m ++ (w.drop m).take (n - 1 - m) := by
        have h1 := List.take_append_drop m u
        have h2 : u.take m = w.take m := by rw [List.take_take, Nat.min_eq_left (by omega)]
        have h3 : u.drop m = (w.drop m).take (n - 1 - m) := by
          simp only [u, List.drop_take]
        rw [← h1, h2, h3]
      let b_pre := Spec.backRunAux (List.replicate n 0) 1 u
      have hvb_pre : ValidBoard n (n - 1) b_pre := by
        have h1 := validBoard_backRunAux (validBoard_replicate_zero n) u
          (fun x hx => hwin x (List.mem_of_mem_take hx)) (by omega)
        simpa [hulen, b_pre] using h1
      have hb_pre_gt : 1 < b_pre.getD (n - 1) 0 := by
        have ha_in_utail : n - 1 ∈ u.tail := by
          rw [hu_eq]
          cases hwm : w.take m with
          | nil => rw [hwm] at ha; simp at ha
          | cons x xs =>
              rw [hwm] at ha
              simp at ha ⊢
              exact Or.inl ha
        have hu_cons : u = p :: u.tail := by
          cases w with
          | nil => simp at hwlen; omega
          | cons x xs =>
              have h1 : n - 1 = (n - 2) + 1 := by omega
              simp [u, h1, p]
        have hb_pre_eq : b_pre = Spec.backRunAux (Spec.backStep (List.replicate n 0) 1 p) 2 u.tail := by
          simp only [b_pre]; rw [hu_cons]; rfl
        rw [hb_pre_eq]
        exact backRunAux_mem_pref_gt ha_in_utail (b := Spec.backStep (List.replicate n 0) 1 p) (r := 1)
          (by rw [length_backStep, List.length_replicate]; omega)
      have hfz_lt : firstZero b_pre < n - 1 := by
        have hle := firstZero_le_r hvb_pre
        by_cases heq_fz : firstZero b_pre = n - 1
        · have hz := getD_firstZero b_pre (by rw [hvb_pre.1]; omega)
          rw [heq_fz] at hz; omega
        · omega
      have hsplit_u : w = u ++ [0] := by
        apply list_ext_getD _ _ (by simp [u, hwlen]; omega)
        intro i hi
        rw [hwlen] at hi
        by_cases hlt : i < n - 1
        · change w.getD i 0 = ((u ++ [0])[i]?).getD 0
          rw [List.getElem?_append_left (by omega)]
          simp [u, List.getD, List.getElem?_take_of_lt hlt]
        · have hieq : i = n - 1 := by omega
          subst i
          change w.getD (n - 1) 0 = ((u ++ [0])[n - 1]?).getD 0
          rw [List.getElem?_append_right (by omega)]
          simp only [hulen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hlast0
      have hstep_fin : Spec.backStep b_pre n 0 = Spec.targetPerm n 0 := by
        unfold Spec.backOutcome at hout
        rw [hsplit_u, backRunAux_append, hulen] at hout
        have heq_n : 1 + (n - 1) = n := by omega
        rw [heq_n] at hout
        exact hout
      have hunch : (Spec.backStep b_pre n 0).getD (n - 1) 0 = b_pre.getD (n - 1) 0 := by
        have hget := getD_eq_getElem?_some b_pre 0 (by rw [hvb_pre.1]; omega)
        cases hval : b_pre.getD 0 0 with
        | zero =>
            rw [hval] at hget
            rw [backStep_zero hget, getD_set_ne _ _ _ _ (by omega)]
        | succ old' =>
            rw [hval] at hget
            rw [backStep_succ hget, firstZero_set_nonzero b_pre 0 n (by rw [hvb_pre.1]; omega) (by rw [hval]; omega) (by omega)]
            rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by omega)]
      rw [hstep_fin, getD_targetPerm n 0 (n - 1) (Nat.zero_le n) (by omega)] at hunch
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hunch; omega
    · omega
  have hm_eq : (m - 1) + 1 = m := by omega
  refine ⟨by omega, by omega, by rw [hdpl_eq]; exact hwm_eq, hlast0, ?_, ?_⟩
  · intro a ha
    have hdecomp : (w.tail).take (n - 2) = (w.take m).tail ++ [p] ++ (w.drop (m + 1)).take (n - 1 - (m + 1)) := by
      cases w with
      | nil => simp at hwlen; omega
      | cons x xs =>
          simp only [List.tail_cons]
          have hxs_len : xs.length = n - 1 := by simp at hwlen; omega
          have htake_m : (x :: xs).take m = x :: xs.take (m - 1) := by
            rw [← hm_eq]; rfl
          rw [htake_m, List.tail_cons]
          have hdrop_m1 : (x :: xs).drop (m + 1) = xs.drop m := rfl
          rw [hdrop_m1]
          have hxm : xs.getD (m - 1) 0 = p := by
            have h1 : (x :: xs).getD m 0 = xs.getD (m - 1) 0 := by
              rw [← hm_eq]; rfl
            rw [← h1]; exact hwm_eq
          have htake_xs : xs.take (n - 2) = xs.take m ++ (xs.drop m).take (n - 2 - m) := by
            have h2 := List.take_append_drop m (xs.take (n - 2))
            rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h2
            exact h2.symm
          have htake_m' : xs.take m = xs.take (m - 1) ++ [p] := by
            rw [← hm_eq, List.take_add_one, getD_eq_getElem?_some xs (m - 1) (by omega), hxm]; simp
          have hsub_eq : n - 1 - (m + 1) = n - 2 - m := by omega
          rw [htake_xs, htake_m', hsub_eq]
    rw [hdecomp] at ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (h1 | rfl) | h2
    · exact ⟨hpos_m a (List.mem_of_mem_tail h1), hno_last_before a h1⟩
    · exact ⟨hw0_pos, hw0_lt⟩
    · exact hmid_after a h2
  · rw [hdpl_eq, distinctPrefixLen_ge_iff]
    refine ⟨by simp [hwlen]; omega, ?_⟩
    have htake_eq : ((w.tail).take (n - 2)).take m = (w.take m).tail ++ [p] := by
      cases w with
      | nil => simp at hwlen; omega
      | cons x xs =>
          simp only [List.tail_cons, List.take_take, Nat.min_eq_left (by omega : m ≤ n - 2)]
          have htake_m : (x :: xs).take m = x :: xs.take (m - 1) := by
            rw [← hm_eq]; rfl
          rw [htake_m, List.tail_cons]
          have hxm : xs.getD (m - 1) 0 = p := by
            have h1 : (x :: xs).getD m 0 = xs.getD (m - 1) 0 := by
              rw [← hm_eq]; rfl
            rw [← h1]; exact hwm_eq
          rw [← hm_eq, List.take_add_one, getD_eq_getElem?_some xs (m - 1) (by simp at hwlen; omega), hxm]
          simp
    rw [htake_eq, List.nodup_append]
    cases w with
    | nil => simp at hwlen; omega
    | cons x xs =>
        have htake_m : (x :: xs).take m = x :: xs.take (m - 1) := by
          rw [← hm_eq]; rfl
        rw [htake_m, List.nodup_cons] at hnd_m
        rw [htake_m, List.tail_cons]
        refine ⟨hnd_m.2, by simp, ?_⟩
        intro a ha b hb hab
        simp at hb; subst hb; subst hab
        exact hnd_m.1 ha

/-- Key simulation for Case (iii) / Claim 1: if `u` has length `n - 2` with entries `< n - 2`,
`1 ≤ k ≤ n - 2`, and `(u.take k).Nodup`, then running `w = (u[k - 1] + 1) :: (u.map (· + 1) ++ [0])`
yields `targetPerm n 0` iff `backOutcome (n - 2) u = targetPerm (n - 2) 0`. -/
theorem case3_backOutcome_iff {n k : Nat} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn2 : k ≤ n - 2)
    {u : List Nat} (hulen : u.length = n - 2) (huin : ∀ a ∈ u, a < n - 2)
    (hnd : (u.take k).Nodup) :
    Spec.backOutcome n ((u.getD (k - 1) 0 + 1) :: (u.map (· + 1) ++ [0])) = Spec.targetPerm n 0 ↔
      Spec.backOutcome (n - 2) u = Spec.targetPerm (n - 2) 0 := by
  let m := n - 2
  have hn_eq : m + 2 = n := by omega
  let p := u.getD (k - 1) 0 + 1
  let mid := u.map (· + 1)
  let w := p :: (mid ++ [0])
  let u_pre := u.take k
  let u_post := u.drop k
  have hu_split : u = u_pre ++ u_post := (List.take_append_drop k u).symm
  have hupre_len : u_pre.length = k := by simp [u_pre, hulen]; omega
  have hk_eq : (k - 1) + 1 = k := by omega
  have hupre_split : u_pre = u.take (k - 1) ++ [u.getD (k - 1) 0] := by
    simp only [u_pre]
    rw [← hk_eq, List.take_add_one, getD_eq_getElem?_some u (k - 1) (by omega)]; simp
  let w_pre := p :: (u.take (k - 1)).map (· + 1)
  have hw_split : w = (w_pre ++ [p]) ++ u_post.map (· + 1) ++ [0] := by
    simp only [w, w_pre, mid]
    have h1 : u.map (· + 1) = (u.take (k - 1)).map (· + 1) ++ [p] ++ u_post.map (· + 1) := by
      have h2 : u = u.take (k - 1) ++ [u.getD (k - 1) 0] ++ u_post := by
        rw [← hupre_split]; exact hu_split
      calc u.map (· + 1)
          = (u.take (k - 1) ++ [u.getD (k - 1) 0] ++ u_post).map (· + 1) := congrArg (List.map (· + 1)) h2
        _ = (u.take (k - 1)).map (· + 1) ++ [p] ++ u_post.map (· + 1) := by
            simp only [List.map_append, List.map_cons, List.map_nil, p]
    rw [h1]; simp [List.append_assoc]
  have hwpre_nd : w_pre.Nodup := by
    have hnd' : u_pre.Nodup := hnd
    rw [hupre_split, List.nodup_append] at hnd'
    simp only [w_pre, List.nodup_cons]
    refine ⟨?_, nodup_map_inj (fun _ _ h => by omega) hnd'.1⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hxp⟩
    have hx_eq : x = u.getD (k - 1) 0 := by omega
    subst x
    exact hnd'.2.2 (u.getD (k - 1) 0) hx (u.getD (k - 1) 0) (by simp) rfl
  have hwpre_in : ∀ a ∈ w_pre, a < n := by
    intro a ha
    simp only [w_pre, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨x, hx, rfl⟩
    · have := huin _ (List.mem_of_getElem? (getD_eq_getElem?_some u (k - 1) (by omega)))
      omega
    · have := huin x (List.mem_of_mem_take hx); omega
  have hwpre_len : w_pre.length = k := by simp [w_pre, hulen]; omega
  rcases backRunAux_nodup_exact w_pre hwpre_in hwpre_nd with ⟨hocc_w, hzero_w⟩
  let b_pre := Spec.backRunAux (List.replicate n 0) 1 w_pre
  have hbpre_len : b_pre.length = n := by rw [length_backRunAux, List.length_replicate]
  have hbpre_0 : b_pre.getD 0 0 = 0 := by
    apply hzero_w 0 (by omega)
    intro hm
    simp only [w_pre, List.mem_cons, List.mem_map] at hm
    rcases hm with heq | ⟨x, _, heq⟩ <;> omega
  have hfz_bpre : firstZero b_pre = 0 := by
    apply firstZero_eq_of_spec
    · intro q hq; omega
    · omega
    · exact hbpre_0
  have hbpre_p : b_pre.getD p 0 = 1 := by
    have h := hocc_w 0 (by omega)
    have h0 : w_pre.getD 0 0 = p := rfl
    rw [h0] at h
    exact h
  rcases backRunAux_nodup_exact u_pre (fun a ha => huin a (List.mem_of_mem_take ha)) hnd with ⟨hocc_u, hzero_u⟩
  let bu_pre := Spec.backRunAux (List.replicate m 0) 1 u_pre
  have hbu_v : ValidBoard m k bu_pre := by
    have h1 := validBoard_backRunAux (validBoard_replicate_zero m) u_pre
      (fun a ha => huin a (List.mem_of_mem_take ha)) (by omega)
    simpa [hupre_len, bu_pre] using h1
  have hafter_k1 : Spec.backRunAux (List.replicate n 0) 1 (w_pre ++ [p]) = wrapMiddle bu_pre := by
    rw [backRunAux_append, hwpre_len, Nat.add_comm 1 k]
    change Spec.backStep b_pre (k + 1) p = wrapMiddle bu_pre
    have hp_lt : p < n := hwpre_in p (by simp [w_pre])
    have hget : b_pre[p]? = some 1 := by rw [getD_eq_getElem?_some b_pre p (by omega), hbpre_p]
    rw [backStep_succ hget,
        firstZero_set_nonzero b_pre p (k + 1) (by omega) (by omega) (by omega), hfz_bpre]
    apply list_ext_getD _ _ (by simp [hbpre_len, length_wrapMiddle, hbu_v.1]; omega)
    intro i hi
    simp only [List.length_set, hbpre_len] at hi
    cases i with
    | zero =>
        rw [getD_set_eq _ _ _ (by simp [hbpre_len]; omega), getD_wrapMiddle_zero]
    | succ i' =>
        by_cases him : i' < m
        · rw [getD_set_ne _ _ _ _ (by omega), getD_wrapMiddle_mid bu_pre i' (by rw [hbu_v.1]; exact him)]
          by_cases hip : i' + 1 = p
          · rw [hip, getD_set_eq _ _ _ (by omega)]
            have hi'_eq : i' = u.getD (k - 1) 0 := by omega
            have hbu_val : bu_pre.getD i' 0 = k := by
              have h1 := hocc_u (k - 1) (by omega)
              have h2 : u_pre.getD (k - 1) 0 = i' := by
                simp only [u_pre, List.getD, List.getElem?_take_of_lt (by omega : k - 1 < k)]
                rw [hi'_eq]; rfl
              rw [h2] at h1
              change bu_pre.getD i' 0 = k - 1 + 1 at h1
              omega
            rw [hbu_val]
            have hbf : (k == 0) = false := beq_false_of_ne (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          · rw [getD_set_ne _ _ _ _ hip]
            by_cases hmem : i' ∈ u.take (k - 1)
            · rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget_idx⟩
              have hidx_lt : idx < k - 1 := by simp at hidx; omega
              have h1 := hocc_w (idx + 1) (by omega)
              have h2 : w_pre.getD (idx + 1) 0 = i' + 1 := by
                simp only [w_pre, List.getD, List.getElem?_cons_succ, List.getElem?_map]
                have h3 : (u.take (k - 1))[idx]? = some i' := by rw [List.getElem?_eq_getElem hidx, hget_idx]
                rw [h3]; rfl
              rw [h2] at h1
              have h3 := hocc_u idx (by omega)
              have h4 : u_pre.getD idx 0 = i' := by
                have h5 : (u.take (k - 1))[idx]? = some i' := by rw [List.getElem?_eq_getElem hidx, hget_idx]
                rw [List.getElem?_take_of_lt hidx_lt] at h5
                simp only [u_pre, List.getD, List.getElem?_take_of_lt (by omega : idx < k), h5]
                rfl
              rw [h4] at h3
              rw [h1, h3]
              have hbf : (idx + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            · have hnot_w : i' + 1 ∉ w_pre := by
                intro hm
                simp only [w_pre, List.mem_cons, List.mem_map] at hm
                rcases hm with heq | ⟨x, hx, heq⟩
                · exact hip heq
                · have hxi : x = i' := by omega
                  exact hmem (hxi ▸ hx)
              have hnot_u : i' ∉ u_pre := by
                rw [hupre_split, List.mem_append, List.mem_singleton]
                intro hm
                rcases hm with hm1 | hm2
                · exact hmem hm1
                · omega
              rw [hzero_w (i' + 1) (by omega) hnot_w, hzero_u i' him hnot_u]; simp
        · have hieq : i' = m := by omega
          subst i'
          have hnot_w : m + 1 ∉ w_pre := by
            intro hm
            simp only [w_pre, List.mem_cons, List.mem_map] at hm
            rcases hm with heq | ⟨x, hx, heq⟩
            · have := huin _ (List.mem_of_getElem? (getD_eq_getElem?_some u (k - 1) (by omega))); omega
            · have := huin x (List.mem_of_mem_take hx); omega
          rw [getD_set_ne _ _ _ _ (by omega), getD_set_ne _ _ _ _ (by
              have := huin _ (List.mem_of_getElem? (getD_eq_getElem?_some u (k - 1) (by omega))); omega),
              hzero_w (m + 1) (by omega) hnot_w, ← hbu_v.1, getD_wrapMiddle_last]
  have hfull : Spec.backOutcome n w =
      Spec.backStep (wrapMiddle (Spec.backOutcome m u)) (m + 2) 0 := by
    unfold Spec.backOutcome
    rw [hw_split, backRunAux_append, backRunAux_append, hafter_k1]
    have hlen1 : 1 + (w_pre ++ [p]).length = k + 2 := by simp [hwpre_len]; omega
    have hlen2 : 1 + (w_pre ++ [p] ++ u_post.map (· + 1)).length = m + 2 := by
      simp [hwpre_len, u_post, hulen]; omega
    rw [hlen1, backRunAux_wrapMiddle hbu_v (by simp [hulen]; omega)
        (fun a ha => huin a (List.mem_of_mem_drop ha)), hlen2]
    have hu_full : Spec.backRunAux bu_pre (k + 1) u_post = Spec.backRunAux (List.replicate m 0) 1 u := by
      symm
      rw [hu_split, backRunAux_append, hupre_len, Nat.add_comm 1 k]
    rw [hu_full]; rfl
  have hvb_end : ValidBoard m m (Spec.backOutcome m u) := by
    have h1 := validBoard_backRunAux (validBoard_replicate_zero m) u huin (by omega)
    simpa [hulen, Spec.backOutcome] using h1
  change Spec.backOutcome n w = Spec.targetPerm n 0 ↔ Spec.backOutcome m u = Spec.targetPerm m 0
  rw [hfull, ← hn_eq]
  exact wrapMiddle_final_eq_targetPerm_iff hvb_end

/-! ### Main recurrence theorems (`revCount_rec_one` and `revCount_rec_ge2`) -/

theorem revCount_rec_one (n : Nat) (hn : 3 ≤ n) :
    revCount n 1 = sumUp (fun i => revCount (n - 2) (i + 1)) (n - 2) := by
  rw [← outcomeCount_zero_eq_sum_revCount (n - 2) (by omega)]
  unfold revCount Spec.outcomeCount
  apply nodup_filter_card_eq
    (Spec.allWords n n) (Spec.allWords (n - 2) (n - 2))
    (fun w => (Spec.backOutcome n w == Spec.targetPerm n 0) && (distinctPrefixLen w == 1))
    (fun u => Spec.backOutcome (n - 2) u == Spec.targetPerm (n - 2) 0)
    (fun w => ((w.tail).take (n - 2)).map (· - 1))
    (fun u => (u.getD 0 0 + 1) :: (u.map (· + 1) ++ [0]))
    (nodup_allWords n n) (nodup_allWords (n - 2) (n - 2))
  · intro w hw hp
    rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨hout, hdpl⟩
    cases w with
    | nil => simp at hwlen; omega
    | cons a w1 =>
        cases w1 with
        | nil => simp at hwlen; omega
        | cons b rest =>
            have hab : a = b := (distinctPrefixLen_eq_one_iff a b rest).mp hdpl
            subst b
            have ha_lt : a < n := hwin a (by simp)
            have ha_ne_last : a ≠ n - 1 := by
              intro heq; subst a
              have hgt := backRunAux_mem_pref_gt (a := n - 1) (b := Spec.backStep (List.replicate n 0) 1 (n - 1))
                (r := 1) (s := (n - 1) :: rest) (by simp) (by rw [length_backStep, List.length_replicate]; omega)
              change 1 < (Spec.backOutcome n ((n - 1) :: (n - 1) :: rest)).getD (n - 1) 0 at hgt
              rw [hout, getD_targetPerm n 0 (n - 1) (Nat.zero_le n) (by omega)] at hgt
              simp at hgt; omega
            have ha_pos : 0 < a := by
              by_cases ha0 : a = 0
              · subst a
                exfalso
                have hstep1 : Spec.backStep (List.replicate n 0) 1 0 = (List.replicate n 0).set 0 1 :=
                  backStep_zero (by simp [(by omega : 0 < n)])
                have hb1v : ValidBoard n 1 (Spec.backStep (List.replicate n 0) 1 0) :=
                  validBoard_backStep (validBoard_replicate_zero n) (by omega) (by omega)
                have hb10 : (Spec.backStep (List.replicate n 0) 1 0).getD 0 0 = 1 := by
                  rw [hstep1, getD_set_eq _ _ _ (by simp; omega)]
                have hrest_len : (0 :: rest).length = n - 1 := by simp at hwlen ⊢; omega
                have hmid := mid_prefs_in_range_of_car1_at_zero hn hb1v (by omega) (by omega) hb10
                  (by omega) (fun x hx => hwin x (by simp [hx])) hout
                have h0mem : 0 ∈ (0 :: rest).take (n - 1 - 1) := by
                  have h1 : n - 1 - 1 = (n - 3) + 1 := by omega
                  rw [h1]; simp
                have := (hmid 0 h0mem).1; omega
              · omega
            rcases case3_structure hn hw hout (by simpa using ha_pos) (by simpa using (by omega : a < n - 1)) with
              ⟨_, _, _, hlast0, hmid_range, _⟩
            let mid := (a :: rest).take (n - 2)
            let u := mid.map (· - 1)
            have hmid_len : mid.length = n - 2 := by simp [mid]; simp at hwlen; omega
            have hu_len : u.length = n - 2 := by simp [u, hmid_len]
            have hu_in : ∀ x ∈ u, x < n - 2 := by
              intro x hx
              rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
              have := hmid_range y hy; omega
            have hmap_back : u.map (· + 1) = mid := by
              simp only [u, List.map_map]
              have : ∀ xs : List Nat, (∀ y ∈ xs, 0 < y) → xs.map (fun y => y - 1 + 1) = xs := by
                intro xs hxs
                induction xs with
                | nil => rfl
                | cons y ys ihy =>
                    simp only [List.map_cons]
                    rw [ihy (fun z hz => hxs z (by simp [hz]))]
                    have := hxs y (by simp); congr 1; omega
              exact this mid (fun y hy => (hmid_range y hy).1)
            have hw_eq : a :: a :: rest = (u.getD 0 0 + 1) :: (u.map (· + 1) ++ [0]) := by
              have hmid0 : mid.getD 0 0 = a := by
                have h1 : n - 2 = (n - 3) + 1 := by omega
                simp [mid, h1]
              have hu0 : u.getD 0 0 + 1 = a := by
                have h1 : u.getD 0 0 = a - 1 := by
                  change ((mid.map (· - 1))[0]?).getD 0 = a - 1
                  rw [List.getElem?_map, getD_eq_getElem?_some mid 0 (by omega), hmid0]; rfl
                omega
              rw [hu0, hmap_back]
              apply list_ext_getD _ _ (by simp [hmid_len]; simp at hwlen; omega)
              intro i hi
              cases i with
              | zero => simp
              | succ i' =>
                  by_cases him : i' < n - 2
                  · change (a :: rest).getD i' 0 = ((a :: (mid ++ [0]))[i' + 1]?).getD 0
                    rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
                    simp [mid, List.getD, List.getElem?_take_of_lt him]
                  · have hieq : i' = n - 2 := by simp at hi hwlen; omega
                    subst i'
                    have h1 : (n - 2) + 1 = n - 1 := by omega
                    change (a :: a :: rest).getD ((n - 2) + 1) 0 = ((a :: (mid ++ [0]))[(n - 2) + 1]?).getD 0
                    rw [h1, hlast0, ← h1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
                    simp [hmid_len]
            have hu_out : Spec.backOutcome (n - 2) u = Spec.targetPerm (n - 2) 0 := by
              rw [hw_eq] at hout
              exact (case3_backOutcome_iff hn (Nat.le_refl 1) (by omega) hu_len hu_in
                (by rw [List.take_add_one, getD_eq_getElem?_some u 0 (by omega)]; simp)).mp hout
            exact ⟨mem_allWords.mpr ⟨hu_len, hu_in⟩, beq_iff_eq.mpr hu_out, hw_eq.symm⟩
  · intro u hu hbeq
    rcases mem_allWords.mp hu with ⟨hulen, huin⟩
    have hout_u : Spec.backOutcome (n - 2) u = Spec.targetPerm (n - 2) 0 := eq_of_beq hbeq
    let w := (u.getD 0 0 + 1) :: (u.map (· + 1) ++ [0])
    have hwin : ∀ a ∈ w, a < n := by
      intro a ha
      simp only [w, List.mem_cons, List.mem_append, List.mem_map] at ha
      rcases ha with rfl | (⟨x, hx, rfl⟩ | h0)
      · have := huin _ (List.mem_of_getElem? (getD_eq_getElem?_some u 0 (by omega))); omega
      · have := huin x hx; omega
      · simp at h0; omega
    have hw_out : Spec.backOutcome n w = Spec.targetPerm n 0 :=
      (case3_backOutcome_iff hn (Nat.le_refl 1) (by omega) hulen huin
        (by rw [List.take_add_one, getD_eq_getElem?_some u 0 (by omega)]; simp)).mpr hout_u
    have hw_dpl : distinctPrefixLen w = 1 := by
      cases u with
      | nil => simp at hulen; omega
      | cons x xs =>
          exact (distinctPrefixLen_eq_one_iff (x + 1) (x + 1) (xs.map (· + 1) ++ [0])).mpr rfl
    have hinv : ((w.tail).take (n - 2)).map (· - 1) = u := by
      have h1 : (w.tail).take (n - 2) = u.map (· + 1) := by
        simp only [w, List.tail_cons]
        rw [List.take_append_of_le_length (by simp [hulen]), List.take_of_length_le (by simp [hulen])]
      rw [h1, List.map_map]
      have : ∀ xs : List Nat, xs.map (fun x => x + 1 - 1) = xs := by
        intro xs; induction xs with | nil => rfl | cons x xs _ => simp
      exact this u
    refine ⟨mem_allWords.mpr ⟨by simp [hulen]; omega, hwin⟩, ?_, hinv⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hw_out, hw_dpl⟩

theorem revCount_rec_ge2 (n k : Nat) (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    revCount n k =
      revCount (n - 1) (k - 1) + sumUp (fun j => revCount (n - 2) (k - 1 + j)) (n - k) := by
  unfold revCount
  rw [filter_split_bool (Spec.allWords n n)
    (fun w => decide (w.getD 0 0 = n - 1))
    (fun w => (Spec.backOutcome n w == Spec.targetPerm n 0) && (distinctPrefixLen w == k))]
  rw [Nat.add_comm]
  congr 1
  · -- Part 1: w[0] = n - 1  <->  revCount (n - 1) (k - 1)
    apply nodup_filter_card_eq
      (Spec.allWords n n) (Spec.allWords (n - 1) (n - 1))
      (fun w => decide (w.getD 0 0 = n - 1) && ((Spec.backOutcome n w == Spec.targetPerm n 0) && (distinctPrefixLen w == k)))
      (fun u => (Spec.backOutcome (n - 1) u == Spec.targetPerm (n - 1) 0) && (distinctPrefixLen u == k - 1))
      (fun w => w.tail) (fun u => (n - 1) :: u)
      (nodup_allWords n n) (nodup_allWords (n - 1) (n - 1))
    · intro w hw hp
      rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      rcases hp with ⟨hw0, hout, hdpl⟩
      cases w with
      | nil => simp at hwlen; omega
      | cons a u =>
          simp only [List.getD_cons_zero] at hw0
          subst a
          have hulen : u.length = n - 1 := by simp at hwlen; omega
          have hu_lt : ∀ x ∈ u, x < n - 1 := by
            intro x hx
            have hx_lt := hwin x (by simp [hx])
            by_cases heq : x = n - 1
            · subst x
              exfalso
              have hgt := backRunAux_mem_pref_gt hx (b := Spec.backStep (List.replicate n 0) 1 (n - 1))
                (r := 1) (by rw [length_backStep, List.length_replicate]; omega)
              change 1 < (Spec.backOutcome n ((n - 1) :: u)).getD (n - 1) 0 at hgt
              rw [hout, getD_targetPerm n 0 (n - 1) (Nat.zero_le n) (by omega)] at hgt
              simp at hgt; omega
            · omega
          have hstep1 : Spec.backStep (List.replicate n 0) 1 (n - 1) =
              (List.replicate (n - 1) 0).map (shiftAbove 0) ++ [1] := by
            have hget : (List.replicate n 0)[n - 1]? = some 0 := by
              simp [(by omega : n - 1 < n)]
            rw [backStep_zero hget]
            apply list_ext_getD _ _ (by simp; omega)
            intro i hi
            simp at hi
            by_cases hlt : i < n - 1
            · rw [getD_set_ne _ _ _ _ (by omega)]
              change (List.replicate n 0).getD i 0 = (((List.replicate (n - 1) 0).map (shiftAbove 0) ++ [1])[i]?).getD 0
              rw [List.getElem?_append_left (by simp; exact hlt), List.getElem?_map]
              simp [List.getD, hi, hlt, shiftAbove]
            · have hieq : i = n - 1 := by omega
              subst i
              rw [getD_set_eq _ _ _ (by simp; omega)]
              change 1 = (((List.replicate (n - 1) 0).map (shiftAbove 0) ++ [1])[n - 1]?).getD 0
              rw [List.getElem?_append_right (by simp)]
              simp
          have hcomm : Spec.backOutcome n ((n - 1) :: u) =
              (Spec.backOutcome (n - 1) u).map (shiftAbove 0) ++ [1] := by
            change Spec.backRunAux (Spec.backStep (List.replicate n 0) 1 (n - 1)) 2 u = _
            rw [hstep1]
            exact backRunAux_shiftAbove_append (validBoard_replicate_zero (n - 1))
              (Nat.le_refl 0) (by omega) hu_lt
          have hu_out : Spec.backOutcome (n - 1) u = Spec.targetPerm (n - 1) 0 := by
            rw [hcomm] at hout
            have htp := map_shiftAbove_targetPerm (n - 1) 0 (Nat.zero_le _)
            have hn1 : n - 1 + 1 = n := by omega
            rw [hn1] at htp
            rw [← htp] at hout
            have hmap_eq := List.append_inj_left' hout rfl
            apply list_ext_getD _ _ (by
              have h1 := congrArg List.length hmap_eq; simp at h1; exact h1)
            intro i hi
            have hlen1 : (Spec.backOutcome (n - 1) u).length = n - 1 := by
              rw [Spec.backOutcome, length_backRunAux, List.length_replicate]
            have hlen2 : (Spec.targetPerm (n - 1) 0).length = n - 1 := length_targetPerm (n - 1) 0 (Nat.zero_le _)
            rw [hlen1] at hi
            have hg : ((Spec.backOutcome (n - 1) u).map (shiftAbove 0)).getD i 0 =
                ((Spec.targetPerm (n - 1) 0).map (shiftAbove 0)).getD i 0 := by rw [hmap_eq]
            change (((Spec.backOutcome (n - 1) u).map (shiftAbove 0))[i]?).getD 0 =
              (((Spec.targetPerm (n - 1) 0).map (shiftAbove 0))[i]?).getD 0 at hg
            rw [List.getElem?_map, List.getElem?_map,
                getD_eq_getElem?_some _ i (by omega), getD_eq_getElem?_some _ i (by omega)] at hg
            exact shiftAbove_inj 0 _ _ hg
          have hfresh : n - 1 ∉ u := fun hm => by have := hu_lt (n - 1) hm; omega
          have hdpl_u : distinctPrefixLen u = k - 1 := by
            rw [distinctPrefixLen_cons_fresh hfresh] at hdpl; omega
          refine ⟨mem_allWords.mpr ⟨hulen, hu_lt⟩, ?_, rfl⟩
          simp [hu_out, hdpl_u]
    · intro u hu hq
      rcases mem_allWords.mp hu with ⟨hulen, huin⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      rcases hq with ⟨hu_out, hdpl_u⟩
      have hfresh : n - 1 ∉ u := fun hm => by have := huin (n - 1) hm; omega
      have hstep1 : Spec.backStep (List.replicate n 0) 1 (n - 1) =
          (List.replicate (n - 1) 0).map (shiftAbove 0) ++ [1] := by
        have hget : (List.replicate n 0)[n - 1]? = some 0 := by
          simp [(by omega : n - 1 < n)]
        rw [backStep_zero hget]
        apply list_ext_getD _ _ (by simp; omega)
        intro i hi
        simp at hi
        by_cases hlt : i < n - 1
        · rw [getD_set_ne _ _ _ _ (by omega)]
          change (List.replicate n 0).getD i 0 = (((List.replicate (n - 1) 0).map (shiftAbove 0) ++ [1])[i]?).getD 0
          rw [List.getElem?_append_left (by simp; exact hlt), List.getElem?_map]
          simp [List.getD, hi, hlt, shiftAbove]
        · have hieq : i = n - 1 := by omega
          subst i
          rw [getD_set_eq _ _ _ (by simp; omega)]
          change 1 = (((List.replicate (n - 1) 0).map (shiftAbove 0) ++ [1])[n - 1]?).getD 0
          rw [List.getElem?_append_right (by simp)]
          simp
      have hw_out : Spec.backOutcome n ((n - 1) :: u) = Spec.targetPerm n 0 := by
        change Spec.backRunAux (Spec.backStep (List.replicate n 0) 1 (n - 1)) 2 u = _
        rw [hstep1, backRunAux_shiftAbove_append (validBoard_replicate_zero (n - 1))
            (Nat.le_refl 0) (by omega) huin]
        change (Spec.backOutcome (n - 1) u).map (shiftAbove 0) ++ [1] = _
        rw [hu_out]
        have htp := map_shiftAbove_targetPerm (n - 1) 0 (Nat.zero_le _)
        have hn1 : n - 1 + 1 = n := by omega
        rw [hn1] at htp; exact htp
      have hw_dpl : distinctPrefixLen ((n - 1) :: u) = k := by
        rw [distinctPrefixLen_cons_fresh hfresh, hdpl_u]; omega
      refine ⟨mem_allWords.mpr ⟨by simp [hulen]; omega, ?_⟩, ?_, rfl⟩
      · intro a ha
        simp at ha
        rcases ha with rfl | hx
        · omega
        · have := huin a hx; omega
      · simp [hw_out, hw_dpl]
  · -- Part 2: w[0] ≠ n - 1  <->  ∑_{j=0}^{n-k-1} revCount (n - 2) (k - 1 + j)
    have hrhs_eq :
        sumUp (fun j => ((Spec.allWords (n - 2) (n - 2)).filter (fun u =>
          (Spec.backOutcome (n - 2) u == Spec.targetPerm (n - 2) 0) &&
          (distinctPrefixLen u == k - 1 + j))).length) (n - k) =
        ((Spec.allWords (n - 2) (n - 2)).filter (fun u =>
          (Spec.backOutcome (n - 2) u == Spec.targetPerm (n - 2) 0) &&
          decide (k - 1 ≤ distinctPrefixLen u))).length := by
      symm
      have h := length_filter_eq_sumUp_of_bounds (Spec.allWords (n - 2) (n - 2))
        (fun u => (Spec.backOutcome (n - 2) u == Spec.targetPerm (n - 2) 0) &&
          decide (k - 1 ≤ distinctPrefixLen u))
        distinctPrefixLen (k - 1) (n - k) (by
          intro u hu hpu
          rcases mem_allWords.mp hu with ⟨hulen, _⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpu
          have hle := distinctPrefixLen_le u
          omega)
      rw [h]
      apply sumUp_congr
      intro j _
      congr 1
      apply List.filter_congr
      intro u _
      cases (Spec.backOutcome (n - 2) u == Spec.targetPerm (n - 2) 0) <;> simp
      by_cases heq : distinctPrefixLen u = k - 1 + j
      · simp [heq]; omega
      · simp [heq]
    rw [hrhs_eq]
    apply nodup_filter_card_eq
      (Spec.allWords n n) (Spec.allWords (n - 2) (n - 2))
      (fun w => (!decide (w.getD 0 0 = n - 1)) && ((Spec.backOutcome n w == Spec.targetPerm n 0) && (distinctPrefixLen w == k)))
      (fun u => (Spec.backOutcome (n - 2) u == Spec.targetPerm (n - 2) 0) && decide (k - 1 ≤ distinctPrefixLen u))
      (fun w => ((w.tail).take (n - 2)).map (· - 1))
      (fun u => (if distinctPrefixLen u == k - 1 then 0 else u.getD (k - 1) 0 + 1) :: (u.map (· + 1) ++ [0]))
      (nodup_allWords n n) (nodup_allWords (n - 2) (n - 2))
    · intro w hw hp
      rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hp
      rcases hp with ⟨hw0_ne, hout, hdpl⟩
      have hw0_lt : w.getD 0 0 < n - 1 := by
        have := hwin _ (List.mem_of_getElem? (getD_eq_getElem?_some w 0 (by omega)))
        omega
      have hlast0 : w.getD (n - 1) 0 = 0 := last_pref_eq_zero (by omega) hw hout
      by_cases hw0_z : w.getD 0 0 = 0
      · -- Case (ii): w[0] = 0
        cases w with
        | nil => simp at hwlen; omega
        | cons a rest =>
            simp only [List.getD_cons_zero] at hw0_z
            subst a
            have hstep1 : Spec.backStep (List.replicate n 0) 1 0 = wrapMiddle (List.replicate (n - 2) 0) := by
              have hget : (List.replicate n 0)[0]? = some 0 := by simp [(by omega : 0 < n)]
              rw [backStep_zero hget]
              apply list_ext_getD _ _ (by simp [length_wrapMiddle]; omega)
              intro i hi
              simp at hi
              cases i with
              | zero => rw [getD_set_eq _ _ _ (by simp; omega), getD_wrapMiddle_zero]
              | succ i' =>
                  rw [getD_set_ne _ _ _ _ (by omega)]
                  have hlhs : (List.replicate n 0).getD (i' + 1) 0 = 0 := by simp [List.getD, hi]
                  rw [hlhs]
                  by_cases him : i' < n - 2
                  · rw [getD_wrapMiddle_mid _ i' (by simp; exact him)]
                    simp [List.getD, him]
                  · have hieq : i' = n - 2 := by omega
                    subst i'
                    have hlen_r : n - 2 + 1 = (List.replicate (n - 2) 0).length + 1 := by simp
                    rw [hlen_r, getD_wrapMiddle_last]
            have hb1v : ValidBoard n 1 (Spec.backStep (List.replicate n 0) 1 0) :=
              validBoard_backStep (validBoard_replicate_zero n) (by omega) (by omega)
            have hb10 : (Spec.backStep (List.replicate n 0) 1 0).getD 0 0 = 1 := by
              rw [hstep1, getD_wrapMiddle_zero]
            have hmid_range := mid_prefs_in_range_of_car1_at_zero hn hb1v (by omega) (by omega) hb10
              (by simp at hwlen; omega) (fun x hx => hwin x (by simp [hx])) hout
            let mid := rest.take (n - 2)
            let u := mid.map (· - 1)
            have hmid_len : mid.length = n - 2 := by simp [mid]; simp at hwlen; omega
            have hu_len : u.length = n - 2 := by simp [u, hmid_len]
            have hmid_in : ∀ x ∈ mid, 0 < x ∧ x < n - 1 := fun x hx =>
              hmid_range x (by simpa [mid, (by omega : n - 1 - 1 = n - 2)] using hx)
            have hu_in : ∀ x ∈ u, x < n - 2 := by
              intro x hx
              rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
              have := hmid_in y hy; omega
            have hmap_back : u.map (· + 1) = mid := by
              simp only [u, List.map_map]
              have : ∀ xs : List Nat, (∀ y ∈ xs, 0 < y) → xs.map (fun y => y - 1 + 1) = xs := by
                intro xs hxs
                induction xs with
                | nil => rfl
                | cons y ys ihy =>
                    simp only [List.map_cons]
                    rw [ihy (fun z hz => hxs z (by simp [hz]))]
                    have := hxs y (by simp); congr 1; omega
              exact this mid (fun y hy => (hmid_in y hy).1)
            have hw_eq : 0 :: rest = 0 :: (u.map (· + 1) ++ [0]) := by
              rw [hmap_back]
              apply list_ext_getD _ _ (by simp [hmid_len]; simp at hwlen; omega)
              intro i hi
              cases i with
              | zero => simp
              | succ i' =>
                  by_cases him : i' < n - 2
                  · change rest.getD i' 0 = ((0 :: (mid ++ [0]))[i' + 1]?).getD 0
                    rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
                    simp [mid, List.getD, List.getElem?_take_of_lt him]
                  · have hieq : i' = n - 2 := by simp at hi hwlen; omega
                    subst i'
                    have h1 : (n - 2) + 1 = n - 1 := by omega
                    change (0 :: rest).getD ((n - 2) + 1) 0 = ((0 :: (mid ++ [0]))[(n - 2) + 1]?).getD 0
                    rw [h1, hlast0, ← h1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
                    simp [hmid_len]
            have hdpl_u : distinctPrefixLen u = k - 1 := by
              have h0not : 0 ∉ u.map (· + 1) := by simp
              rw [hw_eq, distinctPrefixLen_zero_mid_zero h0not, distinctPrefixLen_map_add1] at hdpl
              omega
            have hu_out : Spec.backOutcome (n - 2) u = Spec.targetPerm (n - 2) 0 := by
              have hsim : Spec.backOutcome n (0 :: rest) =
                  Spec.backStep (wrapMiddle (Spec.backOutcome (n - 2) u)) ((n - 2) + 2) 0 := by
                rw [hw_eq]
                change Spec.backRunAux (Spec.backStep (List.replicate n 0) 1 0) 2 (u.map (· + 1) ++ [0]) = _
                rw [hstep1, backRunAux_append, backRunAux_wrapMiddle (validBoard_replicate_zero (n - 2)) (by omega) hu_in]
                have hlen_u : 2 + (u.map (· + 1)).length = (n - 2) + 2 := by simp [hu_len]; omega
                rw [hlen_u]; rfl
              rw [hsim] at hout
              have hvb_u : ValidBoard (n - 2) (n - 2) (Spec.backOutcome (n - 2) u) := by
                have h1 := validBoard_backRunAux (validBoard_replicate_zero (n - 2)) u hu_in (by omega)
                simpa [hu_len, Spec.backOutcome] using h1
              have hn_eq : (n - 2) + 2 = n := by omega
              rw [← hn_eq] at hout
              exact (wrapMiddle_final_eq_targetPerm_iff hvb_u).mp hout
            refine ⟨mem_allWords.mpr ⟨hu_len, hu_in⟩, ?_, ?_⟩
            · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              exact ⟨hu_out, by change k - 1 ≤ distinctPrefixLen u; omega⟩
            · change (if distinctPrefixLen u == k - 1 then 0 else u.getD (k - 1) 0 + 1) :: (u.map (· + 1) ++ [0]) = 0 :: rest
              rw [hdpl_u]
              simp only [beq_self_eq_true, ↓reduceIte]
              exact hw_eq.symm
      · -- Case (iii): 0 < w[0] < n - 1
        have hw0_pos : 0 < w.getD 0 0 := by omega
        rcases case3_structure hn hw hout hw0_pos hw0_lt with
          ⟨_, hk_le_n2, hwk_eq, _, hmid_range, hge_mid⟩
        rw [hdpl] at hk_le_n2 hwk_eq hge_mid
        let mid := (w.tail).take (n - 2)
        let u := mid.map (· - 1)
        have hmid_len : mid.length = n - 2 := by simp [mid, hwlen]; omega
        have hu_len : u.length = n - 2 := by simp [u, hmid_len]
        have hu_in : ∀ x ∈ u, x < n - 2 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          have := hmid_range y hy; omega
        have hmap_back : u.map (· + 1) = mid := by
          simp only [u, List.map_map]
          have : ∀ xs : List Nat, (∀ y ∈ xs, 0 < y) → xs.map (fun y => y - 1 + 1) = xs := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons y ys ihy =>
                simp only [List.map_cons]
                rw [ihy (fun z hz => hxs z (by simp [hz]))]
                have := hxs y (by simp); congr 1; omega
          exact this mid (fun y hy => (hmid_range y hy).1)
        have hdpl_u_ge : k ≤ distinctPrefixLen u := by
          rw [← distinctPrefixLen_map_add1 u, hmap_back]; exact hge_mid
        have hw_eq : w = (u.getD (k - 1) 0 + 1) :: (u.map (· + 1) ++ [0]) := by
          have huk1 : u.getD (k - 1) 0 + 1 = w.getD 0 0 := by
            have hk_eq : (k - 1) + 1 = k := by omega
            have h1 : mid.getD (k - 1) 0 = w.getD k 0 := by
              cases w with
              | nil => simp at hwlen; omega
              | cons a rest =>
                  simp only [mid, List.tail_cons, List.getD, List.getElem?_take_of_lt (by omega : k - 1 < n - 2)]
                  rw [← hk_eq]; rfl
            have h2 : u.getD (k - 1) 0 = mid.getD (k - 1) 0 - 1 := by
              change ((mid.map (· - 1))[k - 1]?).getD 0 = mid.getD (k - 1) 0 - 1
              rw [List.getElem?_map, getD_eq_getElem?_some mid (k - 1) (by omega)]; rfl
            rw [h2, h1, hwk_eq]; omega
          rw [huk1, hmap_back]
          cases w with
          | nil => simp at hwlen; omega
          | cons a rest =>
              apply list_ext_getD _ _ (by simp [mid]; simp at hwlen; omega)
              intro i hi
              cases i with
              | zero => simp
              | succ i' =>
                  by_cases him : i' < n - 2
                  · change rest.getD i' 0 = ((a :: (mid ++ [0]))[i' + 1]?).getD 0
                    rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
                    simp [mid, List.getD, List.getElem?_take_of_lt him]
                  · have hieq : i' = n - 2 := by simp at hi hwlen; omega
                    subst i'
                    have h1 : (n - 2) + 1 = n - 1 := by omega
                    change (a :: rest).getD ((n - 2) + 1) 0 = ((a :: (mid ++ [0]))[(n - 2) + 1]?).getD 0
                    rw [h1, hlast0, ← h1, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
                    simp [hmid_len]
        have hu_out : Spec.backOutcome (n - 2) u = Spec.targetPerm (n - 2) 0 := by
          rw [hw_eq] at hout
          exact (case3_backOutcome_iff hn (by omega) hk_le_n2 hu_len hu_in
            ((distinctPrefixLen_ge_iff u k).mp hdpl_u_ge).2).mp hout
        have hbf : (distinctPrefixLen u == k - 1) = false := beq_false_of_ne (by omega)
        refine ⟨mem_allWords.mpr ⟨hu_len, hu_in⟩, ?_, ?_⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨hu_out, by change k - 1 ≤ distinctPrefixLen u; omega⟩
        · change (if distinctPrefixLen u == k - 1 then 0 else u.getD (k - 1) 0 + 1) :: (u.map (· + 1) ++ [0]) = w
          rw [hbf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hw_eq.symm
    · intro u hu hq
      rcases mem_allWords.mp hu with ⟨hulen, huin⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
      rcases hq with ⟨hu_out, hdpl_ge⟩
      have hinv : ∀ a : Nat, (((a :: (u.map (· + 1) ++ [0])).tail).take (n - 2)).map (· - 1) = u := by
        intro a
        have h1 : ((a :: (u.map (· + 1) ++ [0])).tail).take (n - 2) = u.map (· + 1) := by
          simp only [List.tail_cons]
          rw [List.take_append_of_le_length (by simp [hulen]), List.take_of_length_le (by simp [hulen])]
        rw [h1, List.map_map]
        have : ∀ xs : List Nat, xs.map (fun x => x + 1 - 1) = xs := by
          intro xs; induction xs with | nil => rfl | cons x xs _ => simp
        exact this u
      by_cases heq : distinctPrefixLen u = k - 1
      · -- Case (ii) inverse
        have hbt : (distinctPrefixLen u == k - 1) = true := beq_iff_eq.mpr heq
        simp only [hbt, ↓reduceIte]
        let w := 0 :: (u.map (· + 1) ++ [0])
        have hwin : ∀ a ∈ w, a < n := by
          intro a ha
          simp only [w, List.mem_cons, List.mem_append, List.mem_map] at ha
          rcases ha with rfl | (⟨x, hx, rfl⟩ | h0)
          · omega
          · have := huin x hx; omega
          · simp at h0; omega
        have hw_dpl : distinctPrefixLen w = k := by
          have h0not : 0 ∉ u.map (· + 1) := by simp
          rw [distinctPrefixLen_zero_mid_zero h0not, distinctPrefixLen_map_add1, heq]; omega
        have hw_out : Spec.backOutcome n w = Spec.targetPerm n 0 := by
          have hstep1 : Spec.backStep (List.replicate n 0) 1 0 = wrapMiddle (List.replicate (n - 2) 0) := by
            have hget : (List.replicate n 0)[0]? = some 0 := by simp [(by omega : 0 < n)]
            rw [backStep_zero hget]
            apply list_ext_getD _ _ (by simp [length_wrapMiddle]; omega)
            intro i hi
            simp at hi
            cases i with
            | zero => rw [getD_set_eq _ _ _ (by simp; omega), getD_wrapMiddle_zero]
            | succ i' =>
                rw [getD_set_ne _ _ _ _ (by omega)]
                have hlhs : (List.replicate n 0).getD (i' + 1) 0 = 0 := by simp [List.getD, hi]
                rw [hlhs]
                by_cases him : i' < n - 2
                · rw [getD_wrapMiddle_mid _ i' (by simp; exact him)]
                  simp [List.getD, him]
                · have hieq : i' = n - 2 := by omega
                  subst i'
                  have hlen_r : n - 2 + 1 = (List.replicate (n - 2) 0).length + 1 := by simp
                  rw [hlen_r, getD_wrapMiddle_last]
          change Spec.backRunAux (Spec.backStep (List.replicate n 0) 1 0) 2 (u.map (· + 1) ++ [0]) = _
          rw [hstep1, backRunAux_append, backRunAux_wrapMiddle (validBoard_replicate_zero (n - 2)) (by omega) huin]
          have hlen_u : 2 + (u.map (· + 1)).length = (n - 2) + 2 := by simp [hulen]; omega
          rw [hlen_u]
          have hvb_u : ValidBoard (n - 2) (n - 2) (Spec.backOutcome (n - 2) u) := by
            have h1 := validBoard_backRunAux (validBoard_replicate_zero (n - 2)) u huin (by omega)
            simpa [hulen, Spec.backOutcome] using h1
          have hn_eq : (n - 2) + 2 = n := by omega
          rw [← hn_eq]
          exact (wrapMiddle_final_eq_targetPerm_iff hvb_u).mpr hu_out
        refine ⟨mem_allWords.mpr ⟨by simp [hulen]; omega, hwin⟩, ?_, hinv 0⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
        exact ⟨by simp; omega, hw_out, hw_dpl⟩
      · -- Case (iii) inverse
        have hbf : (distinctPrefixLen u == k - 1) = false := beq_false_of_ne heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hk_le_dpl : k ≤ distinctPrefixLen u := by omega
        have hk_le_n2 : k ≤ n - 2 := by have := distinctPrefixLen_le u; omega
        let w := (u.getD (k - 1) 0 + 1) :: (u.map (· + 1) ++ [0])
        have hwin : ∀ a ∈ w, a < n := by
          intro a ha
          simp only [w, List.mem_cons, List.mem_append, List.mem_map] at ha
          rcases ha with rfl | (⟨x, hx, rfl⟩ | h0)
          · have := huin _ (List.mem_of_getElem? (getD_eq_getElem?_some u (k - 1) (by omega))); omega
          · have := huin x hx; omega
          · simp at h0; omega
        have hw0_ne : u.getD (k - 1) 0 + 1 ≠ n - 1 := by
          have := huin _ (List.mem_of_getElem? (getD_eq_getElem?_some u (k - 1) (by omega))); omega
        have hw_out : Spec.backOutcome n w = Spec.targetPerm n 0 :=
          (case3_backOutcome_iff hn (by omega) hk_le_n2 hulen huin
            ((distinctPrefixLen_ge_iff u k).mp hk_le_dpl).2).mpr hu_out
        have hw_dpl : distinctPrefixLen w = k := by
          have hmid_k : (u.map (· + 1)).getD (k - 1) 0 = u.getD (k - 1) 0 + 1 := by
            change ((u.map (· + 1))[k - 1]?).getD 0 = u.getD (k - 1) 0 + 1
            rw [List.getElem?_map, getD_eq_getElem?_some u (k - 1) (by omega)]; rfl
          have hdpl_m : k ≤ distinctPrefixLen (u.map (· + 1)) := by
            rw [distinctPrefixLen_map_add1]; exact hk_le_dpl
          have h := distinctPrefixLen_case3 hk2 hdpl_m
          rw [hmid_k] at h
          exact h
        refine ⟨mem_allWords.mpr ⟨by simp [hulen]; omega, hwin⟩, ?_, hinv (u.getD (k - 1) 0 + 1)⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
        exact ⟨by simpa [w] using hw0_ne, hw_out, hw_dpl⟩

end BGP52
