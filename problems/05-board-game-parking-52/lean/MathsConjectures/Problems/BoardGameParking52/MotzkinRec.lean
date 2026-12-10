module

public import Init
public import MathsConjectures.Problems.BoardGameParking52.Recurrence

@[expose] public section

namespace BGP52

/-! ### Motzkin path encoding and return counts -/

/-- Validate a Motzkin lattice path encoded over `{0 = H, 1 = U, 2 = D}` starting at height `h`,
staying at height `≥ 0`, and ending at height `0`. -/
noncomputable def isMotzkinFrom : Nat → List Nat → Bool
  | h, [] => h == 0
  | h, 0 :: rest => isMotzkinFrom h rest
  | h, 1 :: rest => isMotzkinFrom (h + 1) rest
  | 0, 2 :: _ => false
  | h + 1, 2 :: rest => isMotzkinFrom h rest
  | _, _ :: _ => false

/-- Number of steps in a Motzkin path (starting from height `h`) that land at height `0`. -/
noncomputable def retCount : Nat → List Nat → Nat
  | _, [] => 0
  | h, 0 :: rest => (if h == 0 then 1 else 0) + retCount h rest
  | h, 1 :: rest => retCount (h + 1) rest
  | 0, 2 :: _ => 0
  | h + 1, 2 :: rest => (if h == 0 then 1 else 0) + retCount h rest
  | _, _ :: _ => 0

/-- Number of Motzkin paths of length `n` with exactly `k` primitive returns to height `0`. -/
noncomputable def motzkinRet (n k : Nat) : Nat :=
  ((Spec.allWords 3 n).filter (fun p => isMotzkinFrom 0 p && (retCount 0 p == k))).length

theorem motzkinRet_1_1 : motzkinRet 1 1 = 1 := by
  decide +kernel

theorem motzkinRet_2_1 : motzkinRet 2 1 = 1 := by
  decide +kernel

theorem motzkinRet_2_2 : motzkinRet 2 2 = 1 := by
  decide +kernel

/-! ### Counting Motzkin paths via `Spec.allWords 3` -/

theorem filter_allWords_3_succ (step : Nat) (p : List Nat → Bool) :
    ((Spec.allWords 3 (step + 1)).filter p).length =
      ((Spec.allWords 3 step).filter (fun w => p (0 :: w))).length +
      ((Spec.allWords 3 step).filter (fun w => p (1 :: w))).length +
      ((Spec.allWords 3 step).filter (fun w => p (2 :: w))).length := by
  simp only [Spec.allWords]
  have hr : List.range 3 = [0, 1, 2] := by decide +kernel
  rw [hr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
    List.length_append, List.filter_map, List.length_map, Function.comp_def]
  omega

theorem motzkinAux_eq_filter_allWords (step : Nat) :
    ∀ h, ((Spec.allWords 3 step).filter (isMotzkinFrom h)).length = Spec.motzkinAux step h := by
  induction step with
  | zero =>
      intro h
      simp only [Spec.allWords, Spec.motzkinAux, List.filter_cons, List.filter_nil, isMotzkinFrom]
      cases h <;> simp
  | succ step ih =>
      intro h
      rw [filter_allWords_3_succ]
      simp only [Spec.motzkinAux]
      have h0 : ((Spec.allWords 3 step).filter (fun w => isMotzkinFrom h (0 :: w))).length =
          Spec.motzkinAux step h := ih h
      have h1 : ((Spec.allWords 3 step).filter (fun w => isMotzkinFrom h (1 :: w))).length =
          Spec.motzkinAux step (h + 1) := ih (h + 1)
      rw [h0, h1]
      cases h with
      | zero =>
          simp [isMotzkinFrom]
      | succ h' =>
          have h2 : ((Spec.allWords 3 step).filter (fun w => isMotzkinFrom (h' + 1) (2 :: w))).length =
              Spec.motzkinAux step h' := ih h'
          rw [h2]

theorem motzkin_eq_filter_allWords (n : Nat) :
    Spec.motzkin n = ((Spec.allWords 3 n).filter (isMotzkinFrom 0)).length :=
  (motzkinAux_eq_filter_allWords n 0).symm

/-! ### Bounds on `retCount` and partition by return count -/

theorem retCount_le_length (p : List Nat) : ∀ h, retCount h p ≤ p.length := by
  induction p with
  | nil => intro _; simp [retCount]
  | cons a rest ih =>
      intro h
      match a with
      | 0 =>
          simp only [retCount, List.length_cons]
          have := ih h
          split <;> omega
      | 1 =>
          simp only [retCount, List.length_cons]
          have := ih (h + 1)
          omega
      | 2 =>
          cases h with
          | zero => simp [retCount]
          | succ h' =>
              simp only [retCount, List.length_cons]
              have := ih h'
              split <;> omega
      | _ + 3 => simp [retCount]

theorem retCount_pos (p : List Nat) :
    ∀ h, isMotzkinFrom h p = true → p ≠ [] → 1 ≤ retCount h p := by
  induction p with
  | nil => intro _ _ hne; exact False.elim (hne rfl)
  | cons a rest ih =>
      intro h hm _
      cases rest with
      | nil =>
          match a with
          | 0 =>
              simp only [isMotzkinFrom, beq_iff_eq] at hm
              subst hm
              simp [retCount]
          | 1 => simp [isMotzkinFrom] at hm
          | 2 =>
              cases h with
              | zero => simp [isMotzkinFrom] at hm
              | succ h' =>
                  simp only [isMotzkinFrom, beq_iff_eq] at hm
                  subst hm
                  simp [retCount]
          | _ + 3 => simp [isMotzkinFrom] at hm
      | cons b rest' =>
          match a with
          | 0 =>
              simp only [isMotzkinFrom] at hm
              simp only [retCount]
              have := ih h hm (by simp)
              omega
          | 1 =>
              simp only [isMotzkinFrom] at hm
              simp only [retCount]
              exact ih (h + 1) hm (by simp)
          | 2 =>
              cases h with
              | zero => simp [isMotzkinFrom] at hm
              | succ h' =>
                  simp only [isMotzkinFrom] at hm
                  simp only [retCount]
                  have := ih h' hm (by simp)
                  omega
          | _ + 3 => simp [isMotzkinFrom] at hm

private theorem sumUp_indicator (k len : Nat) (hk : k < len) :
    sumUp (fun j => if j == k then 1 else 0) len = 1 := by
  induction len with
  | zero => omega
  | succ m ih =>
      rw [sumUp_succ]
      by_cases hkm : k < m
      · have hne : (m == k) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hkm
      · have hkeq : k = m := by omega
        subst hkeq
        have hzero : ∀ l, l ≤ k → sumUp (fun j => if j == k then 1 else 0) l = 0 := by
          intro l hl
          induction l with
          | zero => rfl
          | succ l' ihl =>
              rw [sumUp_succ, ihl (by omega)]
              have hne : (l' == k) = false := beq_false_of_ne (by omega)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [hzero k (Nat.le_refl k)]
        simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add]

private theorem sumUp_zero_const (n : Nat) : sumUp (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumUp, ih]

private theorem filter_partition_sumUp_offset {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat)
    (base len : Nat) (hbound : ∀ x ∈ xs, p x = true → base ≤ f x ∧ f x < base + len) :
    (xs.filter p).length =
      sumUp (fun j => (xs.filter (fun x => p x && (f x == base + j))).length) len := by
  induction xs with
  | nil =>
      simp only [List.filter_nil, List.length_nil]
      exact (sumUp_zero_const len).symm
  | cons a as ih =>
      have ih' := ih (fun x hx hpx => hbound x (by simp [hx]) hpx)
      simp only [List.filter_cons]
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          exact ih'
      | true =>
          simp only [↓reduceIte, Bool.true_and, List.length_cons]
          rw [ih']
          have hba := hbound a (by simp) hpa
          have hstep :
              sumUp (fun j => ((if (f a == base + j) = true then a :: as.filter (fun x => p x && (f x == base + j))
                  else as.filter (fun x => p x && (f x == base + j)))).length) len =
              sumUp (fun j => (as.filter (fun x => p x && (f x == base + j))).length +
                  (if j == f a - base then 1 else 0)) len := by
            apply sumUp_congr
            intro j _
            by_cases hjeq : f a = base + j
            · have h1 : (f a == base + j) = true := beq_iff_eq.mpr hjeq
              have h2 : (j == f a - base) = true := beq_iff_eq.mpr (by omega)
              simp [h1, h2]
            · have h1 : (f a == base + j) = false := beq_false_of_ne hjeq
              have h2 : (j == f a - base) = false := beq_false_of_ne (by omega)
              simp [h1, h2]
          rw [hstep, sumUp_add, sumUp_indicator (f a - base) len (by omega)]

theorem motzkin_eq_sum_motzkinRet (n : Nat) (hn : 0 < n) :
    Spec.motzkin n = sumUp (fun i => motzkinRet n (i + 1)) n := by
  rw [motzkin_eq_filter_allWords]
  have hpart := filter_partition_sumUp_offset (Spec.allWords 3 n) (isMotzkinFrom 0) (retCount 0) 1 n (by
    intro p hp hm
    rcases mem_allWords.mp hp with ⟨hplen, _⟩
    have hne : p ≠ [] := by intro h; subst h; simp at hplen; omega
    have h1 := retCount_pos p 0 hm hne
    have h2 := retCount_le_length p 0
    omega)
  rw [hpart]
  apply sumUp_congr
  intro i _
  unfold motzkinRet
  have hadd : 1 + i = i + 1 := Nat.add_comm 1 i
  rw [hadd]

/-! ### Append and height-shift properties of `isMotzkinFrom` and `retCount` -/

theorem isMotzkinFrom_append (p q : List Nat) :
    ∀ h, isMotzkinFrom h p = true → isMotzkinFrom h (p ++ q) = isMotzkinFrom 0 q := by
  induction p with
  | nil =>
      intro h hm
      simp only [isMotzkinFrom, beq_iff_eq] at hm
      subst hm
      rfl
  | cons a rest ih =>
      intro h hm
      match a with
      | 0 => exact ih h hm
      | 1 => exact ih (h + 1) hm
      | 2 =>
          cases h with
          | zero => simp [isMotzkinFrom] at hm
          | succ h' => exact ih h' hm
      | _ + 3 => simp [isMotzkinFrom] at hm

theorem retCount_append (p q : List Nat) :
    ∀ h, isMotzkinFrom h p = true → retCount h (p ++ q) = retCount h p + retCount 0 q := by
  induction p with
  | nil =>
      intro h hm
      simp only [isMotzkinFrom, beq_iff_eq] at hm
      subst hm
      simp [retCount]
  | cons a rest ih =>
      intro h hm
      match a with
      | 0 =>
          simp only [List.cons_append, retCount]
          rw [ih h hm]
          omega
      | 1 =>
          simp only [List.cons_append, retCount]
          exact ih (h + 1) hm
      | 2 =>
          cases h with
          | zero => simp [isMotzkinFrom] at hm
          | succ h' =>
              simp only [List.cons_append, retCount]
              rw [ih h' hm]
              omega
      | _ + 3 => simp [isMotzkinFrom] at hm

theorem isMotzkinFrom_shift_append (p q : List Nat) :
    ∀ h, isMotzkinFrom h p = true → isMotzkinFrom (h + 1) (p ++ 2 :: q) = isMotzkinFrom 0 q := by
  induction p with
  | nil =>
      intro h hm
      simp only [isMotzkinFrom, beq_iff_eq] at hm
      subst hm
      rfl
  | cons a rest ih =>
      intro h hm
      match a with
      | 0 => exact ih h hm
      | 1 => exact ih (h + 1) hm
      | 2 =>
          cases h with
          | zero => simp [isMotzkinFrom] at hm
          | succ h' => exact ih h' hm
      | _ + 3 => simp [isMotzkinFrom] at hm

theorem retCount_shift_append (p q : List Nat) :
    ∀ h, isMotzkinFrom h p = true → retCount (h + 1) (p ++ 2 :: q) = 1 + retCount 0 q := by
  induction p with
  | nil =>
      intro h hm
      simp only [isMotzkinFrom, beq_iff_eq] at hm
      subst hm
      simp [retCount]
  | cons a rest ih =>
      intro h hm
      match a with
      | 0 =>
          simp only [List.cons_append, retCount]
          have hne : (h + 1 == 0) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih h hm
      | 1 =>
          simp only [List.cons_append, retCount]
          exact ih (h + 1) hm
      | 2 =>
          cases h with
          | zero => simp [isMotzkinFrom] at hm
          | succ h' =>
              simp only [List.cons_append, retCount]
              have hne : (h' + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ih h' hm
      | _ + 3 => simp [isMotzkinFrom] at hm

/-! ### Path splitting at first return and at the `r`-th return -/

/-- Split a path starting at height `h + 1` at its first return to height `0`:
returns `(p, q)` such that `w = p ++ 2 :: q` with `isMotzkinFrom h p = true`. -/
noncomputable def splitFirstRet : Nat → List Nat → List Nat × List Nat
  | _, [] => ([], [])
  | h, 0 :: rest =>
      let pq := splitFirstRet h rest
      (0 :: pq.1, pq.2)
  | h, 1 :: rest =>
      let pq := splitFirstRet (h + 1) rest
      (1 :: pq.1, pq.2)
  | 0, 2 :: rest => ([], rest)
  | h + 1, 2 :: rest =>
      let pq := splitFirstRet h rest
      (2 :: pq.1, pq.2)
  | _, x :: rest => (x :: rest, [])

theorem splitFirstRet_spec (w : List Nat) :
    ∀ h, isMotzkinFrom (h + 1) w = true →
      let pq := splitFirstRet h w
      w = pq.1 ++ 2 :: pq.2 ∧ isMotzkinFrom h pq.1 = true ∧ isMotzkinFrom 0 pq.2 = true := by
  induction w with
  | nil =>
      intro h hm
      simp [isMotzkinFrom] at hm
  | cons a rest ih =>
      intro h hm
      match a with
      | 0 =>
          rcases ih h hm with ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          simp only [splitFirstRet, List.cons_append]
          exact congrArg (0 :: ·) h1
      | 1 =>
          rcases ih (h + 1) hm with ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          simp only [splitFirstRet, List.cons_append]
          exact congrArg (1 :: ·) h1
      | 2 =>
          cases h with
          | zero =>
              exact ⟨rfl, rfl, hm⟩
          | succ h' =>
              rcases ih h' hm with ⟨h1, h2, h3⟩
              refine ⟨?_, h2, h3⟩
              simp only [splitFirstRet, List.cons_append]
              exact congrArg (2 :: ·) h1
      | _ + 3 => simp [isMotzkinFrom] at hm

theorem splitFirstRet_append (p q : List Nat) :
    ∀ h, isMotzkinFrom h p = true → splitFirstRet h (p ++ 2 :: q) = (p, q) := by
  induction p with
  | nil =>
      intro h hm
      simp only [isMotzkinFrom, beq_iff_eq] at hm
      subst hm
      rfl
  | cons a rest ih =>
      intro h hm
      match a with
      | 0 =>
          simp only [List.cons_append, splitFirstRet, ih h hm]
      | 1 =>
          simp only [List.cons_append, splitFirstRet, ih (h + 1) hm]
      | 2 =>
          cases h with
          | zero => simp [isMotzkinFrom] at hm
          | succ h' =>
              simp only [List.cons_append, splitFirstRet, ih h' hm]
      | _ + 3 => simp [isMotzkinFrom] at hm

/-- Split a Motzkin path starting at height `h` right after its `r`-th return to height `0`. -/
noncomputable def splitAfterRet : Nat → Nat → List Nat → List Nat × List Nat
  | 0, 0, w => ([], w)
  | _, _, [] => ([], [])
  | r, h, 0 :: rest =>
      let r' := if h == 0 then r - 1 else r
      let pq := splitAfterRet r' h rest
      (0 :: pq.1, pq.2)
  | r, h, 1 :: rest =>
      let pq := splitAfterRet r (h + 1) rest
      (1 :: pq.1, pq.2)
  | _, 0, 2 :: rest => (2 :: rest, [])
  | r, h + 1, 2 :: rest =>
      let r' := if h == 0 then r - 1 else r
      let pq := splitAfterRet r' h rest
      (2 :: pq.1, pq.2)
  | _, _, x :: rest => (x :: rest, [])

theorem splitAfterRet_spec (w : List Nat) :
    ∀ r h, isMotzkinFrom h w = true → r ≤ retCount h w → (h = 0 ∨ 1 ≤ r) →
      let pq := splitAfterRet r h w
      w = pq.1 ++ pq.2 ∧ isMotzkinFrom h pq.1 = true ∧ isMotzkinFrom 0 pq.2 = true ∧
        retCount h pq.1 = r := by
  induction w with
  | nil =>
      intro r h hm hle _
      simp only [isMotzkinFrom, beq_iff_eq] at hm
      subst hm
      simp only [retCount] at hle
      have hr0 : r = 0 := by omega
      subst hr0
      exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a rest ih =>
      intro r h hm hle hinv
      by_cases hbase : r = 0 ∧ h = 0
      · rcases hbase with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, hm, rfl⟩
      · have hr1 : 1 ≤ r := by omega
        match a with
        | 0 =>
            cases h with
            | zero =>
                cases r with
                | zero => omega
                | succ r' =>
                    simp only [retCount, beq_self_eq_true, ↓reduceIte] at hle
                    rcases ih r' 0 hm (by omega) (Or.inl rfl) with ⟨h1, h2, h3, h4⟩
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · simp only [splitAfterRet, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel,
                        List.cons_append]
                      exact congrArg (0 :: ·) h1
                    · simp only [splitAfterRet, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel,
                        isMotzkinFrom]
                      exact h2
                    · simp only [splitAfterRet, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel]
                      exact h3
                    · simp only [splitAfterRet, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel,
                        retCount]
                      omega
            | succ h' =>
                have hne : (h' + 1 == 0) = false := beq_false_of_ne (by omega)
                simp only [retCount, hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hle
                rcases ih r (h' + 1) hm hle (Or.inr hr1) with ⟨h1, h2, h3, h4⟩
                refine ⟨?_, ?_, ?_, ?_⟩
                · simp only [splitAfterRet, hne, Bool.false_eq_true, ↓reduceIte, List.cons_append]
                  exact congrArg (0 :: ·) h1
                · simp only [splitAfterRet, hne, Bool.false_eq_true, ↓reduceIte, isMotzkinFrom]
                  exact h2
                · simp only [splitAfterRet, hne, Bool.false_eq_true, ↓reduceIte]
                  exact h3
                · simp only [splitAfterRet, hne, Bool.false_eq_true, ↓reduceIte, retCount,
                    Nat.zero_add]
                  exact h4
        | 1 =>
            simp only [retCount] at hle
            rcases ih r (h + 1) hm hle (Or.inr hr1) with ⟨h1, h2, h3, h4⟩
            have hsp : splitAfterRet r h (1 :: rest) =
                (1 :: (splitAfterRet r (h + 1) rest).1, (splitAfterRet r (h + 1) rest).2) := by
              cases r with
              | zero => omega
              | succ _ => rfl
            rw [hsp]
            exact ⟨congrArg (1 :: ·) h1, h2, h3, h4⟩
        | 2 =>
            cases h with
            | zero => simp [isMotzkinFrom] at hm
            | succ h' =>
                cases h' with
                | zero =>
                    cases r with
                    | zero => omega
                    | succ r' =>
                        simp only [retCount, beq_self_eq_true, ↓reduceIte] at hle
                        rcases ih r' 0 hm (by omega) (Or.inl rfl) with ⟨h1, h2, h3, h4⟩
                        refine ⟨?_, ?_, ?_, ?_⟩
                        · simp only [splitAfterRet, beq_self_eq_true, ↓reduceIte,
                            Nat.add_sub_cancel, List.cons_append]
                          exact congrArg (2 :: ·) h1
                        · simp only [splitAfterRet, beq_self_eq_true, ↓reduceIte,
                            Nat.add_sub_cancel, isMotzkinFrom]
                          exact h2
                        · simp only [splitAfterRet, beq_self_eq_true, ↓reduceIte,
                            Nat.add_sub_cancel]
                          exact h3
                        · simp only [splitAfterRet, beq_self_eq_true, ↓reduceIte,
                            Nat.add_sub_cancel, retCount]
                          omega
                | succ h'' =>
                    have hne : (h'' + 1 == 0) = false := beq_false_of_ne (by omega)
                    simp only [retCount, hne, Bool.false_eq_true, ↓reduceIte,
                      Nat.zero_add] at hle
                    rcases ih r (h'' + 1) hm hle (Or.inr hr1) with ⟨h1, h2, h3, h4⟩
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · simp only [splitAfterRet, hne, Bool.false_eq_true, ↓reduceIte,
                        List.cons_append]
                      exact congrArg (2 :: ·) h1
                    · simp only [splitAfterRet, hne, Bool.false_eq_true, ↓reduceIte,
                        isMotzkinFrom]
                      exact h2
                    · simp only [splitAfterRet, hne, Bool.false_eq_true, ↓reduceIte]
                      exact h3
                    · simp only [splitAfterRet, hne, Bool.false_eq_true, ↓reduceIte,
                        retCount, Nat.zero_add]
                      exact h4
        | _ + 3 => simp [isMotzkinFrom] at hm

private theorem splitAfterRet_zero_step (r h : Nat) (rest : List Nat) (hne : r ≠ 0 ∨ h ≠ 0) :
    splitAfterRet r h (0 :: rest) =
      let r' := if h == 0 then r - 1 else r
      let pq := splitAfterRet r' h rest
      (0 :: pq.1, pq.2) := by
  cases r <;> cases h <;> first | omega | rfl

private theorem splitAfterRet_two_step (r h : Nat) (rest : List Nat) :
    splitAfterRet r (h + 1) (2 :: rest) =
      let r' := if h == 0 then r - 1 else r
      let pq := splitAfterRet r' h rest
      (2 :: pq.1, pq.2) := by
  cases r <;> rfl

theorem splitAfterRet_append (p q : List Nat) :
    ∀ h, isMotzkinFrom h p = true → splitAfterRet (retCount h p) h (p ++ q) = (p, q) := by
  induction p with
  | nil =>
      intro h hm
      simp only [isMotzkinFrom, beq_iff_eq] at hm
      subst hm
      simp [retCount, splitAfterRet]
  | cons a rest ih =>
      intro h hm
      match a with
      | 0 =>
          cases h with
          | zero =>
              have hr : retCount 0 (0 :: rest) = retCount 0 rest + 1 := by
                simp only [retCount, beq_self_eq_true, ↓reduceIte]; omega
              rw [hr, List.cons_append, splitAfterRet_zero_step _ _ _ (Or.inl (by omega))]
              simp only [beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel, ih 0 hm]
          | succ h' =>
              have hne : (h' + 1 == 0) = false := beq_false_of_ne (by omega)
              have hr : retCount (h' + 1) (0 :: rest) = retCount (h' + 1) rest := by
                simp [retCount, hne]
              rw [hr, List.cons_append, splitAfterRet_zero_step _ _ _ (Or.inr (by omega))]
              simp only [hne, Bool.false_eq_true, ↓reduceIte, ih (h' + 1) hm]
      | 1 =>
          have hne_rest : rest ≠ [] := by
            intro hnil; subst hnil; simp [isMotzkinFrom] at hm
          have hpos : 1 ≤ retCount (h + 1) rest := retCount_pos rest (h + 1) hm hne_rest
          simp only [List.cons_append, retCount]
          have hsp : splitAfterRet (retCount (h + 1) rest) h (1 :: (rest ++ q)) =
              (1 :: (splitAfterRet (retCount (h + 1) rest) (h + 1) (rest ++ q)).1,
               (splitAfterRet (retCount (h + 1) rest) (h + 1) (rest ++ q)).2) := by
            cases hrc : retCount (h + 1) rest with
            | zero => omega
            | succ _ => rfl
          rw [hsp, ih (h + 1) hm]
      | 2 =>
          cases h with
          | zero => simp [isMotzkinFrom] at hm
          | succ h' =>
              cases h' with
              | zero =>
                  have hr : retCount 1 (2 :: rest) = retCount 0 rest + 1 := by
                    simp only [retCount, beq_self_eq_true, ↓reduceIte]; omega
                  rw [hr, List.cons_append, splitAfterRet_two_step]
                  simp only [beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel, ih 0 hm]
              | succ h'' =>
                  have hne : (h'' + 1 == 0) = false := beq_false_of_ne (by omega)
                  have hr : retCount (h'' + 2) (2 :: rest) = retCount (h'' + 1) rest := by
                    simp [retCount, hne]
                  rw [hr, List.cons_append, splitAfterRet_two_step]
                  simp only [hne, Bool.false_eq_true, ↓reduceIte, ih (h'' + 1) hm]
      | _ + 3 => simp [isMotzkinFrom] at hm

/-! ### Recurrence for `k = 1` (`n ≥ 3`) -/

theorem motzkinRet_rec_one (n : Nat) (hn : 3 ≤ n) :
    motzkinRet n 1 = sumUp (fun i => motzkinRet (n - 2) (i + 1)) (n - 2) := by
  rw [← motzkin_eq_sum_motzkinRet (n - 2) (by omega), motzkin_eq_filter_allWords]
  unfold motzkinRet
  apply nodup_filter_card_eq
    (Spec.allWords 3 n) (Spec.allWords 3 (n - 2))
    (fun p => isMotzkinFrom 0 p && (retCount 0 p == 1))
    (isMotzkinFrom 0)
    (fun w => (splitFirstRet 0 w.tail).1)
    (fun p => 1 :: (p ++ [2]))
    (nodup_allWords 3 n) (nodup_allWords 3 (n - 2))
  · intro w hw hpred
    rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨hm, hret⟩
    cases w with
    | nil => simp at hwlen; omega
    | cons a rest =>
        match a with
        | 0 =>
            simp only [isMotzkinFrom] at hm
            have hne : rest ≠ [] := by intro h; subst h; simp at hwlen; omega
            have hpos := retCount_pos rest 0 hm hne
            simp only [retCount, beq_self_eq_true, ↓reduceIte] at hret
            omega
        | 1 =>
            simp only [isMotzkinFrom] at hm
            rcases splitFirstRet_spec rest 0 hm with ⟨hrest_eq, hmp, hmq⟩
            have hret_s := retCount_shift_append (splitFirstRet 0 rest).1 (splitFirstRet 0 rest).2 0 hmp
            simp only [retCount] at hret
            rw [hrest_eq, hret_s] at hret
            have hq_nil : (splitFirstRet 0 rest).2 = [] := by
              cases hq : (splitFirstRet 0 rest).2 with
              | nil => rfl
              | cons b bs =>
                  rw [hq] at hmq hret
                  have hpos := retCount_pos (b :: bs) 0 hmq (by simp)
                  omega
            rw [hq_nil] at hrest_eq
            have hplen : (splitFirstRet 0 rest).1.length = n - 2 := by
              have hlen := congrArg List.length hrest_eq
              simp at hwlen hlen
              omega
            have hpin : ∀ x ∈ (splitFirstRet 0 rest).1, x < 3 := by
              intro x hx
              apply hwin x
              simp only [List.mem_cons]
              right
              rw [hrest_eq]
              simp [hx]
            refine ⟨mem_allWords.mpr ⟨hplen, hpin⟩, hmp, ?_⟩
            simp only [List.tail_cons]
            exact congrArg (1 :: ·) hrest_eq.symm
        | 2 => simp [isMotzkinFrom] at hm
        | _ + 3 => simp [isMotzkinFrom] at hm
  · intro p hp hmp
    rcases mem_allWords.mp hp with ⟨hplen, hpin⟩
    have hwlen : (1 :: (p ++ [2])).length = n := by simp [hplen]; omega
    have hwin : ∀ x ∈ (1 :: (p ++ [2])), x < 3 := by
      intro x hx
      simp at hx
      rcases hx with rfl | hxp | rfl
      · omega
      · exact hpin x hxp
      · omega
    have hm' : isMotzkinFrom 0 (1 :: (p ++ [2])) = true := by
      simp only [isMotzkinFrom]
      exact isMotzkinFrom_shift_append p [] 0 hmp
    have hret' : retCount 0 (1 :: (p ++ [2])) = 1 := by
      simp only [retCount]
      rw [retCount_shift_append p [] 0 hmp]
      rfl
    refine ⟨mem_allWords.mpr ⟨hwlen, hwin⟩, by simp [hm', hret'], ?_⟩
    simp only [List.tail_cons]
    have hsp := splitFirstRet_append p [] 0 hmp
    change (splitFirstRet 0 (p ++ 2 :: [])).1 = p
    rw [hsp]

/-! ### Recurrence for `2 ≤ k ≤ n` (`n ≥ 3`) -/

private theorem filter_split_bool_len {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter q).length =
      (xs.filter (fun x => p x && q x)).length + (xs.filter (fun x => (!p x) && q x)).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.filter_cons]
      cases hp : p a <;> cases hq : q a <;> simp [ih] <;> omega

theorem motzkinRet_rec_ge2 (n k : Nat) (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    motzkinRet n k =
      motzkinRet (n - 1) (k - 1) + sumUp (fun j => motzkinRet (n - 2) (k - 1 + j)) (n - k) := by
  unfold motzkinRet
  rw [filter_split_bool_len (Spec.allWords 3 n) (fun w => w.headD 3 == 0)
    (fun p => isMotzkinFrom 0 p && (retCount 0 p == k))]
  congr 1
  · -- First step is 0 (H): bijection with length-(n-1) paths having k-1 returns
    apply nodup_filter_card_eq
      (Spec.allWords 3 n) (Spec.allWords 3 (n - 1))
      (fun w => (w.headD 3 == 0) && (isMotzkinFrom 0 w && (retCount 0 w == k)))
      (fun p => isMotzkinFrom 0 p && (retCount 0 p == k - 1))
      List.tail (fun p => 0 :: p)
      (nodup_allWords 3 n) (nodup_allWords 3 (n - 1))
    · intro w hw hpred
      rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases hpred with ⟨hhd, hm, hret⟩
      cases w with
      | nil => simp at hwlen; omega
      | cons a rest =>
          simp only [List.headD_cons] at hhd
          subst hhd
          simp only [List.tail_cons, isMotzkinFrom] at hm ⊢
          simp only [retCount, beq_self_eq_true, ↓reduceIte] at hret
          refine ⟨mem_allWords.mpr ⟨by simp at hwlen; omega, fun x hx => hwin x (by simp [hx])⟩, ?_, trivial⟩
          simp only [Bool.and_eq_true, beq_iff_eq]
          exact ⟨hm, by omega⟩
    · intro p hp hpred
      rcases mem_allWords.mp hp with ⟨hplen, hpin⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases hpred with ⟨hm, hret⟩
      have hpin0 : ∀ x ∈ 0 :: p, x < 3 := by
        intro x hx
        simp at hx
        rcases hx with rfl | hxp
        · omega
        · exact hpin x hxp
      refine ⟨mem_allWords.mpr ⟨by simp [hplen]; omega, hpin0⟩, ?_, rfl⟩
      simp only [List.headD_cons, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
        isMotzkinFrom, retCount, ↓reduceIte, beq_iff_eq]
      exact ⟨hm, by omega⟩
  · -- First step is 1 (U): block-deletion bijection with length-(n-2) paths having ≥ k-1 returns
    have hbij :
        ((Spec.allWords 3 n).filter (fun w => (!(w.headD 3 == 0)) && (isMotzkinFrom 0 w && (retCount 0 w == k)))).length =
        ((Spec.allWords 3 (n - 2)).filter (fun M => isMotzkinFrom 0 M && decide (k - 1 ≤ retCount 0 M))).length := by
      apply nodup_filter_card_eq
        (Spec.allWords 3 n) (Spec.allWords 3 (n - 2))
        (fun w => (!(w.headD 3 == 0)) && (isMotzkinFrom 0 w && (retCount 0 w == k)))
        (fun M => isMotzkinFrom 0 M && decide (k - 1 ≤ retCount 0 M))
        (fun w => let pq := splitFirstRet 0 w.tail; pq.1 ++ pq.2)
        (fun M => let pq := splitAfterRet (retCount 0 M - (k - 1)) 0 M; 1 :: (pq.1 ++ 2 :: pq.2))
        (nodup_allWords 3 n) (nodup_allWords 3 (n - 2))
      · intro w hw hpred
        rcases mem_allWords.mp hw with ⟨hwlen, hwin⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hpred
        rcases hpred with ⟨hhd_ne, hm, hret⟩
        cases w with
        | nil => simp at hwlen; omega
        | cons a rest =>
            simp only [List.headD_cons] at hhd_ne
            match a with
            | 0 => exact False.elim (hhd_ne rfl)
            | 1 =>
                simp only [isMotzkinFrom] at hm
                simp only [retCount] at hret
                rcases splitFirstRet_spec rest 0 hm with ⟨hrest_eq, hmp, hmq⟩
                have hret_s := retCount_shift_append (splitFirstRet 0 rest).1 (splitFirstRet 0 rest).2 0 hmp
                rw [hrest_eq, hret_s] at hret
                have hq_ret : retCount 0 (splitFirstRet 0 rest).2 = k - 1 := by omega
                let p := (splitFirstRet 0 rest).1
                let q := (splitFirstRet 0 rest).2
                have hM_len : (p ++ q).length = n - 2 := by
                  have hlen := congrArg List.length hrest_eq
                  simp only [List.length_cons, List.length_append] at hwlen hlen ⊢
                  dsimp only [p, q]
                  omega
                have hM_in : ∀ x ∈ p ++ q, x < 3 := by
                  intro x hx
                  apply hwin x
                  simp only [List.mem_cons]
                  right
                  rw [hrest_eq]
                  simp at hx ⊢
                  rcases hx with hxp | hxq
                  · exact Or.inl hxp
                  · exact Or.inr (Or.inr hxq)
                have hM_m : isMotzkinFrom 0 (p ++ q) = true := by
                  rw [isMotzkinFrom_append p q 0 hmp]; exact hmq
                have hM_ret : retCount 0 (p ++ q) = retCount 0 p + (k - 1) := by
                  rw [retCount_append p q 0 hmp, hq_ret]
                refine ⟨mem_allWords.mpr ⟨hM_len, hM_in⟩, ?_, ?_⟩
                · change (isMotzkinFrom 0 (p ++ q) && decide (k - 1 ≤ retCount 0 (p ++ q))) = true
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hM_m, by omega⟩
                · simp only [List.tail_cons]
                  have hsub : retCount 0 (p ++ q) - (k - 1) = retCount 0 p := by omega
                  change (let pq := splitAfterRet (retCount 0 (p ++ q) - (k - 1)) 0 (p ++ q)
                          1 :: (pq.1 ++ 2 :: pq.2)) = 1 :: rest
                  rw [hsub, splitAfterRet_append p q 0 hmp]
                  exact congrArg (1 :: ·) hrest_eq.symm
            | 2 => simp [isMotzkinFrom] at hm
            | _ + 3 => simp [isMotzkinFrom] at hm
      · intro M hM hpred
        rcases mem_allWords.mp hM with ⟨hMlen, hMin⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        rcases hpred with ⟨hmM, hge⟩
        let r := retCount 0 M - (k - 1)
        rcases splitAfterRet_spec M r 0 hmM (by omega) (Or.inl rfl) with ⟨hM_eq, hmp, hmq, hret_p⟩
        let p := (splitAfterRet r 0 M).1
        let q := (splitAfterRet r 0 M).2
        have hret_M : retCount 0 M = retCount 0 p + retCount 0 q := by
          rw [← retCount_append p q 0 hmp, ← hM_eq]
        have hret_q : retCount 0 q = k - 1 := by
          dsimp only [p, r] at hret_p hret_M
          omega
        have hwlen : (1 :: (p ++ 2 :: q)).length = n := by
          have hlen := congrArg List.length hM_eq
          simp only [List.length_cons, List.length_append] at hlen ⊢
          dsimp only [p, q]
          omega
        have hwin : ∀ x ∈ (1 :: (p ++ 2 :: q)), x < 3 := by
          intro x hx
          simp at hx
          rcases hx with rfl | hxp | rfl | hxq
          · omega
          · exact hMin x (by rw [hM_eq]; exact List.mem_append_left _ hxp)
          · omega
          · exact hMin x (by rw [hM_eq]; exact List.mem_append_right _ hxq)
        have hm' : isMotzkinFrom 0 (1 :: (p ++ 2 :: q)) = true := by
          simp only [isMotzkinFrom]
          rw [isMotzkinFrom_shift_append p q 0 hmp]
          exact hmq
        have hret' : retCount 0 (1 :: (p ++ 2 :: q)) = k := by
          simp only [retCount]
          rw [retCount_shift_append p q 0 hmp, hret_q]
          omega
        refine ⟨mem_allWords.mpr ⟨hwlen, hwin⟩, ?_, ?_⟩
        · change (!(1 :: (p ++ 2 :: q)).headD 3 == 0 && (isMotzkinFrom 0 (1 :: (p ++ 2 :: q)) && (retCount 0 (1 :: (p ++ 2 :: q)) == k))) = true
          simp only [List.headD_cons, hm', hret', beq_self_eq_true, Bool.and_true]
          rfl
        · simp only [List.tail_cons]
          change (let pq := splitFirstRet 0 (p ++ 2 :: q); pq.1 ++ pq.2) = M
          rw [splitFirstRet_append p q 0 hmp]
          exact hM_eq.symm
    rw [hbij]
    have hpart := filter_partition_sumUp_offset (Spec.allWords 3 (n - 2))
      (fun M => isMotzkinFrom 0 M && decide (k - 1 ≤ retCount 0 M))
      (retCount 0) (k - 1) (n - k) (by
        intro M hM hpred
        rcases mem_allWords.mp hM with ⟨hMlen, _⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        have hle := retCount_le_length M 0
        omega)
    rw [hpart]
    apply sumUp_congr
    intro j _
    congr 1
    apply List.filter_congr
    intro M _
    cases hmM : isMotzkinFrom 0 M with
    | false => simp
    | true =>
        by_cases hreq : retCount 0 M = k - 1 + j
        · simp [hreq]
        · have hbf : (retCount 0 M == k - 1 + j) = false := beq_false_of_ne hreq
          simp [hbf]

/-! ### Master uniqueness corollary -/

theorem motzkin_eq_of_rec (F : Nat → Nat) (f : Nat → Nat → Nat)
    (hsum : ∀ n, 0 < n → F n = sumUp (fun i => f n (i + 1)) n)
    (h11 : f 1 1 = 1) (h21 : f 2 1 = 1) (h22 : f 2 2 = 1)
    (hrec1 : ∀ n, 3 ≤ n → f n 1 = sumUp (fun i => f (n - 2) (i + 1)) (n - 2))
    (hrec2 : ∀ n k, 3 ≤ n → 2 ≤ k → k ≤ n →
      f n k = f (n - 1) (k - 1) + sumUp (fun j => f (n - 2) (k - 1 + j)) (n - k)) :
    ∀ n, 0 < n → F n = Spec.motzkin n := by
  have hf_eq : ∀ N n, n ≤ N → 0 < n → ∀ k, 1 ≤ k → k ≤ n → f n k = motzkinRet n k := by
    intro N
    induction N with
    | zero => intro n hn hpos; omega
    | succ N ih =>
        intro n hn hpos k hk1 hkn
        by_cases hnN : n ≤ N
        · exact ih n hnN hpos k hk1 hkn
        · have hneq : n = N + 1 := by omega
          subst hneq
          cases N with
          | zero =>
              have hk : k = 1 := by omega
              subst hk
              rw [h11, motzkinRet_1_1]
          | succ N1 =>
              cases N1 with
              | zero =>
                  by_cases hk : k = 1
                  · subst hk; rw [h21, motzkinRet_2_1]
                  · have hk2 : k = 2 := by omega
                    subst hk2; rw [h22, motzkinRet_2_2]
              | succ N2 =>
                  have hge3 : 3 ≤ N2 + 3 := by omega
                  by_cases hk : k = 1
                  · subst hk
                    rw [hrec1 (N2 + 3) hge3, motzkinRet_rec_one (N2 + 3) hge3]
                    apply sumUp_congr
                    intro i hi
                    exact ih (N2 + 3 - 2) (by omega) (by omega) (i + 1) (by omega) (by omega)
                  · have hk2 : 2 ≤ k := by omega
                    rw [hrec2 (N2 + 3) k hge3 hk2 hkn, motzkinRet_rec_ge2 (N2 + 3) k hge3 hk2 hkn]
                    have h1 := ih (N2 + 3 - 1) (by omega) (by omega) (k - 1) (by omega) (by omega)
                    rw [h1]
                    congr 1
                    apply sumUp_congr
                    intro j hj
                    exact ih (N2 + 3 - 2) (by omega) (by omega) (k - 1 + j) (by omega) (by omega)
  intro n hn
  rw [hsum n hn, motzkin_eq_sum_motzkinRet n hn]
  apply sumUp_congr
  intro i hi
  exact hf_eq n n (Nat.le_refl n) hn (i + 1) (by omega) (by omega)

end BGP52
