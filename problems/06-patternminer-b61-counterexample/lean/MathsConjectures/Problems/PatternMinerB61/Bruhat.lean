module

public import Init
public import MathsConjectures.Problems.PatternMinerB61.Spec

@[expose] public section

namespace PatternMinerB61
open Spec

/-! ### Core `Init`-only helpers on `List`, `Fin`, and `Perm` -/

theorem countP_eq_of_eq {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem countP_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.countP_cons]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases q a <;> simp <;> omega
    · have hqa : q a = true := h a (List.mem_cons_self ..) hpa
      simp only [hqa, ↓reduceIte]; omega

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hndt⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hnot (hinj y x hfy ▸ hy)

theorem nodup_append_of {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x, x ∈ l1 → x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa
  | cons a t ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha, ht⟩
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    refine ⟨⟨ha, hdisj a (List.mem_cons_self ..)⟩,
      ih ht (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩

theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a b, a ∈ l → b ∈ l → a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
    simp only [List.flatMap_cons]
    apply nodup_append_of (hf a (List.mem_cons_self ..))
    · exact ih hndt (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun x y hx hy hxy => hdisj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy)
    · intro x hxa hxt
      rcases List.mem_flatMap.mp hxt with ⟨b, hbt, hxb⟩
      have hne : a ≠ b := fun h => hnot (h ▸ hbt)
      exact hdisj a b (List.mem_cons_self ..) (List.mem_cons_of_mem a hbt) hne x hxa hxb

theorem countP_perm_bij {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (g ginv : α → α)
    (hleft : ∀ x, ginv (g x) = x) (hright : ∀ x, g (ginv x) = x)
    (hmem : ∀ x, x ∈ l) (P : α → Bool) :
    l.countP (fun x => P (g x)) = l.countP P := by
  have hndg : (l.map g).Nodup := nodup_map_inj hnd (fun a b h => by
    have := congrArg ginv h; rwa [hleft, hleft] at this)
  have hperm : (l.map g).Perm l :=
    (List.perm_ext_iff_of_nodup hndg hnd).mpr fun x =>
      ⟨fun _ => hmem x, fun _ => List.mem_map.mpr ⟨ginv x, hmem _, hright x⟩⟩
  have hmap : (l.map g).countP P = l.countP (fun x => P (g x)) := List.countP_map
  rw [← hmap]
  exact hperm.countP_eq P

theorem countP_finRange_perm {m : Nat} (p : Perm m) (P : Fin m → Bool) :
    (List.finRange m).countP (fun i => P (p.f i)) = (List.finRange m).countP P :=
  countP_perm_bij (List.nodup_finRange m) p.f p.inv p.left_inv p.right_inv List.mem_finRange P

theorem swapFin_invol {m : Nat} (a b i : Fin m) : swapFin a b (swapFin a b i) = i := by
  unfold swapFin
  by_cases h1 : i = a
  · simp only [h1, ite_true]
    by_cases h2 : b = a <;> simp [h2]
  · simp only [h1, ite_false]
    by_cases h2 : i = b
    · simp [h2]
    · simp [h1, h2]

theorem swapFin_self {m : Nat} (a b : Fin m) : swapFin a b a = b := by
  unfold swapFin; simp

theorem swapFin_other {m : Nat} (a b : Fin m) : swapFin a b b = a := by
  unfold swapFin; by_cases h : b = a <;> simp [h]

theorem swapFin_ne {m : Nat} {a b i : Fin m} (ha : i ≠ a) (hb : i ≠ b) : swapFin a b i = i := by
  unfold swapFin; simp [ha, hb]

theorem swapPos_invol {m : Nat} (p : Perm m) (a b : Fin m) : swapPos (swapPos p a b) a b = p := by
  apply Perm.ext; intro i
  show p.f (swapFin a b (swapFin a b i)) = p.f i
  rw [swapFin_invol]

theorem swapAdj_invol {m : Nat} (p : Perm m) (s : Fin (m - 1)) : swapAdj (swapAdj p s) s = p :=
  swapPos_invol p _ _

/-- Left multiplication by the simple transposition `t = (t, t + 1)`: swaps values `t` and `t + 1`. -/
noncomputable def swapLeft {m : Nat} (p : Perm m) (t : Fin (m - 1)) : Perm m :=
  (swapAdj p.symm t).symm

theorem swapLeft_invol {m : Nat} (p : Perm m) (t : Fin (m - 1)) : swapLeft (swapLeft p t) t = p := by
  unfold swapLeft
  have hsymm : ∀ q : Perm m, q.symm.symm = q := fun _ => Perm.ext (fun _ => rfl)
  rw [hsymm, swapAdj_invol, hsymm]

theorem swapLeft_f {m : Nat} (p : Perm m) (t : Fin (m - 1)) (i : Fin m) :
    (swapLeft p t).f i = swapFin ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩ (p.f i) := rfl

theorem swapLeft_symm {m : Nat} (p : Perm m) (t : Fin (m - 1)) :
    (swapLeft p t).symm = swapAdj p.symm t := Perm.ext (fun _ => rfl)

theorem swapAdj_symm {m : Nat} (p : Perm m) (s : Fin (m - 1)) :
    (swapAdj p s).symm = swapLeft p.symm s := Perm.ext (fun _ => rfl)

theorem swapLeft_swapAdj_comm {m : Nat} (p : Perm m) (t s : Fin (m - 1)) :
    swapLeft (swapAdj p s) t = swapAdj (swapLeft p t) s := Perm.ext (fun _ => rfl)

/-! ### Completeness and Nodup of `allPerms m` -/

private theorem insertPerm_inj {m : Nat} {k1 k2 : Fin (m + 1)} {p1 p2 : Perm m}
    (h : insertPerm m k1 p1 = insertPerm m k2 p2) : k1 = k2 ∧ p1 = p2 := by
  have hk : k1 = k2 := by
    have hinv := congrArg (fun q => q.inv ⟨m, Nat.lt_succ_self m⟩) h
    simp only [insertPerm, Nat.lt_irrefl, dite_false] at hinv
    exact hinv
  subst hk
  refine ⟨rfl, Perm.ext fun i => ?_⟩
  by_cases hi : i.val < k1.val
  · have hf := congrArg (fun q => (q.f ⟨i.val, by omega⟩).val) h
    simp only [insertPerm, hi, dite_true] at hf
    exact Fin.ext hf
  · have hnot : ¬ (i.val + 1 < k1.val) := by omega
    have hne : i.val + 1 ≠ k1.val := by omega
    have hf := congrArg (fun q => (q.f ⟨i.val + 1, by omega⟩).val) h
    simp only [insertPerm, hnot, hne, dite_false] at hf
    have hsub : (⟨i.val + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (Nat.add_sub_cancel _ 1)
    rw [hsub] at hf
    exact Fin.ext hf

private noncomputable def deleteTop (m : Nat) (q : Perm (m + 1)) : Perm m :=
  let k := q.inv ⟨m, Nat.lt_succ_self m⟩
  { f := fun i =>
      let pos : Fin (m + 1) := if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hne : q.f pos ≠ ⟨m, Nat.lt_succ_self m⟩ := by
        intro heq
        have hpos := congrArg q.inv heq
        rw [q.left_inv] at hpos
        have hval := congrArg Fin.val hpos
        by_cases hi : i.val < k.val
        · simp only [pos, hi, ite_true] at hval; omega
        · simp only [pos, hi, ite_false] at hval; omega
      ⟨(q.f pos).val, by have := (q.f pos).isLt; have : (q.f pos).val ≠ m := fun e => hne (Fin.ext e); omega⟩
    inv := fun j =>
      let pos := q.inv ⟨j.val, by omega⟩
      have hne : pos ≠ k := by
        intro heq
        have hf := congrArg q.f heq
        rw [q.right_inv, q.right_inv] at hf
        have hval := congrArg Fin.val hf
        dsimp at hval; omega
      have hnev : pos.val ≠ k.val := fun e => hne (Fin.ext e)
      if hp : pos.val < k.val then ⟨pos.val, by have := k.isLt; omega⟩
      else ⟨pos.val - 1, by have := pos.isLt; omega⟩
    left_inv := fun i => by
      dsimp only
      by_cases hi : i.val < k.val
      · simp only [hi, ite_true]
        have h1 : (⟨(q.f ⟨i.val, by omega⟩).val, by omega⟩ : Fin (m + 1)) = q.f ⟨i.val, by omega⟩ :=
          Fin.ext rfl
        have hinv : q.inv ⟨(q.f ⟨i.val, by omega⟩).val, by omega⟩ = ⟨i.val, by omega⟩ := by
          rw [h1, q.left_inv]
        apply Fin.ext
        by_cases hlt : (q.inv ⟨(q.f ⟨i.val, by omega⟩).val, by omega⟩).val < k.val
        · simp only [hinv, hi, dite_true]
        · simp only [hinv] at hlt; exact False.elim (hlt hi)
      · simp only [hi, ite_false]
        have h1 : (⟨(q.f ⟨i.val + 1, by omega⟩).val, by omega⟩ : Fin (m + 1)) = q.f ⟨i.val + 1, by omega⟩ :=
          Fin.ext rfl
        have hinv : q.inv ⟨(q.f ⟨i.val + 1, by omega⟩).val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
          rw [h1, q.left_inv]
        have hnot : ¬ (i.val + 1 < k.val) := by omega
        apply Fin.ext
        by_cases hlt : (q.inv ⟨(q.f ⟨i.val + 1, by omega⟩).val, by omega⟩).val < k.val
        · simp only [hinv] at hlt; exact False.elim (hnot hlt)
        · simp only [hinv, hnot, dite_false]; exact Nat.add_sub_cancel _ 1
    right_inv := fun j => by
      dsimp only
      have hne : q.inv ⟨j.val, by omega⟩ ≠ k := by
        intro heq
        have hf := congrArg q.f heq
        rw [q.right_inv, q.right_inv] at hf
        have hval := congrArg Fin.val hf
        dsimp at hval; omega
      have hnev : (q.inv ⟨j.val, by omega⟩).val ≠ k.val := fun e => hne (Fin.ext e)
      by_cases hp : (q.inv ⟨j.val, by omega⟩).val < k.val
      · simp only [hp, dite_true, ite_true]
        have hpos : (⟨(q.inv ⟨j.val, by omega⟩).val, by omega⟩ : Fin (m + 1)) = q.inv ⟨j.val, by omega⟩ :=
          Fin.ext rfl
        apply Fin.ext; dsimp only; rw [hpos, q.right_inv]
      · simp only [hp, dite_false]
        have hnot : ¬ ((q.inv ⟨j.val, by omega⟩).val - 1 < k.val) := by omega
        simp only [hnot, ite_false]
        have hpos : (⟨(q.inv ⟨j.val, by omega⟩).val - 1 + 1, by have := (q.inv ⟨j.val, by omega⟩).isLt; omega⟩ : Fin (m + 1)) =
            q.inv ⟨j.val, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        apply Fin.ext; dsimp only; rw [hpos, q.right_inv] }

private theorem insertPerm_deleteTop (m : Nat) (q : Perm (m + 1)) :
    insertPerm m (q.inv ⟨m, Nat.lt_succ_self m⟩) (deleteTop m q) = q := by
  apply Perm.ext; intro i
  by_cases h1 : i.val < (q.inv ⟨m, Nat.lt_succ_self m⟩).val
  · simp only [insertPerm, deleteTop, h1, dite_true, ite_true]
  · by_cases h2 : i.val = (q.inv ⟨m, Nat.lt_succ_self m⟩).val
    · simp only [insertPerm, h2, Nat.lt_irrefl, dite_false, dite_true]
      have hik : i = q.inv ⟨m, Nat.lt_succ_self m⟩ := Fin.ext h2
      have hqf : q.f i = ⟨m, Nat.lt_succ_self m⟩ := by rw [hik, q.right_inv]
      exact hqf.symm
    · have hnot : ¬ (i.val - 1 < (q.inv ⟨m, Nat.lt_succ_self m⟩).val) := by omega
      simp only [insertPerm, deleteTop, h1, h2, dite_false, hnot, ite_false]
      have hpos : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (m + 1)) = i := by
        apply Fin.ext; dsimp only; omega
      apply Fin.ext; dsimp only; rw [hpos]

theorem allPerms_complete (m : Nat) (p : Perm m) : p ∈ allPerms m := by
  induction m with
  | zero =>
    simp only [allPerms, List.mem_singleton]
    apply Perm.ext; intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    refine ⟨deleteTop m p, ih _, p.inv ⟨m, Nat.lt_succ_self m⟩, List.mem_finRange _,
      insertPerm_deleteTop m p⟩

theorem allPerms_nodup (m : Nat) : (allPerms m).Nodup := by
  induction m with
  | zero => simp [allPerms]
  | succ m ih =>
    simp only [allPerms]
    apply nodup_flatMap_of ih
    · intro p _
      exact nodup_map_inj (List.nodup_finRange (m + 1)) (fun k1 k2 h => (insertPerm_inj h).1)
    · intro a b _ _ hab x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨k2, _, heq⟩
      exact hab (insertPerm_inj heq).2.symm

/-! ### Prefix rank and Bruhat order basics -/

theorem bruhatLe_refl {m : Nat} (p : Perm m) : BruhatLe p p := fun _ _ => Nat.le_refl _

theorem bruhatLe_trans {m : Nat} {a b c : Perm m} (h1 : BruhatLe a b) (h2 : BruhatLe b c) :
    BruhatLe a c := fun i j => Nat.le_trans (h1 i j) (h2 i j)

private theorem countPrefixGE_step {m : Nat} (p : Perm m) (i j : Fin m) :
    countPrefixGE p i j =
      (if h : 0 < i.val then countPrefixGE p ⟨i.val - 1, by omega⟩ j else 0) +
      (if j.val ≤ (p.f i).val then 1 else 0) := by
  unfold countPrefixGE
  have hsplit : ∀ (l : List (Fin m)),
      l.Nodup → (i ∈ l) →
      l.countP (fun k => decide (k.val ≤ i.val ∧ j.val ≤ (p.f k).val)) =
      l.countP (fun k => decide (k.val < i.val ∧ j.val ≤ (p.f k).val)) +
      (if j.val ≤ (p.f i).val then 1 else 0) := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a t ih =>
      simp only [List.countP_cons]
      rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
      rcases List.mem_cons.mp hmem with haeq | hmt
      · subst haeq
        have hrest : t.countP (fun k => decide (k.val ≤ i.val ∧ j.val ≤ (p.f k).val)) =
                     t.countP (fun k => decide (k.val < i.val ∧ j.val ≤ (p.f k).val)) := by
          apply countP_eq_of_eq; intro x hx
          have hne : x.val ≠ i.val := fun e => hnot (Fin.ext e ▸ hx)
          by_cases h1 : x.val < i.val <;> by_cases h2 : j.val ≤ (p.f x).val <;>
            simp [h1, h2] <;> omega
        rw [hrest]
        by_cases hj : j.val ≤ (p.f i).val <;> simp [hj]
      · have hne : a.val ≠ i.val := fun e => hnot (Fin.ext e.symm ▸ hmt)
        rw [ih hndt hmt]
        have hle_iff : (a.val ≤ i.val) ↔ (a.val < i.val) := by omega
        by_cases h1 : a.val < i.val <;> by_cases h2 : j.val ≤ (p.f a).val <;>
          simp [hle_iff, h1, h2] <;> omega
  rw [hsplit (List.finRange m) (List.nodup_finRange m) (List.mem_finRange i)]
  congr 1
  by_cases hi : 0 < i.val
  · simp only [hi, dite_true]
    apply countP_eq_of_eq; intro k _
    by_cases hk : k.val < i.val <;> by_cases hj : j.val ≤ (p.f k).val <;>
      simp [hk, hj] <;> omega
  · simp only [hi, dite_false]
    have h0 : ∀ k ∈ List.finRange m, decide (k.val < i.val ∧ j.val ≤ (p.f k).val) = false := by
      intro k _; simp; omega
    rw [countP_eq_of_eq _ _ (fun _ => false) h0]
    simp [List.countP_false]

theorem bruhatLe_antisymm {m : Nat} {u v : Perm m} (h1 : BruhatLe u v) (h2 : BruhatLe v u) :
    u = v := by
  have heq : ∀ i j : Fin m, countPrefixGE u i j = countPrefixGE v i j :=
    fun i j => Nat.le_antisymm (h1 i j) (h2 i j)
  apply Perm.ext; intro i
  have hge : ∀ j : Fin m, (j.val ≤ (u.f i).val) ↔ (j.val ≤ (v.f i).val) := by
    intro j
    have hi := heq i j
    rw [countPrefixGE_step u i j, countPrefixGE_step v i j] at hi
    have hprev : (if h : 0 < i.val then countPrefixGE u ⟨i.val - 1, by omega⟩ j else 0) =
                 (if h : 0 < i.val then countPrefixGE v ⟨i.val - 1, by omega⟩ j else 0) := by
      by_cases h0 : 0 < i.val
      · simp only [h0, dite_true]; exact heq _ _
      · simp only [h0, dite_false]
    rw [hprev] at hi
    by_cases hu : j.val ≤ (u.f i).val <;> by_cases hv : j.val ≤ (v.f i).val <;>
      simp [hu, hv] at hi ⊢
  exact Fin.ext (Nat.le_antisymm ((hge (u.f i)).mp (Nat.le_refl _)) ((hge (v.f i)).mpr (Nat.le_refl _)))

private theorem countP_finRange_le (n bound : Nat) (hb : bound < n) :
    (List.finRange n).countP (fun v => decide (v.val ≤ bound)) = bound + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.finRange_succ_last, List.countP_append, List.countP_cons, List.countP_nil, List.countP_map]
    by_cases hbn : bound = n
    · subst hbn
      have h1 : (List.finRange bound).countP ((fun v : Fin (bound + 1) => decide (v.val ≤ bound)) ∘ Fin.castSucc) = bound := by
        rw [countP_eq_of_eq _ _ (fun _ => true) (fun x _ => by simp [Function.comp, Nat.le_of_lt x.isLt])]
        simp [List.countP_true]
      simp [h1]
    · have h1 := ih (by omega)
      have h2 : ¬ (n ≤ bound) := by omega
      have h3 : (List.finRange n).countP ((fun v : Fin (n + 1) => decide (v.val ≤ bound)) ∘ Fin.castSucc) = bound + 1 := by
        have := countP_eq_of_eq (List.finRange n) ((fun v : Fin (n + 1) => decide (v.val ≤ bound)) ∘ Fin.castSucc)
          (fun v : Fin n => decide (v.val ≤ bound)) (fun _ _ => rfl)
        rw [this]; exact h1
      simp [h3, h2]

private theorem countP_finRange_lt (n bound : Nat) (hb : bound < n) :
    (List.finRange n).countP (fun v => decide (v.val < bound)) = bound := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.finRange_succ_last, List.countP_append, List.countP_cons, List.countP_nil, List.countP_map]
    by_cases hbn : bound = n
    · subst hbn
      have h1 : (List.finRange bound).countP ((fun v : Fin (bound + 1) => decide (v.val < bound)) ∘ Fin.castSucc) = bound := by
        rw [countP_eq_of_eq _ _ (fun _ => true) (fun x _ => by simp [Function.comp])]
        simp [List.countP_true]
      simp [h1]
    · have h1 := ih (by omega)
      have h2 : ¬ (n < bound) := by omega
      have h3 : (List.finRange n).countP ((fun v : Fin (n + 1) => decide (v.val < bound)) ∘ Fin.castSucc) = bound := by
        have := countP_eq_of_eq (List.finRange n) ((fun v : Fin (n + 1) => decide (v.val < bound)) ∘ Fin.castSucc)
          (fun v : Fin n => decide (v.val < bound)) (fun _ _ => rfl)
        rw [this]; exact h1
      simp [h3, h2]

theorem bruhatLe_symm {m : Nat} {u v : Perm m} : BruhatLe u v ↔ BruhatLe u.symm v.symm := by
  suffices h : ∀ (a b : Perm m), BruhatLe a b → BruhatLe a.symm b.symm by
    exact ⟨h u v, fun hs => h u.symm v.symm hs⟩
  intro a b hab i j
  have key : ∀ (p : Perm m),
      countPrefixGE p.symm i j + j.val =
      (i.val + 1) + (List.finRange m).countP (fun k => decide (k.val < j.val ∧ i.val < (p.f k).val)) := by
    intro p
    have hA := countP_finRange_le m i.val i.isLt
    have hB := countP_finRange_lt m j.val j.isLt
    have hpart : ∀ (l : List (Fin m)) (P Q : Fin m → Bool),
        l.countP P = l.countP (fun x => P x && Q x) + l.countP (fun x => P x && !Q x) := by
      intro l P Q; induction l with
      | nil => rfl
      | cons x t ih =>
        simp only [List.countP_cons, ih]
        cases P x <;> cases Q x <;> simp <;> omega
    have h1 := hpart (List.finRange m) (fun v => decide (v.val ≤ i.val)) (fun v => decide (j.val ≤ (p.inv v).val))
    rw [hA] at h1
    have h2 := hpart (List.finRange m) (fun k => decide (k.val < j.val)) (fun k => decide ((p.f k).val ≤ i.val))
    rw [hB] at h2
    have hcross : (List.finRange m).countP (fun v => decide (v.val ≤ i.val) && !decide (j.val ≤ (p.inv v).val)) =
                  (List.finRange m).countP (fun k => decide (k.val < j.val) && decide ((p.f k).val ≤ i.val)) := by
      rw [← countP_finRange_perm p]
      apply countP_eq_of_eq; intro k _
      rw [p.left_inv]
      by_cases hk : k.val < j.val <;> by_cases hv : (p.f k).val ≤ i.val <;> simp [hk, hv] <;> omega
    have heq1 : countPrefixGE p.symm i j =
        (List.finRange m).countP (fun v => decide (v.val ≤ i.val) && decide (j.val ≤ (p.inv v).val)) := by
      unfold countPrefixGE; apply countP_eq_of_eq; intro v _
      by_cases h1 : v.val ≤ i.val <;> by_cases h2 : j.val ≤ (p.inv v).val <;> simp [Perm.symm, h1, h2]
    have heq2 : (List.finRange m).countP (fun k => decide (k.val < j.val ∧ i.val < (p.f k).val)) =
        (List.finRange m).countP (fun k => decide (k.val < j.val) && !decide ((p.f k).val ≤ i.val)) := by
      apply countP_eq_of_eq; intro k _
      by_cases hk : k.val < j.val <;> by_cases hv : (p.f k).val ≤ i.val <;> simp [hk, hv] <;> omega
    omega
  have ka := key a
  have kb := key b
  by_cases hj : j.val = 0
  · have ha0 : (List.finRange m).countP (fun k => decide (k.val < j.val ∧ i.val < (a.f k).val)) = 0 := by
      rw [countP_eq_of_eq _ _ (fun _ => false) (fun k _ => by simp; omega)]; simp [List.countP_false]
    have hb0 : (List.finRange m).countP (fun k => decide (k.val < j.val ∧ i.val < (b.f k).val)) = 0 := by
      rw [countP_eq_of_eq _ _ (fun _ => false) (fun k _ => by simp; omega)]; simp [List.countP_false]
    omega
  · by_cases hi : i.val + 1 < m
    · have hle := hab ⟨j.val - 1, by omega⟩ ⟨i.val + 1, hi⟩
      have hae : (List.finRange m).countP (fun k => decide (k.val < j.val ∧ i.val < (a.f k).val)) =
          countPrefixGE a ⟨j.val - 1, by omega⟩ ⟨i.val + 1, hi⟩ := by
        unfold countPrefixGE; apply countP_eq_of_eq; intro k _
        by_cases hk : k.val < j.val <;> by_cases hv : i.val < (a.f k).val <;> simp [hk, hv] <;> omega
      have hbe : (List.finRange m).countP (fun k => decide (k.val < j.val ∧ i.val < (b.f k).val)) =
          countPrefixGE b ⟨j.val - 1, by omega⟩ ⟨i.val + 1, hi⟩ := by
        unfold countPrefixGE; apply countP_eq_of_eq; intro k _
        by_cases hk : k.val < j.val <;> by_cases hv : i.val < (b.f k).val <;> simp [hk, hv] <;> omega
      omega
    · have ha0 : (List.finRange m).countP (fun k => decide (k.val < j.val ∧ i.val < (a.f k).val)) = 0 := by
        rw [countP_eq_of_eq _ _ (fun _ => false) (fun k _ => by have := (a.f k).isLt; simp; omega)]
        simp [List.countP_false]
      have hb0 : (List.finRange m).countP (fun k => decide (k.val < j.val ∧ i.val < (b.f k).val)) = 0 := by
        rw [countP_eq_of_eq _ _ (fun _ => false) (fun k _ => by have := (b.f k).isLt; simp; omega)]
        simp [List.countP_false]
      omega

/-! ### Adjacent swaps and Right Lifting Property -/

theorem countPrefixGE_swapAdj_ne {m : Nat} (p : Perm m) (s : Fin (m - 1)) (i j : Fin m)
    (hi : i.val ≠ s.val) :
    countPrefixGE (swapAdj p s) i j = countPrefixGE p i j := by
  unfold countPrefixGE
  let s0 : Fin m := ⟨s.val, by omega⟩
  let s1 : Fin m := ⟨s.val + 1, by omega⟩
  rw [← countP_finRange_perm (swapPos (Perm.id m) s0 s1)]
  apply countP_eq_of_eq; intro k _
  show decide ((swapFin s0 s1 k).val ≤ i.val ∧ j.val ≤ (p.f (swapFin s0 s1 (swapFin s0 s1 k))).val) =
       decide (k.val ≤ i.val ∧ j.val ≤ (p.f k).val)
  rw [swapFin_invol]
  by_cases h1 : k = s0
  · rw [h1, swapFin_self]
    have : (s1.val ≤ i.val) ↔ (s0.val ≤ i.val) := by dsimp [s0, s1]; omega
    simp [this]
  · by_cases h2 : k = s1
    · rw [h2, swapFin_other]
      have : (s0.val ≤ i.val) ↔ (s1.val ≤ i.val) := by dsimp [s0, s1]; omega
      simp [this]
    · rw [swapFin_ne h1 h2]

theorem countPrefixGE_swapAdj_at {m : Nat} (p : Perm m) (s : Fin (m - 1)) (j : Fin m) :
    let s0 : Fin m := ⟨s.val, by omega⟩
    let s1 : Fin m := ⟨s.val + 1, by omega⟩
    countPrefixGE (swapAdj p s) s0 j + (if j.val ≤ (p.f s0).val then 1 else 0) =
    countPrefixGE p s0 j + (if j.val ≤ (p.f s1).val then 1 else 0) := by
  intro s0 s1
  rw [countPrefixGE_step (swapAdj p s) s0 j, countPrefixGE_step p s0 j]
  have hprev : (if h : 0 < s0.val then countPrefixGE (swapAdj p s) ⟨s0.val - 1, by omega⟩ j else 0) =
               (if h : 0 < s0.val then countPrefixGE p ⟨s0.val - 1, by omega⟩ j else 0) := by
    by_cases h0 : 0 < s0.val
    · simp only [h0, dite_true]; exact countPrefixGE_swapAdj_ne p s _ j (by dsimp only [s0] at h0 ⊢; omega)
    · simp only [h0, dite_false]
  rw [hprev]
  have hf : (swapAdj p s).f s0 = p.f s1 := by
    show p.f (swapFin s0 s1 s0) = p.f s1; rw [swapFin_self]
  rw [hf]; omega

theorem bruhatLe_swapAdj_of_lt {m : Nat} (p : Perm m) (s : Fin (m - 1))
    (h : (p.f ⟨s.val, by omega⟩).val < (p.f ⟨s.val + 1, by omega⟩).val) :
    BruhatLe p (swapAdj p s) := by
  intro i j
  by_cases hi : i.val = s.val
  · have his : i = ⟨s.val, by omega⟩ := Fin.ext hi
    rw [his]
    have hat := countPrefixGE_swapAdj_at p s j; dsimp only at hat
    by_cases h1 : j.val ≤ (p.f ⟨s.val, by omega⟩).val <;>
      by_cases h2 : j.val ≤ (p.f ⟨s.val + 1, by omega⟩).val <;> simp [h1, h2] at hat <;> omega
  · rw [countPrefixGE_swapAdj_ne p s i j hi]; exact Nat.le_refl _

theorem bruhatLe_swapAdj_of_gt {m : Nat} (p : Perm m) (s : Fin (m - 1))
    (h : (p.f ⟨s.val + 1, by omega⟩).val < (p.f ⟨s.val, by omega⟩).val) :
    BruhatLe (swapAdj p s) p := by
  have hlt : ((swapAdj p s).f ⟨s.val, by omega⟩).val < ((swapAdj p s).f ⟨s.val + 1, by omega⟩).val := by
    show (p.f (swapFin ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩ ⟨s.val, by omega⟩)).val <
         (p.f (swapFin ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩ ⟨s.val + 1, by omega⟩)).val
    rw [swapFin_self, swapFin_other]; exact h
  have := bruhatLe_swapAdj_of_lt (swapAdj p s) s hlt
  rwa [swapAdj_invol] at this

theorem lifting_right {m : Nat} {u v : Perm m} (s : Fin (m - 1))
    (huv : BruhatLe u v)
    (hu : (u.f ⟨s.val, by omega⟩).val < (u.f ⟨s.val + 1, by omega⟩).val)
    (hv : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val) :
    BruhatLe (swapAdj u s) v ∧ BruhatLe u (swapAdj v s) := by
  let s0 : Fin m := ⟨s.val, by omega⟩
  let s1 : Fin m := ⟨s.val + 1, by omega⟩
  have hu' : (u.f s0).val < (u.f s1).val := hu
  have hv' : (v.f s1).val < (v.f s0).val := hv
  constructor
  · intro i j
    by_cases hi : i.val = s.val
    · have his : i = s0 := Fin.ext hi; rw [his]
      have hat : countPrefixGE (swapAdj u s) s0 j + (if j.val ≤ (u.f s0).val then 1 else 0) =
          countPrefixGE u s0 j + (if j.val ≤ (u.f s1).val then 1 else 0) := countPrefixGE_swapAdj_at u s j
      by_cases hju0 : j.val ≤ (u.f s0).val
      · have hju1 : j.val ≤ (u.f s1).val := by omega
        simp only [hju0, hju1, ite_true] at hat
        have : countPrefixGE (swapAdj u s) s0 j = countPrefixGE u s0 j := by omega
        rw [this]; exact huv s0 j
      · by_cases hju1 : j.val ≤ (u.f s1).val
        · simp only [hju0, hju1, ite_false, ite_true] at hat
          by_cases hjv1 : j.val ≤ (v.f s1).val
          · have hjv0 : j.val ≤ (v.f s0).val := by omega
            have hu_step := countPrefixGE_step u s0 j
            have hv_step := countPrefixGE_step v s0 j
            simp only [hju0, ite_false, Nat.add_zero] at hu_step
            simp only [hjv0, ite_true] at hv_step
            have hprev : (if h : 0 < s0.val then countPrefixGE u ⟨s0.val - 1, by omega⟩ j else 0) ≤
                         (if h : 0 < s0.val then countPrefixGE v ⟨s0.val - 1, by omega⟩ j else 0) := by
              by_cases h0 : 0 < s0.val
              · simp only [h0, dite_true]; exact huv _ _
              · simp only [h0, dite_false]; exact Nat.le_refl 0
            omega
          · have hu_s1 := countPrefixGE_step u s1 j
            have hv_s1 := countPrefixGE_step v s1 j
            have hs1_pos : 0 < s1.val := by dsimp [s1]; omega
            have hpred : (⟨s1.val - 1, by omega⟩ : Fin m) = s0 := Fin.ext (Nat.add_sub_cancel _ 1)
            simp only [hs1_pos, dite_true, hpred, hju1, hjv1, ite_true, ite_false, Nat.add_zero] at hu_s1 hv_s1
            have hle := huv s1 j
            omega
        · simp only [hju0, hju1, ite_false] at hat
          have : countPrefixGE (swapAdj u s) s0 j = countPrefixGE u s0 j := by omega
          rw [this]; exact huv s0 j
    · rw [countPrefixGE_swapAdj_ne u s i j hi]; exact huv i j
  · intro i j
    by_cases hi : i.val = s.val
    · have his : i = s0 := Fin.ext hi; rw [his]
      have hat : countPrefixGE (swapAdj v s) s0 j + (if j.val ≤ (v.f s0).val then 1 else 0) =
          countPrefixGE v s0 j + (if j.val ≤ (v.f s1).val then 1 else 0) := countPrefixGE_swapAdj_at v s j
      by_cases hjv1 : j.val ≤ (v.f s1).val
      · have hjv0 : j.val ≤ (v.f s0).val := by omega
        simp only [hjv0, hjv1, ite_true] at hat
        have : countPrefixGE (swapAdj v s) s0 j = countPrefixGE v s0 j := by omega
        rw [this]; exact huv s0 j
      · by_cases hjv0 : j.val ≤ (v.f s0).val
        · simp only [hjv0, hjv1, ite_true, ite_false] at hat
          by_cases hju0 : j.val ≤ (u.f s0).val
          · have hju1 : j.val ≤ (u.f s1).val := by omega
            have hu_s1 := countPrefixGE_step u s1 j
            have hv_s1 := countPrefixGE_step v s1 j
            have hs1_pos : 0 < s1.val := by dsimp [s1]; omega
            have hpred : (⟨s1.val - 1, by omega⟩ : Fin m) = s0 := Fin.ext (Nat.add_sub_cancel _ 1)
            simp only [hs1_pos, dite_true, hpred, hju1, hjv1, ite_true, ite_false, Nat.add_zero] at hu_s1 hv_s1
            have hle := huv s1 j
            omega
          · have hu_step := countPrefixGE_step u s0 j
            have hv_step := countPrefixGE_step v s0 j
            simp only [hju0, ite_false, Nat.add_zero] at hu_step
            simp only [hjv0, ite_true] at hv_step
            have hprev : (if h : 0 < s0.val then countPrefixGE u ⟨s0.val - 1, by omega⟩ j else 0) ≤
                         (if h : 0 < s0.val then countPrefixGE v ⟨s0.val - 1, by omega⟩ j else 0) := by
              by_cases h0 : 0 < s0.val
              · simp only [h0, dite_true]; exact huv _ _
              · simp only [h0, dite_false]; exact Nat.le_refl 0
            omega
        · simp only [hjv0, hjv1, ite_false] at hat
          have : countPrefixGE (swapAdj v s) s0 j = countPrefixGE v s0 j := by omega
          rw [this]; exact huv s0 j
    · rw [countPrefixGE_swapAdj_ne v s i j hi]; exact huv i j

theorem lifting_right_both_down {m : Nat} {u v : Perm m} (s : Fin (m - 1))
    (huv : BruhatLe u v)
    (hu : (u.f ⟨s.val + 1, by omega⟩).val < (u.f ⟨s.val, by omega⟩).val)
    (hv : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val) :
    BruhatLe (swapAdj u s) (swapAdj v s) := by
  have h1 : BruhatLe (swapAdj u s) v := bruhatLe_trans (bruhatLe_swapAdj_of_gt u s hu) huv
  have hu' : ((swapAdj u s).f ⟨s.val, by omega⟩).val < ((swapAdj u s).f ⟨s.val + 1, by omega⟩).val := by
    show (u.f (swapFin _ _ _)).val < (u.f (swapFin _ _ _)).val
    rw [swapFin_self, swapFin_other]; exact hu
  exact (lifting_right s h1 hu' hv).2

theorem lifting_right_up_of_down {m : Nat} {u v : Perm m} (s : Fin (m - 1))
    (huv : BruhatLe u (swapAdj v s))
    (hv : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val) :
    BruhatLe u v ∧ BruhatLe (swapAdj u s) v := by
  have hle : BruhatLe (swapAdj v s) v := bruhatLe_swapAdj_of_gt v s hv
  have hu_v : BruhatLe u v := bruhatLe_trans huv hle
  refine ⟨hu_v, ?_⟩
  by_cases h : (u.f ⟨s.val, by omega⟩).val < (u.f ⟨s.val + 1, by omega⟩).val
  · exact (lifting_right s hu_v h hv).1
  · have hne : (u.f ⟨s.val, by omega⟩).val ≠ (u.f ⟨s.val + 1, by omega⟩).val := by
      intro heq
      have hf := congrArg u.inv (Fin.ext heq)
      rw [u.left_inv, u.left_inv] at hf
      have := congrArg Fin.val hf; dsimp at this; omega
    exact bruhatLe_trans (bruhatLe_swapAdj_of_gt u s (by omega)) hu_v

/-! ### Exact inversion-count lemmas -/

private theorem foldl_add_init {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x)]; omega

private theorem finPairs_nodup (m : Nat) :
    ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).Nodup := by
  apply nodup_flatMap_of (List.nodup_finRange m)
  · intro a _
    exact nodup_map_inj (List.nodup_finRange m) (fun x y h => (Prod.mk.inj h).2)
  · intro a b _ _ hab x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨_, _, heq⟩
    exact hab (Prod.mk.inj heq).1.symm

private theorem finPairs_mem {m : Nat} (x : Fin m × Fin m) :
    x ∈ ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)) := by
  rcases x with ⟨a, b⟩
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨a, List.mem_finRange a, b, List.mem_finRange b, rfl⟩

theorem invLen_eq_sum_pairs {m : Nat} (p : Perm m) :
    invLen p =
      ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).countP
        (fun ij => decide (ij.1.val < ij.2.val ∧ (p.f ij.2).val < (p.f ij.1).val)) := by
  unfold invLen
  suffices h : ∀ (l : List (Fin m)),
      l.foldl (fun acc i => acc + (List.finRange m).countP
        (fun j => decide (i.val < j.val ∧ (p.f j).val < (p.f i).val))) 0 =
      (l.flatMap fun i => (List.finRange m).map fun j => (i, j)).countP
        (fun ij => decide (ij.1.val < ij.2.val ∧ (p.f ij.2).val < (p.f ij.1).val)) from h _
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.flatMap_cons, List.countP_append, List.countP_map]
    rw [foldl_add_init, ih]; rfl

private theorem swapAdj_order_eq {m : Nat} (s : Fin (m - 1)) (p : Perm m)
    (h : (p.f ⟨s.val + 1, by omega⟩).val < (p.f ⟨s.val, by omega⟩).val)
    (a b : Fin m) (hne : (a, b) ≠ (⟨s.val, by omega⟩, ⟨s.val + 1, by omega⟩)) :
    let s0 : Fin m := ⟨s.val, by omega⟩
    let s1 : Fin m := ⟨s.val + 1, by omega⟩
    decide ((swapFin s0 s1 a).val < (swapFin s0 s1 b).val ∧ (p.f b).val < (p.f a).val) =
    decide (a.val < b.val ∧ (p.f b).val < (p.f a).val) := by
  intro s0 s1
  by_cases ha0 : a = s0 <;> by_cases hb1 : b = s1
  · exact False.elim (hne (by rw [ha0, hb1]))
  · rw [ha0, swapFin_self]
    by_cases hb0 : b = s0
    · rw [hb0, swapFin_self]; simp
    · rw [swapFin_ne hb0 hb1]
      have hb0' : b.val ≠ s0.val := fun e => hb0 (Fin.ext e)
      have hb1' : b.val ≠ s1.val := fun e => hb1 (Fin.ext e)
      have : (s1.val < b.val) ↔ (s0.val < b.val) := by dsimp only [s0, s1] at hb0' hb1' ⊢; omega
      simp [this]
  · rw [hb1, swapFin_other]
    by_cases ha1 : a = s1
    · rw [ha1, swapFin_other]; simp
    · rw [swapFin_ne ha0 ha1]
      have ha0' : a.val ≠ s0.val := fun e => ha0 (Fin.ext e)
      have ha1' : a.val ≠ s1.val := fun e => ha1 (Fin.ext e)
      have : (a.val < s0.val) ↔ (a.val < s1.val) := by dsimp only [s0, s1] at ha0' ha1' ⊢; omega
      simp [this]
  · by_cases ha1 : a = s1 <;> by_cases hb0 : b = s0
    · rw [ha1, hb0, swapFin_other, swapFin_self]
      have h1 : ¬ (s1.val < s0.val) := by dsimp [s0, s1]; omega
      have h2 : ¬ ((p.f s0).val < (p.f s1).val) := by dsimp [s0, s1]; omega
      simp [h1, h2]
    · rw [ha1, swapFin_other, swapFin_ne hb0 hb1]
      have hb0' : b.val ≠ s0.val := fun e => hb0 (Fin.ext e)
      have hb1' : b.val ≠ s1.val := fun e => hb1 (Fin.ext e)
      have : (s0.val < b.val) ↔ (s1.val < b.val) := by dsimp only [s0, s1] at hb0' hb1' ⊢; omega
      simp [this]
    · rw [hb0, swapFin_ne ha0 ha1, swapFin_self]
      have ha0' : a.val ≠ s0.val := fun e => ha0 (Fin.ext e)
      have ha1' : a.val ≠ s1.val := fun e => ha1 (Fin.ext e)
      have : (a.val < s1.val) ↔ (a.val < s0.val) := by dsimp only [s0, s1] at ha0' ha1' ⊢; omega
      simp [this]
    · rw [swapFin_ne ha0 ha1, swapFin_ne hb0 hb1]

theorem invLen_swapAdj_lt {m : Nat} (p : Perm m) (s : Fin (m - 1))
    (h : (p.f ⟨s.val + 1, by omega⟩).val < (p.f ⟨s.val, by omega⟩).val) :
    invLen (swapAdj p s) + 1 = invLen p := by
  let s0 : Fin m := ⟨s.val, by omega⟩
  let s1 : Fin m := ⟨s.val + 1, by omega⟩
  let g : Fin m × Fin m → Fin m × Fin m := fun ij => (swapFin s0 s1 ij.1, swapFin s0 s1 ij.2)
  have hg_invol : ∀ x, g (g x) = x := fun ⟨a, b⟩ => by dsimp [g]; rw [swapFin_invol, swapFin_invol]
  rw [invLen_eq_sum_pairs (swapAdj p s), invLen_eq_sum_pairs p]
  have hcount :
      ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).countP
        (fun ij => decide (ij.1.val < ij.2.val ∧ ((swapAdj p s).f ij.2).val < ((swapAdj p s).f ij.1).val)) =
      ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).countP
        (fun ij => decide ((swapFin s0 s1 ij.1).val < (swapFin s0 s1 ij.2).val ∧ (p.f ij.2).val < (p.f ij.1).val)) := by
    rw [← countP_perm_bij (finPairs_nodup m) g g hg_invol hg_invol finPairs_mem]
    apply countP_eq_of_eq; intro ⟨a, b⟩ _
    show decide ((swapFin s0 s1 a).val < (swapFin s0 s1 b).val ∧
        (p.f (swapFin s0 s1 (swapFin s0 s1 b))).val < (p.f (swapFin s0 s1 (swapFin s0 s1 a))).val) =
      decide ((swapFin s0 s1 a).val < (swapFin s0 s1 b).val ∧ (p.f b).val < (p.f a).val)
    rw [swapFin_invol, swapFin_invol]
  rw [hcount]
  have hdiff : ∀ (l : List (Fin m × Fin m)), l.Nodup → (s0, s1) ∈ l →
      l.countP (fun ij => decide ((swapFin s0 s1 ij.1).val < (swapFin s0 s1 ij.2).val ∧ (p.f ij.2).val < (p.f ij.1).val)) + 1 =
      l.countP (fun ij => decide (ij.1.val < ij.2.val ∧ (p.f ij.2).val < (p.f ij.1).val)) := by
    intro l hnd hm
    induction l with
    | nil => cases hm
    | cons x t ih =>
      simp only [List.countP_cons]
      rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
      rcases List.mem_cons.mp hm with rfl | hmt
      · have hrest : t.countP (fun ij => decide ((swapFin s0 s1 ij.1).val < (swapFin s0 s1 ij.2).val ∧ (p.f ij.2).val < (p.f ij.1).val)) =
                     t.countP (fun ij => decide (ij.1.val < ij.2.val ∧ (p.f ij.2).val < (p.f ij.1).val)) :=
          countP_eq_of_eq _ _ _ (fun ⟨a, b⟩ hmem_t => swapAdj_order_eq s p h a b (fun e => hnot (e ▸ hmem_t)))
        rw [hrest, swapFin_self, swapFin_other]
        have hlt_yes : s0.val < s1.val := by dsimp [s0, s1]; omega
        have hlt_no : ¬ (s1.val < s0.val) := by dsimp [s0, s1]; omega
        have h' : (p.f s1).val < (p.f s0).val := h
        simp [hlt_yes, hlt_no, h']
      · have hne : x ≠ (s0, s1) := fun e => hnot (e ▸ hmt)
        have hxeq := swapAdj_order_eq s p h x.1 x.2 hne
        rw [hxeq]; have := ih hndt hmt; omega
  exact hdiff _ (finPairs_nodup m) (finPairs_mem (s0, s1))

theorem invLen_swapAdj_gt {m : Nat} (p : Perm m) (s : Fin (m - 1))
    (h : (p.f ⟨s.val, by omega⟩).val < (p.f ⟨s.val + 1, by omega⟩).val) :
    invLen (swapAdj p s) = invLen p + 1 := by
  have hgt : ((swapAdj p s).f ⟨s.val + 1, by omega⟩).val < ((swapAdj p s).f ⟨s.val, by omega⟩).val := by
    show (p.f (swapFin _ _ _)).val < (p.f (swapFin _ _ _)).val
    rw [swapFin_self, swapFin_other]; exact h
  have := invLen_swapAdj_lt (swapAdj p s) s hgt
  rw [swapAdj_invol] at this; exact this.symm

theorem invLen_symm {m : Nat} (p : Perm m) : invLen p.symm = invLen p := by
  rw [invLen_eq_sum_pairs p.symm, invLen_eq_sum_pairs p]
  let g : Fin m × Fin m → Fin m × Fin m := fun ij => (p.f ij.2, p.f ij.1)
  let ginv : Fin m × Fin m → Fin m × Fin m := fun ij => (p.inv ij.2, p.inv ij.1)
  have hleft : ∀ x, ginv (g x) = x := fun ⟨a, b⟩ => by simp [g, ginv, p.left_inv]
  have hright : ∀ x, g (ginv x) = x := fun ⟨a, b⟩ => by simp [g, ginv, p.right_inv]
  rw [← countP_perm_bij (finPairs_nodup m) g ginv hleft hright finPairs_mem]
  apply countP_eq_of_eq; intro ⟨a, b⟩ _
  show decide ((p.f b).val < (p.f a).val ∧ (p.inv (p.f a)).val < (p.inv (p.f b)).val) =
       decide (a.val < b.val ∧ (p.f b).val < (p.f a).val)
  rw [p.left_inv, p.left_inv]
  by_cases h1 : a.val < b.val <;> by_cases h2 : (p.f b).val < (p.f a).val <;> simp [h1, h2]

theorem invLen_swapLeft_lt {m : Nat} (p : Perm m) (t : Fin (m - 1))
    (h : (p.inv ⟨t.val + 1, by omega⟩).val < (p.inv ⟨t.val, by omega⟩).val) :
    invLen (swapLeft p t) + 1 = invLen p := by
  rw [← invLen_symm (swapLeft p t), swapLeft_symm, ← invLen_symm p]
  exact invLen_swapAdj_lt p.symm t h

theorem invLen_swapLeft_gt {m : Nat} (p : Perm m) (t : Fin (m - 1))
    (h : (p.inv ⟨t.val, by omega⟩).val < (p.inv ⟨t.val + 1, by omega⟩).val) :
    invLen (swapLeft p t) = invLen p + 1 := by
  rw [← invLen_symm (swapLeft p t), swapLeft_symm, ← invLen_symm p]
  exact invLen_swapAdj_gt p.symm t h

theorem firstDescent_none_iff {m : Nat} (p : Perm m) :
    firstDescent p = none ↔ p = Perm.id m := by
  constructor
  · intro hnone
    have hall : ∀ s : Fin (m - 1), ¬ ((p.f ⟨s.val, by omega⟩).val > (p.f ⟨s.val + 1, by omega⟩).val) := by
      intro s hgt
      have hfalse := List.find?_eq_none.mp hnone s (List.mem_finRange s)
      simp [hgt] at hfalse
    have hmono : ∀ a b : Fin m, a.val < b.val → (p.f a).val < (p.f b).val := by
      intro a b hab
      have hstep : ∀ k : Nat, ∀ (h1 : a.val + k + 1 < m),
          (p.f a).val < (p.f ⟨a.val + k + 1, h1⟩).val := by
        intro k
        induction k with
        | zero =>
          intro h1
          let a1 : Fin m := ⟨a.val + 1, h1⟩
          have hns : ¬ ((p.f a1).val < (p.f a).val) := by
            have := hall ⟨a.val, by omega⟩
            have h0 : (⟨a.val, by omega⟩ : Fin m) = a := Fin.ext rfl
            have h1' : (⟨a.val + 1, by omega⟩ : Fin m) = a1 := Fin.ext rfl
            dsimp only at this; rw [h0, h1'] at this; exact this
          have hne : (p.f a).val ≠ (p.f a1).val := by
            intro e; have := congrArg p.inv (Fin.ext e); rw [p.left_inv, p.left_inv] at this
            have := congrArg Fin.val this; dsimp [a1] at this; omega
          change (p.f a).val < (p.f a1).val
          omega
        | succ k ih =>
          intro h1
          let ak1 : Fin m := ⟨a.val + k + 1, by omega⟩
          let ak2 : Fin m := ⟨a.val + (k + 1) + 1, h1⟩
          have hprev : (p.f a).val < (p.f ak1).val := ih (by omega)
          have hns : ¬ ((p.f ak2).val < (p.f ak1).val) := by
            have := hall ⟨a.val + k + 1, by omega⟩
            have h0 : (⟨a.val + k + 1, by omega⟩ : Fin m) = ak1 := Fin.ext rfl
            have h1' : (⟨a.val + k + 1 + 1, by omega⟩ : Fin m) = ak2 := Fin.ext (by dsimp [ak2]; omega)
            dsimp only at this; rw [h0, h1'] at this; exact this
          have hne : (p.f ak1).val ≠ (p.f ak2).val := by
            intro e; have := congrArg p.inv (Fin.ext e); rw [p.left_inv, p.left_inv] at this
            have := congrArg Fin.val this; dsimp [ak1, ak2] at this; omega
          change (p.f a).val < (p.f ak2).val
          omega
      have := hstep (b.val - a.val - 1) (by omega)
      have hb : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin m) = b := by apply Fin.ext; dsimp; omega
      rwa [hb] at this
    have hge : ∀ (v : Nat) (hv : v < m), v ≤ (p.f ⟨v, hv⟩).val := by
      intro v
      induction v with
      | zero => intro _; exact Nat.zero_le _
      | succ v ih =>
        intro hv
        have := ih (by omega)
        have hlt := hmono ⟨v, by omega⟩ ⟨v + 1, hv⟩ (by dsimp; omega)
        omega
    have htop : ∀ d : Nat, ∀ (i : Fin m), m - 1 - i.val = d → (p.f i).val ≤ i.val := by
      intro d
      induction d with
      | zero => intro j hj; have := (p.f j).isLt; omega
      | succ d ihd =>
        intro j hj
        let j1 : Fin m := ⟨j.val + 1, by omega⟩
        have hltj : (p.f j).val < (p.f j1).val := hmono j j1 (by dsimp [j1]; omega)
        have hnext : (p.f j1).val ≤ j1.val := ihd j1 (by dsimp [j1]; omega)
        have hj1v : j1.val = j.val + 1 := rfl
        omega
    apply Perm.ext; intro i
    exact Fin.ext (Nat.le_antisymm (htop (m - 1 - i.val) i rfl) (hge i.val i.isLt))
  · rintro rfl
    unfold firstDescent
    rw [List.find?_eq_none]
    intro s _; simp [Perm.id]

theorem firstDescent_some_spec {m : Nat} {p : Perm m} {s : Fin (m - 1)}
    (h : firstDescent p = some s) :
    (p.f ⟨s.val + 1, by omega⟩).val < (p.f ⟨s.val, by omega⟩).val := by
  have hs := List.find?_some h
  simp only [decide_eq_true_eq] at hs
  exact hs

theorem invLen_id (m : Nat) : invLen (Perm.id m) = 0 := by
  rw [invLen_eq_sum_pairs]
  rw [countP_eq_of_eq _ _ (fun _ => false) (fun ⟨a, b⟩ _ =>
    decide_eq_false (fun ⟨h1, h2⟩ => by dsimp [Perm.id] at h1 h2; omega))]
  simp [List.countP_false]

theorem invLen_eq_zero_iff {m : Nat} (p : Perm m) : invLen p = 0 ↔ p = Perm.id m := by
  constructor
  · intro h0
    cases hfd : firstDescent p with
    | none => exact (firstDescent_none_iff p).mp hfd
    | some s =>
      have hgt := firstDescent_some_spec hfd
      have hlt := invLen_swapAdj_lt p s hgt
      omega
  · rintro rfl; exact invLen_id m

theorem bruhatLe_id_left {m : Nat} (w : Perm m) : BruhatLe (Perm.id m) w := by
  intro i' j'
  have hw := countP_finRange_le m i'.val i'.isLt
  have hlt_j : (List.finRange m).countP (fun k => decide ((w.f k).val < j'.val)) = j'.val := by
    rw [countP_finRange_perm w (fun v => decide (v.val < j'.val))]
    exact countP_finRange_lt m j'.val j'.isLt
  have hid_cnt : countPrefixGE (Perm.id m) i' j' = if j'.val ≤ i'.val then i'.val + 1 - j'.val else 0 := by
    unfold countPrefixGE
    have hpart : ∀ (l : List (Fin m)),
        l.countP (fun k => decide (k.val ≤ i'.val)) =
        l.countP (fun k => decide (k.val ≤ i'.val ∧ j'.val ≤ k.val)) +
        l.countP (fun k => decide (k.val ≤ i'.val ∧ k.val < j'.val)) := by
      intro l; induction l with
      | nil => rfl
      | cons x t ih =>
        simp only [List.countP_cons, ih]
        by_cases h1 : x.val ≤ i'.val <;> by_cases h2 : j'.val ≤ x.val
        · have h3 : ¬ (x.val < j'.val) := by omega
          simp [h1, h2, h3]; omega
        · have h3 : x.val < j'.val := by omega
          simp [h1, h2, h3]; omega
        · simp [h1]
        · simp [h1]
    have hp := hpart (List.finRange m)
    rw [hw] at hp
    by_cases hji : j'.val ≤ i'.val
    · have hsmall : (List.finRange m).countP (fun k => decide (k.val ≤ i'.val ∧ k.val < j'.val)) = j'.val := by
        rw [countP_eq_of_eq _ _ (fun k => decide (k.val < j'.val)) (fun k _ => by
          by_cases hk : k.val < j'.val <;> simp [hk] <;> omega)]
        exact countP_finRange_lt m j'.val j'.isLt
      rw [hsmall] at hp
      have hcnt : (List.finRange m).countP (fun k => decide (k.val ≤ i'.val ∧ j'.val ≤ ((Perm.id m).f k).val)) =
          (List.finRange m).countP (fun k => decide (k.val ≤ i'.val ∧ j'.val ≤ k.val)) := rfl
      rw [hcnt]; simp only [hji, ite_true]; omega
    · have h0 : (List.finRange m).countP (fun k => decide (k.val ≤ i'.val ∧ j'.val ≤ k.val)) = 0 := by
        rw [countP_eq_of_eq _ _ (fun _ => false) (fun k _ => by simp; omega)]
        simp [List.countP_false]
      simp only [Perm.id, hji, ite_false]; exact h0
  have hw_part : (List.finRange m).countP (fun k => decide (k.val ≤ i'.val)) =
      countPrefixGE w i' j' + (List.finRange m).countP (fun k => decide (k.val ≤ i'.val ∧ (w.f k).val < j'.val)) := by
    unfold countPrefixGE
    have aux : ∀ (l : List (Fin m)),
        l.countP (fun k => decide (k.val ≤ i'.val)) =
        l.countP (fun k => decide (k.val ≤ i'.val ∧ j'.val ≤ (w.f k).val)) +
        l.countP (fun k => decide (k.val ≤ i'.val ∧ (w.f k).val < j'.val)) := by
      intro l; induction l with
      | nil => rfl
      | cons x t ih =>
        simp only [List.countP_cons, ih]
        by_cases h1 : x.val ≤ i'.val <;> by_cases h2 : j'.val ≤ (w.f x).val
        · have h3 : ¬ ((w.f x).val < j'.val) := by omega
          simp [h1, h2, h3]; omega
        · have h3 : (w.f x).val < j'.val := by omega
          simp [h1, h2, h3]; omega
        · simp [h1]
        · simp [h1]
    exact aux (List.finRange m)
  have hle_j : (List.finRange m).countP (fun k => decide (k.val ≤ i'.val ∧ (w.f k).val < j'.val)) ≤ j'.val :=
    Nat.le_trans
      (countP_le_of_imp _ _ _ (fun k _ hk => by simp only [decide_eq_true_eq] at hk ⊢; exact hk.2))
      (Nat.le_of_eq hlt_j)
  rw [hid_cnt]; split <;> omega

theorem invLen_le_of_bruhatLe {m : Nat} {u v : Perm m} (huv : BruhatLe u v) :
    invLen u ≤ invLen v := by
  suffices h : ∀ d (v u : Perm m), invLen v = d → BruhatLe u v → invLen u ≤ invLen v from
    h (invLen v) v u rfl huv
  intro d
  induction d with
  | zero =>
    intro v u hv huv
    have hv_id : v = Perm.id m := (invLen_eq_zero_iff v).mp hv
    subst hv_id
    have hu_id : u = Perm.id m := bruhatLe_antisymm huv (bruhatLe_id_left u)
    rw [hu_id]; exact Nat.le_refl _
  | succ d ih =>
    intro v u hv huv
    cases hfd : firstDescent v with
    | none =>
      have hv_id := (firstDescent_none_iff v).mp hfd
      rw [hv_id, invLen_id] at hv; omega
    | some s =>
      have hvs_gt := firstDescent_some_spec hfd
      have hlen_vs : invLen (swapAdj v s) = d := by have := invLen_swapAdj_lt v s hvs_gt; omega
      by_cases hu_lt : (u.f ⟨s.val, by omega⟩).val < (u.f ⟨s.val + 1, by omega⟩).val
      · have hle := (lifting_right s huv hu_lt hvs_gt).2
        have := ih (swapAdj v s) u hlen_vs hle
        omega
      · have hne : (u.f ⟨s.val, by omega⟩).val ≠ (u.f ⟨s.val + 1, by omega⟩).val := by
          intro e; have := congrArg u.inv (Fin.ext e); rw [u.left_inv, u.left_inv] at this
          have := congrArg Fin.val this; dsimp at this; omega
        have hu_gt : (u.f ⟨s.val + 1, by omega⟩).val < (u.f ⟨s.val, by omega⟩).val := by omega
        have hle := lifting_right_both_down s huv hu_gt hvs_gt
        have hrec := ih (swapAdj v s) (swapAdj u s) hlen_vs hle
        have hlen_us := invLen_swapAdj_lt u s hu_gt
        omega

theorem eq_of_bruhatLe_of_len_eq {m : Nat} {u v : Perm m}
    (huv : BruhatLe u v) (hlen : invLen u = invLen v) : u = v := by
  suffices h : ∀ d (v u : Perm m), invLen v = d → BruhatLe u v → invLen u = d → u = v from
    h (invLen v) v u rfl huv hlen
  intro d
  induction d with
  | zero =>
    intro v u hv _ hu
    rw [(invLen_eq_zero_iff u).mp hu, (invLen_eq_zero_iff v).mp hv]
  | succ d ih =>
    intro v u hv huv hu
    cases hfd : firstDescent v with
    | none =>
      have hv_id := (firstDescent_none_iff v).mp hfd
      rw [hv_id, invLen_id] at hv; omega
    | some s =>
      have hvs_gt := firstDescent_some_spec hfd
      have hlen_vs : invLen (swapAdj v s) = d := by have := invLen_swapAdj_lt v s hvs_gt; omega
      by_cases hu_lt : (u.f ⟨s.val, by omega⟩).val < (u.f ⟨s.val + 1, by omega⟩).val
      · have hle := (lifting_right s huv hu_lt hvs_gt).2
        have := invLen_le_of_bruhatLe hle; omega
      · have hne : (u.f ⟨s.val, by omega⟩).val ≠ (u.f ⟨s.val + 1, by omega⟩).val := by
          intro e; have := congrArg u.inv (Fin.ext e); rw [u.left_inv, u.left_inv] at this
          have := congrArg Fin.val this; dsimp at this; omega
        have hu_gt : (u.f ⟨s.val + 1, by omega⟩).val < (u.f ⟨s.val, by omega⟩).val := by omega
        have hle := lifting_right_both_down s huv hu_gt hvs_gt
        have hlen_us : invLen (swapAdj u s) = d := by have := invLen_swapAdj_lt u s hu_gt; omega
        have heq := ih (swapAdj v s) (swapAdj u s) hlen_vs hle hlen_us
        have := congrArg (fun q => swapAdj q s) heq
        rwa [swapAdj_invol, swapAdj_invol] at this

/-! ### Bruhat Cover Theorem from `BruhatLe` + length difference 1 -/

private theorem swapAdj_lt_cases {m : Nat} (s : Fin (m - 1)) (x y : Fin m)
    (hxy : x.val < y.val) :
    let s0 : Fin m := ⟨s.val, by omega⟩
    let s1 : Fin m := ⟨s.val + 1, by omega⟩
    (swapFin s0 s1 x).val < (swapFin s0 s1 y).val ∨ (x = s0 ∧ y = s1) := by
  intro s0 s1
  by_cases hx0 : x = s0 <;> by_cases hy1 : y = s1
  · exact Or.inr ⟨hx0, hy1⟩
  · left; rw [hx0, swapFin_self]
    have hy0 : y ≠ s0 := fun e => by rw [hx0, e] at hxy; omega
    rw [swapFin_ne hy0 hy1]
    have hy1' : y.val ≠ s1.val := fun e => hy1 (Fin.ext e)
    rw [hx0] at hxy; dsimp only [s0, s1] at hxy hy1' ⊢; omega
  · left; rw [hy1, swapFin_other]
    have hx1 : x ≠ s1 := fun e => by rw [e, hy1] at hxy; omega
    rw [swapFin_ne hx0 hx1]
    have hx0' : x.val ≠ s0.val := fun e => hx0 (Fin.ext e)
    rw [hy1] at hxy; dsimp only [s0, s1] at hxy hx0' ⊢; omega
  · left
    by_cases hx1 : x = s1 <;> by_cases hy0 : y = s0
    · rw [hx1, hy0] at hxy; dsimp [s0, s1] at hxy; omega
    · rw [hx1, swapFin_other, swapFin_ne hy0 hy1]
      rw [hx1] at hxy; dsimp [s0, s1] at hxy ⊢; omega
    · rw [hy0, swapFin_ne hx0 hx1, swapFin_self]
      rw [hy0] at hxy; dsimp [s0, s1] at hxy ⊢; omega
    · rw [swapFin_ne hx0 hx1, swapFin_ne hy0 hy1]; exact hxy

theorem bruhat_cover_of_len_sub_one {m : Nat} {z v : Perm m}
    (hzv : BruhatLe z v) (hlen : invLen v = invLen z + 1) :
    ∃ a b : Fin m, IsBruhatCover z v a b := by
  suffices h : ∀ d (v z : Perm m), invLen v = d → BruhatLe z v → invLen z + 1 = d →
      ∃ a b : Fin m, IsBruhatCover z v a b from
    h (invLen v) v z rfl hzv hlen.symm
  intro d
  induction d with
  | zero => intro v z _ _ h; omega
  | succ d ih =>
    intro v z hv hzv hz
    cases hfd : firstDescent v with
    | none =>
      have hv_id := (firstDescent_none_iff v).mp hfd
      rw [hv_id, invLen_id] at hv; omega
    | some s =>
      let s0 : Fin m := ⟨s.val, by omega⟩
      let s1 : Fin m := ⟨s.val + 1, by omega⟩
      have hvs_gt := firstDescent_some_spec hfd
      have hlen_vs : invLen (swapAdj v s) = d := by have := invLen_swapAdj_lt v s hvs_gt; omega
      by_cases hz_lt : (z.f s0).val < (z.f s1).val
      · have hle : BruhatLe z (swapAdj v s) := (lifting_right s hzv hz_lt hvs_gt).2
        have hzeq : z = swapAdj v s := eq_of_bruhatLe_of_len_eq hle (by omega)
        refine ⟨s0, s1, by dsimp [s0, s1]; omega, hz_lt, ?_, ?_⟩
        · intro c hc1 hc2; dsimp [s0, s1] at hc1 hc2; omega
        · rw [hzeq]; exact (swapAdj_invol v s).symm
      · have hne : (z.f s0).val ≠ (z.f s1).val := by
          intro e; have := congrArg z.inv (Fin.ext e); rw [z.left_inv, z.left_inv] at this
          have := congrArg Fin.val this; dsimp [s0, s1] at this; omega
        have hz_gt : (z.f s1).val < (z.f s0).val := by omega
        have hle := lifting_right_both_down s hzv hz_gt hvs_gt
        have hlen_zs : invLen (swapAdj z s) + 1 = d := by have := invLen_swapAdj_lt z s hz_gt; omega
        obtain ⟨a, b, hab, hlt_val, hmid, hv_eq⟩ := ih (swapAdj v s) (swapAdj z s) hlen_vs hle hlen_zs
        let a' := swapFin s0 s1 a
        let b' := swapFin s0 s1 b
        have hneq_pair : ¬ (a = s0 ∧ b = s1) := by
          rintro ⟨ha0, hb1⟩
          rw [ha0, hb1] at hv_eq
          have hvz : swapAdj v s = z := hv_eq.trans (swapAdj_invol z s)
          have hv_eq_zs : v = swapAdj z s := by
            have := congrArg (fun q => swapAdj q s) hvz
            rwa [swapAdj_invol] at this
          rw [hv_eq_zs] at hv; omega
        have hswap_eq : v = swapPos z a' b' := by
          have hv2 := congrArg (fun q => swapAdj q s) hv_eq
          rw [swapAdj_invol] at hv2
          rw [hv2]; apply Perm.ext; intro i
          show z.f (swapFin s0 s1 (swapFin a b (swapFin s0 s1 i))) = z.f (swapFin a' b' i)
          congr 1; dsimp only [a', b']
          by_cases hi1 : i = swapFin s0 s1 a
          · rw [hi1, swapFin_invol, swapFin_self, swapFin_self]
          · by_cases hi2 : i = swapFin s0 s1 b
            · rw [hi2, swapFin_invol, swapFin_other, swapFin_other]
            · have h1 : swapFin s0 s1 i ≠ a := fun e => hi1 (by rw [← e, swapFin_invol])
              have h2 : swapFin s0 s1 i ≠ b := fun e => hi2 (by rw [← e, swapFin_invol])
              rw [swapFin_ne h1 h2, swapFin_invol, swapFin_ne hi1 hi2]
        have ha'b' : a'.val < b'.val := by
          rcases swapAdj_lt_cases s a b hab with hlt | hpair
          · exact hlt
          · exact False.elim (hneq_pair hpair)
        have hval_lt : (z.f a').val < (z.f b').val := hlt_val
        refine ⟨a', b', ha'b', hval_lt, ?_, hswap_eq⟩
        intro c hc1 hc2 ⟨hm1, hm2⟩
        let c' := swapFin s0 s1 c
        have hc_f : (swapAdj z s).f c' = z.f c := by
          show z.f (swapFin s0 s1 (swapFin s0 s1 c)) = z.f c; rw [swapFin_invol]
        have hca : a.val < c'.val := by
          rcases swapAdj_lt_cases s a' c hc1 with hlt | ⟨ha'0, hc1'⟩
          · dsimp only [a', c'] at hlt ⊢; rwa [swapFin_invol] at hlt
          · have ha'0' : a' = s0 := ha'0
            have hc1'' : c = s1 := hc1'
            rw [ha'0', hc1''] at hm1; omega
        have hcb : c'.val < b.val := by
          rcases swapAdj_lt_cases s c b' hc2 with hlt | ⟨hc0', hb'1⟩
          · dsimp only [b', c'] at hlt ⊢; rwa [swapFin_invol] at hlt
          · have hc0'' : c = s0 := hc0'
            have hb'1' : b' = s1 := hb'1
            rw [hc0'', hb'1'] at hm2; omega
        exact hmid c' hca hcb ⟨by rw [hc_f]; exact hm1, by rw [hc_f]; exact hm2⟩

/-! ### Cross-inversion invariance for `AllChainsConnected` -/

noncomputable def crossInv {m : Nat} (p : Perm m) (A : Fin m → Bool) : Nat :=
  (List.finRange m).foldl (fun acc i =>
    acc + (List.finRange m).countP (fun j =>
      decide (i.val < j.val ∧ A i ≠ A j ∧ (p.f j).val < (p.f i).val))) 0

private theorem crossInv_eq_sum_pairs {m : Nat} (p : Perm m) (A : Fin m → Bool) :
    crossInv p A =
      ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).countP
        (fun ij => decide (ij.1.val < ij.2.val ∧ A ij.1 ≠ A ij.2 ∧ (p.f ij.2).val < (p.f ij.1).val)) := by
  unfold crossInv
  suffices h : ∀ (l : List (Fin m)),
      l.foldl (fun acc i => acc + (List.finRange m).countP
        (fun j => decide (i.val < j.val ∧ A i ≠ A j ∧ (p.f j).val < (p.f i).val))) 0 =
      (l.flatMap fun i => (List.finRange m).map fun j => (i, j)).countP
        (fun ij => decide (ij.1.val < ij.2.val ∧ A ij.1 ≠ A ij.2 ∧ (p.f ij.2).val < (p.f ij.1).val)) from h _
  intro l
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.flatMap_cons, List.countP_append, List.countP_map]
    rw [foldl_add_init, ih]; rfl

theorem cover_within_cut_invariants {m : Nat} {u v : Perm m} {a b : Fin m} {A : Fin m → Bool}
    (hcov : IsBruhatCover u v a b) (hA : A a = A b) :
    crossInv v A = crossInv u A ∧ (∀ val : Fin m, A (v.inv val) = A (u.inv val)) := by
  rcases hcov with ⟨hab, huv_lt, hmid, rfl⟩
  constructor
  · rw [crossInv_eq_sum_pairs, crossInv_eq_sum_pairs]
    let φ : Fin m × Fin m → Fin m × Fin m := fun ij =>
      if (ij.1 = a ∨ ij.1 = b) ∧ b.val < ij.2.val then (swapFin a b ij.1, ij.2)
      else if (ij.2 = a ∨ ij.2 = b) ∧ ij.1.val < a.val then (ij.1, swapFin a b ij.2)
      else ij
    have hφ_invol : ∀ x, φ (φ x) = x := by
      intro ⟨i, j⟩
      dsimp only [φ]
      by_cases h1 : (i = a ∨ i = b) ∧ b.val < j.val
      · have h1' : (swapFin a b i = a ∨ swapFin a b i = b) ∧ b.val < j.val := by
          rcases h1.1 with hi | hi
          · rw [hi, swapFin_self]; exact ⟨Or.inr rfl, h1.2⟩
          · rw [hi, swapFin_other]; exact ⟨Or.inl rfl, h1.2⟩
        simp [h1, h1', swapFin_invol]
      · by_cases h2 : (j = a ∨ j = b) ∧ i.val < a.val
        · have hnot1 : ¬ ((i = a ∨ i = b) ∧ b.val < (swapFin a b j).val) := by
            rintro ⟨hi | hi, _⟩
            · rw [hi] at h2; omega
            · rw [hi] at h2; omega
          have h2' : (swapFin a b j = a ∨ swapFin a b j = b) ∧ i.val < a.val := by
            rcases h2.1 with hj | hj
            · rw [hj, swapFin_self]; exact ⟨Or.inr rfl, h2.2⟩
            · rw [hj, swapFin_other]; exact ⟨Or.inl rfl, h2.2⟩
          simp [h1, h2, hnot1, h2', swapFin_invol]
        · simp [h1, h2]
    rw [← countP_perm_bij (finPairs_nodup m) φ φ hφ_invol hφ_invol finPairs_mem]
    apply countP_eq_of_eq; intro ⟨i, j⟩ _
    dsimp only [φ]
    by_cases h1 : (i = a ∨ i = b) ∧ b.val < j.val
    · simp only [h1]
      have hja : j ≠ a := fun e => by rw [e] at h1; omega
      have hjb : j ≠ b := fun e => by rw [e] at h1; omega
      show decide ((swapFin a b i).val < j.val ∧ A (swapFin a b i) ≠ A j ∧
          (u.f (swapFin a b j)).val < (u.f (swapFin a b (swapFin a b i))).val) =
        decide (i.val < j.val ∧ A i ≠ A j ∧ (u.f j).val < (u.f i).val)
      rw [swapFin_invol, swapFin_ne hja hjb]
      rcases h1.1 with hi | hi
      · rw [hi, swapFin_self, ← hA]; simp [h1.2, show a.val < j.val by omega]
      · rw [hi, swapFin_other, hA]; simp [h1.2, show a.val < j.val by omega]
    · simp only [h1, ite_false]
      by_cases h2 : (j = a ∨ j = b) ∧ i.val < a.val
      · simp only [h2]
        have hia : i ≠ a := fun e => by rw [e] at h2; omega
        have hib : i ≠ b := fun e => by rw [e] at h2; omega
        show decide (i.val < (swapFin a b j).val ∧ A i ≠ A (swapFin a b j) ∧
            (u.f (swapFin a b (swapFin a b j))).val < (u.f (swapFin a b i)).val) =
          decide (i.val < j.val ∧ A i ≠ A j ∧ (u.f j).val < (u.f i).val)
        rw [swapFin_invol, swapFin_ne hia hib]
        rcases h2.1 with hj | hj
        · rw [hj, swapFin_self, ← hA]; simp [h2.2, show i.val < b.val by omega]
        · rw [hj, swapFin_other, hA]; simp [h2.2, show i.val < b.val by omega]
      · simp only [h2, ite_false]
        show decide (i.val < j.val ∧ A i ≠ A j ∧ (u.f (swapFin a b j)).val < (u.f (swapFin a b i)).val) =
             decide (i.val < j.val ∧ A i ≠ A j ∧ (u.f j).val < (u.f i).val)
        by_cases hij : i.val < j.val ∧ A i ≠ A j
        · simp only [hij.1, true_and]
          by_cases hia : i = a
          · have hjb : j ≠ b := fun e => by rw [hia, e] at hij; exact hij.2 hA
            have hja : j ≠ a := fun e => by rw [hia, e] at hij; omega
            have hjbv : j.val ≠ b.val := fun e => hjb (Fin.ext e)
            have hlt_b : j.val < b.val := by
              by_cases hgt : b.val < j.val
              · exact False.elim (h1 ⟨Or.inl hia, hgt⟩)
              · omega
            rw [hia, swapFin_self, swapFin_ne hja hjb]
            have hnot_mid := hmid j (by rw [← hia]; exact hij.1) hlt_b
            have hne_a : (u.f j).val ≠ (u.f a).val := fun e => hja (by
              have := congrArg u.inv (Fin.ext e); rwa [u.left_inv, u.left_inv] at this)
            have hne_b : (u.f j).val ≠ (u.f b).val := fun e => hjb (by
              have := congrArg u.inv (Fin.ext e); rwa [u.left_inv, u.left_inv] at this)
            by_cases hlt1 : (u.f j).val < (u.f a).val <;> simp [hlt1] <;> omega
          · by_cases hib : i = b
            · exact False.elim (h1 ⟨Or.inr hib, by rw [← hib]; exact hij.1⟩)
            · rw [swapFin_ne hia hib]
              by_cases hja : j = a
              · exact False.elim (h2 ⟨Or.inl hja, by rw [← hja]; exact hij.1⟩)
              · by_cases hjb : j = b
                · have hiav : i.val ≠ a.val := fun e => hia (Fin.ext e)
                  have hgt_a : a.val < i.val := by
                    by_cases hlt : i.val < a.val
                    · exact False.elim (h2 ⟨Or.inr hjb, hlt⟩)
                    · omega
                  rw [hjb, swapFin_other]
                  have hnot_mid := hmid i hgt_a (by rw [← hjb]; exact hij.1)
                  have hne_a : (u.f i).val ≠ (u.f a).val := fun e => hia (by
                    have := congrArg u.inv (Fin.ext e); rwa [u.left_inv, u.left_inv] at this)
                  have hne_b : (u.f i).val ≠ (u.f b).val := fun e => hib (by
                    have := congrArg u.inv (Fin.ext e); rwa [u.left_inv, u.left_inv] at this)
                  by_cases hlt1 : (u.f b).val < (u.f i).val <;> simp [hlt1] <;> omega
                · rw [swapFin_ne hja hjb]
        · by_cases hlt : i.val < j.val <;> by_cases hne : A i ≠ A j <;> simp [hlt, hne] at hij ⊢
  · intro val
    show A (swapFin a b (u.inv val)) = A (u.inv val)
    by_cases h1 : u.inv val = a
    · rw [h1, swapFin_self]; exact hA.symm
    · by_cases h2 : u.inv val = b
      · rw [h2, swapFin_other]; exact hA
      · rw [swapFin_ne h1 h2]

theorem chain_disconnected_invariants {m : Nat} {x w : Perm m} {ch : List (Fin m × Fin m)}
    {A : Fin m → Bool}
    (hch : IsSaturatedChain x w ch) (hcut : ∀ e ∈ ch, A e.1 = A e.2) :
    crossInv w A = crossInv x A ∧ (∀ i : Fin m, A ((relPerm x w).f i) = A i) := by
  induction ch generalizing x with
  | nil =>
    cases hch
    refine ⟨rfl, fun i => ?_⟩
    show A (w.inv (w.f i)) = A i
    rw [w.left_inv]
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rcases hch with ⟨hcov, hrest⟩
    have hAab : A a = A b := hcut (a, b) (List.mem_cons_self ..)
    have ⟨hc1, hv1⟩ := cover_within_cut_invariants hcov hAab
    have ⟨hc2, hv2⟩ := ih hrest (fun e' he' => hcut e' (List.mem_cons_of_mem _ he'))
    refine ⟨hc2.trans hc1, fun i => ?_⟩
    have hstep' : A ((swapPos x a b).inv (w.f i)) = A i := hv2 i
    rw [hv1 (w.f i)] at hstep'
    exact hstep'

end PatternMinerB61
