module

public import Init
public import MathsConjectures.Problems.FanelliMoscardelliDisproof.Spec

@[expose] public section

namespace FanelliMoscardelliDisproof

open Classical

/-! ### Part 1: Pure-`Init` finite sums and cardinalities over `Fin n` -/

def sumList {α : Type} (g : α → Nat) (l : List α) : Nat :=
  l.foldr (fun a acc => g a + acc) 0

theorem sumList_nil {α : Type} (g : α → Nat) : sumList g [] = 0 := rfl

theorem sumList_cons {α : Type} (g : α → Nat) (a : α) (l : List α) :
    sumList g (a :: l) = g a + sumList g l := rfl

theorem sumList_append {α : Type} (g : α → Nat) (l₁ l₂ : List α) :
    sumList g (l₁ ++ l₂) = sumList g l₁ + sumList g l₂ := by
  induction l₁ with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [List.cons_append, sumList_cons, ih]
    omega

theorem sumList_congr {α : Type} {l : List α} {g₁ g₂ : α → Nat}
    (h : ∀ x ∈ l, g₁ x = g₂ x) : sumList g₁ l = sumList g₂ l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sumList_le {α : Type} {l : List α} {g₁ g₂ : α → Nat}
    (h : ∀ x ∈ l, g₁ x ≤ g₂ x) : sumList g₁ l ≤ sumList g₂ l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumList_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sumList_lt_of_exists {α : Type} {l : List α} {g₁ g₂ : α → Nat}
    (hle : ∀ x ∈ l, g₁ x ≤ g₂ x)
    (hlt : ∃ x ∈ l, g₁ x < g₂ x) : sumList g₁ l < sumList g₂ l := by
  induction l with
  | nil =>
    rcases hlt with ⟨_, hx, _⟩
    cases hx
  | cons a t ih =>
    simp only [sumList_cons]
    rcases hlt with ⟨x, hx, hgx⟩
    have ha := hle a (by simp)
    have ht_le := sumList_le (l := t) (fun y hy => hle y (by simp [hy]))
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · have ht_lt := ih (fun y hy => hle y (by simp [hy])) ⟨x, hxt, hgx⟩
      omega

theorem sumList_add {α : Type} (g₁ g₂ : α → Nat) (l : List α) :
    sumList (fun x => g₁ x + g₂ x) l = sumList g₁ l + sumList g₂ l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList_cons, ih]
    omega

theorem sumList_const {α : Type} (c : Nat) (l : List α) :
    sumList (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [sumList_cons, ih, List.length_cons]
    have : (t.length + 1) * c = c + t.length * c := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem sumList_zero {α : Type} (l : List α) : sumList (fun _ => 0) l = 0 := by
  rw [sumList_const, Nat.mul_zero]

theorem sumList_swap {α β : Type} (g : α → β → Nat) (l₁ : List α) (l₂ : List β) :
    sumList (fun a => sumList (fun b => g a b) l₂) l₁ =
    sumList (fun b => sumList (fun a => g a b) l₁) l₂ := by
  induction l₁ with
  | nil =>
    simp [sumList_nil, sumList_zero]
  | cons a t ih =>
    simp only [sumList_cons, ih]
    rw [← sumList_add]

theorem sumList_eq_zero_iff {α : Type} {g : α → Nat} {l : List α} :
    sumList g l = 0 ↔ ∀ x ∈ l, g x = 0 := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [sumList_cons, List.mem_cons]
    constructor
    · intro h x hx
      have ha : g a = 0 := by omega
      have ht : sumList g t = 0 := by omega
      rcases hx with rfl | hxt
      · exact ha
      · exact ih.mp ht x hxt
    · intro h
      have ha := h a (Or.inl rfl)
      have ht := ih.mpr (fun x hx => h x (Or.inr hx))
      omega

theorem sumList_pos_iff {α : Type} {g : α → Nat} {l : List α} :
    0 < sumList g l ↔ ∃ x ∈ l, 0 < g x := by
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => by
      have hz : sumList g l = 0 := sumList_eq_zero_iff.mpr (fun x hx =>
        Classical.byContradiction (fun hnz => hne ⟨x, hx, Nat.pos_of_ne_zero hnz⟩))
      omega)
  · rintro ⟨x, hx, hgx⟩
    have hle : g x ≤ sumList g l := by
      induction l with
      | nil => cases hx
      | cons a t ih =>
        simp only [sumList_cons]
        rcases List.mem_cons.mp hx with rfl | hxt
        · omega
        · have := ih hxt; omega
    omega

theorem sumList_indicator_eq_one {α : Type} {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    sumList (fun y => if y = x then 1 else 0) l = 1 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [sumList_cons]
    have hnd := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hz : sumList (fun y => if y = x then 1 else 0) t = 0 :=
        sumList_eq_zero_iff.mpr (fun y hy => by
          have : y ≠ x := fun heq => hnd.1 (heq ▸ hy)
          simp [this])
      simp only [↓reduceIte, hz]
    · have hne : a ≠ x := fun heq => hnd.1 (heq ▸ hxt)
      have ht := ih hnd.2 hxt
      simp [hne, ht]

theorem sumList_indicator_eq_zero {α : Type} {l : List α} {x : α} (hx : x ∉ l) :
    sumList (fun y => if y = x then 1 else 0) l = 0 :=
  sumList_eq_zero_iff.mpr (fun y hy => by
    have : y ≠ x := fun heq => hx (heq ▸ hy)
    simp [this])

noncomputable def sumF {n : Nat} (g : Fin n → Nat) : Nat :=
  sumList g (List.finRange n)

noncomputable def cardP {n : Nat} (P : Fin n → Prop) : Nat :=
  sumF (fun i => if P i then 1 else 0)

noncomputable def sumP {n : Nat} (P : Fin n → Prop) (g : Fin n → Nat) : Nat :=
  sumF (fun i => if P i then g i else 0)

theorem sumF_congr {n : Nat} {g₁ g₂ : Fin n → Nat} (h : ∀ i, g₁ i = g₂ i) :
    sumF g₁ = sumF g₂ :=
  sumList_congr (fun i _ => h i)

theorem sumF_le {n : Nat} {g₁ g₂ : Fin n → Nat} (h : ∀ i, g₁ i ≤ g₂ i) :
    sumF g₁ ≤ sumF g₂ :=
  sumList_le (fun i _ => h i)

theorem sumF_lt_of_exists {n : Nat} {g₁ g₂ : Fin n → Nat}
    (hle : ∀ i, g₁ i ≤ g₂ i) (hlt : ∃ i, g₁ i < g₂ i) :
    sumF g₁ < sumF g₂ := by
  rcases hlt with ⟨i, hi⟩
  exact sumList_lt_of_exists (fun x _ => hle x) ⟨i, List.mem_finRange i, hi⟩

theorem sumF_add {n : Nat} (g₁ g₂ : Fin n → Nat) :
    sumF (fun i => g₁ i + g₂ i) = sumF g₁ + sumF g₂ :=
  sumList_add g₁ g₂ (List.finRange n)

theorem sumF_swap {n m : Nat} (g : Fin n → Fin m → Nat) :
    sumF (fun i => sumF (fun j => g i j)) = sumF (fun j => sumF (fun i => g i j)) :=
  sumList_swap g (List.finRange n) (List.finRange m)

theorem sumF_const {n : Nat} (c : Nat) : sumF (n := n) (fun _ => c) = n * c := by
  unfold sumF
  rw [sumList_const, List.length_finRange]

theorem cardP_congr {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i ↔ Q i) :
    cardP P = cardP Q :=
  sumF_congr (fun i => by
    by_cases hp : P i
    · have hq := (h i).mp hp; simp [hp, hq]
    · have hq : ¬ Q i := fun hq => hp ((h i).mpr hq); simp [hp, hq])

theorem cardP_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) :
    cardP P ≤ cardP Q :=
  sumF_le (fun i => by
    by_cases hp : P i
    · simp [hp, h i hp]
    · simp [hp])

theorem cardP_true (n : Nat) : cardP (n := n) (fun _ => True) = n := by
  unfold cardP
  rw [sumF_congr (g₂ := fun _ => 1) (fun _ => by simp), sumF_const, Nat.mul_one]

theorem cardP_false (n : Nat) : cardP (n := n) (fun _ => False) = 0 := by
  unfold cardP
  rw [sumF_congr (g₂ := fun _ => 0) (fun _ => by simp), sumF_const, Nat.mul_zero]

theorem cardP_le_n {n : Nat} (P : Fin n → Prop) : cardP P ≤ n := by
  have h1 : cardP P ≤ cardP (n := n) (fun _ => True) := cardP_mono (fun _ _ => trivial)
  rw [cardP_true] at h1
  exact h1

theorem cardP_disj_union {n : Nat} {P Q : Fin n → Prop} (hd : ∀ i, P i → ¬ Q i) :
    cardP (fun i => P i ∨ Q i) = cardP P + cardP Q := by
  unfold cardP
  rw [← sumF_add]
  apply sumF_congr
  intro i
  by_cases hp : P i
  · have hnq := hd i hp
    simp [hp, hnq]
  · by_cases hq : Q i <;> simp [hp, hq]

theorem cardP_compl {n : Nat} (P : Fin n → Prop) :
    cardP P + cardP (fun i => ¬ P i) = n := by
  rw [← cardP_disj_union (fun _ hp hnp => hnp hp)]
  have h1 : cardP (fun i => P i ∨ ¬ P i) = cardP (n := n) (fun _ => True) :=
    cardP_congr (fun i => ⟨fun _ => trivial, fun _ => Classical.em (P i)⟩)
  rw [h1, cardP_true]

theorem cardP_split {n : Nat} (P Q : Fin n → Prop) :
    cardP P = cardP (fun i => P i ∧ Q i) + cardP (fun i => P i ∧ ¬ Q i) := by
  rw [← cardP_disj_union (fun _ h1 h2 => h2.2 h1.2)]
  exact cardP_congr (fun i => by
    constructor
    · intro hp
      by_cases hq : Q i
      · exact Or.inl ⟨hp, hq⟩
      · exact Or.inr ⟨hp, hq⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp)

theorem cardP_singleton {n : Nat} (x : Fin n) : cardP (fun i => i = x) = 1 :=
  sumList_indicator_eq_one (List.nodup_finRange n) (List.mem_finRange x)

theorem cardP_erase {n : Nat} {P : Fin n → Prop} {x : Fin n} (hx : P x) :
    cardP (fun i => P i ∧ i ≠ x) + 1 = cardP P := by
  have hsplit := cardP_split P (fun i => i = x)
  have h1 : cardP (fun i => P i ∧ i = x) = 1 := by
    rw [← cardP_singleton x]
    exact cardP_congr (fun i => ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩)
  have h2 : cardP (fun i => P i ∧ ¬ (i = x)) = cardP (fun i => P i ∧ i ≠ x) :=
    cardP_congr (fun _ => Iff.rfl)
  omega

theorem cardP_insert {n : Nat} {P : Fin n → Prop} {x : Fin n} (hx : ¬ P x) :
    cardP (fun i => P i ∨ i = x) = cardP P + 1 := by
  rw [cardP_disj_union (Q := fun i => i = x) (fun i hp heq => hx (heq ▸ hp)), cardP_singleton]

theorem cardP_eq_zero_iff {n : Nat} {P : Fin n → Prop} :
    cardP P = 0 ↔ ∀ i, ¬ P i := by
  unfold cardP sumF
  rw [sumList_eq_zero_iff]
  constructor
  · intro h i hp
    have := h i (List.mem_finRange i)
    simp [hp] at this
  · intro h i _
    simp [h i]

theorem cardP_pos_iff {n : Nat} {P : Fin n → Prop} :
    0 < cardP P ↔ ∃ i, P i := by
  unfold cardP sumF
  rw [sumList_pos_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    by_cases hp : P i
    · exact ⟨i, hp⟩
    · simp [hp] at hi
  · rintro ⟨i, hp⟩
    exact ⟨i, List.mem_finRange i, by simp [hp]⟩

theorem cardP_sub_eq_of_eq {n : Nat} {P Q : Fin n → Prop}
    (hsub : ∀ i, P i → Q i) (heq : cardP P = cardP Q) : ∀ i, Q i → P i := by
  intro i hq
  exact Classical.byContradiction (fun hnp => by
    have hlt : cardP P < cardP Q := by
      unfold cardP
      exact sumF_lt_of_exists
        (fun j => by by_cases hp : P j <;> simp [hp, hsub j])
        ⟨i, by simp [hnp, hq]⟩
    omega)

theorem cardP_le_of_inj {n m : Nat} {P : Fin n → Prop} {Q : Fin m → Prop}
    (φ : Fin n → Fin m)
    (hmap : ∀ i, P i → Q (φ i))
    (hinj : ∀ i₁ i₂, P i₁ → P i₂ → φ i₁ = φ i₂ → i₁ = i₂) :
    cardP P ≤ cardP Q := by
  have h1 : cardP P = sumF (fun i => sumF (fun j => if P i ∧ φ i = j then 1 else 0)) := by
    unfold cardP
    apply sumF_congr
    intro i
    by_cases hp : P i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      have hs : sumF (fun j => if P i ∧ φ i = j then 1 else 0) =
                cardP (fun j => j = φ i) := by
        unfold cardP
        apply sumF_congr
        intro j
        by_cases heq : j = φ i
        · subst heq; simp [hp]
        · have hne : φ i ≠ j := fun h => heq h.symm
          simp [hp, heq, hne]
      rw [hs, cardP_singleton]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      symm
      exact sumList_eq_zero_iff.mpr (fun j _ => by simp [hp])
  rw [h1, sumF_swap]
  unfold cardP
  apply sumF_le
  intro j
  by_cases hq : Q j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
    by_cases hex : ∃ i, P i ∧ φ i = j
    · rcases hex with ⟨i₀, hpi₀, hφi₀⟩
      have hs : sumF (fun i => if P i ∧ φ i = j then 1 else 0) =
                cardP (fun i => i = i₀) := by
        unfold cardP
        apply sumF_congr
        intro i
        by_cases heq : i = i₀
        · subst heq; simp [hpi₀, hφi₀]
        · have hnot : ¬ (P i ∧ φ i = j) := fun ⟨hpi, hφi⟩ =>
            heq (hinj i i₀ hpi hpi₀ (hφi.trans hφi₀.symm))
          simp [heq, hnot]
      rw [hs, cardP_singleton]
      exact Nat.le_refl 1
    · have hs : sumF (fun i => if P i ∧ φ i = j then 1 else 0) = 0 :=
        sumList_eq_zero_iff.mpr (fun i _ => by
          have hnot : ¬ (P i ∧ φ i = j) := fun h => hex ⟨i, h⟩
          simp [hnot])
      rw [hs]
      exact Nat.zero_le 1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
    have hs : sumF (fun i => if P i ∧ φ i = j then 1 else 0) = 0 :=
      sumList_eq_zero_iff.mpr (fun i _ => by
        have hnot : ¬ (P i ∧ φ i = j) := fun ⟨hpi, hφi⟩ => hq (hφi ▸ hmap i hpi)
        simp [hnot])
    rw [hs]
    exact Nat.le_refl 0

theorem cardP_eq_of_bij {n m : Nat} {P : Fin n → Prop} {Q : Fin m → Prop}
    (φ : Fin n → Fin m) (ψ : Fin m → Fin n)
    (hmap₁ : ∀ i, P i → Q (φ i))
    (hmap₂ : ∀ j, Q j → P (ψ j))
    (hleft : ∀ i, P i → ψ (φ i) = i)
    (hright : ∀ j, Q j → φ (ψ j) = j) :
    cardP P = cardP Q := by
  have h1 : cardP P ≤ cardP Q :=
    cardP_le_of_inj φ hmap₁ (fun i₁ i₂ h₁ h₂ heq => by
      have := congrArg ψ heq
      rw [hleft i₁ h₁, hleft i₂ h₂] at this
      exact this)
  have h2 : cardP Q ≤ cardP P :=
    cardP_le_of_inj ψ hmap₂ (fun j₁ j₂ h₁ h₂ heq => by
      have := congrArg φ heq
      rw [hright j₁ h₁, hright j₂ h₂] at this
      exact this)
  omega

theorem sumP_congr {n : Nat} {P : Fin n → Prop} {g₁ g₂ : Fin n → Nat}
    (h : ∀ i, P i → g₁ i = g₂ i) : sumP P g₁ = sumP P g₂ :=
  sumF_congr (fun i => by
    by_cases hp : P i
    · simp [hp, h i hp]
    · simp [hp])

theorem sumP_le {n : Nat} {P : Fin n → Prop} {g₁ g₂ : Fin n → Nat}
    (h : ∀ i, P i → g₁ i ≤ g₂ i) : sumP P g₁ ≤ sumP P g₂ :=
  sumF_le (fun i => by
    by_cases hp : P i
    · simp [hp, h i hp]
    · simp [hp])

theorem sumP_lt_of_exists {n : Nat} {P : Fin n → Prop} {g₁ g₂ : Fin n → Nat}
    (hle : ∀ i, P i → g₁ i ≤ g₂ i)
    (hlt : ∃ i, P i ∧ g₁ i < g₂ i) : sumP P g₁ < sumP P g₂ := by
  rcases hlt with ⟨i, hpi, hgi⟩
  exact sumF_lt_of_exists
    (fun j => by by_cases hp : P j <;> simp [hp, hle j])
    ⟨i, by simp [hpi, hgi]⟩

theorem sumP_add {n : Nat} (P : Fin n → Prop) (g₁ g₂ : Fin n → Nat) :
    sumP P (fun i => g₁ i + g₂ i) = sumP P g₁ + sumP P g₂ := by
  unfold sumP
  rw [← sumF_add]
  apply sumF_congr
  intro i
  by_cases hp : P i <;> simp [hp]

theorem sumP_const {n : Nat} (P : Fin n → Prop) (c : Nat) :
    sumP P (fun _ => c) = cardP P * c := by
  unfold sumP cardP sumF
  induction List.finRange n with
  | nil => simp [sumList_nil]
  | cons a t ih =>
    simp only [sumList_cons, ih]
    by_cases hp : P a
    · simp only [hp, ↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul]
    · simp only [hp, ↓reduceIte, Nat.zero_add]

theorem double_count {n m : Nat} (P : Fin n → Prop) (Q : Fin m → Prop) (R : Fin n → Fin m → Prop) :
    sumP P (fun i => cardP (fun j => Q j ∧ R i j)) =
    sumP Q (fun j => cardP (fun i => P i ∧ R i j)) := by
  have h1 : sumP P (fun i => cardP (fun j => Q j ∧ R i j)) =
      sumF (fun i => sumF (fun j => if P i ∧ Q j ∧ R i j then 1 else 0)) := by
    unfold sumP cardP
    apply sumF_congr
    intro i
    by_cases hp : P i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      apply sumF_congr
      intro j
      simp [hp]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      symm
      exact sumList_eq_zero_iff.mpr (fun j _ => by simp [hp])
  have h2 : sumP Q (fun j => cardP (fun i => P i ∧ R i j)) =
      sumF (fun j => sumF (fun i => if P i ∧ Q j ∧ R i j then 1 else 0)) := by
    unfold sumP cardP
    apply sumF_congr
    intro j
    by_cases hq : Q j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)]
      apply sumF_congr
      intro i
      by_cases hp : P i <;> by_cases hr : R i j <;> simp [hp, hq, hr]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)]
      symm
      exact sumList_eq_zero_iff.mpr (fun i _ => by simp [hq])
  rw [h1, h2, sumF_swap]

theorem exists_max_on_list {α : Type} (l : List α) (P : α → Prop) (g : α → Nat)
    (hne : ∃ x ∈ l, P x) :
    ∃ x ∈ l, P x ∧ ∀ y ∈ l, P y → g y ≤ g x := by
  induction l with
  | nil =>
    rcases hne with ⟨_, hx, _⟩
    cases hx
  | cons a t ih =>
    by_cases hpa : P a
    · by_cases hnt : ∃ x ∈ t, P x
      · rcases ih hnt with ⟨x, hxt, hpx, hmax⟩
        by_cases hle : g a ≤ g x
        · refine ⟨x, List.mem_cons.mpr (Or.inr hxt), hpx, fun y hy hpy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact hle
          · exact hmax y hyt hpy
        · refine ⟨a, List.mem_cons.mpr (Or.inl rfl), hpa, fun y hy hpy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact Nat.le_refl _
          · have := hmax y hyt hpy; omega
      · refine ⟨a, List.mem_cons.mpr (Or.inl rfl), hpa, fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact Nat.le_refl _
        · exact False.elim (hnt ⟨y, hyt, hpy⟩)
    · have hnt : ∃ x ∈ t, P x := by
        rcases hne with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact False.elim (hpa hpx)
        · exact ⟨x, hxt, hpx⟩
      rcases ih hnt with ⟨x, hxt, hpx, hmax⟩
      refine ⟨x, List.mem_cons.mpr (Or.inr hxt), hpx, fun y hy hpy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyt
      · exact False.elim (hpa hpy)
      · exact hmax y hyt hpy

theorem exists_max_on {n : Nat} (P : Fin n → Prop) (g : Fin n → Nat) (hne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → g y ≤ g x := by
  rcases hne with ⟨x₀, hx₀⟩
  rcases exists_max_on_list (List.finRange n) P g ⟨x₀, List.mem_finRange x₀, hx₀⟩ with
    ⟨x, _, hpx, hmax⟩
  exact ⟨x, hpx, fun y hpy => hmax y (List.mem_finRange y) hpy⟩

theorem exists_max_nat (Q : Nat → Prop) (B : Nat) (hne : ∃ k, Q k) (hbd : ∀ k, Q k → k ≤ B) :
    ∃ k, Q k ∧ ∀ j, Q j → j ≤ k := by
  have haux : ∀ d : Nat, (∃ k, Q k ∧ B - d ≤ k) → ∃ k, Q k ∧ ∀ j, Q j → j ≤ k := by
    intro d
    induction d with
    | zero =>
      rintro ⟨k, hqk, hge⟩
      exact ⟨k, hqk, fun j hqj => by have := hbd j hqj; omega⟩
    | succ d ih =>
      intro hex
      by_cases hhi : ∃ k, Q k ∧ B - d ≤ k
      · exact ih hhi
      · rcases hex with ⟨k, hqk, hge⟩
        refine ⟨k, hqk, fun j hqj => ?_⟩
        exact Classical.byContradiction (fun hgt =>
          hhi ⟨j, hqj, by omega⟩)
  apply haux B
  rcases hne with ⟨k, hqk⟩
  exact ⟨k, hqk, by omega⟩

/-! ### Part 2: Counting intervals in `Fin n` -/

theorem cardP_fin_lt (n k : Nat) (hk : k ≤ n) :
    cardP (fun r : Fin n => r.val < k) = k := by
  induction k with
  | zero =>
    have h : cardP (fun r : Fin n => r.val < 0) = cardP (n := n) (fun _ => False) :=
      cardP_congr (fun r => by simp)
    rw [h, cardP_false]
  | succ k ih =>
    have hkn : k < n := by omega
    have hsplit : cardP (fun r : Fin n => r.val < k + 1) =
        cardP (fun r : Fin n => r.val < k ∨ r = ⟨k, hkn⟩) :=
      cardP_congr (fun r => by
        constructor
        · intro h
          by_cases hlt : r.val < k
          · exact Or.inl hlt
          · exact Or.inr (Fin.ext (by show r.val = k; omega))
        · rintro (hlt | heq)
          · omega
          · rw [heq]; exact Nat.lt_succ_self k)
    have hnot : ¬ (⟨k, hkn⟩ : Fin n).val < k := Nat.lt_irrefl k
    rw [hsplit, cardP_insert hnot, ih (by omega)]

theorem cardP_fin_range (n a b : Nat) (ha : 1 ≤ a) (hb : b ≤ n) (hab : a ≤ b + 1) :
    cardP (fun r : Fin n => a ≤ r.val + 1 ∧ r.val + 1 ≤ b) = b + 1 - a := by
  have h1 := cardP_fin_lt n b hb
  have h2 := cardP_fin_lt n (a - 1) (by omega)
  have hsplit : cardP (fun r : Fin n => r.val < b) =
      cardP (fun r : Fin n => r.val < a - 1) +
      cardP (fun r : Fin n => a ≤ r.val + 1 ∧ r.val + 1 ≤ b) := by
    rw [← cardP_disj_union (fun r h1 h2 => by omega)]
    exact cardP_congr (fun r => by constructor <;> intro h <;> omega)
  omega

/-! ### Part 3: CompleteProfile, `partnerRank`, `f`, `Hm`, Immunity, and Matchings -/

theorem partnerRank_pos {n : Nat} (p : Spec.CompleteProfile n) (i j : Fin n) :
    1 ≤ Spec.partnerRank p i j := by
  unfold Spec.partnerRank
  omega

theorem partnerRank_le {n : Nat} (p : Spec.CompleteProfile n) (i j : Fin n) :
    Spec.partnerRank p i j ≤ n := by
  unfold Spec.partnerRank
  exact (p.rank i j).isLt

theorem partnerRank_self {n : Nat} (p : Spec.CompleteProfile n) (i : Fin n) :
    Spec.partnerRank p i i = n := by
  unfold Spec.partnerRank
  exact p.self_last i

theorem partnerRank_inj {n : Nat} (p : Spec.CompleteProfile n) (i j₁ j₂ : Fin n)
    (h : Spec.partnerRank p i j₁ = Spec.partnerRank p i j₂) : j₁ = j₂ := by
  unfold Spec.partnerRank at h
  have hval : p.rank i j₁ = p.rank i j₂ := Fin.ext (by omega)
  exact (p.bijective i).1 j₁ j₂ hval

theorem partnerRank_eq_last_iff {n : Nat} (p : Spec.CompleteProfile n) (i j : Fin n) :
    Spec.partnerRank p i j = n ↔ j = i := by
  constructor
  · intro h
    exact partnerRank_inj p i j i (h.trans (partnerRank_self p i).symm)
  · intro h
    rw [h]
    exact partnerRank_self p i

theorem partnerRank_ne_le {n : Nat} (p : Spec.CompleteProfile n) {i j : Fin n} (hne : j ≠ i) :
    Spec.partnerRank p i j ≤ n - 1 := by
  have hle := partnerRank_le p i j
  have hne' : Spec.partnerRank p i j ≠ n := fun h => hne ((partnerRank_eq_last_iff p i j).mp h)
  omega

theorem partnerRank_surj {n : Nat} (p : Spec.CompleteProfile n) (i : Fin n)
    (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ n) :
    ∃ j : Fin n, Spec.partnerRank p i j = k := by
  rcases (p.bijective i).2 ⟨k - 1, by omega⟩ with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  unfold Spec.partnerRank
  rw [hj]
  show k - 1 + 1 = k
  omega

theorem cardP_partnerRank_range {n : Nat} (p : Spec.CompleteProfile n) (i : Fin n)
    (a b : Nat) (ha : 1 ≤ a) (hb : b ≤ n) (hab : a ≤ b + 1) :
    cardP (fun j => a ≤ Spec.partnerRank p i j ∧ Spec.partnerRank p i j ≤ b) = b + 1 - a := by
  have hinv : ∀ r : Fin n, ∃ j : Fin n, p.rank i j = r := (p.bijective i).2
  let ψ : Fin n → Fin n := fun r => Classical.choose (hinv r)
  have hψ : ∀ r : Fin n, p.rank i (ψ r) = r := fun r => Classical.choose_spec (hinv r)
  have hbij : cardP (fun j => a ≤ Spec.partnerRank p i j ∧ Spec.partnerRank p i j ≤ b) =
      cardP (fun r : Fin n => a ≤ r.val + 1 ∧ r.val + 1 ≤ b) := by
    apply cardP_eq_of_bij (p.rank i) ψ
    · intro j hj; exact hj
    · intro r hr; unfold Spec.partnerRank; rw [hψ r]; exact hr
    · intro j _; exact (p.bijective i).1 _ _ (hψ (p.rank i j))
    · intro r _; exact hψ r
  rw [hbij]
  exact cardP_fin_range n a b ha hb hab

theorem cardP_partnerRank_le {n : Nat} (p : Spec.CompleteProfile n) (i : Fin n)
    (b : Nat) (hb : b ≤ n) :
    cardP (fun j => Spec.partnerRank p i j ≤ b) = b := by
  have h := cardP_partnerRank_range p i 1 b (Nat.le_refl 1) hb (by omega)
  have heq : cardP (fun j => Spec.partnerRank p i j ≤ b) =
      cardP (fun j => 1 ≤ Spec.partnerRank p i j ∧ Spec.partnerRank p i j ≤ b) :=
    cardP_congr (fun j => ⟨fun hle => ⟨partnerRank_pos p i j, hle⟩, fun h => h.2⟩)
  rw [heq, h]
  omega

/-- The unique agent ranked `m + 1` by `i` in a profile on `2 * m + 1` agents. -/
noncomputable def f {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (i : Fin (2 * m + 1)) :
    Fin (2 * m + 1) :=
  Classical.choose (partnerRank_surj p i (m + 1) (by omega) (by omega))

theorem partnerRank_f {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (i : Fin (2 * m + 1)) :
    Spec.partnerRank p i (f p i) = m + 1 :=
  Classical.choose_spec (partnerRank_surj p i (m + 1) (by omega) (by omega))

theorem f_eq_iff {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (i j : Fin (2 * m + 1)) :
    j = f p i ↔ Spec.partnerRank p i j = m + 1 := by
  constructor
  · rintro rfl; exact partnerRank_f p i
  · intro h; exact partnerRank_inj p i j (f p i) (h.trans (partnerRank_f p i).symm)

theorem f_ne_self {m : Nat} (hm : 1 ≤ m) (p : Spec.CompleteProfile (2 * m + 1))
    (i : Fin (2 * m + 1)) : f p i ≠ i := by
  intro heq
  have h1 := partnerRank_f p i
  rw [heq, partnerRank_self] at h1
  omega

/-- Mutual top-`m` adjacency relation `H_m`. -/
def Hm {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) (i j : Fin (2 * m + 1)) : Prop :=
  i ≠ j ∧ Spec.partnerRank p i j ≤ m ∧ Spec.partnerRank p j i ≤ m

theorem Hm_symm {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)} {i j : Fin (2 * m + 1)}
    (h : Hm p i j) : Hm p j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem Hm_irrefl {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)} (i : Fin (2 * m + 1)) :
    ¬ Hm p i i :=
  fun h => h.1 rfl

theorem isKBlockingPair_symm {n : Nat} {p : Spec.CompleteProfile n} {k : Nat}
    {μ : Spec.Matching n} {i j : Fin n}
    (h : Spec.IsKBlockingPair p k μ i j) : Spec.IsKBlockingPair p k μ j i := by
  rcases h with ⟨hne, hnm, h1, h2⟩
  refine ⟨hne.symm, ?_, h2, h1⟩
  intro heq
  apply hnm
  have := congrArg μ.val heq
  rw [μ.involutive] at this
  exact this.symm

theorem immune_no_block_left {n : Nat} {p : Spec.CompleteProfile n} {k : Nat}
    {μ : Spec.Matching n} {i j : Fin n}
    (himm : Spec.partnerRank p i (μ.val i) ≤ k) :
    ¬ Spec.IsKBlockingPair p k μ i j := by
  rintro ⟨_, _, h1, _⟩
  have hpos := partnerRank_pos p i j
  omega

theorem immune_no_block_right {n : Nat} {p : Spec.CompleteProfile n} {k : Nat}
    {μ : Spec.Matching n} {i j : Fin n}
    (himm : Spec.partnerRank p j (μ.val j) ≤ k) :
    ¬ Spec.IsKBlockingPair p k μ i j :=
  fun h => immune_no_block_left himm (isKBlockingPair_symm h)

theorem matched_block_imp_Hm {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {μ : Spec.Matching (2 * m + 1)} {i j : Fin (2 * m + 1)}
    (hi : μ.val i ≠ i) (hj : μ.val j ≠ j)
    (hblk : Spec.IsKBlockingPair p m μ i j) : Hm p i j := by
  rcases hblk with ⟨hne, _, h1, h2⟩
  have hri : Spec.partnerRank p i (μ.val i) ≤ 2 * m := partnerRank_ne_le p hi
  have hrj : Spec.partnerRank p j (μ.val j) ≤ 2 * m := partnerRank_ne_le p hj
  exact ⟨hne, by omega, by omega⟩

theorem single_matched_block_ranks {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {μ : Spec.Matching (2 * m + 1)} {a s : Fin (2 * m + 1)}
    (ha : μ.val a ≠ a) (hs : μ.val s = s)
    (hblk : Spec.IsKBlockingPair p m μ a s) :
    Spec.partnerRank p a s ≤ m ∧ Spec.partnerRank p s a ≤ m + 1 := by
  rcases hblk with ⟨_, _, h1, h2⟩
  have hra : Spec.partnerRank p a (μ.val a) ≤ 2 * m := partnerRank_ne_le p ha
  rw [hs, partnerRank_self] at h2
  exact ⟨by omega, by omega⟩

theorem not_Hm_single_matched_block_imp_f {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {μ : Spec.Matching (2 * m + 1)} {a s : Fin (2 * m + 1)}
    (ha : μ.val a ≠ a) (hs : μ.val s = s) (hno : ¬ Hm p a s)
    (hblk : Spec.IsKBlockingPair p m μ a s) :
    a = f p s ∧ Spec.partnerRank p a s + m ≤ Spec.partnerRank p a (μ.val a) := by
  have ⟨h1, h2⟩ := single_matched_block_ranks ha hs hblk
  have hne : a ≠ s := hblk.1
  have hge : m + 1 ≤ Spec.partnerRank p s a :=
    Classical.byContradiction (fun hlt => hno ⟨hne, h1, by omega⟩)
  have heq : Spec.partnerRank p s a = m + 1 := by omega
  exact ⟨(f_eq_iff p s a).mpr heq, hblk.2.2.1⟩

/-! ### Part 4: Matching constructors and maximum `H_m`-matching -/

def idMatching (n : Nat) : Spec.Matching n where
  val := id
  involutive := fun _ => rfl

noncomputable def swapMatching {n : Nat} (a b : Fin n) : Spec.Matching n where
  val := fun i => if i = a then b else if i = b then a else i
  involutive := fun i => by
    by_cases hia : i = a
    · subst hia
      by_cases hab : b = i <;> simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]
      · simp [hia, hib]

theorem swapMatching_left {n : Nat} (a b : Fin n) : (swapMatching a b).val a = b := by
  simp [swapMatching]

theorem swapMatching_right {n : Nat} (a b : Fin n) : (swapMatching a b).val b = a := by
  by_cases h : b = a <;> simp [swapMatching, h]

theorem swapMatching_other {n : Nat} {a b i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    (swapMatching a b).val i = i := by
  simp [swapMatching, ha, hb]

noncomputable def combineMatching {n : Nat} (S : Fin n → Prop)
    (μ₁ μ₂ : Spec.Matching n)
    (h₁ : ∀ i, S i → S (μ₁.val i))
    (h₂ : ∀ i, ¬ S i → ¬ S (μ₂.val i)) : Spec.Matching n where
  val := fun i => if S i then μ₁.val i else μ₂.val i
  involutive := fun i => by
    by_cases hs : S i
    · simp only [hs, ↓reduceIte, h₁ i hs, μ₁.involutive]
    · simp only [hs, ↓reduceIte, h₂ i hs, μ₂.involutive]

theorem combineMatching_pos {n : Nat} {S : Fin n → Prop} {μ₁ μ₂ : Spec.Matching n}
    {h₁ : ∀ i, S i → S (μ₁.val i)} {h₂ : ∀ i, ¬ S i → ¬ S (μ₂.val i)}
    {i : Fin n} (hi : S i) :
    (combineMatching S μ₁ μ₂ h₁ h₂).val i = μ₁.val i := by
  simp [combineMatching, hi]

theorem combineMatching_neg {n : Nat} {S : Fin n → Prop} {μ₁ μ₂ : Spec.Matching n}
    {h₁ : ∀ i, S i → S (μ₁.val i)} {h₂ : ∀ i, ¬ S i → ¬ S (μ₂.val i)}
    {i : Fin n} (hi : ¬ S i) :
    (combineMatching S μ₁ μ₂ h₁ h₂).val i = μ₂.val i := by
  simp [combineMatching, hi]

/-- Any even-cardinality subset `S ⊆ Fin n` admits a perfect matching fixing `¬ S`. -/
theorem exists_perfect_matching_on {n : Nat} (S : Fin n → Prop) (heven : cardP S % 2 = 0) :
    ∃ μ : Spec.Matching n,
      (∀ i, S i → S (μ.val i) ∧ μ.val i ≠ i) ∧
      (∀ i, ¬ S i → μ.val i = i) := by
  have hstrong : ∀ k : Nat, ∀ T : Fin n → Prop, cardP T = k → k % 2 = 0 →
      ∃ μ : Spec.Matching n,
        (∀ i, T i → T (μ.val i) ∧ μ.val i ≠ i) ∧
        (∀ i, ¬ T i → μ.val i = i) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro T hcard hk
      cases k with
      | zero =>
        refine ⟨idMatching n, ?_, fun _ _ => rfl⟩
        intro i hi
        have hz := cardP_eq_zero_iff.mp hcard i
        exact False.elim (hz hi)
      | succ k' =>
        have hpos : 0 < cardP T := by omega
        rcases cardP_pos_iff.mp hpos with ⟨a, ha⟩
        let T1 : Fin n → Prop := fun i => T i ∧ i ≠ a
        have hc1 : cardP T1 + 1 = cardP T := cardP_erase ha
        have hpos1 : 0 < cardP T1 := by omega
        rcases cardP_pos_iff.mp hpos1 with ⟨b, hb, hba⟩
        let T2 : Fin n → Prop := fun i => T1 i ∧ i ≠ b
        have hc2 : cardP T2 + 1 = cardP T1 := cardP_erase (x := b) ⟨hb, hba⟩
        have hc2_eq : cardP T2 = k' - 1 := by omega
        rcases ih (k' - 1) (by omega) T2 hc2_eq (by omega) with ⟨μ', hμ'in, hμ'out⟩
        let P2 : Fin n → Prop := fun i => i = a ∨ i = b
        have hp2_in : ∀ i, P2 i → P2 ((swapMatching a b).val i) := by
          rintro i (rfl | rfl)
          · rw [swapMatching_left]; exact Or.inr rfl
          · rw [swapMatching_right]; exact Or.inl rfl
        have hp2_out : ∀ i, ¬ P2 i → ¬ P2 (μ'.val i) := by
          intro i hi hmem
          by_cases ht2 : T2 i
          · have h2 := (hμ'in i ht2).1
            rcases hmem with heq | heq
            · exact h2.1.2 heq
            · exact h2.2 heq
          · rw [hμ'out i ht2] at hmem
            exact hi hmem
        refine ⟨combineMatching P2 (swapMatching a b) μ' hp2_in hp2_out, ?_, ?_⟩
        · intro i hti
          by_cases hp : P2 i
          · rw [combineMatching_pos hp]
            rcases hp with rfl | rfl
            · rw [swapMatching_left]; exact ⟨hb, hba⟩
            · rw [swapMatching_right]; exact ⟨ha, hba.symm⟩
          · rw [combineMatching_neg hp]
            have ht2 : T2 i := ⟨⟨hti, fun h => hp (Or.inl h)⟩, fun h => hp (Or.inr h)⟩
            have ⟨h1, h2⟩ := hμ'in i ht2
            exact ⟨h1.1.1, h2⟩
        · intro i hnti
          have hnp : ¬ P2 i := by
            rintro (rfl | rfl)
            · exact hnti ha
            · exact hnti hb
          have hnt2 : ¬ T2 i := fun h => hnti h.1.1
          rw [combineMatching_neg hnp, hμ'out i hnt2]
  exact hstrong (cardP S) S rfl heven

/-- Every matching on `Fin n` has an even number of matched vertices. -/
theorem cardP_matched_even {n : Nat} (μ : Spec.Matching n) :
    cardP (fun i => μ.val i ≠ i) % 2 = 0 := by
  have hsplit : cardP (fun i => μ.val i ≠ i) =
      cardP (fun i => i.val < (μ.val i).val) +
      cardP (fun i => (μ.val i).val < i.val) := by
    rw [← cardP_disj_union (fun i h1 h2 => by omega)]
    apply cardP_congr
    intro i
    constructor
    · intro hne
      have hne' : i.val ≠ (μ.val i).val := fun h => hne (Fin.ext h.symm)
      omega
    · rintro (h | h) <;> intro heq <;> rw [heq] at h <;> omega
  have heq : cardP (fun i => i.val < (μ.val i).val) =
      cardP (fun i => (μ.val i).val < i.val) := by
    apply cardP_eq_of_bij μ.val μ.val
    · intro i hi; rw [μ.involutive]; exact hi
    · intro j hj; rw [μ.involutive]; exact hj
    · intro i _; exact μ.involutive i
    · intro j _; exact μ.involutive j
  omega

/-- A matching whose matched edges all lie in `H_m`. -/
def IsHmMatching {m : Nat} (p : Spec.CompleteProfile (2 * m + 1))
    (M : Spec.Matching (2 * m + 1)) : Prop :=
  ∀ i, M.val i ≠ i → Hm p i (M.val i)

noncomputable def matchedCard {n : Nat} (M : Spec.Matching n) : Nat :=
  cardP (fun i => M.val i ≠ i)

def IsMaxHmMatching {m : Nat} (p : Spec.CompleteProfile (2 * m + 1))
    (M : Spec.Matching (2 * m + 1)) : Prop :=
  IsHmMatching p M ∧
  ∀ M' : Spec.Matching (2 * m + 1), IsHmMatching p M' → matchedCard M' ≤ matchedCard M

theorem exists_max_HmMatching {m : Nat} (p : Spec.CompleteProfile (2 * m + 1)) :
    ∃ M : Spec.Matching (2 * m + 1), IsMaxHmMatching p M := by
  let Q : Nat → Prop := fun k => ∃ M : Spec.Matching (2 * m + 1), IsHmMatching p M ∧ matchedCard M = k
  have hne : ∃ k, Q k := by
    refine ⟨matchedCard (idMatching (2 * m + 1)), idMatching (2 * m + 1), ?_, rfl⟩
    intro i hi
    exact False.elim (hi rfl)
  have hbd : ∀ k, Q k → k ≤ 2 * m + 1 := by
    rintro k ⟨M, _, rfl⟩
    exact cardP_le_n _
  rcases exists_max_nat Q (2 * m + 1) hne hbd with ⟨k, ⟨M, hM, hcard⟩, hmax⟩
  refine ⟨M, hM, fun M' hM' => ?_⟩
  rw [hcard]
  exact hmax (matchedCard M') ⟨M', hM', rfl⟩

/-- `H_m`-perfect matching on a subset `S ⊆ Fin (2 * m + 1)` (fixing `¬ S`). -/
def HasHmPM {m : Nat} (p : Spec.CompleteProfile (2 * m + 1))
    (S : Fin (2 * m + 1) → Prop) : Prop :=
  ∃ ν : Spec.Matching (2 * m + 1),
    (∀ i, S i → S (ν.val i) ∧ Hm p i (ν.val i)) ∧
    (∀ i, ¬ S i → ν.val i = i)

theorem HasHmPM_congr {m : Nat} {p : Spec.CompleteProfile (2 * m + 1)}
    {S₁ S₂ : Fin (2 * m + 1) → Prop} (h : ∀ i, S₁ i ↔ S₂ i) (hpm : HasHmPM p S₁) :
    HasHmPM p S₂ := by
  rcases hpm with ⟨ν, hin, hout⟩
  refine ⟨ν, ?_, ?_⟩
  · intro i hi
    have ⟨h1, h2⟩ := hin i ((h i).mpr hi)
    exact ⟨(h (ν.val i)).mp h1, h2⟩
  · intro i hi
    exact hout i (fun h1 => hi ((h i).mp h1))

end FanelliMoscardelliDisproof
