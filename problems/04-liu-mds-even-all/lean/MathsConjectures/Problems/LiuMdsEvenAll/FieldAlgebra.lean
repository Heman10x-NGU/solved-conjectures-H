module

public import Init
public import MathsConjectures.Problems.LiuMdsEvenAll.Spec

@[expose] public section

namespace LiuMdsEvenAll.FieldAlgebra
open Spec

section BasicLaws
variable {q : Nat} (K : F2Field q)

theorem add_zero (a : Fin q) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem mul_one (a : Fin q) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem right_distrib (a b c : Fin q) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem add_left_comm (a b c : Fin q) : K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [← K.add_assoc, K.add_comm a b, K.add_assoc]

theorem add_right_comm (a b c : Fin q) : K.add (K.add a b) c = K.add (K.add a c) b := by
  rw [K.add_assoc, K.add_comm b c, ← K.add_assoc]

theorem add_self_left (a b : Fin q) : K.add a (K.add a b) = b := by
  rw [← K.add_assoc, K.add_self, K.zero_add]

theorem add_self_right (a b : Fin q) : K.add (K.add a b) b = a := by
  rw [K.add_assoc, K.add_self, add_zero]

theorem add_cancel_left {a b c : Fin q} (h : K.add a b = K.add a c) : b = c := by
  have h2 := congrArg (K.add a) h
  simpa [add_self_left] using h2

theorem add_eq_zero_iff {a b : Fin q} : K.add a b = K.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (K.add a) h
    rw [add_self_left, add_zero] at h2
    exact h2.symm
  · intro h
    subst h
    exact K.add_self a

theorem mul_zero (a : Fin q) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero]
  exact add_cancel_left K h

theorem zero_mul (a : Fin q) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

theorem inv_mul_cancel {a : Fin q} (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

theorem mul_left_comm (a b c : Fin q) : K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

theorem mul_right_comm (a b c : Fin q) : K.mul (K.mul a b) c = K.mul (K.mul a c) b := by
  rw [K.mul_assoc, K.mul_comm b c, ← K.mul_assoc]

theorem mul_eq_zero {a b : Fin q} : K.mul a b = K.zero ↔ a = K.zero ∨ b = K.zero := by
  constructor
  · intro h
    by_cases ha : a = K.zero
    · exact Or.inl ha
    · right
      have h2 := congrArg (K.mul (K.inv a)) h
      rw [← K.mul_assoc, inv_mul_cancel K ha, K.one_mul, mul_zero] at h2
      exact h2
  · rintro (rfl | rfl)
    · exact zero_mul K b
    · exact mul_zero K a

theorem inv_ne_zero {a : Fin q} (ha : a ≠ K.zero) : K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact K.zero_ne_one h1

theorem mul_left_cancel {a b c : Fin q} (ha : a ≠ K.zero) (h : K.mul a b = K.mul a c) : b = c := by
  have h2 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, ← K.mul_assoc, inv_mul_cancel K ha, K.one_mul, K.one_mul] at h2
  exact h2

theorem mul_right_cancel {a b c : Fin q} (hc : c ≠ K.zero) (h : K.mul a c = K.mul b c) : a = b := by
  rw [K.mul_comm a c, K.mul_comm b c] at h
  exact mul_left_cancel K hc h

noncomputable def pow (a : Fin q) : Nat → Fin q
  | 0 => K.one
  | n + 1 => K.mul a (pow a n)

theorem pow_zero (a : Fin q) : pow K a 0 = K.one := rfl

theorem pow_succ (a : Fin q) (n : Nat) : pow K a (n + 1) = K.mul a (pow K a n) := rfl

theorem pow_one (a : Fin q) : pow K a 1 = a := by
  rw [pow_succ, pow_zero, mul_one]

theorem pow_two (a : Fin q) : pow K a 2 = K.mul a a := by
  rw [pow_succ, pow_one]

theorem pow_add (a : Fin q) (m n : Nat) :
    pow K a (m + n) = K.mul (pow K a m) (pow K a n) := by
  induction m with
  | zero => simp [pow_zero, K.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, pow_succ, pow_succ, ih, K.mul_assoc]

theorem pow_mul (a : Fin q) (m n : Nat) : pow K a (m * n) = pow K (pow K a m) n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, pow_succ, ih, K.mul_comm]

theorem mul_pow (a b : Fin q) (n : Nat) :
    pow K (K.mul a b) n = K.mul (pow K a n) (pow K b n) := by
  induction n with
  | zero => simp [pow_zero, K.one_mul]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [K.mul_assoc, mul_left_comm K b (pow K a n) (pow K b n), ← K.mul_assoc]

theorem one_pow (n : Nat) : pow K K.one n = K.one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, K.one_mul]

theorem zero_pow {n : Nat} (hn : 0 < n) : pow K K.zero n = K.zero := by
  cases n with
  | zero => omega
  | succ n => rw [pow_succ, zero_mul]

theorem pow_ne_zero {a : Fin q} (ha : a ≠ K.zero) (n : Nat) : pow K a n ≠ K.zero := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact K.zero_ne_one.symm
  | succ n ih =>
    rw [pow_succ]
    intro h
    rcases (mul_eq_zero K).mp h with h1 | h2
    · exact ha h1
    · exact ih h2

theorem pow_eq_zero_iff {a : Fin q} {n : Nat} (hn : 0 < n) : pow K a n = K.zero ↔ a = K.zero := by
  constructor
  · intro h
    by_cases ha : a = K.zero
    · exact ha
    · exact absurd h (pow_ne_zero K ha n)
  · intro h
    subst h
    exact zero_pow K hn

theorem add_sq (a b : Fin q) :
    K.mul (K.add a b) (K.add a b) = K.add (K.mul a a) (K.mul b b) := by
  rw [K.left_distrib, right_distrib, right_distrib]
  rw [K.mul_comm b a]
  rw [K.add_assoc, ← K.add_assoc (K.mul a b) (K.mul a b), K.add_self, K.zero_add]

theorem pow_two_pow_add (k : Nat) (a b : Fin q) :
    pow K (K.add a b) (2 ^ k) = K.add (pow K a (2 ^ k)) (pow K b (2 ^ k)) := by
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = (2 ^ k) * 2 := by omega
    rw [hpow, pow_mul, pow_mul, pow_mul, ih, pow_two, pow_two, pow_two, add_sq]

end BasicLaws

section ListTools

theorem nodup_map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfab⟩
    have heq := hinj b a hfab
    subst heq
    exact hl.1 hb

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.filter_cons]
    by_cases hp : p a = true
    · simp only [hp, ite_true]
      rw [List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hmem
      rw [List.mem_filter] at hmem
      exact hl.1 hmem.1
    · have hpf : p a = false := by cases h : p a <;> simp_all
      simp only [hpf]
      exact ih hl.2

private theorem filter_bne_eq_of_not_mem {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : List α, a ∉ l → l.filter (fun x => x != a) = l
  | [], _ => rfl
  | b :: bs, h => by
    have hba : b ≠ a := fun he => h (by simp [he])
    have hb_not : a ∉ bs := fun he => h (by simp [he])
    have hbne : (b != a) = true := by simp [hba]
    simp only [List.filter_cons, hbne, ite_true, filter_bne_eq_of_not_mem a bs hb_not]

theorem length_filter_ne_of_mem {α : Type} [BEq α] [LawfulBEq α] {z : α} {l : List α}
    (hl : l.Nodup) (hz : z ∈ l) : (l.filter (fun x => x != z)).length + 1 = l.length := by
  induction l with
  | nil => simp at hz
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.filter_cons]
    by_cases haz : a = z
    · subst haz
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false,
        filter_bne_eq_of_not_mem a as hl.1, List.length_cons]
    · have hne : (a != z) = true := by simp [haz]
      simp only [hne, ite_true, List.length_cons]
      have hz_as : z ∈ as := by
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · exact absurd rfl haz
        · exact hmem
      have hlen := ih hl.2 hz_as
      omega

theorem foldr_append_cons {α β : Type} (op : β → β → β)
    (hcomm : ∀ x y, op x y = op y x) (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (z : β) (f : α → β) (l1 l2 : List α) (a : α) :
    (l1 ++ a :: l2).foldr (fun x acc => op (f x) acc) z =
      op (f a) ((l1 ++ l2).foldr (fun x acc => op (f x) acc) z) := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih, ← hassoc, hcomm (f x) (f a), hassoc]

theorem foldr_eq_of_nodup_equiv {α β : Type} (op : β → β → β)
    (hcomm : ∀ x y, op x y = op y x) (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (z : β) (f : α → β) {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.foldr (fun x acc => op (f x) acc) z = l2.foldr (fun x acc => op (f x) acc) z := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have hb : b ∈ ([] : List α) := (heq b).mpr (by simp)
      simp at hb
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    have ha : a ∈ l2 := (heq a).mp (by simp)
    rcases List.mem_iff_append.mp ha with ⟨s, t, rfl⟩
    rw [foldr_append_cons op hcomm hassoc z f s t a]
    simp only [List.foldr_cons]
    congr 1
    rw [List.nodup_append, List.nodup_cons] at h2
    have hst_nd : (s ++ t).Nodup := by
      rw [List.nodup_append]
      refine ⟨h2.1, h2.2.1.2, ?_⟩
      intro x hx y hy
      exact h2.2.2 x hx y (by simp [hy])
    have ha_not_st : a ∉ s ++ t := by
      intro hmem
      rw [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact h2.2.2 a hmem a (by simp) rfl
      · exact h2.2.1.1 hmem
    apply ih h1.2 hst_nd
    intro x
    have hx := heq x
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    constructor
    · intro hxa
      have hne : x ≠ a := by
        intro h
        subst h
        exact h1.1 hxa
      rcases hx.mp (Or.inr hxa) with hxs | rfl | hxt
      · exact Or.inl hxs
      · exact absurd rfl hne
      · exact Or.inr hxt
    · intro hxst
      have hne : x ≠ a := by
        intro h
        subst h
        apply ha_not_st
        rw [List.mem_append]
        exact hxst
      have hmem2 : x ∈ s ∨ x = a ∨ x ∈ t := by
        rcases hxst with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      rcases hx.mpr hmem2 with rfl | h
      · exact absurd rfl hne
      · exact h

theorem nodup_subset_length_le {α : Type} [BEq α] [LawfulBEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    have ha : a ∈ l2 := hsub a (by simp)
    have hlen := List.length_erase_of_mem ha
    have has : ∀ x ∈ as, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := by
        intro h
        subst h
        exact h1.1 hx
      rw [List.mem_erase_of_ne hne]
      exact hsub x (by simp [hx])
    have hih := ih h1.2 has
    have hpos : 0 < l2.length := by
      cases l2 with
      | nil => simp at ha
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

theorem inj_imp_surj_fin {n : Nat} {f : Fin n → Fin n}
    (hinj : ∀ a b, f a = f b → a = b) : ∀ y : Fin n, ∃ x, f x = y := by
  intro y
  by_cases hmem : y ∈ (List.finRange n).map f
  · rw [List.mem_map] at hmem
    rcases hmem with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩
  · exfalso
    have hnd : (y :: (List.finRange n).map f).Nodup := by
      rw [List.nodup_cons]
      exact ⟨hmem, nodup_map hinj (List.nodup_finRange n)⟩
    have hsub : ∀ z ∈ (y :: (List.finRange n).map f), z ∈ List.finRange n := by
      intro z _
      exact List.mem_finRange z
    have hle := nodup_subset_length_le hnd hsub
    simp only [List.length_cons, List.length_map, List.length_finRange] at hle
    omega

theorem not_inj_imp_not_surj_fin {n : Nat} {f : Fin n → Fin n}
    (hni : ∃ a b, a ≠ b ∧ f a = f b) : ∃ y : Fin n, ∀ x, f x ≠ y := by
  rcases hni with ⟨a, b, hab, hfab⟩
  apply Classical.byContradiction
  intro hsurj
  have hsurj' : ∀ y : Fin n, ∃ x, f x = y := by
    intro y
    apply Classical.byContradiction
    intro hnone
    apply hsurj
    exact ⟨y, fun x hx => hnone ⟨x, hx⟩⟩
  let l := ((List.finRange n).erase a).map f
  have hsub : ∀ y ∈ List.finRange n, y ∈ l := by
    intro y _
    rcases hsurj' y with ⟨x, rfl⟩
    rw [List.mem_map]
    by_cases hxa : x = a
    · refine ⟨b, ?_, ?_⟩
      · rw [List.mem_erase_of_ne (Ne.symm hab)]
        exact List.mem_finRange b
      · rw [hxa, hfab]
    · refine ⟨x, ?_, rfl⟩
      rw [List.mem_erase_of_ne hxa]
      exact List.mem_finRange x
  have hle := nodup_subset_length_le (List.nodup_finRange n) hsub
  have hlen : l.length = n - 1 := by
    dsimp [l]
    rw [List.length_map, List.length_erase_of_mem (List.mem_finRange a), List.length_finRange]
  rw [List.length_finRange, hlen] at hle
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  omega

end ListTools

section SumsAndProducts
variable {q : Nat} (K : F2Field q)

def sumList {α : Type} (f : α → Fin q) (l : List α) : Fin q :=
  l.foldr (fun x acc => K.add (f x) acc) K.zero

def prodList {α : Type} (f : α → Fin q) (l : List α) : Fin q :=
  l.foldr (fun x acc => K.mul (f x) acc) K.one

theorem sumList_nil {α : Type} (f : α → Fin q) : sumList K f [] = K.zero := rfl

theorem sumList_cons {α : Type} (f : α → Fin q) (a : α) (as : List α) :
    sumList K f (a :: as) = K.add (f a) (sumList K f as) := rfl

theorem sumList_congr {α : Type} {f g : α → Fin q} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : sumList K f l = sumList K g l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumList_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumList_add {α : Type} (f g : α → Fin q) (l : List α) :
    sumList K (fun x => K.add (f x) (g x)) l = K.add (sumList K f l) (sumList K g l) := by
  induction l with
  | nil => simp [sumList_nil, K.zero_add]
  | cons a as ih =>
    simp only [sumList_cons, ih]
    rw [K.add_assoc, add_left_comm K (g a), ← K.add_assoc]

theorem sumList_mul_left {α : Type} (c : Fin q) (f : α → Fin q) (l : List α) :
    sumList K (fun x => K.mul c (f x)) l = K.mul c (sumList K f l) := by
  induction l with
  | nil => simp [sumList_nil, mul_zero]
  | cons a as ih =>
    simp only [sumList_cons, ih, K.left_distrib]

theorem sumList_mul_right {α : Type} (f : α → Fin q) (c : Fin q) (l : List α) :
    sumList K (fun x => K.mul (f x) c) l = K.mul (sumList K f l) c := by
  induction l with
  | nil => simp [sumList_nil, zero_mul]
  | cons a as ih =>
    simp only [sumList_cons, ih, right_distrib]

theorem sumList_zero {α : Type} (l : List α) : sumList K (fun _ => K.zero) l = K.zero := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [sumList_cons, ih, K.zero_add]

theorem sumList_const_parity {α : Type} (c : Fin q) (l : List α) :
    sumList K (fun _ => c) l = if l.length % 2 = 0 then K.zero else c := by
  induction l with
  | nil => simp [sumList_nil]
  | cons a as ih =>
    simp only [sumList_cons, ih, List.length_cons]
    by_cases h : as.length % 2 = 0
    · have h1 : (as.length + 1) % 2 ≠ 0 := by omega
      simp [h, h1, add_zero]
    · have h1 : (as.length + 1) % 2 = 0 := by omega
      simp [h, h1, K.add_self]

theorem sumList_ite_single {α : Type} [DecidableEq α] (z : α) (c : Fin q) {l : List α}
    (hl : l.Nodup) (hz : z ∈ l) :
    sumList K (fun x => if x = z then c else K.zero) l = c := by
  induction l with
  | nil => simp at hz
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [sumList_cons]
    by_cases haz : a = z
    · subst haz
      have hzero : sumList K (fun x => if x = a then c else K.zero) as = K.zero := by
        refine Eq.trans ?_ (sumList_zero K as)
        apply sumList_congr
        intro x hx
        have hne : x ≠ a := fun h => hl.1 (h ▸ hx)
        simp [hne]
      simp [hzero, add_zero]
    · have hzas : z ∈ as := by
        simp only [List.mem_cons] at hz
        rcases hz with rfl | h
        · exact absurd rfl haz
        · exact h
      simp [haz, ih hl.2 hzas, K.zero_add]

theorem sumList_map {α β : Type} (f : β → Fin q) (g : α → β) (l : List α) :
    sumList K f (l.map g) = sumList K (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [sumList_cons, ih]

theorem sumList_perm {α : Type} (f : α → Fin q) {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    sumList K f l1 = sumList K f l2 :=
  foldr_eq_of_nodup_equiv K.add K.add_comm K.add_assoc K.zero f h1 h2 heq

theorem sumFin_eq_sumList (n : Nat) (f : Fin n → Fin q) :
    sumFin K n f = sumList K f (List.finRange n) := rfl

theorem sumFin_congr {n : Nat} {f g : Fin n → Fin q}
    (h : ∀ x, f x = g x) : sumFin K n f = sumFin K n g :=
  sumList_congr K (fun x _ => h x)

theorem sumFin_add (n : Nat) (f g : Fin n → Fin q) :
    sumFin K n (fun x => K.add (f x) (g x)) = K.add (sumFin K n f) (sumFin K n g) :=
  sumList_add K f g (List.finRange n)

theorem sumFin_mul_left (n : Nat) (c : Fin q) (f : Fin n → Fin q) :
    sumFin K n (fun x => K.mul c (f x)) = K.mul c (sumFin K n f) :=
  sumList_mul_left K c f (List.finRange n)

theorem sumFin_mul_right (n : Nat) (f : Fin n → Fin q) (c : Fin q) :
    sumFin K n (fun x => K.mul (f x) c) = K.mul (sumFin K n f) c :=
  sumList_mul_right K f c (List.finRange n)

theorem sumFin_const_even {n : Nat} (hn : n % 2 = 0) (c : Fin q) :
    sumFin K n (fun _ => c) = K.zero := by
  rw [sumFin_eq_sumList, sumList_const_parity, List.length_finRange]
  simp [hn]

theorem sumFin_bij {n : Nat} (f : Fin n → Fin q) {σ : Fin n → Fin n}
    (hinj : ∀ a b, σ a = σ b → a = b) :
    sumFin K n (fun x => f (σ x)) = sumFin K n f := by
  rw [sumFin_eq_sumList, sumFin_eq_sumList, ← sumList_map]
  apply sumList_perm K f
  · exact nodup_map hinj (List.nodup_finRange n)
  · exact List.nodup_finRange n
  · intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _
      rw [List.mem_map]
      rcases inj_imp_surj_fin hinj y with ⟨x, rfl⟩
      exact ⟨x, List.mem_finRange x, rfl⟩

theorem sumFin_ite_single {n : Nat} (z : Fin n) (c : Fin q) :
    sumFin K n (fun x => if x = z then c else K.zero) = c :=
  sumList_ite_single K z c (List.nodup_finRange n) (List.mem_finRange z)

theorem sumFin_split_zero {n : Nat} (z : Fin n) (f : Fin n → Fin q) :
    sumFin K n f = K.add (f z) (sumFin K n (fun x => if x = z then K.zero else f x)) := by
  have heq : ∀ x : Fin n,
      f x = K.add (if x = z then f z else K.zero) (if x = z then K.zero else f x) := by
    intro x
    by_cases hxz : x = z
    · subst hxz; simp [add_zero]
    · simp [hxz, K.zero_add]
  rw [sumFin_congr K heq, sumFin_add, sumFin_ite_single]

theorem sumFin_units_one (hq : q % 2 = 0) :
    sumFin K q (fun x => if x = K.zero then K.zero else K.one) = K.one := by
  have h1 := sumFin_split_zero K K.zero (fun _ => K.one)
  rw [sumFin_const_even K hq K.one] at h1
  exact ((add_eq_zero_iff K).mp h1.symm).symm

theorem prodList_nil {α : Type} (f : α → Fin q) : prodList K f [] = K.one := rfl

theorem prodList_cons {α : Type} (f : α → Fin q) (a : α) (as : List α) :
    prodList K f (a :: as) = K.mul (f a) (prodList K f as) := rfl

theorem prodList_mul_const {α : Type} (c : Fin q) (f : α → Fin q) (l : List α) :
    prodList K (fun x => K.mul c (f x)) l = K.mul (pow K c l.length) (prodList K f l) := by
  induction l with
  | nil => simp [prodList_nil, pow_zero, K.one_mul]
  | cons a as ih =>
    simp only [prodList_cons, List.length_cons, pow_succ, ih]
    rw [K.mul_assoc, K.mul_assoc, mul_left_comm K (f a) (pow K c as.length)]

theorem prodList_ne_zero {α : Type} (f : α → Fin q) (l : List α)
    (h : ∀ x ∈ l, f x ≠ K.zero) : prodList K f l ≠ K.zero := by
  induction l with
  | nil =>
    rw [prodList_nil]
    exact K.zero_ne_one.symm
  | cons a as ih =>
    rw [prodList_cons]
    intro h0
    rcases (mul_eq_zero K).mp h0 with h1 | h2
    · exact h a (by simp) h1
    · exact ih (fun x hx => h x (by simp [hx])) h2

theorem prodList_map {α β : Type} (f : β → Fin q) (g : α → β) (l : List α) :
    prodList K f (l.map g) = prodList K (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [prodList_cons, ih]

theorem prodList_perm {α : Type} (f : α → Fin q) {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    prodList K f l1 = prodList K f l2 :=
  foldr_eq_of_nodup_equiv K.mul K.mul_comm K.mul_assoc K.one f h1 h2 heq

theorem pow_q_sub_one_eq_one {a : Fin q} (ha : a ≠ K.zero) :
    pow K a (q - 1) = K.one := by
  let units : List (Fin q) := (List.finRange q).filter (fun x => x != K.zero)
  have hnd : units.Nodup := nodup_filter _ (List.nodup_finRange q)
  have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le K.zero.val) K.zero.isLt
  have hlen : units.length = q - 1 := by
    have h := length_filter_ne_of_mem (List.nodup_finRange q) (List.mem_finRange K.zero)
    rw [List.length_finRange] at h
    change units.length + 1 = q at h
    omega
  have hmem : ∀ u, u ∈ units ↔ u ≠ K.zero := by
    intro u
    simp [units, List.mem_filter, List.mem_finRange]
  have hinj : ∀ x y, K.mul a x = K.mul a y → x = y := fun x y => mul_left_cancel K ha
  have hperm : prodList K id (units.map (K.mul a)) = prodList K id units := by
    apply prodList_perm K id (nodup_map hinj hnd) hnd
    intro y
    constructor
    · intro hy
      rw [List.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [hmem] at hx ⊢
      intro h0
      rcases (mul_eq_zero K).mp h0 with h | h
      · exact ha h
      · exact hx h
    · intro hy
      rw [hmem] at hy
      rw [List.mem_map]
      refine ⟨K.mul (K.inv a) y, ?_, ?_⟩
      · rw [hmem]
        intro h0
        rcases (mul_eq_zero K).mp h0 with h | h
        · exact inv_ne_zero K ha h
        · exact hy h
      · rw [← K.mul_assoc, K.mul_inv_cancel a ha, K.one_mul]
  rw [prodList_map] at hperm
  have hprod_mul := prodList_mul_const K a id units
  have hprod_ne : prodList K id units ≠ K.zero := by
    apply prodList_ne_zero
    intro x hx
    exact (hmem x).mp hx
  have heq1 : K.mul (pow K a units.length) (prodList K id units) =
      K.mul K.one (prodList K id units) := by
    simp only [id] at hperm hprod_mul
    rw [← hprod_mul, hperm, K.one_mul]
  have hpow := mul_right_cancel K hprod_ne heq1
  rwa [hlen] at hpow

theorem pow_q_eq_self (hq : 1 ≤ q) (a : Fin q) : pow K a q = a := by
  have hq1 : q = 1 + (q - 1) := by omega
  by_cases ha : a = K.zero
  · subst ha
    exact zero_pow K hq
  · have hqpow : pow K a q = pow K a (1 + (q - 1)) := by congr 1
    rw [hqpow, pow_add, pow_one, pow_q_sub_one_eq_one K ha, mul_one]

end SumsAndProducts

section Polynomials
variable {q : Nat} (K : F2Field q)

noncomputable def eval (p : List (Fin q)) (x : Fin q) : Fin q :=
  match p with
  | [] => K.zero
  | c :: cs => K.add c (K.mul x (eval cs x))

noncomputable def isZeroPoly : List (Fin q) → Bool
  | [] => true
  | c :: cs => (c == K.zero) && isZeroPoly cs

noncomputable def addPoly : List (Fin q) → List (Fin q) → List (Fin q)
  | [], qs => qs
  | ps, [] => ps
  | a :: ps, b :: qs => K.add a b :: addPoly ps qs

noncomputable def scalePoly (c : Fin q) : List (Fin q) → List (Fin q)
  | [] => []
  | a :: ps => K.mul c a :: scalePoly c ps

noncomputable def mulPoly : List (Fin q) → List (Fin q) → List (Fin q)
  | [], _ => []
  | a :: ps, qs => addPoly K (scalePoly K a qs) (K.zero :: mulPoly ps qs)

theorem eval_nil (x : Fin q) : eval K [] x = K.zero := rfl

theorem eval_cons (c : Fin q) (cs : List (Fin q)) (x : Fin q) :
    eval K (c :: cs) x = K.add c (K.mul x (eval K cs x)) := rfl

theorem eval_addPoly (p1 p2 : List (Fin q)) (x : Fin q) :
    eval K (addPoly K p1 p2) x = K.add (eval K p1 x) (eval K p2 x) := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 <;> simp [addPoly, eval_nil, K.zero_add]
  | cons a ps ih =>
    cases p2 with
    | nil => simp [addPoly, eval_nil, add_zero]
    | cons b qs =>
      simp only [addPoly, eval_cons, ih, K.left_distrib]
      rw [K.add_assoc, add_left_comm K b, ← K.add_assoc]

theorem eval_scalePoly (c : Fin q) (p : List (Fin q)) (x : Fin q) :
    eval K (scalePoly K c p) x = K.mul c (eval K p x) := by
  induction p with
  | nil => simp [scalePoly, eval_nil, mul_zero]
  | cons a ps ih =>
    simp only [scalePoly, eval_cons, ih, K.left_distrib]
    rw [mul_left_comm K c x]

theorem eval_mulPoly (p1 p2 : List (Fin q)) (x : Fin q) :
    eval K (mulPoly K p1 p2) x = K.mul (eval K p1 x) (eval K p2 x) := by
  induction p1 with
  | nil => simp [mulPoly, eval_nil, zero_mul]
  | cons a ps ih =>
    simp only [mulPoly, eval_addPoly, eval_scalePoly, eval_cons, ih]
    rw [K.zero_add, right_distrib, K.mul_assoc]

noncomputable def divLinear (r : Fin q) : List (Fin q) → List (Fin q) × Fin q
  | [] => ([], K.zero)
  | [a] => ([], a)
  | c :: c2 :: cs =>
    let res := divLinear r (c2 :: cs)
    (res.2 :: res.1, K.add c (K.mul r res.2))

theorem divLinear_length (r : Fin q) :
    ∀ p : List (Fin q), p ≠ [] → (divLinear K r p).1.length + 1 = p.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | c :: c2 :: cs, _ => by
    have ih := divLinear_length r (c2 :: cs) (by simp)
    simp only [divLinear, List.length_cons] at ih ⊢
    omega

theorem divLinear_eval (r : Fin q) :
    ∀ (p : List (Fin q)) (x : Fin q),
      eval K p x = K.add (K.mul (K.add x r) (eval K (divLinear K r p).1 x)) (divLinear K r p).2
  | [], x => by simp [divLinear, eval_nil, mul_zero, add_zero]
  | [a], x => by simp [divLinear, eval_cons, eval_nil, mul_zero, add_zero, K.zero_add]
  | c :: c2 :: cs, x => by
    have ih := divLinear_eval r (c2 :: cs) x
    have hev0 : eval K (c :: c2 :: cs) x = K.add c (K.mul x (eval K (c2 :: cs) x)) := rfl
    rw [hev0, ih]
    simp only [divLinear, eval_cons]
    letI : Std.Associative K.add := ⟨K.add_assoc⟩
    letI : Std.Commutative K.add := ⟨K.add_comm⟩
    letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
    letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
    have hrem_twice :
        K.add (K.mul (K.add x r) (K.add (divLinear K r (c2 :: cs)).2
            (K.mul x (eval K (divLinear K r (c2 :: cs)).1 x))))
          (K.add c (K.mul r (divLinear K r (c2 :: cs)).2)) =
        K.add c
          (K.add (K.add (K.mul r (divLinear K r (c2 :: cs)).2)
              (K.mul r (divLinear K r (c2 :: cs)).2))
            (K.add (K.mul r (K.mul x (eval K (divLinear K r (c2 :: cs)).1 x)))
              (K.add (K.mul x (divLinear K r (c2 :: cs)).2)
                (K.mul x (K.mul x (eval K (divLinear K r (c2 :: cs)).1 x)))))) := by
      simp only [K.left_distrib, right_distrib]
      ac_rfl
    rw [hrem_twice, K.add_self, K.zero_add]
    simp only [K.left_distrib, right_distrib]
    ac_rfl

theorem divLinear_isZeroPoly (r : Fin q) :
    ∀ p : List (Fin q),
      (isZeroPoly K (divLinear K r p).1 = true ∧ (divLinear K r p).2 = K.zero) ↔
        isZeroPoly K p = true
  | [] => by simp [divLinear, isZeroPoly]
  | [a] => by simp [divLinear, isZeroPoly]
  | c :: c2 :: cs => by
    have ih := divLinear_isZeroPoly r (c2 :: cs)
    simp only [divLinear, isZeroPoly, Bool.and_eq_true, beq_iff_eq] at ih ⊢
    constructor
    · rintro ⟨⟨hrem, hq⟩, hc⟩
      rw [hrem, mul_zero, add_zero] at hc
      exact ⟨hc, ih.mp ⟨hq, hrem⟩⟩
    · rintro ⟨hc, htail⟩
      obtain ⟨hq, hrem⟩ := ih.mpr htail
      refine ⟨⟨hrem, hq⟩, ?_⟩
      rw [hc, hrem, mul_zero, add_zero]

theorem root_bound :
    ∀ (n : Nat) (p : List (Fin q)) (l : List (Fin q)),
      p.length = n → isZeroPoly K p = false → l.Nodup →
      (∀ x ∈ l, eval K p x = K.zero) → l.length < p.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p l hplen hpne hnd hroots
    cases l with
    | nil =>
      cases p with
      | nil => simp [isZeroPoly] at hpne
      | cons _ _ => simp
    | cons r rs =>
      have hp_ne_nil : p ≠ [] := by
        intro h; subst h; simp [isZeroPoly] at hpne
      rw [List.nodup_cons] at hnd
      have hr0 : eval K p r = K.zero := hroots r (by simp)
      have hev := divLinear_eval K r p r
      rw [K.add_self, zero_mul, K.zero_add] at hev
      have hrem : (divLinear K r p).2 = K.zero := hev.symm.trans hr0
      have hq_nz : isZeroPoly K (divLinear K r p).1 = false := by
        apply Classical.byContradiction
        intro hq_true
        have hq_true' : isZeroPoly K (divLinear K r p).1 = true := by
          cases h : isZeroPoly K (divLinear K r p).1 <;> simp_all
        have hp_true := (divLinear_isZeroPoly K r p).mp ⟨hq_true', hrem⟩
        rw [hp_true] at hpne
        contradiction
      have hq_roots : ∀ x ∈ rs, eval K (divLinear K r p).1 x = K.zero := by
        intro x hx
        have hne : x ≠ r := fun h => hnd.1 (h ▸ hx)
        have hxr : K.add x r ≠ K.zero := by
          intro h0
          exact hne ((add_eq_zero_iff K).mp h0)
        have hx0 := hroots x (by simp [hx])
        have hevx := divLinear_eval K r p x
        rw [hx0, hrem, add_zero] at hevx
        rcases (mul_eq_zero K).mp hevx.symm with h1 | h2
        · exact absurd h1 hxr
        · exact h2
      have hqlen := divLinear_length K r p hp_ne_nil
      have hlt_n : (divLinear K r p).1.length < n := by omega
      have hrec := ih (divLinear K r p).1.length hlt_n (divLinear K r p).1 rs rfl hq_nz hnd.2 hq_roots
      simp only [List.length_cons]
      omega

end Polynomials

section PowerSums
variable {q : Nat} (K : F2Field q)

theorem eval_pow_sub_one {e : Nat} (he : 0 < e) (x : Fin q) :
    eval K (K.one :: List.replicate (e - 1) K.zero ++ [K.one]) x = K.add K.one (pow K x e) := by
  have hrep : ∀ k : Nat, eval K (List.replicate k K.zero ++ [K.one]) x = pow K x k := by
    intro k
    induction k with
    | zero =>
      simp [List.replicate_zero, eval_cons, eval_nil, mul_zero, add_zero, pow_zero]
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, eval_cons, ih, K.zero_add, pow_succ]
  rw [List.cons_append, eval_cons, hrep (e - 1)]
  have he1 : 1 + (e - 1) = e := by omega
  rw [← pow_succ, show (e - 1) + 1 = e by omega]

theorem exists_pow_ne_one {e : Nat} (he0 : 0 < e) (heq : e < q - 1) :
    ∃ b : Fin q, b ≠ K.zero ∧ pow K b e ≠ K.one := by
  apply Classical.byContradiction
  intro hall
  have hall' : ∀ b : Fin q, b ≠ K.zero → pow K b e = K.one := by
    intro b hb
    apply Classical.byContradiction
    intro hne
    exact hall ⟨b, hb, hne⟩
  let p : List (Fin q) := K.one :: List.replicate (e - 1) K.zero ++ [K.one]
  let units : List (Fin q) := (List.finRange q).filter (fun x => x != K.zero)
  have hnd : units.Nodup := nodup_filter _ (List.nodup_finRange q)
  have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le K.zero.val) K.zero.isLt
  have hlen : units.length = q - 1 := by
    have h := length_filter_ne_of_mem (List.nodup_finRange q) (List.mem_finRange K.zero)
    rw [List.length_finRange] at h
    change units.length + 1 = q at h
    omega
  have hp_nz : isZeroPoly K p = false := by
    have hnz : ∀ k : Nat, isZeroPoly K (List.replicate k K.zero ++ [K.one]) = false := by
      intro k
      induction k with
      | zero => simp [isZeroPoly, K.zero_ne_one.symm]
      | succ k ih => simp [List.replicate_succ, isZeroPoly, ih]
    simp [p, List.cons_append, isZeroPoly, hnz (e - 1)]
  have hroots : ∀ x ∈ units, eval K p x = K.zero := by
    intro x hx
    simp only [units, List.mem_filter, bne_iff_ne] at hx
    rw [eval_pow_sub_one K he0, hall' x hx.2, K.add_self]
  have hbound := root_bound K p.length p units rfl hp_nz hnd hroots
  have hplen : p.length = e + 1 := by
    simp only [p, List.cons_append, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]
    omega
  omega

theorem sumFin_pow_eq_zero {e : Nat} (he0 : 0 < e) (heq : e < q - 1) :
    sumFin K q (fun x => pow K x e) = K.zero := by
  rcases exists_pow_ne_one K he0 heq with ⟨b, hb0, hbe⟩
  let S := sumFin K q (fun x => pow K x e)
  have hbij := sumFin_bij K (fun x => pow K x e) (fun x y => mul_left_cancel K hb0)
  have hmul : sumFin K q (fun x => pow K (K.mul b x) e) = K.mul (pow K b e) S := by
    rw [sumFin_congr K (fun x => mul_pow K b x e), sumFin_mul_left]
  have hS : K.mul (K.add (pow K b e) K.one) S = K.zero := by
    rw [right_distrib, K.one_mul, ← hmul, hbij, K.add_self]
  have hc0 : K.add (pow K b e) K.one ≠ K.zero := by
    intro h
    exact hbe ((add_eq_zero_iff K).mp h)
  rcases (mul_eq_zero K).mp hS with h1 | h2
  · exact absurd h1 hc0
  · exact h2

end PowerSums

section ArcAndNumberTheory

theorem det3_scale_cols {q : Nat} (K : F2Field q) (sa sb sc : Fin q)
    (a b c : Fin 3 → Fin q) :
    det3 K (fun r => K.mul sa (a r)) (fun r => K.mul sb (b r)) (fun r => K.mul sc (c r)) =
      K.mul sa (K.mul sb (K.mul sc (det3 K a b c))) := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [det3, K.left_distrib]
  ac_rfl

theorem det3_swap23 {q : Nat} (K : F2Field q) (a b c : Fin 3 → Fin q) :
    det3 K a c b = det3 K a b c := by
  simp only [det3]
  have s12 : K.add (K.mul (c 1) (b 2)) (K.mul (c 2) (b 1)) =
      K.add (K.mul (b 1) (c 2)) (K.mul (b 2) (c 1)) := by
    rw [K.add_comm, K.mul_comm (c 2) (b 1), K.mul_comm (c 1) (b 2)]
  have s20 : K.add (K.mul (c 2) (b 0)) (K.mul (c 0) (b 2)) =
      K.add (K.mul (b 2) (c 0)) (K.mul (b 0) (c 2)) := by
    rw [K.add_comm, K.mul_comm (c 0) (b 2), K.mul_comm (c 2) (b 0)]
  have s01 : K.add (K.mul (c 0) (b 1)) (K.mul (c 1) (b 0)) =
      K.add (K.mul (b 0) (c 1)) (K.mul (b 1) (c 0)) := by
    rw [K.add_comm, K.mul_comm (c 1) (b 0), K.mul_comm (c 0) (b 1)]
  rw [s12, s20, s01]

theorem det3_cycle {q : Nat} (K : F2Field q) (a b c : Fin 3 → Fin q) :
    det3 K a b c = det3 K b c a := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [det3, K.left_distrib]
  ac_rfl

theorem det3_swap12 {q : Nat} (K : F2Field q) (a b c : Fin 3 → Fin q) :
    det3 K b a c = det3 K a b c := by
  rw [det3_cycle, det3_swap23, ← det3_cycle, det3_swap23]

theorem det3_affine {q : Nat} (K : F2Field q) (x1 y1 x2 y2 x3 y3 : Fin q) :
    det3 K
      (fun r => match r with | 0 => K.one | 1 => x1 | 2 => y1)
      (fun r => match r with | 0 => K.one | 1 => x2 | 2 => y2)
      (fun r => match r with | 0 => K.one | 1 => x3 | 2 => y3) =
      K.add (K.mul (K.add x2 x1) (K.add y3 y1)) (K.mul (K.add x3 x1) (K.add y2 y1)) := by
  letI : Std.Associative K.add := ⟨K.add_assoc⟩
  letI : Std.Commutative K.add := ⟨K.add_comm⟩
  letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
  letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
  simp only [det3, K.one_mul, mul_one, K.left_distrib, right_distrib]
  -- Cancel repeated x1*y1 + x1*y1 on RHS
  have rhs_eq :
      K.add
        (K.add (K.add (K.mul x2 y3) (K.mul x2 y1)) (K.add (K.mul x1 y3) (K.mul x1 y1)))
        (K.add (K.add (K.mul x3 y2) (K.mul x3 y1)) (K.add (K.mul x1 y2) (K.mul x1 y1))) =
      K.add
        (K.add (K.mul x2 y3) (K.mul y2 x3))
        (K.add (K.add (K.mul x1 y3) (K.mul x1 y2)) (K.add (K.mul y1 x3) (K.mul y1 x2))) := by
    have hre : K.add
        (K.add (K.add (K.mul x2 y3) (K.mul x2 y1)) (K.add (K.mul x1 y3) (K.mul x1 y1)))
        (K.add (K.add (K.mul x3 y2) (K.mul x3 y1)) (K.add (K.mul x1 y2) (K.mul x1 y1))) =
        K.add
          (K.add
            (K.add (K.mul x2 y3) (K.mul y2 x3))
            (K.add (K.add (K.mul x1 y3) (K.mul x1 y2)) (K.add (K.mul y1 x3) (K.mul y1 x2))))
          (K.add (K.mul x1 y1) (K.mul x1 y1)) := by ac_rfl
    rw [hre, K.add_self, add_zero]
  have lhs_eq :
      K.add (K.mul K.one (K.add (K.mul x2 y3) (K.mul y2 x3)))
        (K.add (K.mul x1 (K.add (K.mul y2 K.one) (K.mul K.one y3)))
          (K.mul y1 (K.add (K.mul K.one x3) (K.mul x2 K.one)))) =
      K.add
        (K.add (K.mul x2 y3) (K.mul y2 x3))
        (K.add (K.add (K.mul x1 y3) (K.mul x1 y2)) (K.add (K.mul y1 x3) (K.mul y1 x2))) := by
    simp only [K.one_mul, mul_one, K.left_distrib]
    ac_rfl
  -- Note simp already simplified K.one_mul, mul_one, K.left_distrib in goal!
  have goal_re :
      K.add (K.add (K.mul x2 y3) (K.mul y2 x3))
        (K.add (K.add (K.mul x1 y2) (K.mul x1 y3)) (K.add (K.mul y1 x3) (K.mul y1 x2))) =
      K.add
        (K.add (K.mul x2 y3) (K.mul y2 x3))
        (K.add (K.add (K.mul x1 y3) (K.mul x1 y2)) (K.add (K.mul y1 x3) (K.mul y1 x2))) := by ac_rfl
  rw [goal_re, ← rhs_eq]
  ac_rfl

theorem det3_inf1 {q : Nat} (K : F2Field q) (x1 y1 x2 y2 : Fin q) :
    det3 K
      (fun r => match r with | 0 => K.one | 1 => x1 | 2 => y1)
      (fun r => match r with | 0 => K.one | 1 => x2 | 2 => y2)
      (fun r => match r with | 0 => K.zero | 1 => K.one | 2 => K.zero) =
      K.add y1 y2 := by
  simp only [det3, K.one_mul, mul_one, mul_zero, K.zero_add, add_zero]
  exact K.add_comm y2 y1

theorem det3_inf2 {q : Nat} (K : F2Field q) (x1 y1 x2 y2 : Fin q) :
    det3 K
      (fun r => match r with | 0 => K.one | 1 => x1 | 2 => y1)
      (fun r => match r with | 0 => K.one | 1 => x2 | 2 => y2)
      (fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => K.one) =
      K.add x1 x2 := by
  simp only [det3, K.one_mul, mul_one, mul_zero, K.zero_add, add_zero]
  exact K.add_comm x2 x1

theorem det3_both_inf {q : Nat} (K : F2Field q) (x1 y1 : Fin q) :
    det3 K
      (fun r => match r with | 0 => K.one | 1 => x1 | 2 => y1)
      (fun r => match r with | 0 => K.zero | 1 => K.one | 2 => K.zero)
      (fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => K.one) =
      K.one := by
  simp only [det3, K.one_mul, mul_one, mul_zero, K.zero_add, add_zero]

theorem arc_of_affine_and_slopes {q : Nat} (K : F2Field q)
    (x y s : Fin q → Fin q) (s1 s2 : Fin q)
    (hs : ∀ i, s i ≠ K.zero) (hs1 : s1 ≠ K.zero) (hs2 : s2 ≠ K.zero)
    (hx : ∀ i j, x i = x j → i = j)
    (hy : ∀ i j, y i = y j → i = j)
    (hslopes : ∀ i j k : Fin q, i ≠ j → i ≠ k → j ≠ k →
      K.mul (K.add (y j) (y i)) (K.inv (K.add (x j) (x i))) ≠
      K.mul (K.add (y k) (y i)) (K.inv (K.add (x k) (x i)))) :
    let affCol := fun (i : Fin q) (r : Fin 3) =>
      K.mul (s i) (match r with | 0 => K.one | 1 => x i | 2 => y i)
    let inf1 := fun (r : Fin 3) =>
      K.mul s1 (match r with | 0 => K.zero | 1 => K.one | 2 => K.zero)
    let inf2 := fun (r : Fin 3) =>
      K.mul s2 (match r with | 0 => K.zero | 1 => K.zero | 2 => K.one)
    let G : Fin (q + 2) → Fin 3 → Fin q := fun j =>
      if h : j.val < q then affCol ⟨j.val, h⟩
      else if j.val = q then inf1 else inf2
    Arc K G := by
  intro affCol inf1 inf2 G i j k hij hik hjk
  have hcol : ∀ t : Fin (q + 2), ∃ (st : Fin q) (pt : Fin 3 → Fin q),
      st ≠ K.zero ∧ G t = (fun r => K.mul st (pt r)) ∧
      ((∃ a : Fin q, t.val = a.val ∧ pt = (fun r => match r with | 0 => K.one | 1 => x a | 2 => y a)) ∨
       (t.val = q ∧ pt = (fun r => match r with | 0 => K.zero | 1 => K.one | 2 => K.zero)) ∨
       (t.val = q + 1 ∧ pt = (fun r => match r with | 0 => K.zero | 1 => K.zero | 2 => K.one))) := by
    intro t
    by_cases ht : t.val < q
    · refine ⟨s ⟨t.val, ht⟩, _, hs _, ?_, Or.inl ⟨⟨t.val, ht⟩, rfl, rfl⟩⟩
      simp [G, ht, affCol]
    · by_cases htq : t.val = q
      · refine ⟨s1, _, hs1, ?_, Or.inr (Or.inl ⟨htq, rfl⟩)⟩
        simp [G, htq, inf1]
      · have htq1 : t.val = q + 1 := by omega
        refine ⟨s2, _, hs2, ?_, Or.inr (Or.inr ⟨htq1, rfl⟩)⟩
        simp [G, ht, htq, inf2]
  have h_ordered : ∀ (t1 t2 t3 : Fin (q + 2)),
      t1.val < t2.val → t2.val < t3.val →
      det3 K (G t1) (G t2) (G t3) ≠ K.zero := by
    intro t1 t2 t3 h12 h23
    rcases hcol t1 with ⟨st1, p1, hst1, hp1, c1⟩
    rcases hcol t2 with ⟨st2, p2, hst2, hp2, c2⟩
    rcases hcol t3 with ⟨st3, p3, hst3, hp3, c3⟩
    rw [hp1, hp2, hp3, det3_scale_cols]
    have hmul_nz : ∀ {u v : Fin q}, u ≠ K.zero → v ≠ K.zero → K.mul u v ≠ K.zero := by
      intro u v hu hv h0
      rcases (mul_eq_zero K).mp h0 with h | h <;> contradiction
    apply hmul_nz hst1 (hmul_nz hst2 (hmul_nz hst3 ?_))
    rcases c3 with ⟨a3, ha3, rfl⟩ | ⟨hq3, rfl⟩ | ⟨hq3, rfl⟩
    · have ht1q : t1.val < q := by omega
      have ht2q : t2.val < q := by omega
      rcases c1 with ⟨a1, ha1, rfl⟩ | ⟨hq1, _⟩ | ⟨hq1, _⟩
      · rcases c2 with ⟨a2, ha2, rfl⟩ | ⟨hq2, _⟩ | ⟨hq2, _⟩
        · rw [det3_affine]
          have h12a : a1 ≠ a2 := fun h => by subst h; omega
          have h13a : a1 ≠ a3 := fun h => by subst h; omega
          have h23a : a2 ≠ a3 := fun h => by subst h; omega
          have dx21 : K.add (x a2) (x a1) ≠ K.zero := fun h =>
            h12a (hx a2 a1 ((add_eq_zero_iff K).mp h)).symm
          have dx31 : K.add (x a3) (x a1) ≠ K.zero := fun h =>
            h13a (hx a3 a1 ((add_eq_zero_iff K).mp h)).symm
          have hfac : K.mul (K.mul (K.add (x a2) (x a1)) (K.add (x a3) (x a1)))
              (K.add
                (K.mul (K.add (y a2) (y a1)) (K.inv (K.add (x a2) (x a1))))
                (K.mul (K.add (y a3) (y a1)) (K.inv (K.add (x a3) (x a1))))) =
              K.add (K.mul (K.add (x a2) (x a1)) (K.add (y a3) (y a1)))
                    (K.mul (K.add (x a3) (x a1)) (K.add (y a2) (y a1))) := by
            letI : Std.Associative K.mul := ⟨K.mul_assoc⟩
            letI : Std.Commutative K.mul := ⟨K.mul_comm⟩
            rw [K.left_distrib]
            have tA : K.mul (K.mul (K.add (x a2) (x a1)) (K.add (x a3) (x a1)))
                (K.mul (K.add (y a2) (y a1)) (K.inv (K.add (x a2) (x a1)))) =
                K.mul (K.add (x a3) (x a1)) (K.add (y a2) (y a1)) := by
              calc K.mul (K.mul (K.add (x a2) (x a1)) (K.add (x a3) (x a1)))
                    (K.mul (K.add (y a2) (y a1)) (K.inv (K.add (x a2) (x a1))))
                  = K.mul (K.mul (K.add (x a3) (x a1)) (K.add (y a2) (y a1)))
                      (K.mul (K.add (x a2) (x a1)) (K.inv (K.add (x a2) (x a1)))) := by ac_rfl
                _ = K.mul (K.add (x a3) (x a1)) (K.add (y a2) (y a1)) := by
                      rw [K.mul_inv_cancel _ dx21, mul_one]
            have tB : K.mul (K.mul (K.add (x a2) (x a1)) (K.add (x a3) (x a1)))
                (K.mul (K.add (y a3) (y a1)) (K.inv (K.add (x a3) (x a1)))) =
                K.mul (K.add (x a2) (x a1)) (K.add (y a3) (y a1)) := by
              calc K.mul (K.mul (K.add (x a2) (x a1)) (K.add (x a3) (x a1)))
                    (K.mul (K.add (y a3) (y a1)) (K.inv (K.add (x a3) (x a1))))
                  = K.mul (K.mul (K.add (x a2) (x a1)) (K.add (y a3) (y a1)))
                      (K.mul (K.add (x a3) (x a1)) (K.inv (K.add (x a3) (x a1)))) := by ac_rfl
                _ = K.mul (K.add (x a2) (x a1)) (K.add (y a3) (y a1)) := by
                      rw [K.mul_inv_cancel _ dx31, mul_one]
            rw [tA, tB, K.add_comm]
          have hslope := hslopes a1 a2 a3 h12a h13a h23a
          have hne : K.add
              (K.mul (K.add (y a2) (y a1)) (K.inv (K.add (x a2) (x a1))))
              (K.mul (K.add (y a3) (y a1)) (K.inv (K.add (x a3) (x a1)))) ≠ K.zero := by
            intro h0
            exact hslope ((add_eq_zero_iff K).mp h0)
          intro hdet0
          have hprod0 := hfac.trans hdet0
          rcases (mul_eq_zero K).mp hprod0 with hdx | hs0
          · rcases (mul_eq_zero K).mp hdx with h | h
            · exact dx21 h
            · exact dx31 h
          · exact hne hs0
        · omega
        · omega
      · omega
      · omega
    · have ht1q : t1.val < q := by omega
      have ht2q : t2.val < q := by omega
      rcases c1 with ⟨a1, ha1, rfl⟩ | ⟨hq1, _⟩ | ⟨hq1, _⟩
      · rcases c2 with ⟨a2, ha2, rfl⟩ | ⟨hq2, _⟩ | ⟨hq2, _⟩
        · rw [det3_inf1]
          intro h0
          have h12a : a1 ≠ a2 := fun h => by subst h; omega
          exact h12a (hy a1 a2 ((add_eq_zero_iff K).mp h0))
        · omega
        · omega
      · omega
      · omega
    · rcases c1 with ⟨a1, ha1, rfl⟩ | ⟨hq1, _⟩ | ⟨hq1, _⟩
      · rcases c2 with ⟨a2, ha2, rfl⟩ | ⟨hq2, rfl⟩ | ⟨hq2, _⟩
        · rw [det3_inf2]
          intro h0
          have h12a : a1 ≠ a2 := fun h => by subst h; omega
          exact h12a (hx a1 a2 ((add_eq_zero_iff K).mp h0))
        · rw [det3_both_inf]
          exact K.zero_ne_one.symm
        · omega
      · omega
      · omega
  -- Permute (i, j, k) into sorted order using det3_swap12 and det3_swap23
  by_cases h1 : i.val < j.val
  · by_cases h2 : j.val < k.val
    · exact h_ordered i j k h1 h2
    · have hk : k.val < j.val := by
        have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        omega
      rw [det3_swap23]
      by_cases h3 : i.val < k.val
      · exact h_ordered i k j h3 hk
      · have hi : k.val < i.val := by
          have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
          omega
        rw [det3_swap12]
        exact h_ordered k i j hi h1
  · have hj : j.val < i.val := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    rw [det3_swap12]
    by_cases h2 : i.val < k.val
    · exact h_ordered j i k hj h2
    · have hk : k.val < i.val := by
        have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
        omega
      rw [det3_swap23]
      by_cases h3 : j.val < k.val
      · exact h_ordered j k i h3 hk
      · have hj2 : k.val < j.val := by
          have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          omega
        rw [det3_swap12]
        exact h_ordered k j i hj2 hj

theorem gcd_mul_add_right (a k r : Nat) : Nat.gcd a (k * a + r) = Nat.gcd a r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_right_comm, Nat.gcd_add_self_right, ih]

theorem pow2_sub_one_div_step (a b : Nat) (hab : a ≤ b) :
    2 ^ b - 1 = 2 ^ (b - a) * (2 ^ a - 1) + (2 ^ (b - a) - 1) := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow _ _ (by decide)
  have h3 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
  have hexp : 2 ^ (b - a) * 2 ^ a = 2 ^ b := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hab]
  have hle : 2 ^ (b - a) ≤ 2 ^ b := by
    rw [← hexp]
    exact Nat.le_mul_of_pos_right _ h1
  have hmul : 2 ^ (b - a) * (2 ^ a - 1) = 2 ^ b - 2 ^ (b - a) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hexp]
  rw [hmul]
  omega

theorem nat_gcd_pow2_sub_one : ∀ a b : Nat, Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  intro a b
  have hsum : ∀ s a b : Nat, a + b ≤ s →
      Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
    intro s
    induction s with
    | zero =>
      intro a b hs
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ s ih =>
      intro a b hs
      cases a with
      | zero => simp
      | succ a =>
        cases b with
        | zero => simp
        | succ b =>
          by_cases hle : a + 1 ≤ b + 1
          · rw [pow2_sub_one_div_step (a + 1) (b + 1) hle, gcd_mul_add_right]
            rw [ih (a + 1) (b + 1 - (a + 1)) (by omega)]
            rw [← Nat.gcd_sub_self_right hle]
          · have hlt : b + 1 ≤ a + 1 := by omega
            rw [Nat.gcd_comm (2 ^ (a + 1) - 1), Nat.gcd_comm (a + 1)]
            rw [pow2_sub_one_div_step (b + 1) (a + 1) hlt, gcd_mul_add_right]
            rw [ih (b + 1) (a + 1 - (b + 1)) (by omega)]
            rw [← Nat.gcd_sub_self_right hlt]
  exact hsum (a + b) a b (Nat.le_refl _)

private theorem bezout_flip {a b u v d : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : b * u = a * v + d) : ∃ x y : Nat, a * x = b * y + d := by
  let k := u + v
  have hkb : v ≤ k * b := by
    have : v ≤ k := by omega
    exact Nat.le_trans this (Nat.le_trans (by omega : k ≤ k * 1) (Nat.mul_le_mul_left k hb))
  have hka : u ≤ k * a := by
    have : u ≤ k := by omega
    exact Nat.le_trans this (Nat.le_trans (by omega : k ≤ k * 1) (Nat.mul_le_mul_left k ha))
  refine ⟨k * b - v, k * a - u, ?_⟩
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  have hcomm : a * (k * b) = b * (k * a) := by ac_rfl
  have hle1 : a * v ≤ a * (k * b) := Nat.mul_le_mul_left a hkb
  have hle2 : b * u ≤ b * (k * a) := Nat.mul_le_mul_left b hka
  omega

theorem bezout_nat : ∀ a b : Nat, 0 < a → 0 < b →
    ∃ x y : Nat, a * x = b * y + Nat.gcd a b := by
  intro a b ha hb
  have hsum : ∀ s a b : Nat, a + b ≤ s → 0 < a → 0 < b →
      ∃ x y : Nat, a * x = b * y + Nat.gcd a b := by
    intro s
    induction s with
    | zero => intro a b hs ha _; omega
    | succ s ih =>
      intro a b hs ha hb
      by_cases heq : a = b
      · subst heq
        refine ⟨1, 0, ?_⟩
        simp
      · by_cases hlt : a < b
        · have hba : 0 < b - a := by omega
          rcases ih a (b - a) (by omega) ha hba with ⟨x, y, hxy⟩
          refine ⟨x + y, y, ?_⟩
          rw [Nat.mul_add, hxy, Nat.mul_sub_right_distrib, Nat.gcd_sub_self_right (by omega)]
          have : a * y ≤ b * y := Nat.mul_le_mul_right y (by omega)
          omega
        · have hlt2 : b < a := by omega
          have hab : 0 < a - b := by omega
          rcases ih b (a - b) (by omega) hb hab with ⟨u, v, huv⟩
          have huv' : b * (u + v) = a * v + Nat.gcd a b := by
            rw [Nat.mul_add, huv, Nat.mul_sub_right_distrib, Nat.gcd_comm a b,
                Nat.gcd_sub_self_right (by omega)]
            have : b * v ≤ a * v := Nat.mul_le_mul_right v (by omega)
            omega
          exact bezout_flip ha hb huv'
  exact hsum (a + b) a b (Nat.le_refl _) ha hb

end ArcAndNumberTheory

end LiuMdsEvenAll.FieldAlgebra
