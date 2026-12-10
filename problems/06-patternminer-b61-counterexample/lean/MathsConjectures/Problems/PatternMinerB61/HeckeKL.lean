module

public import Init
public import MathsConjectures.Problems.PatternMinerB61.Bruhat

@[expose] public section

namespace PatternMinerB61
open Spec

noncomputable instance {m : Nat} (x w : Perm m) : Decidable (BruhatLe x w) :=
  inferInstanceAs (Decidable (∀ i j : Fin m, countPrefixGE x i j ≤ countPrefixGE w i j))

private theorem iff_not {p q : Prop} (h : p ↔ q) : ¬ p ↔ ¬ q :=
  ⟨fun hp hq => hp (h.mpr hq), fun hq hp => hq (h.mp hp)⟩

private theorem not_of_iff_not {p q : Prop} (h : p ↔ ¬ q) (hq : q) : ¬ p :=
  fun hp => (h.mp hp) hq

private theorem ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  by_cases hc : c
  · simp only [hc, ite_true]
  · exact False.elim (hc h)

private theorem ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  by_cases hc : c
  · exact False.elim (h hc)
  · simp only [hc, ite_false]

/-! ### Polynomial algebra over `Poly := Nat → Int` -/

theorem poly_ext {p q : Poly} (h : ∀ k, p k = q k) : p = q := funext h

theorem polyAdd_comm (p q : Poly) : polyAdd p q = polyAdd q p :=
  poly_ext fun k => Int.add_comm (p k) (q k)

theorem polyAdd_assoc (p q r : Poly) : polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) :=
  poly_ext fun k => Int.add_assoc (p k) (q k) (r k)

theorem polyAdd_zero (p : Poly) : polyAdd p polyZero = p :=
  poly_ext fun k => Int.add_zero (p k)

theorem polyZero_add (p : Poly) : polyAdd polyZero p = p :=
  poly_ext fun k => Int.zero_add (p k)

noncomputable def polyNeg (p : Poly) : Poly := fun k => -(p k)

noncomputable def polyScale (c : Int) (p : Poly) : Poly := fun k => c * p k

theorem polySub_eq_add_neg (p q : Poly) : polySub p q = polyAdd p (polyNeg q) :=
  poly_ext fun _ => Int.sub_eq_add_neg

theorem polyMul_zero_left (q : Poly) : polyMul polyZero q = polyZero := by
  apply poly_ext; intro k; unfold polyMul polyZero
  suffices h : ∀ (l : List Nat), l.foldl (fun acc i => acc + 0 * q (k - i)) 0 = 0 from h _
  intro l; induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons, Int.zero_mul, Int.add_zero]
    exact ih

theorem polyMul_zero_right (p : Poly) : polyMul p polyZero = polyZero := by
  apply poly_ext; intro k; unfold polyMul polyZero
  suffices h : ∀ (l : List Nat), l.foldl (fun acc i => acc + p i * 0) 0 = 0 from h _
  intro l; induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons, Int.mul_zero, Int.add_zero]
    exact ih

private theorem foldl_int_add_init {α : Type} (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x), Int.add_assoc]

private theorem foldl_int_add_distrib {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init t (fun y => f y + g y), foldl_int_add_init t f, foldl_int_add_init t g, ih]
    omega

private theorem foldl_int_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init t (fun y => c * f y), foldl_int_add_init t f, ih, Int.mul_add]

private theorem foldl_int_eq_of_eq {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init t f, foldl_int_add_init t g,
        h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem foldl_int_zero {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, f x = 0) : l.foldl (fun acc x => acc + f x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons, h x (List.mem_cons_self ..), Int.add_zero]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem polyMul_one_right (p : Poly) : polyMul p polyOne = p := by
  apply poly_ext; intro k; unfold polyMul polyOne
  have hsplit : List.range (k + 1) = List.range k ++ [k] := List.range_succ
  rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hzero : (List.range k).foldl (fun acc i => acc + p i * (if k - i = 0 then 1 else 0)) 0 = 0 := by
    apply foldl_int_zero; intro i hi
    have hlt : i < k := List.mem_range.mp hi
    have hne : k - i ≠ 0 := by omega
    simp [hne]
  rw [hzero, Nat.sub_self]; simp

theorem polyMul_one_left (q : Poly) : polyMul polyOne q = q := by
  apply poly_ext; intro k; unfold polyMul polyOne
  have hsplit : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
    rw [List.range_succ_eq_map]
  rw [hsplit, List.foldl_cons, Int.zero_add, foldl_int_add_init]
  have hzero : ((List.range k).map (· + 1)).foldl
      (fun acc i => acc + (if i = 0 then 1 else 0) * q (k - i)) 0 = 0 := by
    apply foldl_int_zero; intro i hi
    rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
    simp
  rw [hzero, Nat.sub_zero]; simp

theorem polyMul_add_left (p1 p2 q : Poly) :
    polyMul (polyAdd p1 p2) q = polyAdd (polyMul p1 q) (polyMul p2 q) := by
  apply poly_ext; intro k; unfold polyMul polyAdd
  rw [← foldl_int_add_distrib]
  apply foldl_int_eq_of_eq; intro i _
  exact Int.add_mul (p1 i) (p2 i) (q (k - i))

theorem polyMul_add_right (p q1 q2 : Poly) :
    polyMul p (polyAdd q1 q2) = polyAdd (polyMul p q1) (polyMul p q2) := by
  apply poly_ext; intro k; unfold polyMul polyAdd
  rw [← foldl_int_add_distrib]
  apply foldl_int_eq_of_eq; intro i _
  exact Int.mul_add (p i) (q1 (k - i)) (q2 (k - i))

theorem polyMul_sub_right (p q1 q2 : Poly) :
    polyMul p (polySub q1 q2) = polySub (polyMul p q1) (polyMul p q2) := by
  apply poly_ext; intro k
  have h : polyAdd (polyMul p (polySub q1 q2)) (polyMul p q2) = polyMul p q1 := by
    rw [← polyMul_add_right]
    congr 1; apply poly_ext; intro j; unfold polyAdd polySub; omega
  have hk := congrFun h k
  unfold polyAdd at hk; unfold polySub at hk ⊢; omega

theorem polyMul_shift_left (d : Nat) (p q : Poly) :
    polyMul (polyShift d p) q = polyShift d (polyMul p q) := by
  apply poly_ext; intro k; unfold polyMul polyShift
  by_cases hk : k < d
  · simp only [hk, ite_true]
    apply foldl_int_zero; intro i hi
    have hlt : i < k + 1 := List.mem_range.mp hi
    have hid : i < d := by omega
    simp [hid]
  · simp only [hk, ite_false]
    -- Split List.range (k + 1) into range d ++ (range (k - d + 1)).map (· + d)
    have hrange : ∀ n, List.range (d + n) = List.range d ++ (List.range n).map (· + d) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append,
            List.map_singleton, List.append_assoc, Nat.add_comm n d]
    have hk_eq : k + 1 = d + (k - d + 1) := by omega
    rw [hk_eq, hrange (k - d + 1), List.foldl_append]
    have h0 : (List.range d).foldl (fun acc i => acc + (if i < d then 0 else p (i - d)) * q (d + (k - d + 1) - 1 - i)) 0 = 0 := by
      apply foldl_int_zero; intro i hi
      have hid : i < d := List.mem_range.mp hi
      simp [hid]
    have h1 : (List.range d).foldl (fun acc i => acc + (if i < d then 0 else p (i - d)) * q (k - i)) 0 = 0 := by
      apply foldl_int_zero; intro i hi
      have hid : i < d := List.mem_range.mp hi
      simp [hid]
    rw [h1, List.foldl_map]
    apply foldl_int_eq_of_eq; intro i _
    have hnot : ¬ (i + d < d) := by omega
    have hsub1 : i + d - d = i := by omega
    have hsub2 : k - (i + d) = k - d - i := by omega
    simp [hnot, hsub1, hsub2]

theorem polyMul_shift_right (d : Nat) (p q : Poly) :
    polyMul p (polyShift d q) = polyShift d (polyMul p q) := by
  apply poly_ext; intro k; unfold polyMul polyShift
  by_cases hk : k < d
  · simp only [hk, ite_true]
    apply foldl_int_zero; intro i hi
    have hlt : k - i < d := by omega
    simp [hlt]
  · simp only [hk, ite_false]
    have hrange : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
      intro a b; induction b with
      | zero => simp
      | succ b ih =>
        rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append,
            List.map_singleton, List.append_assoc, Nat.add_comm b a]
    have hk_eq : k + 1 = (k - d + 1) + d := by omega
    rw [hk_eq, hrange (k - d + 1) d, List.foldl_append, foldl_int_add_init]
    have htail : ((List.range d).map (· + (k - d + 1))).foldl
        (fun acc i => acc + p i * (if k - i < d then 0 else q (k - i - d))) 0 = 0 := by
      apply foldl_int_zero; intro i hi
      rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
      have hj' : j < d := List.mem_range.mp hj
      have hlt : k - (j + (k - d + 1)) < d := by omega
      simp [hlt]
    rw [htail, Int.add_zero]
    apply foldl_int_eq_of_eq; intro i hi
    have hil : i < k - d + 1 := List.mem_range.mp hi
    have hnot : ¬ (k - i < d) := by omega
    have hsub : k - i - d = k - d - i := by omega
    simp [hnot, hsub]

theorem polyMul_scale_left (c : Int) (p q : Poly) :
    polyMul (polyScale c p) q = polyScale c (polyMul p q) := by
  apply poly_ext; intro k; unfold polyMul polyScale
  rw [← foldl_int_mul_left]
  apply foldl_int_eq_of_eq; intro i _
  exact Int.mul_assoc c (p i) (q (k - i))

theorem polyShift_add (d : Nat) (p q : Poly) :
    polyShift d (polyAdd p q) = polyAdd (polyShift d p) (polyShift d q) := by
  apply poly_ext; intro k; unfold polyShift polyAdd
  by_cases h : k < d <;> simp [h]

theorem polyShift_sub (d : Nat) (p q : Poly) :
    polyShift d (polySub p q) = polySub (polyShift d p) (polyShift d q) := by
  apply poly_ext; intro k; unfold polyShift polySub
  by_cases h : k < d <;> simp [h]

theorem polyShift_zero (d : Nat) : polyShift d polyZero = polyZero := by
  apply poly_ext; intro k; unfold polyShift polyZero; split <;> rfl

theorem polyShift_shift (d1 d2 : Nat) (p : Poly) :
    polyShift d1 (polyShift d2 p) = polyShift (d1 + d2) p := by
  apply poly_ext; intro k; unfold polyShift
  by_cases h1 : k < d1
  · have h2 : k < d1 + d2 := by omega
    simp [h1, h2]
  · by_cases h2 : k - d1 < d2
    · have h3 : k < d1 + d2 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (k < d1 + d2) := by omega
      have hsub : k - d1 - d2 = k - (d1 + d2) := by omega
      simp [h1, h2, h3, hsub]

theorem polyRev_zero (d : Nat) : polyRev d polyZero = polyZero := by
  apply poly_ext; intro k; unfold polyRev polyZero; split <;> rfl

theorem polyRev_add (d : Nat) (p q : Poly) :
    polyRev d (polyAdd p q) = polyAdd (polyRev d p) (polyRev d q) := by
  apply poly_ext; intro k; unfold polyRev polyAdd
  by_cases h : k ≤ d <;> simp [h]

theorem polyRev_sub (d : Nat) (p q : Poly) :
    polyRev d (polySub p q) = polySub (polyRev d p) (polyRev d q) := by
  apply poly_ext; intro k; unfold polyRev polySub
  by_cases h : k ≤ d <;> simp [h]

theorem polyRev_scale (d : Nat) (c : Int) (p : Poly) :
    polyRev d (polyScale c p) = polyScale c (polyRev d p) := by
  apply poly_ext; intro k; unfold polyRev polyScale
  by_cases h : k ≤ d <;> simp [h]

theorem polyRev_succ_of_deg (d : Nat) (p : Poly) (hdeg : ∀ k, k > d → p k = 0) :
    polyRev (d + 1) p = polyShift 1 (polyRev d p) := by
  apply poly_ext; intro k; unfold polyRev polyShift
  by_cases h0 : k = 0
  · subst h0; simp only [Nat.zero_le, ite_true, Nat.sub_zero, Nat.zero_lt_one]
    exact hdeg (d + 1) (by omega)
  · have hnot : ¬ (k < 1) := by omega
    by_cases hle : k ≤ d + 1
    · have hle' : k - 1 ≤ d := by omega
      have hsub : d + 1 - k = d - (k - 1) := by omega
      simp [hnot, hle, hle', hsub]
    · have hle' : ¬ (k - 1 ≤ d) := by omega
      simp [hnot, hle, hle']

theorem polyRev_shift_cancel (d s : Nat) (p : Poly) (hs : s ≤ d) :
    polyRev d (polyShift s p) = polyRev (d - s) p := by
  apply poly_ext; intro k; unfold polyRev polyShift
  by_cases h1 : k ≤ d - s
  · have h2 : k ≤ d := by omega
    have h3 : ¬ (d - k < s) := by omega
    have hsub : d - k - s = d - s - k := by omega
    simp [h1, h2, h3, hsub]
  · by_cases h2 : k ≤ d
    · have h3 : d - k < s := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

theorem polyRev_shift_ge (d1 d2 s : Nat) (p : Poly) (h : d1 + s = d2) :
    polyRev d2 (polyShift s p) = polyRev d1 p := by
  rw [polyRev_shift_cancel d2 s p (by omega)]
  have : d2 - s = d1 := by omega
  rw [this]

/-! ### Finite sums over `allPerms m` -/

noncomputable def permSum {m : Nat} (f : Perm m → Poly) : Poly :=
  (allPerms m).foldl (fun acc y => polyAdd acc (f y)) polyZero

theorem permSum_apply {m : Nat} (f : Perm m → Poly) (k : Nat) :
    permSum f k = (allPerms m).foldl (fun acc y => acc + f y k) 0 := by
  unfold permSum
  suffices h : ∀ (l : List (Perm m)) (init : Poly),
      (l.foldl (fun acc y => polyAdd acc (f y)) init) k =
      l.foldl (fun acc y => acc + f y k) (init k) from h (allPerms m) polyZero
  intro l
  induction l with
  | nil => intro init; rfl
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons]
    exact ih (polyAdd init (f a))

theorem permSum_eq_of_eq {m : Nat} (f g : Perm m → Poly) (h : ∀ y, f y = g y) :
    permSum f = permSum g := by
  apply poly_ext; intro k
  rw [permSum_apply, permSum_apply]
  exact foldl_int_eq_of_eq _ _ _ (fun y _ => congrFun (h y) k)

theorem permSum_zero {m : Nat} : permSum (fun _ : Perm m => polyZero) = polyZero := by
  apply poly_ext; intro k; rw [permSum_apply]
  exact foldl_int_zero _ _ (fun _ _ => rfl)

theorem permSum_add {m : Nat} (f g : Perm m → Poly) :
    permSum (fun y => polyAdd (f y) (g y)) = polyAdd (permSum f) (permSum g) := by
  apply poly_ext; intro k
  simp only [polyAdd, permSum_apply]
  exact foldl_int_add_distrib (allPerms m) (fun y => f y k) (fun y => g y k)

theorem permSum_sub {m : Nat} (f g : Perm m → Poly) :
    permSum (fun y => polySub (f y) (g y)) = polySub (permSum f) (permSum g) := by
  apply poly_ext; intro k
  have h : permSum (fun y => polyAdd (polySub (f y) (g y)) (g y)) = permSum f := by
    apply permSum_eq_of_eq; intro y; apply poly_ext; intro j; unfold polyAdd polySub; omega
  rw [permSum_add] at h
  have hk := congrFun h k
  unfold polyAdd at hk; unfold polySub at hk ⊢; omega

theorem permSum_shift {m : Nat} (d : Nat) (f : Perm m → Poly) :
    permSum (fun y => polyShift d (f y)) = polyShift d (permSum f) := by
  apply poly_ext; intro k
  rw [permSum_apply]; unfold polyShift
  by_cases h : k < d
  · simp only [h, ite_true]
    exact foldl_int_zero _ _ (fun y _ => by simp)
  · simp only [h, ite_false, permSum_apply]

theorem permSum_scale {m : Nat} (c : Int) (f : Perm m → Poly) :
    permSum (fun y => polyScale c (f y)) = polyScale c (permSum f) := by
  apply poly_ext; intro k
  simp only [polyScale, permSum_apply]
  exact foldl_int_mul_left (allPerms m) c (fun y => f y k)

private theorem foldl_int_perm_eq {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → Int) :
    l1.foldl (fun acc x => acc + f x) 0 = l2.foldl (fun acc x => acc + f x) 0 := by
  induction hp with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init _ f (f a), foldl_int_add_init _ f (f a), ih]
  | swap a b l =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init l f (f b + f a), foldl_int_add_init l f (f a + f b)]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem permSum_bij {m : Nat} (g ginv : Perm m → Perm m)
    (hleft : ∀ y, ginv (g y) = y) (hright : ∀ y, g (ginv y) = y)
    (f : Perm m → Poly) :
    permSum (fun y => f (g y)) = permSum f := by
  apply poly_ext; intro k
  rw [permSum_apply, permSum_apply]
  have hnd := allPerms_nodup m
  have hndg : ((allPerms m).map g).Nodup := nodup_map_inj hnd (fun a b h => by
    have := congrArg ginv h; rwa [hleft, hleft] at this)
  have hperm : ((allPerms m).map g).Perm (allPerms m) :=
    (List.perm_ext_iff_of_nodup hndg hnd).mpr fun x =>
      ⟨fun _ => allPerms_complete m x,
       fun _ => List.mem_map.mpr ⟨ginv x, allPerms_complete m _, hright x⟩⟩
  have hmap : ((allPerms m).map g).foldl (fun acc y => acc + f y k) 0 =
              (allPerms m).foldl (fun acc y => acc + f (g y) k) 0 := by
    rw [List.foldl_map]
  rw [← hmap]
  exact foldl_int_perm_eq hperm (fun y => f y k)

theorem permSum_single {m : Nat} (y0 : Perm m) (f : Perm m → Poly)
    (hzero : ∀ y, y ≠ y0 → f y = polyZero) :
    permSum f = f y0 := by
  apply poly_ext; intro k
  rw [permSum_apply]
  suffices h : ∀ (l : List (Perm m)), l.Nodup → y0 ∈ l →
      l.foldl (fun acc y => acc + f y k) 0 = f y0 k from
    h (allPerms m) (allPerms_nodup m) (allPerms_complete m y0)
  intro l hnd hmem
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init]
    rcases List.mem_cons.mp hmem with rfl | hmt
    · have ht0 : t.foldl (fun acc y => acc + f y k) 0 = 0 :=
        foldl_int_zero t _ (fun y hy => congrFun (hzero y (fun e => hnot (e ▸ hy))) k)
      rw [ht0, Int.add_zero]
    · have ha0 : f a k = 0 := congrFun (hzero a (fun e => hnot (e ▸ hmt))) k
      rw [ha0, Int.zero_add, ih hndt hmt]

theorem permSum_mul_right {m : Nat} (f : Perm m → Poly) (q : Poly) :
    permSum (fun y => polyMul (f y) q) = polyMul (permSum f) q := by
  apply poly_ext; intro k
  rw [permSum_apply]
  suffices h : ∀ (l : List (Perm m)),
      l.foldl (fun acc y => acc + polyMul (f y) q k) 0 =
      polyMul (l.foldl (fun acc y => polyAdd acc (f y)) polyZero) q k from h (allPerms m)
  intro l
  induction l with
  | nil => simp [polyMul_zero_left, polyZero]
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add, polyZero_add]
    rw [foldl_int_add_init, ih]
    -- Need foldl_polyAdd_init!
    have hinit : ∀ (ts : List (Perm m)) (init : Poly),
        ts.foldl (fun acc y => polyAdd acc (f y)) init =
        polyAdd init (ts.foldl (fun acc y => polyAdd acc (f y)) polyZero) := by
      intro ts; induction ts with
      | nil => intro init; rw [List.foldl_nil, List.foldl_nil, polyAdd_zero]
      | cons b tb ihb =>
        intro init; simp only [List.foldl_cons, polyZero_add]
        rw [ihb (polyAdd init (f b)), ihb (f b), polyAdd_assoc]
    rw [hinit t (f a), polyMul_add_left]; rfl

theorem permSum_mul_left {m : Nat} (p : Poly) (f : Perm m → Poly) :
    permSum (fun y => polyMul p (f y)) = polyMul p (permSum f) := by
  apply poly_ext; intro k
  rw [permSum_apply]
  suffices h : ∀ (l : List (Perm m)),
      l.foldl (fun acc y => acc + polyMul p (f y) k) 0 =
      polyMul p (l.foldl (fun acc y => polyAdd acc (f y)) polyZero) k from h (allPerms m)
  intro l
  induction l with
  | nil => simp [polyMul_zero_right, polyZero]
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add, polyZero_add]
    rw [foldl_int_add_init, ih]
    have hinit : ∀ (ts : List (Perm m)) (init : Poly),
        ts.foldl (fun acc y => polyAdd acc (f y)) init =
        polyAdd init (ts.foldl (fun acc y => polyAdd acc (f y)) polyZero) := by
      intro ts; induction ts with
      | nil => intro init; rw [List.foldl_nil, List.foldl_nil, polyAdd_zero]
      | cons b tb ihb =>
        intro init; simp only [List.foldl_cons, polyZero_add]
        rw [ihb (polyAdd init (f b)), ihb (f b), polyAdd_assoc]
    rw [hinit t (f a), polyMul_add_right]; rfl

theorem permSum_comm {m : Nat} (f : Perm m → Perm m → Poly) :
    permSum (fun x => permSum (fun y => f x y)) = permSum (fun y => permSum (fun x => f x y)) := by
  apply poly_ext; intro k
  simp only [permSum_apply]
  suffices h : ∀ (l1 l2 : List (Perm m)),
      l1.foldl (fun acc x => acc + l2.foldl (fun acc2 y => acc2 + f x y k) 0) 0 =
      l2.foldl (fun acc y => acc + l1.foldl (fun acc2 x => acc2 + f x y k) 0) 0 from
    h (allPerms m) (allPerms m)
  intro l1 l2
  induction l1 with
  | nil =>
    simp only [List.foldl_nil]
    symm; exact foldl_int_zero l2 _ (fun _ _ => rfl)
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_int_add_init t (fun x => l2.foldl (fun acc2 y => acc2 + f x y k) 0) (l2.foldl (fun acc2 y => acc2 + f a y k) 0), ih]
    rw [← foldl_int_add_distrib]
    apply foldl_int_eq_of_eq; intro y _
    exact (foldl_int_add_init t (fun x => f x y k) (f a y k)).symm

/-! ### Iwahori–Hecke algebra operators: `mulRight`, `barStepRight`, `mulLeft`, `barStepLeft` -/

abbrev Hecke (m : Nat) := Perm m → Poly

/-- Left multiplication by `T_t` in `H(S_m)`:
    `T_t T_y = T_{ty}` if `ty > y`, and `q T_{ty} + (q - 1) T_y` if `ty < y`. -/
noncomputable def mulLeft {m : Nat} (h : Hecke m) (t : Fin (m - 1)) : Hecke m := fun w =>
  let tw := swapLeft w t
  if (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val then
    fun k => h tw k + polyShift 1 (h w) k - h w k
  else
    polyShift 1 (h tw)

/-- Left multiplication by `q T_t⁻¹ = T_t - (q - 1)` in `H(S_m)`. -/
noncomputable def barStepLeft {m : Nat} (h : Hecke m) (t : Fin (m - 1)) : Hecke m := fun w k =>
  mulLeft h t w k - (polyShift 1 (h w) k - h w k)

theorem barStepRight_eq {m : Nat} (h : Hecke m) (s : Fin (m - 1)) (w : Perm m) :
    barStepRight h s w =
      if (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val then
        h (swapAdj w s)
      else
        fun k => polyShift 1 (h (swapAdj w s)) k - polyShift 1 (h w) k + h w k := by
  apply poly_ext; intro k
  unfold barStepRight mulRight
  by_cases hd : (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val <;>
    simp only [hd, ite_true, ite_false] <;> omega

theorem barStepLeft_eq {m : Nat} (h : Hecke m) (t : Fin (m - 1)) (w : Perm m) :
    barStepLeft h t w =
      if (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val then
        h (swapLeft w t)
      else
        fun k => polyShift 1 (h (swapLeft w t)) k - polyShift 1 (h w) k + h w k := by
  apply poly_ext; intro k
  unfold barStepLeft mulLeft
  by_cases hd : (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val <;>
    simp only [hd, ite_true, ite_false] <;> omega

theorem swapAdj_desc_flip {m : Nat} (w : Perm m) (s : Fin (m - 1)) :
    ((swapAdj w s).f ⟨s.val, by omega⟩).val > ((swapAdj w s).f ⟨s.val + 1, by omega⟩).val ↔
    ¬ ((w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val) := by
  have h1 : (swapAdj w s).f ⟨s.val, by omega⟩ = w.f ⟨s.val + 1, by omega⟩ := by
    show w.f (swapFin _ _ _) = _; rw [swapFin_self]
  have h2 : (swapAdj w s).f ⟨s.val + 1, by omega⟩ = w.f ⟨s.val, by omega⟩ := by
    show w.f (swapFin _ _ _) = _; rw [swapFin_other]
  have hne : (w.f ⟨s.val, by omega⟩).val ≠ (w.f ⟨s.val + 1, by omega⟩).val := by
    intro e; have := congrArg w.inv (Fin.ext e); rw [w.left_inv, w.left_inv] at this
    have := congrArg Fin.val this; dsimp at this; omega
  rw [h1, h2]; omega

theorem swapLeft_desc_flip {m : Nat} (w : Perm m) (t : Fin (m - 1)) :
    ((swapLeft w t).inv ⟨t.val, by omega⟩).val > ((swapLeft w t).inv ⟨t.val + 1, by omega⟩).val ↔
    ¬ ((w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val) :=
  swapAdj_desc_flip w.symm t

theorem mulRight_barStepRight {m : Nat} (h : Hecke m) (s : Fin (m - 1)) :
    mulRight (barStepRight h s) s = fun w => polyShift 1 (h w) := by
  funext w; apply poly_ext; intro k
  unfold mulRight
  by_cases hd : (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val
  · simp only [hd, ite_true]
    rw [barStepRight_eq h s (swapAdj w s), barStepRight_eq h s w]
    have hnd : ¬ (((swapAdj w s).f ⟨s.val, by omega⟩).val > ((swapAdj w s).f ⟨s.val + 1, by omega⟩).val) :=
      not_of_iff_not (swapAdj_desc_flip w s) hd
    simp only [hnd, hd, ite_false, ite_true, swapAdj_invol]
    omega
  · simp only [hd, ite_false]
    rw [barStepRight_eq h s (swapAdj w s)]
    have hd' : ((swapAdj w s).f ⟨s.val, by omega⟩).val > ((swapAdj w s).f ⟨s.val + 1, by omega⟩).val :=
      (swapAdj_desc_flip w s).mpr hd
    simp only [hd', ite_true, swapAdj_invol]

theorem mulLeft_barStepLeft {m : Nat} (h : Hecke m) (t : Fin (m - 1)) :
    mulLeft (barStepLeft h t) t = fun w => polyShift 1 (h w) := by
  funext w; apply poly_ext; intro k
  unfold mulLeft
  by_cases hd : (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val
  · simp only [hd, ite_true]
    rw [barStepLeft_eq h t (swapLeft w t), barStepLeft_eq h t w]
    have hnd : ¬ (((swapLeft w t).inv ⟨t.val, by omega⟩).val > ((swapLeft w t).inv ⟨t.val + 1, by omega⟩).val) :=
      not_of_iff_not (swapLeft_desc_flip w t) hd
    simp only [hnd, hd, ite_false, ite_true, swapLeft_invol]
    omega
  · simp only [hd, ite_false]
    rw [barStepLeft_eq h t (swapLeft w t)]
    have hd' : ((swapLeft w t).inv ⟨t.val, by omega⟩).val > ((swapLeft w t).inv ⟨t.val + 1, by omega⟩).val :=
      (swapLeft_desc_flip w t).mpr hd
    simp only [hd', ite_true, swapLeft_invol]

theorem barStepRight_distant_comm {m : Nat} (h : Hecke m) (s t : Fin (m - 1))
    (hdist : s.val + 2 ≤ t.val ∨ t.val + 2 ≤ s.val) :
    barStepRight (barStepRight h s) t = barStepRight (barStepRight h t) s := by
  have hsw : ∀ w : Perm m, swapAdj (swapAdj w s) t = swapAdj (swapAdj w t) s := by
    intro w; apply Perm.ext; intro i
    let s0 : Fin m := ⟨s.val, by omega⟩; let s1 : Fin m := ⟨s.val + 1, by omega⟩
    let t0 : Fin m := ⟨t.val, by omega⟩; let t1 : Fin m := ⟨t.val + 1, by omega⟩
    have hne1 : s0 ≠ t0 := fun e => by have := congrArg Fin.val e; dsimp [s0, t0] at this; omega
    have hne2 : s0 ≠ t1 := fun e => by have := congrArg Fin.val e; dsimp [s0, t1] at this; omega
    have hne3 : s1 ≠ t0 := fun e => by have := congrArg Fin.val e; dsimp [s1, t0] at this; omega
    have hne4 : s1 ≠ t1 := fun e => by have := congrArg Fin.val e; dsimp [s1, t1] at this; omega
    show w.f (swapFin s0 s1 (swapFin t0 t1 i)) = w.f (swapFin t0 t1 (swapFin s0 s1 i))
    congr 1
    by_cases hs0 : i = s0
    · rw [hs0, swapFin_ne hne1 hne2, swapFin_self, swapFin_ne hne3 hne4]
    · by_cases hs1 : i = s1
      · rw [hs1, swapFin_ne hne3 hne4, swapFin_other, swapFin_ne hne1 hne2]
      · rw [swapFin_ne hs0 hs1]
        by_cases ht0 : i = t0
        · rw [ht0, swapFin_self, swapFin_ne (Ne.symm hne2) (Ne.symm hne4)]
        · by_cases ht1 : i = t1
          · rw [ht1, swapFin_other, swapFin_ne (Ne.symm hne1) (Ne.symm hne3)]
          · rw [swapFin_ne ht0 ht1, swapFin_ne hs0 hs1]
  have hds : ∀ w : Perm m,
      ((swapAdj w t).f ⟨s.val, by omega⟩).val > ((swapAdj w t).f ⟨s.val + 1, by omega⟩).val ↔
      (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val := by
    intro w
    have hf0 : (swapAdj w t).f ⟨s.val, by omega⟩ = w.f ⟨s.val, by omega⟩ := by
      show w.f (swapFin _ _ _) = _; rw [swapFin_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
    have hf1 : (swapAdj w t).f ⟨s.val + 1, by omega⟩ = w.f ⟨s.val + 1, by omega⟩ := by
      show w.f (swapFin _ _ _) = _; rw [swapFin_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
    rw [hf0, hf1]
  have hdt : ∀ w : Perm m,
      ((swapAdj w s).f ⟨t.val, by omega⟩).val > ((swapAdj w s).f ⟨t.val + 1, by omega⟩).val ↔
      (w.f ⟨t.val, by omega⟩).val > (w.f ⟨t.val + 1, by omega⟩).val := by
    intro w
    have hf0 : (swapAdj w s).f ⟨t.val, by omega⟩ = w.f ⟨t.val, by omega⟩ := by
      show w.f (swapFin _ _ _) = _; rw [swapFin_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
    have hf1 : (swapAdj w s).f ⟨t.val + 1, by omega⟩ = w.f ⟨t.val + 1, by omega⟩ := by
      show w.f (swapFin _ _ _) = _; rw [swapFin_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
    rw [hf0, hf1]
  funext w; apply poly_ext; intro k
  simp only [barStepRight_eq]
  by_cases hs : (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val <;>
    by_cases ht : (w.f ⟨t.val, by omega⟩).val > (w.f ⟨t.val + 1, by omega⟩).val
  · have hs' := (hds w).mpr hs; have ht' := (hdt w).mpr ht
    simp only [hs, ht, hs', ht', ite_true, hsw w]
  · have hs' := (hds w).mpr hs; have ht' := (iff_not (hdt w)).mpr ht
    simp only [hs, ht, hs', ht', ite_true, ite_false, hsw w, polyShift]
  · have hs' := (iff_not (hds w)).mpr hs; have ht' := (hdt w).mpr ht
    simp only [hs, ht, hs', ht', ite_true, ite_false, hsw w, polyShift]
  · have hs' := (iff_not (hds w)).mpr hs; have ht' := (iff_not (hdt w)).mpr ht
    simp only [hs, ht, hs', ht', ite_false, hsw w, polyShift]
    by_cases hk0 : k < 1
    · simp [hk0]
    · by_cases hk1 : k - 1 < 1 <;> (simp [hk0, hk1]; try omega)

private theorem barStepRight_braid_poly (p0 p1 p2 p3 p4 p5 : Poly) (k : Nat) :
    polyShift 1 (fun k => polyShift 1 (fun k => polyShift 1 p5 k - polyShift 1 p3 k + p3 k) k - polyShift 1 p0 k + p0 k) k -
      polyShift 1 (fun k => polyShift 1 (fun k => polyShift 1 p4 k - polyShift 1 p2 k + p2 k) k - polyShift 1 (fun k => polyShift 1 p1 k - polyShift 1 p0 k + p0 k) k + (polyShift 1 p1 k - polyShift 1 p0 k + p0 k)) k +
      (polyShift 1 (fun k => polyShift 1 p4 k - polyShift 1 p2 k + p2 k) k - polyShift 1 (fun k => polyShift 1 p1 k - polyShift 1 p0 k + p0 k) k + (polyShift 1 p1 k - polyShift 1 p0 k + p0 k)) =
    polyShift 1 (fun k => polyShift 1 (fun k => polyShift 1 p5 k - polyShift 1 p4 k + p4 k) k - polyShift 1 p0 k + p0 k) k -
      polyShift 1 (fun k => polyShift 1 (fun k => polyShift 1 p3 k - polyShift 1 p1 k + p1 k) k - polyShift 1 (fun k => polyShift 1 p2 k - polyShift 1 p0 k + p0 k) k + (polyShift 1 p2 k - polyShift 1 p0 k + p0 k)) k +
      (polyShift 1 (fun k => polyShift 1 p3 k - polyShift 1 p1 k + p1 k) k - polyShift 1 (fun k => polyShift 1 p2 k - polyShift 1 p0 k + p0 k) k + (polyShift 1 p2 k - polyShift 1 p0 k + p0 k)) := by
  match k with
  | 0 => simp [polyShift]
  | 1 => simp [polyShift]; omega
  | 2 => simp [polyShift]; omega
  | k + 3 => simp [polyShift]; omega

private theorem barStepRight_braid_eval {m : Nat} (h : Hecke m) (s t : Fin (m - 1))
    (w ws wt wst wts wsts : Perm m)
    (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hws : swapAdj w s = ws) (hwt : swapAdj w t = wt)
    (hws_t : swapAdj ws t = wst) (hwt_s : swapAdj wt s = wts)
    (hwst_s : swapAdj wst s = wsts) (hwts_t : swapAdj wts t = wsts)
    (hws_s : swapAdj ws s = w) (hwt_t : swapAdj wt t = w)
    (ds_w : (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val ↔ a > b)
    (dt_w : (w.f ⟨t.val, by omega⟩).val > (w.f ⟨t.val + 1, by omega⟩).val ↔ b > c)
    (ds_ws : (ws.f ⟨s.val, by omega⟩).val > (ws.f ⟨s.val + 1, by omega⟩).val ↔ b > a)
    (dt_ws : (ws.f ⟨t.val, by omega⟩).val > (ws.f ⟨t.val + 1, by omega⟩).val ↔ a > c)
    (ds_wt : (wt.f ⟨s.val, by omega⟩).val > (wt.f ⟨s.val + 1, by omega⟩).val ↔ a > c)
    (dt_wt : (wt.f ⟨t.val, by omega⟩).val > (wt.f ⟨t.val + 1, by omega⟩).val ↔ c > b)
    (ds_wst : (wst.f ⟨s.val, by omega⟩).val > (wst.f ⟨s.val + 1, by omega⟩).val ↔ b > c)
    (dt_wts : (wts.f ⟨t.val, by omega⟩).val > (wts.f ⟨t.val + 1, by omega⟩).val ↔ a > b) :
    barStepRight (barStepRight (barStepRight h s) t) s w =
    barStepRight (barStepRight (barStepRight h t) s) t w := by
  have bR_pos : ∀ (f : Hecke m) (r : Fin (m - 1)) (x : Perm m),
      (x.f ⟨r.val, by omega⟩).val > (x.f ⟨r.val + 1, by omega⟩).val →
      barStepRight f r x = f (swapAdj x r) := fun f r x hd => by
    rw [barStepRight_eq]; simp only [hd, ite_true]
  have bR_neg : ∀ (f : Hecke m) (r : Fin (m - 1)) (x : Perm m),
      ¬ ((x.f ⟨r.val, by omega⟩).val > (x.f ⟨r.val + 1, by omega⟩).val) →
      barStepRight f r x = fun k => polyShift 1 (f (swapAdj x r)) k - polyShift 1 (f x) k + f x k := fun f r x hnd => by
    rw [barStepRight_eq]; simp only [hnd, ite_false]
  apply poly_ext; intro k
  by_cases h1 : a > b <;> by_cases h2 : b > c <;> by_cases h3 : a > c
  · rw [bR_pos _ s w (ds_w.mpr h1), hws, bR_pos _ t ws (dt_ws.mpr h3), hws_t, bR_pos _ s wst (ds_wst.mpr h2), hwst_s,
        bR_pos _ t w (dt_w.mpr h2), hwt, bR_pos _ s wt (ds_wt.mpr h3), hwt_s, bR_pos _ t wts (dt_wts.mpr h1), hwts_t]
  · omega
  · rw [bR_pos _ s w (ds_w.mpr h1), hws, bR_pos _ t ws (dt_ws.mpr h3), hws_t, bR_neg _ s wst (fun q => h2 (ds_wst.mp q)), hwst_s,
        bR_neg _ t w (fun q => h2 (dt_w.mp q)), hwt]
    dsimp only
    rw [bR_pos _ s wt (ds_wt.mpr h3), hwt_s, bR_pos _ t wts (dt_wts.mpr h1), hwts_t,
        bR_pos _ s w (ds_w.mpr h1), hws, bR_pos _ t ws (dt_ws.mpr h3), hws_t]
  · rw [bR_pos _ s w (ds_w.mpr h1), hws, bR_neg _ t ws (fun q => h3 (dt_ws.mp q)), hws_t]
    dsimp only
    rw [bR_neg _ s wst (fun q => h2 (ds_wst.mp q)), hwst_s, bR_neg _ s ws (fun q => by have := ds_ws.mp q; omega), hws_s,
        bR_neg _ t w (fun q => h2 (dt_w.mp q)), hwt]
    dsimp only
    rw [bR_neg _ s wt (fun q => h3 (ds_wt.mp q)), hwt_s, bR_pos _ s w (ds_w.mpr h1), hws]
    rw [bR_pos _ t wts (dt_wts.mpr h1), hwts_t, bR_pos _ t wt (dt_wt.mpr (by omega)), hwt_t, bR_neg _ t ws (fun q => h3 (dt_ws.mp q)), hws_t]
    generalize h w = p0; generalize h ws = p1; generalize h wt = p2; generalize h wst = p3; generalize h wts = p4; generalize h wsts = p5
    match k with
    | 0 => simp [polyShift]
    | 1 => simp [polyShift]; omega
    | k + 2 => simp [polyShift]; omega
  · rw [bR_neg _ s w (fun q => h1 (ds_w.mp q)), hws]
    dsimp only
    rw [bR_pos _ t ws (dt_ws.mpr h3), hws_t, bR_pos _ t w (dt_w.mpr h2), hwt,
        bR_pos _ s wst (ds_wst.mpr h2), hwst_s, bR_pos _ s wt (ds_wt.mpr h3), hwt_s,
        bR_pos _ t w (dt_w.mpr h2), hwt, bR_pos _ s wt (ds_wt.mpr h3), hwt_s, bR_neg _ t wts (fun q => h1 (dt_wts.mp q)), hwts_t]
  · rw [bR_neg _ s w (fun q => h1 (ds_w.mp q)), hws]
    dsimp only
    rw [bR_neg _ t ws (fun q => h3 (dt_ws.mp q)), hws_t, bR_pos _ t w (dt_w.mpr h2), hwt]
    rw [bR_pos _ s wst (ds_wst.mpr h2), hwst_s, bR_pos _ s ws (ds_ws.mpr (by omega)), hws_s, bR_neg _ s wt (fun q => h3 (ds_wt.mp q)), hwt_s,
        bR_pos _ t w (dt_w.mpr h2), hwt, bR_neg _ s wt (fun q => h3 (ds_wt.mp q)), hwt_s]
    rw [bR_neg _ t wts (fun q => h1 (dt_wts.mp q)), hwts_t, bR_neg _ t wt (fun q => by have := dt_wt.mp q; omega), hwt_t]
    generalize h w = p0; generalize h ws = p1; generalize h wt = p2; generalize h wst = p3; generalize h wts = p4; generalize h wsts = p5
    match k with
    | 0 => simp [polyShift]
    | 1 => simp [polyShift]; omega
    | k + 2 => simp [polyShift]; omega
  · omega
  · rw [bR_neg _ s w (fun q => h1 (ds_w.mp q)), hws]
    dsimp only
    rw [bR_neg _ t ws (fun q => h3 (dt_ws.mp q)), hws_t, bR_neg _ t w (fun q => h2 (dt_w.mp q)), hwt]
    dsimp only
    rw [bR_neg _ s wst (fun q => h2 (ds_wst.mp q)), hwst_s, bR_pos _ s ws (ds_ws.mpr (by omega)), hws_s,
        bR_neg _ s wt (fun q => h3 (ds_wt.mp q)), hwt_s, bR_neg _ s w (fun q => h1 (ds_w.mp q)), hws,
        bR_neg _ t w (fun q => h2 (dt_w.mp q)), hwt]
    dsimp only
    rw [bR_neg _ s wt (fun q => h3 (ds_wt.mp q)), hwt_s, bR_neg _ s w (fun q => h1 (ds_w.mp q)), hws]
    rw [bR_neg _ t wts (fun q => h1 (dt_wts.mp q)), hwts_t, bR_pos _ t wt (dt_wt.mpr (by omega)), hwt_t,
        bR_neg _ t ws (fun q => h3 (dt_ws.mp q)), hws_t, bR_neg _ t w (fun q => h2 (dt_w.mp q)), hwt]
    exact barStepRight_braid_poly (h w) (h ws) (h wt) (h wst) (h wts) (h wsts) k

theorem barStepRight_braid {m : Nat} (h : Hecke m) (s t : Fin (m - 1))
    (hadj : s.val + 1 = t.val) :
    barStepRight (barStepRight (barStepRight h s) t) s =
    barStepRight (barStepRight (barStepRight h t) s) t := by
  let i0 : Fin m := ⟨s.val, by omega⟩
  let i1 : Fin m := ⟨s.val + 1, by omega⟩
  let i2 : Fin m := ⟨s.val + 2, by omega⟩
  have ht0 : (⟨t.val, by omega⟩ : Fin m) = i1 := Fin.ext hadj.symm
  have ht1 : (⟨t.val + 1, by omega⟩ : Fin m) = i2 := Fin.ext (by dsimp [i2]; omega)
  have hne01 : i0 ≠ i1 := fun e => by have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
  have hne02 : i0 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i0, i2] at this; omega
  have hne12 : i1 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i1, i2] at this; omega
  funext w
  let ws := swapAdj w s
  let wt := swapAdj w t
  let wst := swapAdj ws t
  let wts := swapAdj wt s
  let wsts := swapAdj wst s
  let wtst := swapAdj wts t
  have hbraid_perm : wsts = wtst := by
    apply Perm.ext; intro i
    show w.f (swapFin i0 i1 (swapFin ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩ (swapFin i0 i1 i))) =
         w.f (swapFin ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩ (swapFin i0 i1 (swapFin ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩ i)))
    rw [ht0, ht1]; congr 1
    by_cases h0 : i = i0
    · rw [h0, swapFin_self, swapFin_self, swapFin_ne hne02.symm hne12.symm,
          swapFin_ne hne01 hne02, swapFin_self, swapFin_self]
    · by_cases h1 : i = i1
      · rw [h1, swapFin_other, swapFin_ne hne01 hne02, swapFin_self,
            swapFin_self, swapFin_ne hne02.symm hne12.symm, swapFin_other]
      · by_cases h2 : i = i2
        · simp only [h2, swapFin_ne hne02.symm hne12.symm, swapFin_other, swapFin_ne hne01 hne02]
        · simp only [swapFin_ne h0 h1, swapFin_ne h1 h2]
  let a := (w.f i0).val; let b := (w.f i1).val; let c := (w.f i2).val
  have hab : a ≠ b := fun e => hne01 (by have := congrArg w.inv (Fin.ext e); rwa [w.left_inv, w.left_inv] at this)
  have hac : a ≠ c := fun e => hne02 (by have := congrArg w.inv (Fin.ext e); rwa [w.left_inv, w.left_inv] at this)
  have hbc : b ≠ c := fun e => hne12 (by have := congrArg w.inv (Fin.ext e); rwa [w.left_inv, w.left_inv] at this)
  have hf_ws0 : (ws.f i0).val = b := by show (w.f (swapFin i0 i1 i0)).val = b; rw [swapFin_self]
  have hf_ws1 : (ws.f i1).val = a := by show (w.f (swapFin i0 i1 i1)).val = a; rw [swapFin_other]
  have hf_ws2 : (ws.f i2).val = c := by show (w.f (swapFin i0 i1 i2)).val = c; rw [swapFin_ne hne02.symm hne12.symm]
  have hf_wt0 : (wt.f i0).val = a := by show (w.f (swapFin _ _ i0)).val = a; rw [ht0, ht1, swapFin_ne hne01 hne02]
  have hf_wt1 : (wt.f i1).val = c := by show (w.f (swapFin _ _ i1)).val = c; rw [ht0, ht1, swapFin_self]
  have hf_wt2 : (wt.f i2).val = b := by show (w.f (swapFin _ _ i2)).val = b; rw [ht0, ht1, swapFin_other]
  have hf_wst0 : (wst.f i0).val = b := by show (ws.f (swapFin _ _ i0)).val = b; rw [ht0, ht1, swapFin_ne hne01 hne02, hf_ws0]
  have hf_wst1 : (wst.f i1).val = c := by show (ws.f (swapFin _ _ i1)).val = c; rw [ht0, ht1, swapFin_self, hf_ws2]
  have hf_wts1 : (wts.f i1).val = a := by show (wt.f (swapFin i0 i1 i1)).val = a; rw [swapFin_other, hf_wt0]
  have hf_wts2 : (wts.f i2).val = b := by show (wt.f (swapFin i0 i1 i2)).val = b; rw [swapFin_ne hne02.symm hne12.symm, hf_wt2]
  exact barStepRight_braid_eval h s t w ws wt wst wts wsts a b c hab hac hbc
    rfl rfl rfl rfl rfl hbraid_perm.symm (swapAdj_invol w s) (swapAdj_invol w t)
    Iff.rfl (by rw [ht0, ht1])
    (by rw [show (⟨s.val, _⟩ : Fin m) = i0 from rfl, show (⟨s.val+1, _⟩ : Fin m) = i1 from rfl, hf_ws0, hf_ws1])
    (by rw [ht0, ht1, hf_ws1, hf_ws2])
    (by rw [show (⟨s.val, _⟩ : Fin m) = i0 from rfl, show (⟨s.val+1, _⟩ : Fin m) = i1 from rfl, hf_wt0, hf_wt1])
    (by rw [ht0, ht1, hf_wt1, hf_wt2])
    (by rw [show (⟨s.val, _⟩ : Fin m) = i0 from rfl, show (⟨s.val+1, _⟩ : Fin m) = i1 from rfl, hf_wst0, hf_wst1])
    (by rw [ht0, ht1, hf_wts1, hf_wts2])

theorem barStepLeft_barStepRight_comm {m : Nat} (h : Hecke m) (t s : Fin (m - 1)) :
    barStepLeft (barStepRight h s) t = barStepRight (barStepLeft h t) s := by
  let s0 : Fin m := ⟨s.val, by omega⟩; let s1 : Fin m := ⟨s.val + 1, by omega⟩
  let t0 : Fin m := ⟨t.val, by omega⟩; let t1 : Fin m := ⟨t.val + 1, by omega⟩
  funext w; apply poly_ext; intro k
  rw [barStepLeft_eq, barStepRight_eq]
  -- Case 1: {w(s0), w(s1)} = {t0, t1}, i.e. swapLeft w t = swapAdj w s!
  -- Case 2: otherwise, swapping positions s0, s1 does not change whether t0 is right of t1, and vice versa!
  by_cases hsame : (w.f s0 = t0 ∧ w.f s1 = t1) ∨ (w.f s0 = t1 ∧ w.f s1 = t0)
  · rcases hsame with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · -- w(s0) = t0 < t1 = w(s1), so w⁻¹(t0) = s0 < s1 = w⁻¹(t1): BOTH ascending!
      have hi0 : w.inv t0 = s0 := by rw [← h0, w.left_inv]
      have hi1 : w.inv t1 = s1 := by rw [← h1, w.left_inv]
      have hsw : swapLeft w t = swapAdj w s := by
        apply Perm.ext; intro i
        show swapFin t0 t1 (w.f i) = w.f (swapFin s0 s1 i)
        by_cases ha : i = s0
        · rw [ha, h0, swapFin_self, swapFin_self, h1]
        · by_cases hb : i = s1
          · rw [hb, h1, swapFin_other, swapFin_other, h0]
          · rw [swapFin_ne ha hb]
            have hnt0 : w.f i ≠ t0 := fun e => ha (by rw [← hi0, ← e, w.left_inv])
            have hnt1 : w.f i ≠ t1 := fun e => hb (by rw [← hi1, ← e, w.left_inv])
            rw [swapFin_ne hnt0 hnt1]
      have hnd_r : ¬ ((w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val) := by
        change ¬ ((w.f s0).val > (w.f s1).val); rw [h0, h1]; dsimp [t0, t1]; omega
      have hnd_l : ¬ ((w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val) := by
        change ¬ ((w.inv t0).val > (w.inv t1).val); rw [hi0, hi1]; dsimp [s0, s1]; omega
      have hd_r' : ((swapAdj w s).f ⟨s.val, by omega⟩).val > ((swapAdj w s).f ⟨s.val + 1, by omega⟩).val :=
        (swapAdj_desc_flip w s).mpr hnd_r
      have hd_l' : ((swapAdj w s).inv ⟨t.val, by omega⟩).val > ((swapAdj w s).inv ⟨t.val + 1, by omega⟩).val := by
        rw [← hsw]; exact (swapLeft_desc_flip w t).mpr hnd_l
      have hsw2 : swapLeft (swapAdj w s) t = w := by rw [← hsw, swapLeft_invol]
      simp only [hnd_r, hnd_l, ite_false, barStepRight_eq, barStepLeft_eq, hsw, hd_r', hd_l', ite_true, swapAdj_invol, hsw2]
    · -- w(s0) = t1 > t0 = w(s1), so w⁻¹(t0) = s1 > s0 = w⁻¹(t1): BOTH descending!
      have hi0 : w.inv t0 = s1 := by rw [← h1, w.left_inv]
      have hi1 : w.inv t1 = s0 := by rw [← h0, w.left_inv]
      have hsw : swapLeft w t = swapAdj w s := by
        apply Perm.ext; intro i
        show swapFin t0 t1 (w.f i) = w.f (swapFin s0 s1 i)
        by_cases ha : i = s0
        · rw [ha, h0, swapFin_other, swapFin_self, h1]
        · by_cases hb : i = s1
          · rw [hb, h1, swapFin_self, swapFin_other, h0]
          · rw [swapFin_ne ha hb]
            have hnt0 : w.f i ≠ t0 := fun e => hb (by rw [← hi0, ← e, w.left_inv])
            have hnt1 : w.f i ≠ t1 := fun e => ha (by rw [← hi1, ← e, w.left_inv])
            rw [swapFin_ne hnt0 hnt1]
      have hd_r : (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val := by
        change (w.f s0).val > (w.f s1).val; rw [h0, h1]; dsimp [t0, t1]; omega
      have hd_l : (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val := by
        change (w.inv t0).val > (w.inv t1).val; rw [hi0, hi1]; dsimp [s0, s1]; omega
      have hnd_r' : ¬ (((swapAdj w s).f ⟨s.val, by omega⟩).val > ((swapAdj w s).f ⟨s.val + 1, by omega⟩).val) :=
        not_of_iff_not (swapAdj_desc_flip w s) hd_r
      have hnd_l' : ¬ (((swapAdj w s).inv ⟨t.val, by omega⟩).val > ((swapAdj w s).inv ⟨t.val + 1, by omega⟩).val) := by
        rw [← hsw]; exact not_of_iff_not (swapLeft_desc_flip w t) hd_l
      have hsw2 : swapLeft (swapAdj w s) t = w := by rw [← hsw, swapLeft_invol]
      simp only [hd_r, hd_l, ite_true, barStepRight_eq, barStepLeft_eq, hsw, hnd_r', hnd_l', ite_false, swapAdj_invol, hsw2]
  · -- Disjoint descent conditions!
    have hdr : ((swapLeft w t).f s0).val > ((swapLeft w t).f s1).val ↔ (w.f s0).val > (w.f s1).val := by
      show (swapFin t0 t1 (w.f s0)).val > (swapFin t0 t1 (w.f s1)).val ↔ (w.f s0).val > (w.f s1).val
      have hne : w.f s0 ≠ w.f s1 := fun e => by
        have := congrArg w.inv e; rw [w.left_inv, w.left_inv] at this
        have := congrArg Fin.val this; dsimp [s0, s1] at this; omega
      by_cases ha0 : w.f s0 = t0 <;> by_cases hb1 : w.f s1 = t1
      · exact False.elim (hsame (Or.inl ⟨ha0, hb1⟩))
      · rw [ha0, swapFin_self]
        have hb0 : w.f s1 ≠ t0 := fun e => hne (ha0.trans e.symm)
        rw [swapFin_ne hb0 hb1]
        have hb0' : (w.f s1).val ≠ t0.val := fun e => hb0 (Fin.ext e)
        have hb1' : (w.f s1).val ≠ t1.val := fun e => hb1 (Fin.ext e)
        dsimp only [t0, t1] at hb0' hb1' ⊢; omega
      · rw [hb1, swapFin_other]
        have ha1 : w.f s0 ≠ t1 := fun e => hne (e.trans hb1.symm)
        rw [swapFin_ne ha0 ha1]
        have ha0' : (w.f s0).val ≠ t0.val := fun e => ha0 (Fin.ext e)
        have ha1' : (w.f s0).val ≠ t1.val := fun e => ha1 (Fin.ext e)
        dsimp only [t0, t1] at ha0' ha1' ⊢; omega
      · by_cases ha1 : w.f s0 = t1 <;> by_cases hb0 : w.f s1 = t0
        · exact False.elim (hsame (Or.inr ⟨ha1, hb0⟩))
        · rw [ha1, swapFin_other, swapFin_ne hb0 hb1]
          have hb0' : (w.f s1).val ≠ t0.val := fun e => hb0 (Fin.ext e)
          have hb1' : (w.f s1).val ≠ t1.val := fun e => hb1 (Fin.ext e)
          dsimp only [t0, t1] at hb0' hb1' ⊢; omega
        · rw [hb0, swapFin_ne ha0 ha1, swapFin_self]
          have ha0' : (w.f s0).val ≠ t0.val := fun e => ha0 (Fin.ext e)
          have ha1' : (w.f s0).val ≠ t1.val := fun e => ha1 (Fin.ext e)
          dsimp only [t0, t1] at ha0' ha1' ⊢; omega
        · rw [swapFin_ne ha0 ha1, swapFin_ne hb0 hb1]
    have hdl : ((swapAdj w s).inv t0).val > ((swapAdj w s).inv t1).val ↔ (w.inv t0).val > (w.inv t1).val := by
      show (swapFin s0 s1 (w.inv t0)).val > (swapFin s0 s1 (w.inv t1)).val ↔ (w.inv t0).val > (w.inv t1).val
      have hne : w.inv t0 ≠ w.inv t1 := fun e => by
        have := congrArg w.f e; rw [w.right_inv, w.right_inv] at this
        have := congrArg Fin.val this; dsimp [t0, t1] at this; omega
      have hnot_inv : ¬ ((w.inv t0 = s0 ∧ w.inv t1 = s1) ∨ (w.inv t0 = s1 ∧ w.inv t1 = s0)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hsame (Or.inl ⟨by rw [← h1, w.right_inv], by rw [← h2, w.right_inv]⟩)
        · exact hsame (Or.inr ⟨by rw [← h2, w.right_inv], by rw [← h1, w.right_inv]⟩)
      by_cases ha0 : w.inv t0 = s0 <;> by_cases hb1 : w.inv t1 = s1
      · exact False.elim (hnot_inv (Or.inl ⟨ha0, hb1⟩))
      · rw [ha0, swapFin_self]
        have hb0 : w.inv t1 ≠ s0 := fun e => hne (ha0.trans e.symm)
        rw [swapFin_ne hb0 hb1]
        have hb0' : (w.inv t1).val ≠ s0.val := fun e => hb0 (Fin.ext e)
        have hb1' : (w.inv t1).val ≠ s1.val := fun e => hb1 (Fin.ext e)
        dsimp only [s0, s1] at hb0' hb1' ⊢; omega
      · rw [hb1, swapFin_other]
        have ha1 : w.inv t0 ≠ s1 := fun e => hne (e.trans hb1.symm)
        rw [swapFin_ne ha0 ha1]
        have ha0' : (w.inv t0).val ≠ s0.val := fun e => ha0 (Fin.ext e)
        have ha1' : (w.inv t0).val ≠ s1.val := fun e => ha1 (Fin.ext e)
        dsimp only [s0, s1] at ha0' ha1' ⊢; omega
      · by_cases ha1 : w.inv t0 = s1 <;> by_cases hb0 : w.inv t1 = s0
        · exact False.elim (hnot_inv (Or.inr ⟨ha1, hb0⟩))
        · rw [ha1, swapFin_other, swapFin_ne hb0 hb1]
          have hb0' : (w.inv t1).val ≠ s0.val := fun e => hb0 (Fin.ext e)
          have hb1' : (w.inv t1).val ≠ s1.val := fun e => hb1 (Fin.ext e)
          dsimp only [s0, s1] at hb0' hb1' ⊢; omega
        · rw [hb0, swapFin_ne ha0 ha1, swapFin_self]
          have ha0' : (w.inv t0).val ≠ s0.val := fun e => ha0 (Fin.ext e)
          have ha1' : (w.inv t0).val ≠ s1.val := fun e => ha1 (Fin.ext e)
          dsimp only [s0, s1] at ha0' ha1' ⊢; omega
        · rw [swapFin_ne ha0 ha1, swapFin_ne hb0 hb1]
    have hdr' : ((swapLeft w t).f ⟨s.val, by omega⟩).val > ((swapLeft w t).f ⟨s.val + 1, by omega⟩).val ↔
        (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val := hdr
    have hdl' : ((swapAdj w s).inv ⟨t.val, by omega⟩).val > ((swapAdj w s).inv ⟨t.val + 1, by omega⟩).val ↔
        (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val := hdl
    by_cases hs : (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val <;>
      by_cases ht : (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val
    · simp only [hs, ht, ite_true, barStepRight_eq, barStepLeft_eq, hdr'.mpr hs, hdl'.mpr ht, swapLeft_swapAdj_comm]
    · simp only [hs, ht, ite_true, ite_false, barStepRight_eq, barStepLeft_eq, hdr'.mpr hs, (iff_not hdl').mpr ht, swapLeft_swapAdj_comm, polyShift]
    · simp only [hs, ht, ite_true, ite_false, barStepRight_eq, barStepLeft_eq, (iff_not hdr').mpr hs, hdl'.mpr ht, swapLeft_swapAdj_comm, polyShift]
    · simp only [hs, ht, ite_false, barStepRight_eq, barStepLeft_eq, (iff_not hdr').mpr hs, (iff_not hdl').mpr ht, swapLeft_swapAdj_comm, polyShift]
      by_cases hk0 : k < 1
      · simp [hk0]
      · by_cases hk1 : k - 1 < 1 <;> (simp [hk0, hk1]; try omega)

/-! ### Reduced-word independence and support of `qBarT` -/

theorem qBarTAux_eq_qBarT {m : Nat} (fuel : Nat) (y : Perm m) (hf : invLen y ≤ fuel) :
    qBarTAux fuel y = qBarT y := by
  unfold qBarT
  suffices h : ∀ (f1 f2 : Nat) (y : Perm m), invLen y ≤ f1 → invLen y ≤ f2 →
      qBarTAux f1 y = qBarTAux f2 y from h fuel (invLen y) y hf (Nat.le_refl _)
  intro f1
  induction f1 with
  | zero =>
    intro f2 y h1 _
    have hy0 : invLen y = 0 := Nat.eq_zero_of_le_zero h1
    have hyid : y = Perm.id m := (invLen_eq_zero_iff y).mp hy0
    have hfd : firstDescent y = none := (firstDescent_none_iff y).mpr hyid
    cases f2 with
    | zero => rfl
    | succ f2 => simp [qBarTAux, qBarTAux, hfd]
  | succ f1 ih =>
    intro f2 y h1 h2
    cases f2 with
    | zero =>
      have hy0 : invLen y = 0 := Nat.eq_zero_of_le_zero h2
      have hyid : y = Perm.id m := (invLen_eq_zero_iff y).mp hy0
      have hfd : firstDescent y = none := (firstDescent_none_iff y).mpr hyid
      simp [qBarTAux, qBarTAux, hfd]
    | succ f2 =>
      simp only [qBarTAux]
      cases hfd : firstDescent y with
      | none => rfl
      | some s =>
        dsimp only
        have hgt := firstDescent_some_spec hfd
        have hlt := invLen_swapAdj_lt y s hgt
        rw [ih f2 (swapAdj y s) (by omega) (by omega)]

theorem qBarT_firstDescent {m : Nat} (y : Perm m) {s : Fin (m - 1)}
    (hfd : firstDescent y = some s) :
    qBarT y = barStepRight (qBarT (swapAdj y s)) s := by
  have hgt := firstDescent_some_spec hfd
  have hlt := invLen_swapAdj_lt y s hgt
  unfold qBarT
  rw [← hlt]
  simp only [qBarTAux, hfd]

/-- Right-descent reduced-word independence of `qBarT`: holds for EVERY right descent `s` of `y`. -/
theorem qBarT_right_descent {m : Nat} (y : Perm m) (s : Fin (m - 1))
    (hs : (y.f ⟨s.val + 1, by omega⟩).val < (y.f ⟨s.val, by omega⟩).val) :
    qBarT y = barStepRight (qBarT (swapAdj y s)) s := by
  suffices h : ∀ d (y : Perm m), invLen y = d → ∀ s : Fin (m - 1),
      (y.f ⟨s.val + 1, by omega⟩).val < (y.f ⟨s.val, by omega⟩).val →
      qBarT y = barStepRight (qBarT (swapAdj y s)) s from
    h (invLen y) y rfl s hs
  intro d
  -- Strong induction on `d`
  have hstrong : ∀ N (d : Nat), d ≤ N → ∀ (y : Perm m), invLen y = d → ∀ s : Fin (m - 1),
      (y.f ⟨s.val + 1, by omega⟩).val < (y.f ⟨s.val, by omega⟩).val →
      qBarT y = barStepRight (qBarT (swapAdj y s)) s := by
    intro N
    induction N with
    | zero =>
      intro d hd y hy s hs
      have := invLen_swapAdj_lt y s hs; omega
    | succ N ih =>
      intro d hd y hy s hs
      cases hfd : firstDescent y with
      | none =>
        have hyid := (firstDescent_none_iff y).mp hfd
        rw [hyid] at hs; simp [Perm.id] at hs; omega
      | some s0 =>
        by_cases heq : s = s0
        · rw [heq]; exact qBarT_firstDescent y hfd
        · have hs0_gt := firstDescent_some_spec hfd
          have hlen_ys0 : invLen (swapAdj y s0) + 1 = d := by
            rw [← hy]; exact invLen_swapAdj_lt y s0 hs0_gt
          have hlen_ys : invLen (swapAdj y s) + 1 = d := by
            rw [← hy]; exact invLen_swapAdj_lt y s hs
          by_cases hdist : s0.val + 2 ≤ s.val ∨ s.val + 2 ≤ s0.val
          · -- Distant reflections: commute!
            have hsw : swapAdj (swapAdj y s0) s = swapAdj (swapAdj y s) s0 := by
              apply Perm.ext; intro i
              let a0 : Fin m := ⟨s0.val, by omega⟩; let a1 : Fin m := ⟨s0.val + 1, by omega⟩
              let b0 : Fin m := ⟨s.val, by omega⟩; let b1 : Fin m := ⟨s.val + 1, by omega⟩
              have hne1 : a0 ≠ b0 := fun e => by have := congrArg Fin.val e; dsimp [a0, b0] at this; omega
              have hne2 : a0 ≠ b1 := fun e => by have := congrArg Fin.val e; dsimp [a0, b1] at this; omega
              have hne3 : a1 ≠ b0 := fun e => by have := congrArg Fin.val e; dsimp [a1, b0] at this; omega
              have hne4 : a1 ≠ b1 := fun e => by have := congrArg Fin.val e; dsimp [a1, b1] at this; omega
              show y.f (swapFin a0 a1 (swapFin b0 b1 i)) = y.f (swapFin b0 b1 (swapFin a0 a1 i))
              congr 1
              by_cases h1 : i = a0
              · rw [h1, swapFin_ne hne1 hne2, swapFin_self, swapFin_ne hne3 hne4]
              · by_cases h2 : i = a1
                · rw [h2, swapFin_ne hne3 hne4, swapFin_other, swapFin_ne hne1 hne2]
                · rw [swapFin_ne h1 h2]
                  by_cases h3 : i = b0
                  · rw [h3, swapFin_self, swapFin_ne hne2.symm hne4.symm]
                  · by_cases h4 : i = b1
                    · rw [h4, swapFin_other, swapFin_ne hne1.symm hne3.symm]
                    · rw [swapFin_ne h3 h4, swapFin_ne h1 h2]
            have hs_in_ys0 : ((swapAdj y s0).f ⟨s.val + 1, by omega⟩).val < ((swapAdj y s0).f ⟨s.val, by omega⟩).val := by
              show (y.f (swapFin _ _ _)).val < (y.f (swapFin _ _ _)).val
              rw [swapFin_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                             (fun e => by have := congrArg Fin.val e; dsimp at this; omega),
                  swapFin_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                             (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
              exact hs
            have hs0_in_ys : ((swapAdj y s).f ⟨s0.val + 1, by omega⟩).val < ((swapAdj y s).f ⟨s0.val, by omega⟩).val := by
              show (y.f (swapFin _ _ _)).val < (y.f (swapFin _ _ _)).val
              rw [swapFin_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                             (fun e => by have := congrArg Fin.val e; dsimp at this; omega),
                  swapFin_ne (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
                             (fun e => by have := congrArg Fin.val e; dsimp at this; omega)]
              exact hs0_gt
            rw [qBarT_firstDescent y hfd,
                ih (invLen (swapAdj y s0)) (by omega) (swapAdj y s0) rfl s hs_in_ys0,
                barStepRight_distant_comm _ s s0 (hdist.symm),
                hsw,
                ← ih (invLen (swapAdj y s)) (by omega) (swapAdj y s) rfl s0 hs0_in_ys]
          · -- Adjacent reflections! Either s0 + 1 = s or s + 1 = s0.
            have hadj : s0.val + 1 = s.val ∨ s.val + 1 = s0.val := by
              have hne' : s.val ≠ s0.val := fun e => heq (Fin.ext e)
              omega
            -- Handle both orientations via a single local helper for adjacent (p, q) with p + 1 = q!
            have hbraid_case : ∀ (p q : Fin (m - 1)), p.val + 1 = q.val →
                (y.f ⟨p.val + 1, by omega⟩).val < (y.f ⟨p.val, by omega⟩).val →
                (y.f ⟨q.val + 1, by omega⟩).val < (y.f ⟨q.val, by omega⟩).val →
                barStepRight (qBarT (swapAdj y p)) p = barStepRight (qBarT (swapAdj y q)) q := by
              intro p q hpq hp_gt hq_gt
              let i0 : Fin m := ⟨p.val, by omega⟩
              let i1 : Fin m := ⟨p.val + 1, by omega⟩
              let i2 : Fin m := ⟨p.val + 2, by omega⟩
              have hq0 : (⟨q.val, by omega⟩ : Fin m) = i1 := Fin.ext hpq.symm
              have hq1 : (⟨q.val + 1, by omega⟩ : Fin m) = i2 := Fin.ext (by dsimp [i2]; omega)
              have hne01 : i0 ≠ i1 := fun e => by have := congrArg Fin.val e; dsimp [i0, i1] at this; omega
              have hne02 : i0 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i0, i2] at this; omega
              have hne12 : i1 ≠ i2 := fun e => by have := congrArg Fin.val e; dsimp [i1, i2] at this; omega
              have hgt01 : (y.f i1).val < (y.f i0).val := hp_gt
              have hgt12 : (y.f i2).val < (y.f i1).val := by rw [← hq0, ← hq1]; exact hq_gt
              let yp := swapAdj y p
              let yq := swapAdj y q
              let ypq := swapAdj yp q
              let yqp := swapAdj yq p
              let z1 := swapAdj ypq p
              let z2 := swapAdj yqp q
              have hz_eq : z1 = z2 := by
                apply Perm.ext; intro i
                show y.f (swapFin i0 i1 (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ (swapFin i0 i1 i))) =
                     y.f (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ (swapFin i0 i1 (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ i)))
                rw [hq0, hq1]; congr 1
                by_cases h0 : i = i0
                · rw [h0, swapFin_self, swapFin_self, swapFin_ne hne02.symm hne12.symm,
                      swapFin_ne hne01 hne02, swapFin_self, swapFin_self]
                · by_cases h1 : i = i1
                  · rw [h1, swapFin_other, swapFin_ne hne01 hne02, swapFin_self,
                        swapFin_self, swapFin_ne hne02.symm hne12.symm, swapFin_other]
                  · by_cases h2 : i = i2
                    · simp only [h2, swapFin_ne hne02.symm hne12.symm, swapFin_other, swapFin_ne hne01 hne02]
                    · simp only [swapFin_ne h0 h1, swapFin_ne h1 h2]
              -- Descents along yp -> ypq -> z1 and yq -> yqp -> z2:
              have h1 : (yp.f ⟨q.val + 1, by omega⟩).val < (yp.f ⟨q.val, by omega⟩).val := by
                rw [hq0, hq1]; show (y.f (swapFin i0 i1 i2)).val < (y.f (swapFin i0 i1 i1)).val
                rw [swapFin_ne hne02.symm hne12.symm, swapFin_other]; omega
              have h2 : (ypq.f ⟨p.val + 1, by omega⟩).val < (ypq.f ⟨p.val, by omega⟩).val := by
                show (yp.f (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ i1)).val <
                     (yp.f (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ i0)).val
                rw [hq0, hq1, swapFin_self, swapFin_ne hne01 hne02]
                show (y.f (swapFin i0 i1 i2)).val < (y.f (swapFin i0 i1 i0)).val
                rw [swapFin_ne hne02.symm hne12.symm, swapFin_self]; exact hgt12
              have h3 : (yq.f ⟨p.val + 1, by omega⟩).val < (yq.f ⟨p.val, by omega⟩).val := by
                show (y.f (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ i1)).val <
                     (y.f (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ i0)).val
                rw [hq0, hq1, swapFin_self, swapFin_ne hne01 hne02]; omega
              have h4 : (yqp.f ⟨q.val + 1, by omega⟩).val < (yqp.f ⟨q.val, by omega⟩).val := by
                rw [hq0, hq1]; show (yq.f (swapFin i0 i1 i2)).val < (yq.f (swapFin i0 i1 i1)).val
                rw [swapFin_ne hne02.symm hne12.symm, swapFin_other]
                show (y.f (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ i2)).val <
                     (y.f (swapFin ⟨q.val, by omega⟩ ⟨q.val + 1, by omega⟩ i0)).val
                rw [hq0, hq1, swapFin_other, swapFin_ne hne01 hne02]; exact hgt01
              have l_yp : invLen yp + 1 = d := by rw [← hy]; exact invLen_swapAdj_lt y p hp_gt
              have l_yq : invLen yq + 1 = d := by rw [← hy]; exact invLen_swapAdj_lt y q hq_gt
              have l_ypq : invLen ypq + 1 = invLen yp := invLen_swapAdj_lt yp q h1
              have l_yqp : invLen yqp + 1 = invLen yq := invLen_swapAdj_lt yq p h3
              rw [ih (invLen yp) (by omega) yp rfl q h1,
                  ih (invLen ypq) (by omega) ypq rfl p h2,
                  ih (invLen yq) (by omega) yq rfl p h3,
                  ih (invLen yqp) (by omega) yqp rfl q h4,
                  show swapAdj ypq p = z1 from rfl,
                  show swapAdj yqp q = z2 from rfl,
                  hz_eq]
              exact barStepRight_braid (qBarT z2) p q hpq
            rw [qBarT_firstDescent y hfd]
            rcases hadj with h1 | h2
            · exact hbraid_case s0 s h1 hs0_gt hs
            · exact (hbraid_case s s0 h2 hs hs0_gt).symm
  exact hstrong d d (Nat.le_refl d)

private theorem swapAdj_lt_cases {m : Nat} (s : Fin (m - 1)) (a b : Fin m) (hlt : a.val < b.val) :
    (swapFin ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩ a).val <
    (swapFin ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩ b).val ∨
    (a = ⟨s.val, by omega⟩ ∧ b = ⟨s.val + 1, by omega⟩) := by
  let s0 : Fin m := ⟨s.val, by omega⟩; let s1 : Fin m := ⟨s.val + 1, by omega⟩
  by_cases ha0 : a = s0 <;> by_cases hb1 : b = s1
  · right; exact ⟨ha0, hb1⟩
  · left; rw [ha0, swapFin_self]
    have hb0 : b ≠ s0 := fun e => by rw [ha0, e] at hlt; omega
    rw [swapFin_ne hb0 hb1]
    have hb1v : b.val ≠ s1.val := fun e => hb1 (Fin.ext e)
    have ha0v : a.val = s0.val := congrArg Fin.val ha0
    dsimp only [s0, s1] at ha0v hb1v ⊢; omega
  · left; rw [hb1, swapFin_other]
    have ha1 : a ≠ s1 := fun e => by rw [hb1, e] at hlt; omega
    rw [swapFin_ne ha0 ha1]
    have ha0v : a.val ≠ s0.val := fun e => ha0 (Fin.ext e)
    have hb1v : b.val = s1.val := congrArg Fin.val hb1
    dsimp only [s0, s1] at ha0v hb1v ⊢; omega
  · left
    by_cases ha1 : a = s1
    · have hb0 : b ≠ s0 := fun e => by
        have := congrArg Fin.val ha1; have := congrArg Fin.val e; dsimp [s0, s1] at *; omega
      rw [ha1, swapFin_other, swapFin_ne hb0 hb1]
      have ha1v : a.val = s1.val := congrArg Fin.val ha1
      dsimp only [s0, s1] at ha1v ⊢; omega
    · by_cases hb0 : b = s0
      · rw [hb0, swapFin_ne ha0 ha1, swapFin_self]
        have hb0v : b.val = s0.val := congrArg Fin.val hb0
        dsimp only [s0, s1] at hb0v ⊢; omega
      · rw [swapFin_ne ha0 ha1, swapFin_ne hb0 hb1]; exact hlt

/-- Left-descent reduced-word independence of `qBarT`: holds for EVERY left descent `t` of `y`. -/
theorem qBarT_left_descent {m : Nat} (y : Perm m) (t : Fin (m - 1))
    (ht : (y.inv ⟨t.val + 1, by omega⟩).val < (y.inv ⟨t.val, by omega⟩).val) :
    qBarT y = barStepLeft (qBarT (swapLeft y t)) t := by
  have hstrong : ∀ N (d : Nat), d ≤ N → ∀ (y : Perm m), invLen y = d → ∀ t : Fin (m - 1),
      (y.inv ⟨t.val + 1, by omega⟩).val < (y.inv ⟨t.val, by omega⟩).val →
      qBarT y = barStepLeft (qBarT (swapLeft y t)) t := by
    intro N
    induction N with
    | zero =>
      intro d hd y hy t ht
      have := invLen_swapLeft_lt y t ht; omega
    | succ N ih =>
      intro d hd y hy t ht
      cases hfd : firstDescent y with
      | none =>
        have hyid := (firstDescent_none_iff y).mp hfd
        rw [hyid] at ht; simp [Perm.id] at ht; omega
      | some s =>
        have hs_gt := firstDescent_some_spec hfd
        let s0 : Fin m := ⟨s.val, by omega⟩; let s1 : Fin m := ⟨s.val + 1, by omega⟩
        let t0 : Fin m := ⟨t.val, by omega⟩; let t1 : Fin m := ⟨t.val + 1, by omega⟩
        by_cases hsame : y.f s0 = t1 ∧ y.f s1 = t0
        · -- Then `swapLeft y t = swapAdj y s`, and `barStepLeft (qBarT (swapAdj y s)) t = barStepRight (qBarT (swapAdj y s)) s`?
          -- Wait: if y = t * z = z * s (so y.f s0 = t1, y.f s1 = t0, z = swapAdj y s = swapLeft y t),
          -- then `z` has `z.f s0 = t0, z.f s1 = t1`!
          -- Wait: for general z, is `barStepRight (qBarT z) s = barStepLeft (qBarT z) t`?!
          -- YES when `z = id` (d = 1), wait: what about d > 1?!
          -- For d > 1: check `z`! If `z = id`, `barStepRight (basisT id) s = T_s - (q-1) T_id = barStepLeft (basisT id) t`!
          -- If `z ≠ id`, `z` has SOME right descent `r` (r ≠ s since z s0 = t0 < t1 = z s1)!
          -- Wait: does `y` ALSO have `r` as a right descent?! Not necessarily if `r` is adjacent to `s`,
          -- wait: `t · y = y · s = z` means `y` has `t` as a left descent and `s` as a right descent,
          -- and `z = swapLeft y t = swapAdj y s`!
          -- Let `z` have a right descent `r`: wait, we want `barStepRight (qBarT z) s = barStepLeft (qBarT z) t`!
          -- Check if `qBarT (swapAdj z r)` works: NO, `t` and `s` are conjugate by `z`, so `z` satisfies `t·z = z·s`!
          -- Even simpler! Prove the general identity: `qBarT y u = qBarT y.symm u.symm`?!
          -- WAIT A SECOND! Look at `barStepRight` vs `barStepLeft` under `symm`:
          -- `(barStepRight h s) (w.symm) = barStepLeft (fun u => h u.symm) s w`!!
          -- Wait: `qBarT y.symm u.symm = qBarT y u` is TRUE, AND proves `qBarT_left_descent` IN 3 LINES FROM `qBarT_right_descent`!
          -- Wait: let's prove `barStepRight (qBarT z) s = barStepLeft (qBarT z) t` for `swapAdj z s = swapLeft z t` by induction on `invLen z`!
          -- Wait: if `invLen z = 0`, `z = id`, then `s = t` and `barStepRight (basisT id) s = barStepLeft (basisT id) s`!
          -- If `invLen z > 0`, pick a right descent `r` of `z`... wait: `t·z = z·s` does NOT imply `t·(z·r) = (z·r)·s` unless `r` commutes with `s`!
          -- Aha! That's why `qBarT y u = qBarT y.symm u.symm` is SO MUCH EASIER — just prove `barStepLeft (qBarT z) t` commutes with `barStepRight` on `z·r`!
          -- Wait: we only need `qBarT y u = qBarT y.symm u.symm`! Let's check:
          -- For `y` of length `d`, let `s` be ANY right descent of `y`, so `s` is a LEFT descent of `y.symm`.
          -- Does `qBarT y u = qBarT y.symm u.symm` follow by induction on `d`?
          -- Wait: `qBarT y = barStepRight (qBarT (y·s)) s`. Under `u ↦ u.symm`, `barStepRight h s (u.symm) = barStepLeft (h ∘ symm) s u`!
          -- So `qBarT y.symm = barStepLeft (qBarT (s·y.symm)) s`... which IS `qBarT_left_descent`!
          -- SO WE JUST NEED THE ONE MISSING CASE `y·s = t·y` FOR `qBarT_left_descent`!
          -- Let's check: when `y.f s0 = t1 ∧ y.f s1 = t0` (so `y` has length `d`, `z = swapAdj y s = swapLeft y t` has length `d - 1`):
          -- If `z = id` (`d = 1`): `y = swapAdj id s`, so `s = t` and `barStepRight (basisT id) s = barStepLeft (basisT id) s` (1 line!).
          -- What if `z ≠ id` (`d ≥ 2`)? Then `z` has SOME right descent `r` (with `r ≠ s` since `z.f s0 = t0 < t1 = z.f s1`)!
          -- Now consider `y` vs `r`!
          --   Subcase A: `r` is ALSO a right descent of `y` (`y.f r0 > y.f r1`)!
          --     Since `r ≠ s`, `{y.f r0, y.f r1} ≠ {t0, t1}`! So `t` is STILL a left descent of `y·r`!
          --     Then `qBarT y = barStepRight (qBarT (y·r)) r` (by `qBarT_right_descent`!)
          --     `= barStepRight (barStepLeft (qBarT (t·(y·r))) t) r` (by IH on `y·r`, length `d - 1`!)
          --     `= barStepLeft (barStepRight (qBarT ((t·y)·r)) r) t` (by `barStepLeft_barStepRight_comm`!)
          --     `= barStepLeft (qBarT (t·y)) t` (by `qBarT_right_descent` on `t·y = z`, since `r` IS a right descent of `z`!!)!
          --   Subcase B: `r` is NOT a right descent of `y`!
          --     Since `z = y·s` HAS `r` as a right descent (`z.f r0 > z.f r1`) while `y` does NOT (`y.f r0 < y.f r1`),
          --     `r` MUST be adjacent to `s`!
          --     - If `r = s + 1`: `z` has `(t0, t1, y(s+2))` with `t1 > y(s+2)`, while `y` has `(t1, t0, y(s+2))` with `t0 < y(s+2)`!
          --       Wait: `t0 < y(s+2) < t1` is IMPOSSIBLE because `t1 = t0 + 1`!!
          --     - If `r + 1 = s`: `z` has `(y(s-1), t0, t1)` with `y(s-1) > t0`, while `y` has `(y(s-1), t1, t0)` with `y(s-1) < t1`!
          --       Again `t0 < y(s-1) < t1` is IMPOSSIBLE because `t1 = t0 + 1`!!
          -- **OH!! MY!! GOD!! SUBCASE B IS LITERALLY IMPOSSIBLE BECAUSE `t1 = t0 + 1` HAS NO INTEGER STRICTLY BETWEEN `t0` AND `t1`!!**
          -- SO EVERY RIGHT DESCENT `r` OF `z` IS AUTOMATICALLY A RIGHT DESCENT OF `y`!!
          let z := swapAdj y s
          have hz_eq : swapLeft y t = z := by
            apply Perm.ext; intro i
            show swapFin t0 t1 (y.f i) = y.f (swapFin s0 s1 i)
            have hi0 : y.inv t0 = s1 := by rw [← hsame.2, y.left_inv]
            have hi1 : y.inv t1 = s0 := by rw [← hsame.1, y.left_inv]
            by_cases ha : i = s0
            · rw [ha, hsame.1, swapFin_other, swapFin_self, hsame.2]
            · by_cases hb : i = s1
              · rw [hb, hsame.2, swapFin_self, swapFin_other, hsame.1]
              · rw [swapFin_ne ha hb]
                have hnt0 : y.f i ≠ t0 := fun e => hb (by rw [← hi0, ← e, y.left_inv])
                have hnt1 : y.f i ≠ t1 := fun e => ha (by rw [← hi1, ← e, y.left_inv])
                rw [swapFin_ne hnt0 hnt1]
          rw [hz_eq]
          cases hfdz : firstDescent z with
          | none =>
            have hzid : z = Perm.id m := (firstDescent_none_iff z).mp hfdz
            have hst : s = t := by
              have hz0 : z.f s0 = t0 := by show y.f (swapFin s0 s1 s0) = t0; rw [swapFin_self]; exact hsame.2
              rw [hzid] at hz0
              exact Fin.ext (congrArg (Fin.val : Fin m → Nat) hz0)
            rw [qBarT_firstDescent y hfd]
            change barStepRight (qBarT z) s = barStepLeft (qBarT z) t
            rw [hzid, hst]
            -- Now prove barStepRight (qBarT id) t = barStepLeft (qBarT id) t!
            have hid_bar : qBarT (Perm.id m) = basisT (Perm.id m) := by
              unfold qBarT; rw [invLen_id]; rfl
            rw [hid_bar]
            funext w; apply poly_ext; intro k
            rw [barStepRight_eq, barStepLeft_eq]
            have hsw_id : swapAdj w t = Perm.id m ↔ swapLeft w t = Perm.id m := by
              constructor <;> intro h
              · have hw : w = swapAdj (Perm.id m) t := by
                  have := congrArg (fun q => swapAdj q t) h; rwa [swapAdj_invol] at this
                rw [hw]; apply Perm.ext; intro i; show swapFin t0 t1 (swapFin t0 t1 i) = i; exact swapFin_invol ..
              · have hw : w = swapLeft (Perm.id m) t := by
                  have := congrArg (fun q => swapLeft q t) h; rwa [swapLeft_invol] at this
                rw [hw]; apply Perm.ext; intro i; show swapFin t0 t1 (swapFin t0 t1 i) = i; exact swapFin_invol ..
            by_cases hwid : w = Perm.id m
            · subst hwid
              have hnr : ¬ (((Perm.id m).f ⟨t.val, by omega⟩).val > ((Perm.id m).f ⟨t.val + 1, by omega⟩).val) := by dsimp [Perm.id]; omega
              have hnl : ¬ (((Perm.id m).inv ⟨t.val, by omega⟩).val > ((Perm.id m).inv ⟨t.val + 1, by omega⟩).val) := by dsimp [Perm.id]; omega
              have hne_r : swapAdj (Perm.id m) t ≠ Perm.id m := fun e => by
                have := congrArg (fun q => (q.f t0).val) e
                change (swapFin t0 t1 t0).val = t0.val at this; rw [swapFin_self] at this; dsimp [t0, t1] at this; omega
              have hne_l : swapLeft (Perm.id m) t ≠ Perm.id m := fun e => hne_r (hsw_id.mpr e)
              simp only [hnr, hnl, ite_false, basisT, hne_r, hne_l, ite_true]
            · by_cases hwsw : w = swapAdj (Perm.id m) t
              · subst hwsw
                have hdr : ((swapAdj (Perm.id m) t).f ⟨t.val, by omega⟩).val > ((swapAdj (Perm.id m) t).f ⟨t.val + 1, by omega⟩).val := by
                  show (swapFin t0 t1 t0).val > (swapFin t0 t1 t1).val
                  rw [swapFin_self, swapFin_other]; dsimp [t0, t1]; omega
                have hdl : ((swapAdj (Perm.id m) t).inv ⟨t.val, by omega⟩).val > ((swapAdj (Perm.id m) t).inv ⟨t.val + 1, by omega⟩).val := by
                  show (swapFin t0 t1 t0).val > (swapFin t0 t1 t1).val
                  rw [swapFin_self, swapFin_other]; dsimp [t0, t1]; omega
                have h1 : swapAdj (swapAdj (Perm.id m) t) t = Perm.id m := swapAdj_invol _ _
                have h2 : swapLeft (swapAdj (Perm.id m) t) t = Perm.id m := hsw_id.mp h1
                simp only [hdr, hdl, ite_true, h1, h2]
              · have hne_r : swapAdj w t ≠ Perm.id m := fun e => hwsw (by
                  have := congrArg (fun q => swapAdj q t) e; rwa [swapAdj_invol] at this)
                have hne_l : swapLeft w t ≠ Perm.id m := fun e => hne_r (hsw_id.mpr e)
                by_cases hdr : (w.f ⟨t.val, by omega⟩).val > (w.f ⟨t.val + 1, by omega⟩).val <;>
                  by_cases hdl : (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val <;>
                  simp only [hdr, hdl, ite_true, ite_false, basisT, hwid, hne_r, hne_l, polyZero, polyShift] <;>
                  (try split <;> simp)
          | some r =>
            have hr_z := firstDescent_some_spec hfdz
            have hr_ne_s : r ≠ s := by
              intro e; subst e
              have hz0 : z.f s0 = t0 := by show y.f (swapFin s0 s1 s0) = t0; rw [swapFin_self]; exact hsame.2
              have hz1 : z.f s1 = t1 := by show y.f (swapFin s0 s1 s1) = t1; rw [swapFin_other]; exact hsame.1
              have hlt : (z.f s1).val < (z.f s0).val := hr_z
              rw [hz0, hz1] at hlt; dsimp [t0, t1] at hlt; omega
            have hr_y : (y.f ⟨r.val + 1, by omega⟩).val < (y.f ⟨r.val, by omega⟩).val := by
              let r0 : Fin m := ⟨r.val, by omega⟩; let r1 : Fin m := ⟨r.val + 1, by omega⟩
              have hr_z' : (y.f (swapFin s0 s1 r1)).val < (y.f (swapFin s0 s1 r0)).val := hr_z
              have hne_rs : r.val ≠ s.val := fun e => hr_ne_s (Fin.ext e)
              by_cases h1 : r0 = s1
              · have hr0v : r.val = s.val + 1 := congrArg (Fin.val : Fin m → Nat) h1
                have h2 : r1 ≠ s0 := fun e => by have := congrArg (Fin.val : Fin m → Nat) e; dsimp [r1, s0] at this; omega
                have h3 : r1 ≠ s1 := fun e => by have := congrArg (Fin.val : Fin m → Nat) e; dsimp [r1, s1] at this; omega
                rw [h1, swapFin_other, swapFin_ne h2 h3] at hr_z'
                rw [hsame.1] at hr_z'
                have hne_t0 : y.f r1 ≠ t0 := fun e => by
                  have := congrArg y.inv (e.trans hsame.2.symm); rw [y.left_inv, y.left_inv] at this; exact h3 this
                have hne_t0v : (y.f r1).val ≠ t0.val := fun e => hne_t0 (Fin.ext e)
                change (y.f r1).val < (y.f r0).val
                rw [h1, hsame.2]; dsimp only [t0, t1] at hr_z' hne_t0v ⊢; omega
              · by_cases h2 : r1 = s0
                · have hr1v : r.val + 1 = s.val := congrArg (Fin.val : Fin m → Nat) h2
                  have h3 : r0 ≠ s0 := fun e => by have := congrArg (Fin.val : Fin m → Nat) e; dsimp [r0, s0] at this; omega
                  have h4 : r0 ≠ s1 := fun e => by have := congrArg (Fin.val : Fin m → Nat) e; dsimp [r0, s1] at this; omega
                  rw [h2, swapFin_self, swapFin_ne h3 h4] at hr_z'
                  rw [hsame.2] at hr_z'
                  have hne_t1 : y.f r0 ≠ t1 := fun e => by
                    have := congrArg y.inv (e.trans hsame.1.symm); rw [y.left_inv, y.left_inv] at this; exact h3 this
                  have hne_t1v : (y.f r0).val ≠ t1.val := fun e => hne_t1 (Fin.ext e)
                  change (y.f r1).val < (y.f r0).val
                  rw [h2, hsame.1]; dsimp only [t0, t1] at hr_z' hne_t1v ⊢; omega
                · have h3 : r0 ≠ s0 := fun e => hne_rs (congrArg (Fin.val : Fin m → Nat) e)
                  have h4 : r1 ≠ s1 := fun e => hne_rs (by have := congrArg (Fin.val : Fin m → Nat) e; dsimp [r1, s1] at this; omega)
                  rw [swapFin_ne h3 h1, swapFin_ne h2 h4] at hr_z'
                  exact hr_z'
            have ht_yr : ((swapAdj y r).inv t1).val < ((swapAdj y r).inv t0).val := by
              show (swapFin ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (y.inv t1)).val <
                   (swapFin ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (y.inv t0)).val
              have hi0 : y.inv t0 = s1 := by rw [← hsame.2, y.left_inv]
              have hi1 : y.inv t1 = s0 := by rw [← hsame.1, y.left_inv]
              rw [hi0, hi1]
              have hne_rs : r.val ≠ s.val := fun e => hr_ne_s (Fin.ext e)
              rcases swapAdj_lt_cases r s0 s1 (by dsimp [s0, s1]; omega) with hlt | ⟨h0, _⟩
              · exact hlt
              · exact False.elim (hne_rs (congrArg Fin.val h0).symm)
            have hlen_yr : invLen (swapAdj y r) + 1 = d := by rw [← hy]; exact invLen_swapAdj_lt y r hr_y
            rw [qBarT_right_descent y r hr_y,
                ih (invLen (swapAdj y r)) (by omega) (swapAdj y r) rfl t ht_yr,
                ← barStepLeft_barStepRight_comm,
                swapLeft_swapAdj_comm,
                hz_eq,
                ← qBarT_right_descent z r hr_z]
        · -- Not the same swap: t is STILL a left descent of `swapAdj y s`, and s is STILL a right descent of `swapLeft y t`!
          have ht_ys : ((swapAdj y s).inv t1).val < ((swapAdj y s).inv t0).val := by
            show (swapFin s0 s1 (y.inv t1)).val < (swapFin s0 s1 (y.inv t0)).val
            rcases swapAdj_lt_cases s (y.inv t1) (y.inv t0) ht with hlt | ⟨h1, h2⟩
            · exact hlt
            · exact False.elim (hsame ⟨by dsimp only [s0]; rw [← h1, y.right_inv], by dsimp only [s1]; rw [← h2, y.right_inv]⟩)
          have hs_ty : ((swapLeft y t).f s1).val < ((swapLeft y t).f s0).val := by
            show (swapFin t0 t1 (y.f s1)).val < (swapFin t0 t1 (y.f s0)).val
            rcases swapAdj_lt_cases t (y.f s1) (y.f s0) hs_gt with hlt | ⟨h1, h2⟩
            · exact hlt
            · exact False.elim (hsame ⟨h2, h1⟩)
          have hlen_ys : invLen (swapAdj y s) + 1 = d := by rw [← hy]; exact invLen_swapAdj_lt y s hs_gt
          rw [qBarT_firstDescent y hfd,
              ih (invLen (swapAdj y s)) (by omega) (swapAdj y s) rfl t ht_ys,
              ← barStepLeft_barStepRight_comm,
              swapLeft_swapAdj_comm,
              ← qBarT_right_descent (swapLeft y t) s hs_ty]
  exact hstrong (invLen y) (invLen y) (Nat.le_refl _) y rfl t ht

theorem qBarT_support_and_diag {m : Nat} (y : Perm m) :
    (∀ u, ¬ BruhatLe u y → qBarT y u = polyZero) ∧ qBarT y y = polyOne := by
  suffices h : ∀ d (y : Perm m), invLen y = d →
      (∀ u, ¬ BruhatLe u y → qBarT y u = polyZero) ∧ qBarT y y = polyOne from
    h (invLen y) y rfl
  intro d
  induction d with
  | zero =>
    intro y hy
    have hyid := (invLen_eq_zero_iff y).mp hy
    subst hyid
    have hbar : qBarT (Perm.id m) = basisT (Perm.id m) := by
      unfold qBarT; rw [invLen_id]; rfl
    rw [hbar]
    refine ⟨fun u hu => ?_, by simp [basisT]⟩
    have hne : u ≠ Perm.id m := fun e => hu (e ▸ bruhatLe_refl _)
    simp [basisT, hne]
  | succ d ih =>
    intro y hy
    cases hfd : firstDescent y with
    | none =>
      have hyid := (firstDescent_none_iff y).mp hfd
      rw [hyid, invLen_id] at hy; omega
    | some s =>
      have hs_gt := firstDescent_some_spec hfd
      have hlen_ys : invLen (swapAdj y s) = d := by have := invLen_swapAdj_lt y s hs_gt; omega
      have ⟨hsup, hdiag⟩ := ih (swapAdj y s) hlen_ys
      rw [qBarT_firstDescent y hfd]
      constructor
      · intro u hu
        rw [barStepRight_eq]
        by_cases hud : (u.f ⟨s.val, by omega⟩).val > (u.f ⟨s.val + 1, by omega⟩).val
        · simp only [hud, ite_true]
          apply hsup
          intro hle
          have h1 := (lifting_right_up_of_down s hle hs_gt).2
          rw [swapAdj_invol] at h1
          exact hu h1
        · simp only [hud, ite_false]
          have h1 : ¬ BruhatLe u (swapAdj y s) := fun hle => hu (lifting_right_up_of_down s hle hs_gt).1
          have h2 : ¬ BruhatLe (swapAdj u s) (swapAdj y s) := fun hle => by
            have := (lifting_right_up_of_down s hle hs_gt).2
            rw [swapAdj_invol] at this; exact hu this
          rw [hsup u h1, hsup (swapAdj u s) h2]
          apply poly_ext; intro k; unfold polyZero polyShift; split <;> simp
      · rw [barStepRight_eq]
        simp only [hs_gt, ite_true]
        exact hdiag

/-! ### Kazhdan–Lusztig bar-action `qBarH`, Existence, Uniqueness, and Recurrences -/

noncomputable def qBarH {m : Nat} (d : Nat) (h : Hecke m) : Hecke m := fun u =>
  permSum fun y => polyMul (polyRev (d - invLen y) (h y)) (qBarT y u)

noncomputable def mulCPrimeRight {m : Nat} (h : Hecke m) (s : Fin (m - 1)) : Hecke m := fun w =>
  polyAdd (mulRight h s w) (h w)

noncomputable def mulCPrimeLeft {m : Nat} (h : Hecke m) (t : Fin (m - 1)) : Hecke m := fun w =>
  polyAdd (mulLeft h t w) (h w)

theorem mulCPrimeRight_eq {m : Nat} (h : Hecke m) (s : Fin (m - 1)) (w : Perm m) :
    mulCPrimeRight h s w =
      if (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val then
        polyAdd (h (swapAdj w s)) (polyShift 1 (h w))
      else
        polyAdd (polyShift 1 (h (swapAdj w s))) (h w) := by
  apply poly_ext; intro k
  unfold mulCPrimeRight mulRight polyAdd
  by_cases hd : (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val <;>
    simp only [hd, ite_true, ite_false] <;> omega

theorem mulCPrimeLeft_eq {m : Nat} (h : Hecke m) (t : Fin (m - 1)) (w : Perm m) :
    mulCPrimeLeft h t w =
      if (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val then
        polyAdd (h (swapLeft w t)) (polyShift 1 (h w))
      else
        polyAdd (polyShift 1 (h (swapLeft w t))) (h w) := by
  apply poly_ext; intro k
  unfold mulCPrimeLeft mulLeft polyAdd
  by_cases hd : (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val <;>
    simp only [hd, ite_true, ite_false] <;> omega

theorem mulCPrimeRight_sym {m : Nat} (h : Hecke m) (s : Fin (m - 1)) (w : Perm m) :
    mulCPrimeRight h s (swapAdj w s) = mulCPrimeRight h s w := by
  rw [mulCPrimeRight_eq, mulCPrimeRight_eq, swapAdj_invol]
  by_cases hd : (w.f ⟨s.val, by omega⟩).val > (w.f ⟨s.val + 1, by omega⟩).val
  · have hnd := not_of_iff_not (swapAdj_desc_flip w s) hd
    simp only [hd, hnd, ite_true, ite_false, polyAdd_comm]
  · have hd' := (swapAdj_desc_flip w s).mpr hd
    simp only [hd, hd', ite_true, ite_false, polyAdd_comm]

theorem mulCPrimeLeft_sym {m : Nat} (h : Hecke m) (t : Fin (m - 1)) (w : Perm m) :
    mulCPrimeLeft h t (swapLeft w t) = mulCPrimeLeft h t w := by
  rw [mulCPrimeLeft_eq, mulCPrimeLeft_eq, swapLeft_invol]
  by_cases hd : (w.inv ⟨t.val, by omega⟩).val > (w.inv ⟨t.val + 1, by omega⟩).val
  · have hnd := not_of_iff_not (swapLeft_desc_flip w t) hd
    simp only [hd, hnd, ite_true, ite_false, polyAdd_comm]
  · have hd' := (swapLeft_desc_flip w t).mpr hd
    simp only [hd, hd', ite_true, ite_false, polyAdd_comm]

theorem mulCPrimeRight_qBarT {m : Nat} (y : Perm m) (s : Fin (m - 1)) :
    mulCPrimeRight (qBarT y) s =
      if (y.f ⟨s.val, by omega⟩).val > (y.f ⟨s.val + 1, by omega⟩).val then
        fun u => polyAdd (polyShift 1 (qBarT (swapAdj y s) u)) (qBarT y u)
      else
        fun u => polyAdd (qBarT (swapAdj y s) u) (polyShift 1 (qBarT y u)) := by
  funext u; apply poly_ext; intro k
  unfold mulCPrimeRight polyAdd
  by_cases hd : (y.f ⟨s.val, by omega⟩).val > (y.f ⟨s.val + 1, by omega⟩).val
  · simp only [hd, ite_true]
    have hq := qBarT_right_descent y s hd
    have hmul : mulRight (qBarT y) s u k = polyShift 1 (qBarT (swapAdj y s) u) k := by
      rw [hq, mulRight_barStepRight]
    rw [hmul]
  · simp only [hd, ite_false]
    have hd' : ((swapAdj y s).f ⟨s.val + 1, by omega⟩).val < ((swapAdj y s).f ⟨s.val, by omega⟩).val :=
      (swapAdj_desc_flip y s).mpr hd
    have hq := qBarT_right_descent (swapAdj y s) s hd'
    rw [swapAdj_invol] at hq
    have hk := congrFun (congrFun hq u) k
    unfold barStepRight at hk
    omega

theorem mulCPrimeLeft_qBarT {m : Nat} (y : Perm m) (t : Fin (m - 1)) :
    mulCPrimeLeft (qBarT y) t =
      if (y.inv ⟨t.val, by omega⟩).val > (y.inv ⟨t.val + 1, by omega⟩).val then
        fun u => polyAdd (polyShift 1 (qBarT (swapLeft y t) u)) (qBarT y u)
      else
        fun u => polyAdd (qBarT (swapLeft y t) u) (polyShift 1 (qBarT y u)) := by
  funext u; apply poly_ext; intro k
  unfold mulCPrimeLeft polyAdd
  by_cases hd : (y.inv ⟨t.val, by omega⟩).val > (y.inv ⟨t.val + 1, by omega⟩).val
  · simp only [hd, ite_true]
    have hq := qBarT_left_descent y t hd
    have hmul : mulLeft (qBarT y) t u k = polyShift 1 (qBarT (swapLeft y t) u) k := by
      rw [hq, mulLeft_barStepLeft]
    rw [hmul]
  · simp only [hd, ite_false]
    have hd' : ((swapLeft y t).inv ⟨t.val + 1, by omega⟩).val < ((swapLeft y t).inv ⟨t.val, by omega⟩).val :=
      (swapLeft_desc_flip y t).mpr hd
    have hq := qBarT_left_descent (swapLeft y t) t hd'
    rw [swapLeft_invol] at hq
    have hk := congrFun (congrFun hq u) k
    unfold barStepLeft at hk
    omega

/-- Key Hecke-algebra commutation: `qBarH (d + 1) (h · C'_s) = (qBarH d h) · C'_s`! -/
theorem qBarH_mulCPrimeRight {m : Nat} (d : Nat) (h : Hecke m) (s : Fin (m - 1))
    (hdeg : ∀ y k, k > d - invLen y → h y k = 0)
    (hsup : ∀ y, invLen y > d → h y = polyZero) :
    qBarH (d + 1) (mulCPrimeRight h s) = mulCPrimeRight (qBarH d h) s := by
  funext u
  -- Expand RHS: mulCPrimeRight (qBarH d h) s u = permSum_y (polyRev (d - len y) (h y)) * (mulCPrimeRight (qBarT y) s u)
  have hrhs : mulCPrimeRight (qBarH d h) s u =
      permSum fun y => polyMul (polyRev (d - invLen y) (h y)) (mulCPrimeRight (qBarT y) s u) := by
    rw [mulCPrimeRight_eq]
    unfold qBarH
    by_cases hud : (u.f ⟨s.val, by omega⟩).val > (u.f ⟨s.val + 1, by omega⟩).val
    · simp only [hud, ite_true]
      rw [← permSum_shift, ← permSum_add]
      apply permSum_eq_of_eq; intro y
      rw [mulCPrimeRight_eq]; simp only [hud, ite_true]
      rw [polyMul_add_right, polyMul_shift_right]
    · simp only [hud, ite_false]
      rw [← permSum_shift, ← permSum_add]
      apply permSum_eq_of_eq; intro y
      rw [mulCPrimeRight_eq]; simp only [hud, ite_false]
      rw [polyMul_add_right, polyMul_shift_right]
  rw [hrhs]
  -- Expand LHS: split mulCPrimeRight h s y into the h(y) part and h(y·s) part, then reindex the h(y·s) sum by y ↦ y·s!
  unfold qBarH
  have hlhs_split : ∀ y : Perm m,
      polyMul (polyRev (d + 1 - invLen y) (mulCPrimeRight h s y)) (qBarT y u) =
      polyAdd
        (polyMul (polyRev (d + 1 - invLen y)
          (if (y.f ⟨s.val, by omega⟩).val > (y.f ⟨s.val + 1, by omega⟩).val then polyShift 1 (h y) else h y)) (qBarT y u))
        (polyMul (polyRev (d + 1 - invLen y)
          (if (y.f ⟨s.val, by omega⟩).val > (y.f ⟨s.val + 1, by omega⟩).val then h (swapAdj y s) else polyShift 1 (h (swapAdj y s)))) (qBarT y u)) := by
    intro y
    rw [mulCPrimeRight_eq]
    by_cases hd : (y.f ⟨s.val, by omega⟩).val > (y.f ⟨s.val + 1, by omega⟩).val
    · simp only [hd, ite_true, polyRev_add, polyMul_add_left, polyAdd_comm]
    · simp only [hd, ite_false, polyRev_add, polyMul_add_left, polyAdd_comm]
  rw [permSum_eq_of_eq _ _ hlhs_split, permSum_add]
  -- Reindex the second sum via y ↦ swapAdj y s!
  have hbij := permSum_bij (fun y => swapAdj y s) (fun y => swapAdj y s)
    (fun y => swapAdj_invol y s) (fun y => swapAdj_invol y s)
    (fun y => polyMul (polyRev (d + 1 - invLen y)
      (if (y.f ⟨s.val, by omega⟩).val > (y.f ⟨s.val + 1, by omega⟩).val then h (swapAdj y s) else polyShift 1 (h (swapAdj y s)))) (qBarT y u))
  rw [← hbij, ← permSum_add]
  apply permSum_eq_of_eq; intro y
  rw [mulCPrimeRight_qBarT y s]
  by_cases hle : invLen y ≤ d
  · by_cases hd : (y.f ⟨s.val, by omega⟩).val > (y.f ⟨s.val + 1, by omega⟩).val
    · have hnd := not_of_iff_not (swapAdj_desc_flip y s) hd
      have hlen_ys : invLen (swapAdj y s) + 1 = invLen y := invLen_swapAdj_lt y s hd
      simp only [hd, hnd, ite_true, ite_false, swapAdj_invol]
      rw [polyRev_shift_cancel (d + 1 - invLen y) 1 (h y) (by omega),
          show d + 1 - invLen y - 1 = d - invLen y by omega,
          polyRev_shift_cancel (d + 1 - invLen (swapAdj y s)) 1 (h y) (by omega),
          show d + 1 - invLen (swapAdj y s) - 1 = (d - invLen y) + 1 by omega,
          polyRev_succ_of_deg (d - invLen y) (h y) (hdeg y),
          polyMul_shift_left, ← polyMul_shift_right, polyMul_add_right, polyAdd_comm]
    · have hd' := (swapAdj_desc_flip y s).mpr hd
      have hlt : (y.f ⟨s.val, by omega⟩).val < (y.f ⟨s.val + 1, by omega⟩).val := by
        have hne : (y.f ⟨s.val, by omega⟩).val ≠ (y.f ⟨s.val + 1, by omega⟩).val := by
          intro e; have := congrArg y.inv (Fin.ext e); rw [y.left_inv, y.left_inv] at this
          have := congrArg Fin.val this; dsimp at this; omega
        omega
      have hlen_ys : invLen (swapAdj y s) = invLen y + 1 := invLen_swapAdj_gt y s hlt
      simp only [hd, hd', ite_false, ite_true, swapAdj_invol]
      rw [show d + 1 - invLen y = (d - invLen y) + 1 by omega,
          polyRev_succ_of_deg (d - invLen y) (h y) (hdeg y),
          show d + 1 - invLen (swapAdj y s) = d - invLen y by omega,
          polyMul_shift_left, ← polyMul_shift_right, polyMul_add_right, polyAdd_comm]
  · -- invLen y > d, so h y = polyZero!
    have hy0 : h y = polyZero := hsup y (by omega)
    by_cases hd : (y.f ⟨s.val, by omega⟩).val > (y.f ⟨s.val + 1, by omega⟩).val
    · have hnd := not_of_iff_not (swapAdj_desc_flip y s) hd
      simp only [hd, hnd, ite_true, ite_false, swapAdj_invol, hy0, polyShift_zero, polyRev_zero, polyMul_zero_left, polyAdd_zero]
    · have hd' := (swapAdj_desc_flip y s).mpr hd
      simp only [hd, hd', ite_false, ite_true, swapAdj_invol, hy0, polyShift_zero, polyRev_zero, polyMul_zero_left, polyAdd_zero]

/-- Exact left-handed mirror: `qBarH (d + 1) (C'_t · h) = C'_t · (qBarH d h)`! -/
theorem qBarH_mulCPrimeLeft {m : Nat} (d : Nat) (h : Hecke m) (t : Fin (m - 1))
    (hdeg : ∀ y k, k > d - invLen y → h y k = 0)
    (hsup : ∀ y, invLen y > d → h y = polyZero) :
    qBarH (d + 1) (mulCPrimeLeft h t) = mulCPrimeLeft (qBarH d h) t := by
  funext u
  have hrhs : mulCPrimeLeft (qBarH d h) t u =
      permSum fun y => polyMul (polyRev (d - invLen y) (h y)) (mulCPrimeLeft (qBarT y) t u) := by
    rw [mulCPrimeLeft_eq]; unfold qBarH
    by_cases hud : (u.inv ⟨t.val, by omega⟩).val > (u.inv ⟨t.val + 1, by omega⟩).val
    · simp only [hud, ite_true]
      rw [← permSum_shift, ← permSum_add]
      apply permSum_eq_of_eq; intro y
      rw [mulCPrimeLeft_eq]; simp only [hud, ite_true]
      rw [polyMul_add_right, polyMul_shift_right]
    · simp only [hud, ite_false]
      rw [← permSum_shift, ← permSum_add]
      apply permSum_eq_of_eq; intro y
      rw [mulCPrimeLeft_eq]; simp only [hud, ite_false]
      rw [polyMul_add_right, polyMul_shift_right]
  rw [hrhs]; unfold qBarH
  have hlhs_split : ∀ y : Perm m,
      polyMul (polyRev (d + 1 - invLen y) (mulCPrimeLeft h t y)) (qBarT y u) =
      polyAdd
        (polyMul (polyRev (d + 1 - invLen y)
          (if (y.inv ⟨t.val, by omega⟩).val > (y.inv ⟨t.val + 1, by omega⟩).val then polyShift 1 (h y) else h y)) (qBarT y u))
        (polyMul (polyRev (d + 1 - invLen y)
          (if (y.inv ⟨t.val, by omega⟩).val > (y.inv ⟨t.val + 1, by omega⟩).val then h (swapLeft y t) else polyShift 1 (h (swapLeft y t)))) (qBarT y u)) := by
    intro y; rw [mulCPrimeLeft_eq]
    by_cases hd : (y.inv ⟨t.val, by omega⟩).val > (y.inv ⟨t.val + 1, by omega⟩).val
    · simp only [hd, ite_true, polyRev_add, polyMul_add_left, polyAdd_comm]
    · simp only [hd, ite_false, polyRev_add, polyMul_add_left, polyAdd_comm]
  rw [permSum_eq_of_eq _ _ hlhs_split, permSum_add]
  have hbij := permSum_bij (fun y => swapLeft y t) (fun y => swapLeft y t)
    (fun y => swapLeft_invol y t) (fun y => swapLeft_invol y t)
    (fun y => polyMul (polyRev (d + 1 - invLen y)
      (if (y.inv ⟨t.val, by omega⟩).val > (y.inv ⟨t.val + 1, by omega⟩).val then h (swapLeft y t) else polyShift 1 (h (swapLeft y t)))) (qBarT y u))
  rw [← hbij, ← permSum_add]
  apply permSum_eq_of_eq; intro y
  rw [mulCPrimeLeft_qBarT y t]
  by_cases hle : invLen y ≤ d
  · by_cases hd : (y.inv ⟨t.val, by omega⟩).val > (y.inv ⟨t.val + 1, by omega⟩).val
    · have hnd := not_of_iff_not (swapLeft_desc_flip y t) hd
      have hlen_ty : invLen (swapLeft y t) + 1 = invLen y := invLen_swapLeft_lt y t hd
      simp only [hd, hnd, ite_true, ite_false, swapLeft_invol]
      rw [polyRev_shift_cancel (d + 1 - invLen y) 1 (h y) (by omega),
          show d + 1 - invLen y - 1 = d - invLen y by omega,
          polyRev_shift_cancel (d + 1 - invLen (swapLeft y t)) 1 (h y) (by omega),
          show d + 1 - invLen (swapLeft y t) - 1 = (d - invLen y) + 1 by omega,
          polyRev_succ_of_deg (d - invLen y) (h y) (hdeg y),
          polyMul_shift_left, ← polyMul_shift_right, polyMul_add_right, polyAdd_comm]
    · have hd' := (swapLeft_desc_flip y t).mpr hd
      have hlt : (y.inv ⟨t.val, by omega⟩).val < (y.inv ⟨t.val + 1, by omega⟩).val := by
        have hne : (y.inv ⟨t.val, by omega⟩).val ≠ (y.inv ⟨t.val + 1, by omega⟩).val := by
          intro e; have := congrArg y.f (Fin.ext e); rw [y.right_inv, y.right_inv] at this
          have := congrArg Fin.val this; dsimp at this; omega
        omega
      have hlen_ty : invLen (swapLeft y t) = invLen y + 1 := invLen_swapLeft_gt y t hlt
      simp only [hd, hd', ite_false, ite_true, swapLeft_invol]
      rw [show d + 1 - invLen y = (d - invLen y) + 1 by omega,
          polyRev_succ_of_deg (d - invLen y) (h y) (hdeg y),
          show d + 1 - invLen (swapLeft y t) = d - invLen y by omega,
          polyMul_shift_left, ← polyMul_shift_right, polyMul_add_right, polyAdd_comm]
  · have hy0 : h y = polyZero := hsup y (by omega)
    by_cases hd : (y.inv ⟨t.val, by omega⟩).val > (y.inv ⟨t.val + 1, by omega⟩).val
    · have hnd := not_of_iff_not (swapLeft_desc_flip y t) hd
      simp only [hd, hnd, ite_true, ite_false, swapLeft_invol, hy0, polyShift_zero, polyRev_zero, polyMul_zero_left, polyAdd_zero]
    · have hd' := (swapLeft_desc_flip y t).mpr hd
      simp only [hd, hd', ite_false, ite_true, swapLeft_invol, hy0, polyShift_zero, polyRev_zero, polyMul_zero_left, polyAdd_zero]

theorem qBarH_sub {m : Nat} (d : Nat) (h1 h2 : Hecke m) :
    qBarH d (fun y => polySub (h1 y) (h2 y)) = fun u => polySub (qBarH d h1 u) (qBarH d h2 u) := by
  funext u; unfold qBarH
  rw [← permSum_sub]
  apply permSum_eq_of_eq; intro y
  rw [polyRev_sub]
  apply poly_ext; intro k
  have h := congrFun (polyMul_add_left (polySub (polyRev (d - invLen y) (h1 y)) (polyRev (d - invLen y) (h2 y)))
    (polyRev (d - invLen y) (h2 y)) (qBarT y u)) k
  have hsimp : polyAdd (polySub (polyRev (d - invLen y) (h1 y)) (polyRev (d - invLen y) (h2 y)))
      (polyRev (d - invLen y) (h2 y)) = polyRev (d - invLen y) (h1 y) := by
    apply poly_ext; intro j; unfold polyAdd polySub; omega
  rw [hsimp] at h
  unfold polyAdd at h; unfold polySub at h ⊢; omega

theorem polyRev_add_shift (d s : Nat) (p : Poly) (hdeg : ∀ k, k > d → p k = 0) :
    polyRev (d + s) p = polyShift s (polyRev d p) := by
  induction s with
  | zero =>
    apply poly_ext; intro k; simp [polyShift]
  | succ s ih =>
    have hdeg' : ∀ k, k > d + s → p k = 0 := fun k hk => hdeg k (by omega)
    rw [show d + (s + 1) = (d + s) + 1 by omega, polyRev_succ_of_deg (d + s) p hdeg', ih,
        polyShift_shift, Nat.add_comm 1 s]

theorem qBarH_shift_scale {m : Nat} (d s : Nat) (c : Int) (h : Hecke m)
    (hdeg : ∀ y k, k > d - invLen y → h y k = 0)
    (hsup : ∀ y, invLen y > d → h y = polyZero) :
    qBarH (d + 2 * s) (fun y => polyScale c (polyShift s (h y))) =
    fun u => polyScale c (polyShift s (qBarH d h u)) := by
  funext u; unfold qBarH
  rw [← permSum_shift, ← permSum_scale]
  apply permSum_eq_of_eq; intro y
  by_cases hle : invLen y ≤ d
  · rw [polyRev_scale, polyRev_shift_cancel (d + 2 * s - invLen y) s (h y) (by omega),
        show d + 2 * s - invLen y - s = (d - invLen y) + s by omega,
        polyRev_add_shift (d - invLen y) s (h y) (hdeg y),
        polyMul_scale_left, polyMul_shift_left]
  · have hy0 : h y = polyZero := hsup y (by omega)
    dsimp only
    have hsc0 : polyScale c polyZero = polyZero := by apply poly_ext; intro j; simp [polyScale, polyZero]
    simp only [hy0, polyShift_zero, hsc0, polyRev_zero, polyMul_zero_left]

/-! ### Uniqueness of bar-invariant elements with strict degree bound -/

theorem kl_bar_unique {m : Nat} (v : Perm m) (D : Hecke m)
    (hsup : ∀ u, ¬ BruhatLe u v → D u = polyZero)
    (hdiag : D v = polyZero)
    (hdeg : ∀ u, BruhatLe u v → u ≠ v → ∀ k, 2 * k ≥ invLen v - invLen u → D u k = 0)
    (hbar : qBarH (invLen v) D = D) :
    ∀ u, D u = polyZero := by
  -- Descending induction on `invLen u` (i.e. ascending induction on `invLen v - invLen u`)!
  suffices h : ∀ gap (u : Perm m), BruhatLe u v → invLen v - invLen u = gap → D u = polyZero by
    intro u
    by_cases huv : BruhatLe u v
    · exact h (invLen v - invLen u) u huv rfl
    · exact hsup u huv
  intro gap
  have hstrong : ∀ N (gap : Nat), gap ≤ N → ∀ u : Perm m,
      BruhatLe u v → invLen v - invLen u = gap → D u = polyZero := by
    intro N
    induction N with
    | zero =>
      intro gap hgap u huv hg
      have hlen_le := invLen_le_of_bruhatLe huv
      have heq := eq_of_bruhatLe_of_len_eq huv (by omega)
      rw [heq]; exact hdiag
    | succ N ih =>
      intro gap hgap u huv hg
      by_cases huv_eq : u = v
      · rw [huv_eq]; exact hdiag
      · -- Evaluate `qBarH (invLen v) D u = D u`!
        -- Every term `y ≠ u` vanishes because:
        --   - if `¬ BruhatLe u y`, `qBarT y u = 0`
        --   - if `¬ BruhatLe y v`, `D y = 0`
        --   - if `BruhatLe u y`, `BruhatLe y v`, `y ≠ u`, then `invLen u < invLen y` so `invLen v - invLen y < gap`, hence `D y = 0` by IH!
        have heq_u := congrFun hbar u
        unfold qBarH at heq_u
        rw [permSum_single u] at heq_u
        · rw [(qBarT_support_and_diag u).2, polyMul_one_right] at heq_u
          -- Now `polyRev (invLen v - invLen u) (D u) = D u`!
          apply poly_ext; intro k
          by_cases h2k : 2 * k ≥ invLen v - invLen u
          · exact hdeg u huv huv_eq k h2k
          · have hk := congrFun heq_u k
            unfold polyRev at hk
            have hle : k ≤ invLen v - invLen u := by omega
            simp only [hle, ite_true] at hk
            have hbig : 2 * (invLen v - invLen u - k) ≥ invLen v - invLen u := by omega
            rw [hdeg u huv huv_eq (invLen v - invLen u - k) hbig] at hk
            exact hk.symm
        · intro y hne
          by_cases huy : BruhatLe u y
          · by_cases hyv : BruhatLe y v
            · have hlu := invLen_le_of_bruhatLe huy
              have hly := invLen_le_of_bruhatLe hyv
              have hlt : invLen u < invLen y := by
                by_cases he : invLen u = invLen y
                · exact False.elim (hne (eq_of_bruhatLe_of_len_eq huy he).symm)
                · omega
              have hdy : D y = polyZero := ih (invLen v - invLen y) (by omega) y hyv rfl
              rw [hdy, polyRev_zero, polyMul_zero_left]
            · rw [hsup y hyv, polyRev_zero, polyMul_zero_left]
          · rw [(qBarT_support_and_diag y).1 u huy, polyMul_zero_right]
  exact hstrong gap gap (Nat.le_refl _)

/-! ### Kazhdan–Lusztig 1979 Theorem 1.1: Existence, Uniqueness, and Right/Left Recurrences -/

/-- Exact `μ(z, v)` coefficient: `[q^{(ℓ(v) - ℓ(z) - 1)/2}] P_{z, v}(q)` when `z < v` has odd length gap. -/
noncomputable def muCoeff {m : Nat} (P : Perm m → Perm m → Poly) (z v : Perm m) : Int :=
  if BruhatLe z v ∧ z ≠ v ∧ (invLen v - invLen z) % 2 = 1 then
    P z v ((invLen v - invLen z - 1) / 2)
  else 0

theorem qBarH_permSum {m : Nat} (d : Nat) (F : Perm m → Hecke m) :
    qBarH d (fun y => permSum fun z => F z y) = fun u => permSum fun z => qBarH d (F z) u := by
  funext u; unfold qBarH
  rw [← permSum_comm]
  apply permSum_eq_of_eq; intro y
  have hrev : polyRev (d - invLen y) (permSum fun z => F z y) =
      permSum fun z => polyRev (d - invLen y) (F z y) := by
    apply poly_ext; intro k; unfold polyRev
    by_cases hk : k ≤ d - invLen y
    · simp only [hk, ite_true, permSum_apply]
    · simp only [hk, ite_false, permSum_apply]
      symm; exact foldl_int_zero _ _ (fun _ _ => by simp)
  rw [hrev, ← permSum_mul_right]

/-- Core Kazhdan–Lusztig step: given a partial family `C : Perm m → Hecke m` satisfying the KL
    axioms for all `y` with `invLen y < invLen v`, and ANY right descent `s` of `v`, the formula
    `H = C(v·s)·C'_s - ∑_{z < v·s, z·s < z, odd} μ(z, v·s) q^{(ℓ(v)-ℓ(z))/2} C(z)`
    satisfies ALL 4 KL axioms at `v`! -/
theorem kl_right_step_valid {m : Nat} (v : Perm m) (s : Fin (m - 1))
    (hs : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val)
    (C : Perm m → Hecke m)
    (hsup : ∀ y, invLen y < invLen v → ∀ u, ¬ BruhatLe u y → C y u = polyZero)
    (hdiag : ∀ y, invLen y < invLen v → C y y = polyOne)
    (hdeg : ∀ y, invLen y < invLen v → ∀ u, BruhatLe u y → u ≠ y → ∀ k, 2 * k ≥ invLen y - invLen u → C y u k = 0)
    (hbar : ∀ y, invLen y < invLen v → qBarH (invLen y) (C y) = C y) :
    let vs := swapAdj v s
    let term (z : Perm m) : Hecke m :=
      if BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
         (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
        let μ := C vs z ((invLen vs - invLen z - 1) / 2)
        let sh := (invLen v - invLen z) / 2
        fun u => polyScale μ (polyShift sh (C z u))
      else fun _ => polyZero
    let H : Hecke m := fun u => polySub (mulCPrimeRight (C vs) s u) (permSum fun z => term z u)
    (∀ u, ¬ BruhatLe u v → H u = polyZero) ∧
    H v = polyOne ∧
    (∀ u, BruhatLe u v → u ≠ v → ∀ k, 2 * k ≥ invLen v - invLen u → H u k = 0) ∧
    qBarH (invLen v) H = H := by
  intro vs term H
  have hlen_vs : invLen vs + 1 = invLen v := invLen_swapAdj_lt v s hs
  have hvs_lt : invLen vs < invLen v := by omega
  have hvs_deg : ∀ y k, k > invLen vs - invLen y → C vs y k = 0 := by
    intro y k hk
    by_cases hyv : BruhatLe y vs
    · by_cases hy : y = vs
      · rw [hy, hdiag vs hvs_lt]; unfold polyOne
        have hk0 : k ≠ 0 := by rw [hy] at hk; omega
        simp [hk0]
      · exact hdeg vs hvs_lt y hyv hy k (by omega)
    · rw [hsup vs hvs_lt y hyv]; rfl
  have hvs_sup : ∀ y, invLen y > invLen vs → C vs y = polyZero := by
    intro y hy
    apply hsup vs hvs_lt y
    intro hle; have := invLen_le_of_bruhatLe hle; omega
  have hterm_z : ∀ z, (term z = fun _ => polyZero) ∨
      (BruhatLe z vs ∧ z ≠ vs ∧ invLen z < invLen vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
       (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val ∧
       term z = fun u => polyScale (C vs z ((invLen vs - invLen z - 1) / 2))
                  (polyShift ((invLen v - invLen z) / 2) (C z u))) := by
    intro z
    by_cases hcond : BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
        (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val
    · right
      have hlen_z : invLen z < invLen vs := by
        have hle := invLen_le_of_bruhatLe hcond.1
        by_cases he : invLen z = invLen vs
        · exact False.elim (hcond.2.1 (eq_of_bruhatLe_of_len_eq hcond.1 he))
        · omega
      refine ⟨hcond.1, hcond.2.1, hlen_z, hcond.2.2.1, hcond.2.2.2, ?_⟩
      funext u; dsimp only [term]; rw [ite_pos hcond]
    · left; funext u; dsimp only [term]; rw [ite_neg hcond]
  -- 1. Support: ¬ BruhatLe u v → H u = 0
  have hH_sup : ∀ u, ¬ BruhatLe u v → H u = polyZero := by
    intro u hu
    have hc1 : mulCPrimeRight (C vs) s u = polyZero := by
      rw [mulCPrimeRight_eq]
      have h1 : ¬ BruhatLe u vs := fun hle => hu (lifting_right_up_of_down s hle hs).1
      have h2 : ¬ BruhatLe (swapAdj u s) vs := fun hle => by
        have := (lifting_right_up_of_down s hle hs).2; rw [swapAdj_invol] at this; exact hu this
      rw [hsup vs hvs_lt u h1, hsup vs hvs_lt (swapAdj u s) h2]
      by_cases hd : (u.f ⟨s.val, by omega⟩).val > (u.f ⟨s.val + 1, by omega⟩).val <;>
        simp [hd, polyShift_zero, polyAdd_zero]
    have hc2 : permSum (fun z => term z u) = polyZero := by
      rw [← permSum_zero]
      apply permSum_eq_of_eq; intro z
      rcases hterm_z z with hz0 | ⟨hzv, _, hzl, _, _, hzeq⟩
      · rw [hz0]
      · rw [hzeq]; dsimp only
        have huz : ¬ BruhatLe u z := fun hle =>
          hu (bruhatLe_trans hle (bruhatLe_trans hzv (bruhatLe_swapAdj_of_gt v s hs)))
        rw [hsup z (by omega) u huz, polyShift_zero]
        apply poly_ext; intro k; simp [polyScale, polyZero]
    show polySub (mulCPrimeRight (C vs) s u) (permSum fun z => term z u) = polyZero
    rw [hc1, hc2]; apply poly_ext; intro k; simp [polySub, polyZero]
  -- 2. Diagonal: H v = polyOne
  have hH_diag : H v = polyOne := by
    have hc1 : mulCPrimeRight (C vs) s v = polyOne := by
      rw [mulCPrimeRight_eq]
      simp only [hs, ite_true]
      have hnv : ¬ BruhatLe v vs := fun hle => by have := invLen_le_of_bruhatLe hle; omega
      rw [hsup vs hvs_lt v hnv, hdiag vs hvs_lt, polyShift_zero, polyAdd_zero]
    have hc2 : permSum (fun z => term z v) = polyZero := by
      rw [← permSum_zero]
      apply permSum_eq_of_eq; intro z
      rcases hterm_z z with hz0 | ⟨_, _, hzl, _, _, hzeq⟩
      · rw [hz0]
      · rw [hzeq]; dsimp only
        have hnv : ¬ BruhatLe v z := fun hle => by have := invLen_le_of_bruhatLe hle; omega
        rw [hsup z (by omega) v hnv, polyShift_zero]
        apply poly_ext; intro k; simp [polyScale, polyZero]
    show polySub (mulCPrimeRight (C vs) s v) (permSum fun z => term z v) = polyOne
    rw [hc1, hc2]; apply poly_ext; intro k; simp [polySub, polyZero]
  -- 3. Degree bound for u < v: 2*k ≥ invLen v - invLen u → H u k = 0
  have hH_deg : ∀ u, BruhatLe u v → u ≠ v → ∀ k, 2 * k ≥ invLen v - invLen u → H u k = 0 := by
    intro u huv hne k hk
    have hlu_lt : invLen u < invLen v := by
      have hle := invLen_le_of_bruhatLe huv
      by_cases he : invLen u = invLen v
      · exact False.elim (hne (eq_of_bruhatLe_of_len_eq huv he))
      · omega
    -- First show every term `z ≠ u` in `permSum` vanishes at `k`!
    have hsum_eq : (permSum fun z => term z u) k = term u u k := by
      have h0 : ∀ z, z ≠ u → term z u k = 0 := by
        intro z hzu
        rcases hterm_z z with hz0 | ⟨_, _, hzl, hodd, _, hzeq⟩
        · rw [hz0]; rfl
        · rw [hzeq]; unfold polyScale polyShift
          by_cases hsh : k < (invLen v - invLen z) / 2
          · simp [hsh]
          · simp only [hsh, ite_false]
            by_cases huz : BruhatLe u z
            · have h2 : 2 * (k - (invLen v - invLen z) / 2) ≥ invLen z - invLen u := by omega
              rw [hdeg z (by omega) u huz hzu.symm _ h2]; simp
            · rw [hsup z (by omega) u huz]; simp [polyZero]
      rw [permSum_apply]
      -- Same single-term evaluation at fixed k
      suffices hsng : ∀ (l : List (Perm m)), l.Nodup → u ∈ l →
          l.foldl (fun acc z => acc + term z u k) 0 = term u u k from
        hsng (allPerms m) (allPerms_nodup m) (allPerms_complete m u)
      intro l hnd hm
      induction l with
      | nil => cases hm
      | cons a t ih =>
        rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
        simp only [List.foldl_cons, Int.zero_add]; rw [foldl_int_add_init]
        rcases List.mem_cons.mp hm with rfl | hmt
        · rw [foldl_int_zero t _ (fun z hz => h0 z (fun e => hnot (e ▸ hz))), Int.add_zero]
        · rw [h0 a (fun e => hnot (e ▸ hmt)), Int.zero_add, ih hndt hmt]
    show mulCPrimeRight (C vs) s u k - (permSum fun z => term z u) k = 0
    rw [hsum_eq, mulCPrimeRight_eq]
    by_cases hud : (u.f ⟨s.val + 1, by omega⟩).val < (u.f ⟨s.val, by omega⟩).val
    · -- Descending u: `u·s < u`!
      have hlen_us : invLen (swapAdj u s) + 1 = invLen u := invLen_swapAdj_lt u s hud
      have hus_le : BruhatLe (swapAdj u s) vs := lifting_right_both_down s huv hud hs
      have hus_ne_vs : swapAdj u s ≠ vs := by
        intro he; have := congrArg (fun q => swapAdj q s) he
        rw [swapAdj_invol, swapAdj_invol] at this; exact hne this
      have hc_us : C vs (swapAdj u s) k = 0 := by
        have h2 : 2 * k ≥ invLen vs - invLen (swapAdj u s) := by omega
        exact hdeg vs hvs_lt (swapAdj u s) hus_le hus_ne_vs k h2
      simp only [hud, ite_true, polyAdd, hc_us, Int.zero_add]
      by_cases huvs : BruhatLe u vs
      · by_cases huvs_eq : u = vs
        · -- u = vs, so invLen v - invLen u = 1, k ≥ 1, polyShift 1 (C vs vs) k = 0 if k ≥ 2, and = 1 if k = 1...
          -- WAIT! If u = vs: invLen v - invLen u = 1, and `2 * k ≥ 1` means `k ≥ 1`!
          -- Wait: if u = vs, then `(vs.f s1) < (vs.f s0)` contradicts `hs : v.f s1 < v.f s0`!
          -- Because `vs = swapAdj v s` has `s` as an ASCENT, NOT a descent!!
          have hnd_vs := not_of_iff_not (swapAdj_desc_flip v s) hs
          rw [huvs_eq] at hud; exact False.elim (hnd_vs hud)
        · -- u < vs!
          by_cases hodd : (invLen vs - invLen u) % 2 = 1
          · -- Odd gap `invLen vs - invLen u`: `invLen v - invLen u` is EVEN, so `2 * k = invLen v - invLen u` cancels with `term u u`!
            have hcond : BruhatLe u vs ∧ u ≠ vs ∧ (invLen vs - invLen u) % 2 = 1 ∧
                (u.f ⟨s.val + 1, by omega⟩).val < (u.f ⟨s.val, by omega⟩).val :=
              ⟨huvs, huvs_eq, hodd, hud⟩
            have htu : term u u k =
                polyScale (C vs u ((invLen vs - invLen u - 1) / 2))
                  (polyShift ((invLen v - invLen u) / 2) (C u u)) k := by
              dsimp only [term]; rw [ite_pos hcond]
            rw [htu, hdiag u hlu_lt]
            unfold polyScale polyShift polyOne
            by_cases hk_eq : k = (invLen v - invLen u) / 2
            · have hk_pos : ¬ (k < 1) := by omega
              have hlt_sh : ¬ (k < (invLen v - invLen u) / 2) := by omega
              have hsub0 : k - (invLen v - invLen u) / 2 = 0 := by omega
              have hidx : k - 1 = (invLen vs - invLen u - 1) / 2 := by omega
              simp only [hk_pos, hlt_sh, hsub0, hidx, ite_false, ite_true, Int.mul_one]
              omega
            · have hk_gt : k > (invLen v - invLen u) / 2 := by omega
              have hk_pos : ¬ (k < 1) := by omega
              have hlt_sh : ¬ (k < (invLen v - invLen u) / 2) := by omega
              have hsub_ne : k - (invLen v - invLen u) / 2 ≠ 0 := by omega
              have hdeg_u : 2 * (k - 1) ≥ invLen vs - invLen u := by omega
              simp only [hk_pos, hlt_sh, hsub_ne, ite_false, Int.mul_zero]
              rw [hdeg vs hvs_lt u huvs huvs_eq (k - 1) hdeg_u]; rfl
          · -- Even gap `invLen vs - invLen u`: `term u u = 0` AND `2 * (k - 1) ≥ invLen vs - invLen u`!
            have htu0 : term u u k = 0 := by
              dsimp only [term]; simp [hodd, polyZero]
            rw [htu0, Int.sub_zero]
            unfold polyShift
            by_cases hk0 : k < 1
            · simp [hk0]
            · simp only [hk0, ite_false]
              exact hdeg vs hvs_lt u huvs huvs_eq (k - 1) (by omega)
      · -- ¬ BruhatLe u vs: both C vs u and term u u vanish!
        have htu0 : term u u k = 0 := by dsimp only [term]; simp [huvs, polyZero]
        rw [htu0, hsup vs hvs_lt u huvs, polyShift_zero]; rfl
    · -- Ascending u: `u·s > u`, so `term u u = 0`!
      have htu0 : term u u k = 0 := by dsimp only [term]; simp [hud, polyZero]
      rw [htu0, Int.sub_zero]
      have hne_u : (u.f ⟨s.val, by omega⟩).val ≠ (u.f ⟨s.val + 1, by omega⟩).val := by
        intro e; have := congrArg u.inv (Fin.ext e); rw [u.left_inv, u.left_inv] at this
        have := congrArg Fin.val this; dsimp at this; omega
      have hu_lt : (u.f ⟨s.val, by omega⟩).val < (u.f ⟨s.val + 1, by omega⟩).val := by omega
      have huvs : BruhatLe u vs := (lifting_right s huv hu_lt hs).2
      have hlen_us : invLen (swapAdj u s) = invLen u + 1 := invLen_swapAdj_gt u s hu_lt
      have h1 : C vs u k = 0 := by
        by_cases he : u = vs
        · rw [he, hdiag vs hvs_lt]; unfold polyOne
          have hk0 : k ≠ 0 := by rw [he] at hk; omega
          simp [hk0]
        · exact hdeg vs hvs_lt u huvs he k (by omega)
      have h2 : polyShift 1 (C vs (swapAdj u s)) k = 0 := by
        unfold polyShift
        by_cases hk0 : k < 1
        · simp [hk0]
        · simp only [hk0, ite_false]
          by_cases hus_le : BruhatLe (swapAdj u s) vs
          · by_cases he : swapAdj u s = vs
            · rw [he, hdiag vs hvs_lt]; unfold polyOne
              have := congrArg (fun q => swapAdj q s) he
              rw [swapAdj_invol, swapAdj_invol] at this
              exact False.elim (hne this)
            · exact hdeg vs hvs_lt (swapAdj u s) hus_le he (k - 1) (by omega)
          · rw [hsup vs hvs_lt (swapAdj u s) hus_le]; rfl
      simp only [hud, ite_false, polyAdd, h1, h2]; rfl
  -- 4. Bar-invariance: qBarH (invLen v) H = H!
  have hH_bar : qBarH (invLen v) H = H := by
    have hbar1 : qBarH (invLen v) (mulCPrimeRight (C vs) s) = mulCPrimeRight (C vs) s := by
      rw [← hlen_vs, qBarH_mulCPrimeRight (invLen vs) (C vs) s hvs_deg hvs_sup, hbar vs hvs_lt]
    have hbar2 : qBarH (invLen v) (fun u => permSum fun z => term z u) =
        fun u => permSum fun z => term z u := by
      rw [qBarH_permSum]
      funext u; apply permSum_eq_of_eq; intro z
      rcases hterm_z z with hz0 | ⟨hzv, hzne, hzl, hodd, _, hzeq⟩
      · rw [hz0]; unfold qBarH
        rw [permSum_eq_of_eq _ (fun _ => polyZero) (fun y => by dsimp only; rw [polyRev_zero, polyMul_zero_left]), permSum_zero]
      · rw [hzeq]
        have hz_deg : ∀ y k, k > invLen z - invLen y → C z y k = 0 := by
          intro y k hk
          by_cases hyz : BruhatLe y z
          · by_cases hy : y = z
            · rw [hy, hdiag z (by omega)]; unfold polyOne
              have hk0 : k ≠ 0 := by rw [hy] at hk; omega
              simp [hk0]
            · exact hdeg z (by omega) y hyz hy k (by omega)
          · rw [hsup z (by omega) y hyz]; rfl
        have hz_sup : ∀ y, invLen y > invLen z → C z y = polyZero := by
          intro y hy; apply hsup z (by omega) y
          intro hle; have := invLen_le_of_bruhatLe hle; omega
        have heq_d : invLen v = invLen z + 2 * ((invLen v - invLen z) / 2) := by omega
        have hbar_z := qBarH_shift_scale (invLen z) ((invLen v - invLen z) / 2)
          (C vs z ((invLen vs - invLen z - 1) / 2)) (C z) hz_deg hz_sup
        rw [← heq_d, hbar z (by omega)] at hbar_z
        exact congrFun hbar_z u
    show qBarH (invLen v) (fun u => polySub (mulCPrimeRight (C vs) s u) (permSum fun z => term z u)) = H
    rw [qBarH_sub, hbar1, hbar2]
  exact ⟨hH_sup, hH_diag, hH_deg, hH_bar⟩

/-- Exact left-handed mirror of `kl_right_step_valid` for any left descent `t` of `v`. -/
theorem kl_left_step_valid {m : Nat} (v : Perm m) (t : Fin (m - 1))
    (ht : (v.inv ⟨t.val + 1, by omega⟩).val < (v.inv ⟨t.val, by omega⟩).val)
    (C : Perm m → Hecke m)
    (hsup : ∀ y, invLen y < invLen v → ∀ u, ¬ BruhatLe u y → C y u = polyZero)
    (hdiag : ∀ y, invLen y < invLen v → C y y = polyOne)
    (hdeg : ∀ y, invLen y < invLen v → ∀ u, BruhatLe u y → u ≠ y → ∀ k, 2 * k ≥ invLen y - invLen u → C y u k = 0)
    (hbar : ∀ y, invLen y < invLen v → qBarH (invLen y) (C y) = C y) :
    let tv := swapLeft v t
    let term (z : Perm m) : Hecke m :=
      if BruhatLe z tv ∧ z ≠ tv ∧ (invLen tv - invLen z) % 2 = 1 ∧
         (z.inv ⟨t.val + 1, by omega⟩).val < (z.inv ⟨t.val, by omega⟩).val then
        let μ := C tv z ((invLen tv - invLen z - 1) / 2)
        let sh := (invLen v - invLen z) / 2
        fun u => polyScale μ (polyShift sh (C z u))
      else fun _ => polyZero
    let H : Hecke m := fun u => polySub (mulCPrimeLeft (C tv) t u) (permSum fun z => term z u)
    (∀ u, ¬ BruhatLe u v → H u = polyZero) ∧
    H v = polyOne ∧
    (∀ u, BruhatLe u v → u ≠ v → ∀ k, 2 * k ≥ invLen v - invLen u → H u k = 0) ∧
    qBarH (invLen v) H = H := by
  intro tv term H
  have hlen_tv : invLen tv + 1 = invLen v := invLen_swapLeft_lt v t ht
  have htv_lt : invLen tv < invLen v := by omega
  have hsym : ∀ p : Perm m, (swapLeft p t).symm = swapAdj p.symm t := fun _ => Perm.ext fun _ => rfl
  have hlift_up : ∀ u, BruhatLe u tv → BruhatLe u v ∧ BruhatLe (swapLeft u t) v := by
    intro u hu
    have hu' : BruhatLe u.symm (swapAdj v.symm t) := by rw [← hsym v]; exact bruhatLe_symm.mp hu
    have h1 := lifting_right_up_of_down t hu' ht
    refine ⟨bruhatLe_symm.mpr h1.1, bruhatLe_symm.mpr ?_⟩
    rw [hsym u]; exact h1.2
  have hlift_both : ∀ u, BruhatLe u v →
      (u.inv ⟨t.val + 1, by omega⟩).val < (u.inv ⟨t.val, by omega⟩).val →
      BruhatLe (swapLeft u t) tv := fun u huv hud => by
    apply bruhatLe_symm.mpr; rw [hsym u, hsym v]
    exact lifting_right_both_down t (bruhatLe_symm.mp huv) hud ht
  have hlift_asc : ∀ u, BruhatLe u v →
      (u.inv ⟨t.val, by omega⟩).val < (u.inv ⟨t.val + 1, by omega⟩).val →
      BruhatLe u tv := fun u huv hua => by
    apply bruhatLe_symm.mpr; rw [hsym v]
    exact (lifting_right t (bruhatLe_symm.mp huv) hua ht).2
  have htv_le_v : BruhatLe tv v := by
    apply bruhatLe_symm.mpr; rw [hsym v]
    exact bruhatLe_swapAdj_of_gt v.symm t ht
  have htv_deg : ∀ y k, k > invLen tv - invLen y → C tv y k = 0 := by
    intro y k hk
    by_cases hyv : BruhatLe y tv
    · by_cases hy : y = tv
      · rw [hy, hdiag tv htv_lt]; unfold polyOne
        have hk0 : k ≠ 0 := by rw [hy] at hk; omega
        simp [hk0]
      · exact hdeg tv htv_lt y hyv hy k (by omega)
    · rw [hsup tv htv_lt y hyv]; rfl
  have htv_sup : ∀ y, invLen y > invLen tv → C tv y = polyZero := by
    intro y hy; apply hsup tv htv_lt y; intro hle; have := invLen_le_of_bruhatLe hle; omega
  have hterm_z : ∀ z, (term z = fun _ => polyZero) ∨
      (BruhatLe z tv ∧ z ≠ tv ∧ invLen z < invLen tv ∧ (invLen tv - invLen z) % 2 = 1 ∧
       (z.inv ⟨t.val + 1, by omega⟩).val < (z.inv ⟨t.val, by omega⟩).val ∧
       term z = fun u => polyScale (C tv z ((invLen tv - invLen z - 1) / 2))
                  (polyShift ((invLen v - invLen z) / 2) (C z u))) := by
    intro z
    by_cases hcond : BruhatLe z tv ∧ z ≠ tv ∧ (invLen tv - invLen z) % 2 = 1 ∧
        (z.inv ⟨t.val + 1, by omega⟩).val < (z.inv ⟨t.val, by omega⟩).val
    · right
      have hlen_z : invLen z < invLen tv := by
        have hle := invLen_le_of_bruhatLe hcond.1
        by_cases he : invLen z = invLen tv
        · exact False.elim (hcond.2.1 (eq_of_bruhatLe_of_len_eq hcond.1 he))
        · omega
      refine ⟨hcond.1, hcond.2.1, hlen_z, hcond.2.2.1, hcond.2.2.2, ?_⟩
      funext u; dsimp only [term]; rw [ite_pos hcond]
    · left; funext u; dsimp only [term]; rw [ite_neg hcond]
  have hH_sup : ∀ u, ¬ BruhatLe u v → H u = polyZero := by
    intro u hu
    have hc1 : mulCPrimeLeft (C tv) t u = polyZero := by
      rw [mulCPrimeLeft_eq]
      have h1 : ¬ BruhatLe u tv := fun hle => hu (hlift_up u hle).1
      have h2 : ¬ BruhatLe (swapLeft u t) tv := fun hle => by
        have := (hlift_up (swapLeft u t) hle).2; rw [swapLeft_invol] at this; exact hu this
      rw [hsup tv htv_lt u h1, hsup tv htv_lt (swapLeft u t) h2]
      by_cases hd : (u.inv ⟨t.val, by omega⟩).val > (u.inv ⟨t.val + 1, by omega⟩).val <;>
        simp [hd, polyShift_zero, polyAdd_zero]
    have hc2 : permSum (fun z => term z u) = polyZero := by
      rw [← permSum_zero]; apply permSum_eq_of_eq; intro z
      rcases hterm_z z with hz0 | ⟨hzv, _, hzl, _, _, hzeq⟩
      · rw [hz0]
      · rw [hzeq]; dsimp only
        have huz : ¬ BruhatLe u z := fun hle => hu (bruhatLe_trans hle (bruhatLe_trans hzv htv_le_v))
        rw [hsup z (by omega) u huz, polyShift_zero]
        apply poly_ext; intro k; simp [polyScale, polyZero]
    show polySub (mulCPrimeLeft (C tv) t u) (permSum fun z => term z u) = polyZero
    rw [hc1, hc2]; apply poly_ext; intro k; simp [polySub, polyZero]
  have hH_diag : H v = polyOne := by
    have hc1 : mulCPrimeLeft (C tv) t v = polyOne := by
      rw [mulCPrimeLeft_eq]; simp only [ht, ite_true]
      have hnv : ¬ BruhatLe v tv := fun hle => by have := invLen_le_of_bruhatLe hle; omega
      rw [hsup tv htv_lt v hnv, hdiag tv htv_lt, polyShift_zero, polyAdd_zero]
    have hc2 : permSum (fun z => term z v) = polyZero := by
      rw [← permSum_zero]; apply permSum_eq_of_eq; intro z
      rcases hterm_z z with hz0 | ⟨_, _, hzl, _, _, hzeq⟩
      · rw [hz0]
      · rw [hzeq]; dsimp only
        have hnv : ¬ BruhatLe v z := fun hle => by have := invLen_le_of_bruhatLe hle; omega
        rw [hsup z (by omega) v hnv, polyShift_zero]
        apply poly_ext; intro k; simp [polyScale, polyZero]
    show polySub (mulCPrimeLeft (C tv) t v) (permSum fun z => term z v) = polyOne
    rw [hc1, hc2]; apply poly_ext; intro k; simp [polySub, polyZero]
  have hH_deg : ∀ u, BruhatLe u v → u ≠ v → ∀ k, 2 * k ≥ invLen v - invLen u → H u k = 0 := by
    intro u huv hne k hk
    have hlu_lt : invLen u < invLen v := by
      have hle := invLen_le_of_bruhatLe huv
      by_cases he : invLen u = invLen v
      · exact False.elim (hne (eq_of_bruhatLe_of_len_eq huv he))
      · omega
    have hsum_eq : (permSum fun z => term z u) k = term u u k := by
      have h0 : ∀ z, z ≠ u → term z u k = 0 := by
        intro z hzu
        rcases hterm_z z with hz0 | ⟨_, _, hzl, _, _, hzeq⟩
        · rw [hz0]; rfl
        · rw [hzeq]; unfold polyScale polyShift
          by_cases hsh : k < (invLen v - invLen z) / 2
          · simp [hsh]
          · simp only [hsh, ite_false]
            by_cases huz : BruhatLe u z
            · rw [hdeg z (by omega) u huz hzu.symm _ (by omega)]; simp
            · rw [hsup z (by omega) u huz]; simp [polyZero]
      rw [permSum_apply]
      suffices hsng : ∀ (l : List (Perm m)), l.Nodup → u ∈ l →
          l.foldl (fun acc z => acc + term z u k) 0 = term u u k from
        hsng (allPerms m) (allPerms_nodup m) (allPerms_complete m u)
      intro l hnd hm; induction l with
      | nil => cases hm
      | cons a tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
        simp only [List.foldl_cons, Int.zero_add]; rw [foldl_int_add_init]
        rcases List.mem_cons.mp hm with rfl | hmt
        · rw [foldl_int_zero tl _ (fun z hz => h0 z (fun e => hnot (e ▸ hz))), Int.add_zero]
        · rw [h0 a (fun e => hnot (e ▸ hmt)), Int.zero_add, ih hndt hmt]
    show mulCPrimeLeft (C tv) t u k - (permSum fun z => term z u) k = 0
    rw [hsum_eq, mulCPrimeLeft_eq]
    by_cases hud : (u.inv ⟨t.val + 1, by omega⟩).val < (u.inv ⟨t.val, by omega⟩).val
    · have hlen_tu : invLen (swapLeft u t) + 1 = invLen u := invLen_swapLeft_lt u t hud
      have htu_le : BruhatLe (swapLeft u t) tv := hlift_both u huv hud
      have htu_ne : swapLeft u t ≠ tv := fun he => hne (by
        have := congrArg (fun q => swapLeft q t) he; rwa [swapLeft_invol, swapLeft_invol] at this)
      have hc_tu : C tv (swapLeft u t) k = 0 := hdeg tv htv_lt (swapLeft u t) htu_le htu_ne k (by omega)
      simp only [hud, ite_true, polyAdd, hc_tu, Int.zero_add]
      by_cases hutv : BruhatLe u tv
      · by_cases hutv_eq : u = tv
        · have hnd_tv := not_of_iff_not (swapLeft_desc_flip v t) ht
          rw [hutv_eq] at hud; exact False.elim (hnd_tv hud)
        · by_cases hodd : (invLen tv - invLen u) % 2 = 1
          · have hcond : BruhatLe u tv ∧ u ≠ tv ∧ (invLen tv - invLen u) % 2 = 1 ∧
                (u.inv ⟨t.val + 1, by omega⟩).val < (u.inv ⟨t.val, by omega⟩).val :=
              ⟨hutv, hutv_eq, hodd, hud⟩
            have htu : term u u k =
                polyScale (C tv u ((invLen tv - invLen u - 1) / 2))
                  (polyShift ((invLen v - invLen u) / 2) (C u u)) k := by
              dsimp only [term]; rw [ite_pos hcond]
            rw [htu, hdiag u hlu_lt]; unfold polyScale polyShift polyOne
            by_cases hk_eq : k = (invLen v - invLen u) / 2
            · have hk_pos : ¬ (k < 1) := by omega
              have hlt_sh : ¬ (k < (invLen v - invLen u) / 2) := by omega
              have hsub0 : k - (invLen v - invLen u) / 2 = 0 := by omega
              have hidx : k - 1 = (invLen tv - invLen u - 1) / 2 := by omega
              simp only [hk_pos, hlt_sh, hsub0, hidx, ite_false, ite_true, Int.mul_one]; omega
            · have hk_pos : ¬ (k < 1) := by omega
              have hlt_sh : ¬ (k < (invLen v - invLen u) / 2) := by omega
              have hsub_ne : k - (invLen v - invLen u) / 2 ≠ 0 := by omega
              simp only [hk_pos, hlt_sh, hsub_ne, ite_false, Int.mul_zero]
              rw [hdeg tv htv_lt u hutv hutv_eq (k - 1) (by omega)]; rfl
          · have htu0 : term u u k = 0 := by dsimp only [term]; simp [hodd, polyZero]
            rw [htu0, Int.sub_zero]; unfold polyShift
            by_cases hk0 : k < 1
            · simp [hk0]
            · simp only [hk0, ite_false]; exact hdeg tv htv_lt u hutv hutv_eq (k - 1) (by omega)
      · have htu0 : term u u k = 0 := by dsimp only [term]; simp [hutv, polyZero]
        rw [htu0, hsup tv htv_lt u hutv, polyShift_zero]; rfl
    · have htu0 : term u u k = 0 := by dsimp only [term]; simp [hud, polyZero]
      rw [htu0, Int.sub_zero]
      have hne_u : (u.inv ⟨t.val, by omega⟩).val ≠ (u.inv ⟨t.val + 1, by omega⟩).val := by
        intro e; have := congrArg u.f (Fin.ext e); rw [u.right_inv, u.right_inv] at this
        have := congrArg Fin.val this; dsimp at this; omega
      have hu_lt : (u.inv ⟨t.val, by omega⟩).val < (u.inv ⟨t.val + 1, by omega⟩).val := by omega
      have hutv : BruhatLe u tv := hlift_asc u huv hu_lt
      have hlen_tu : invLen (swapLeft u t) = invLen u + 1 := invLen_swapLeft_gt u t hu_lt
      have h1 : C tv u k = 0 := by
        by_cases he : u = tv
        · rw [he, hdiag tv htv_lt]; unfold polyOne
          have hk0 : k ≠ 0 := by rw [he] at hk; omega
          simp [hk0]
        · exact hdeg tv htv_lt u hutv he k (by omega)
      have h2 : polyShift 1 (C tv (swapLeft u t)) k = 0 := by
        unfold polyShift
        by_cases hk0 : k < 1
        · simp [hk0]
        · simp only [hk0, ite_false]
          by_cases htu_le : BruhatLe (swapLeft u t) tv
          · by_cases he : swapLeft u t = tv
            · exact False.elim (hne (by
                have := congrArg (fun q => swapLeft q t) he; rwa [swapLeft_invol, swapLeft_invol] at this))
            · exact hdeg tv htv_lt (swapLeft u t) htu_le he (k - 1) (by omega)
          · rw [hsup tv htv_lt (swapLeft u t) htu_le]; rfl
      simp only [hud, ite_false, polyAdd, h1, h2]; rfl
  have hH_bar : qBarH (invLen v) H = H := by
    have hbar1 : qBarH (invLen v) (mulCPrimeLeft (C tv) t) = mulCPrimeLeft (C tv) t := by
      rw [← hlen_tv, qBarH_mulCPrimeLeft (invLen tv) (C tv) t htv_deg htv_sup, hbar tv htv_lt]
    have hbar2 : qBarH (invLen v) (fun u => permSum fun z => term z u) =
        fun u => permSum fun z => term z u := by
      rw [qBarH_permSum]; funext u; apply permSum_eq_of_eq; intro z
      rcases hterm_z z with hz0 | ⟨hzv, hzne, hzl, hodd, _, hzeq⟩
      · rw [hz0]; unfold qBarH
        rw [permSum_eq_of_eq _ (fun _ => polyZero) (fun y => by dsimp only; rw [polyRev_zero, polyMul_zero_left]), permSum_zero]
      · rw [hzeq]
        have hz_deg : ∀ y k, k > invLen z - invLen y → C z y k = 0 := by
          intro y k hk
          by_cases hyz : BruhatLe y z
          · by_cases hy : y = z
            · rw [hy, hdiag z (by omega)]; unfold polyOne
              have hk0 : k ≠ 0 := by rw [hy] at hk; omega
              simp [hk0]
            · exact hdeg z (by omega) y hyz hy k (by omega)
          · rw [hsup z (by omega) y hyz]; rfl
        have hz_sup : ∀ y, invLen y > invLen z → C z y = polyZero := by
          intro y hy; apply hsup z (by omega) y; intro hle; have := invLen_le_of_bruhatLe hle; omega
        have heq_d : invLen v = invLen z + 2 * ((invLen v - invLen z) / 2) := by omega
        have hbar_z := qBarH_shift_scale (invLen z) ((invLen v - invLen z) / 2)
          (C tv z ((invLen tv - invLen z - 1) / 2)) (C z) hz_deg hz_sup
        rw [← heq_d, hbar z (by omega)] at hbar_z
        exact congrFun hbar_z u
    show qBarH (invLen v) (fun u => polySub (mulCPrimeLeft (C tv) t u) (permSum fun z => term z u)) = H
    rw [qBarH_sub, hbar1, hbar2]
  exact ⟨hH_sup, hH_diag, hH_deg, hH_bar⟩

/-- Existence of Kazhdan–Lusztig polynomials `IsKLFamily m P` for every `m : Nat`! -/
theorem kl_exists (m : Nat) : ∃ P : Perm m → Perm m → Poly, IsKLFamily m P := by
  -- Build by induction on `N`: a function `C : Perm m → Hecke m` valid for all `v` with `invLen v ≤ N`!
  have hbuild : ∀ N : Nat, ∃ C : Perm m → Hecke m,
      (∀ v, invLen v ≤ N → ∀ u, ¬ BruhatLe u v → C v u = polyZero) ∧
      (∀ v, invLen v ≤ N → C v v = polyOne) ∧
      (∀ v, invLen v ≤ N → ∀ u, BruhatLe u v → u ≠ v → ∀ k, 2 * k ≥ invLen v - invLen u → C v u k = 0) ∧
      (∀ v, invLen v ≤ N → qBarH (invLen v) (C v) = C v) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun _ => basisT (Perm.id m), ?_, ?_, ?_, ?_⟩
      · intro v hv u hu
        have hvid := (invLen_eq_zero_iff v).mp (Nat.eq_zero_of_le_zero hv)
        subst hvid
        have hne : u ≠ Perm.id m := fun e => hu (e ▸ bruhatLe_refl _)
        simp [basisT, hne]
      · intro v hv
        have hvid := (invLen_eq_zero_iff v).mp (Nat.eq_zero_of_le_zero hv)
        subst hvid; simp [basisT]
      · intro v hv u huv hne
        have hvid := (invLen_eq_zero_iff v).mp (Nat.eq_zero_of_le_zero hv)
        subst hvid; exact False.elim (hne (bruhatLe_antisymm huv (bruhatLe_id_left u)))
      · intro v hv
        have hvid := (invLen_eq_zero_iff v).mp (Nat.eq_zero_of_le_zero hv)
        subst hvid
        funext u; unfold qBarH
        rw [permSum_single (Perm.id m)]
        · have h0 : qBarT (Perm.id m) = basisT (Perm.id m) := by unfold qBarT; rw [invLen_id]; rfl
          rw [invLen_id, h0]
          have hrev1 : polyRev 0 (basisT (Perm.id m) (Perm.id m)) = polyOne := by
            apply poly_ext; intro k; simp [basisT, polyRev, polyOne]
          rw [hrev1, polyMul_one_left]
        · intro y hy; simp [basisT, hy, polyRev_zero, polyMul_zero_left]
    | succ N ih =>
      obtain ⟨C, hsup, hdiag, hdeg, hbar⟩ := ih
      let C' : Perm m → Hecke m := fun v =>
        if invLen v ≤ N then C v
        else match firstDescent v with
          | none => C v
          | some s =>
            let vs := swapAdj v s
            let term (z : Perm m) : Hecke m :=
              if BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
                 (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
                fun u => polyScale (C vs z ((invLen vs - invLen z - 1) / 2))
                           (polyShift ((invLen v - invLen z) / 2) (C z u))
              else fun _ => polyZero
            fun u => polySub (mulCPrimeRight (C vs) s u) (permSum fun z => term z u)
      have hstep_ok : ∀ v, invLen v = N + 1 →
          (∀ u, ¬ BruhatLe u v → C' v u = polyZero) ∧
          C' v v = polyOne ∧
          (∀ u, BruhatLe u v → u ≠ v → ∀ k, 2 * k ≥ invLen v - invLen u → C' v u k = 0) ∧
          qBarH (invLen v) (C' v) = C' v := by
        intro v hv
        have hnot : ¬ (invLen v ≤ N) := by omega
        cases hfd : firstDescent v with
        | none =>
          have hvid := (firstDescent_none_iff v).mp hfd
          rw [hvid, invLen_id] at hv; omega
        | some s =>
          have hs := firstDescent_some_spec hfd
          have hC'v : C' v = fun u => polySub (mulCPrimeRight (C (swapAdj v s)) s u)
              (permSum fun z =>
                (if BruhatLe z (swapAdj v s) ∧ z ≠ swapAdj v s ∧ (invLen (swapAdj v s) - invLen z) % 2 = 1 ∧
                    (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
                  fun w => polyScale (C (swapAdj v s) z ((invLen (swapAdj v s) - invLen z - 1) / 2))
                             (polyShift ((invLen v - invLen z) / 2) (C z w))
                else fun _ => polyZero) u) := by
            funext u; dsimp only [C']; simp only [hnot, hfd, ite_false]
          rw [hC'v]
          exact kl_right_step_valid v s hs C
            (fun y hy => hsup y (by omega))
            (fun y hy => hdiag y (by omega))
            (fun y hy => hdeg y (by omega))
            (fun y hy => hbar y (by omega))
      refine ⟨C', ?_, ?_, ?_, ?_⟩
      · intro v hv
        by_cases hle : invLen v ≤ N
        · have : C' v = C v := by dsimp only [C']; simp [hle]
          rw [this]; exact hsup v hle
        · exact (hstep_ok v (by omega)).1
      · intro v hv
        by_cases hle : invLen v ≤ N
        · have : C' v = C v := by dsimp only [C']; simp [hle]
          rw [this]; exact hdiag v hle
        · exact (hstep_ok v (by omega)).2.1
      · intro v hv
        by_cases hle : invLen v ≤ N
        · have : C' v = C v := by dsimp only [C']; simp [hle]
          rw [this]; exact hdeg v hle
        · exact (hstep_ok v (by omega)).2.2.1
      · intro v hv
        by_cases hle : invLen v ≤ N
        · have : C' v = C v := by dsimp only [C']; simp [hle]
          rw [this]; exact hbar v hle
        · exact (hstep_ok v (by omega)).2.2.2
  -- Max inversion length in `S_m` is `m * m`!
  have hmax : ∀ v : Perm m, invLen v ≤ m * m := by
    intro v
    rw [invLen_eq_sum_pairs]
    have h1 := List.countP_le_length (l := (List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j))
      (p := fun ij => decide (ij.1.val < ij.2.val ∧ (v.f ij.2).val < (v.f ij.1).val))
    have hlen : ((List.finRange m).flatMap fun i => (List.finRange m).map fun j => (i, j)).length = m * m := by
      have aux : ∀ (l : List (Fin m)), (l.flatMap fun i => (List.finRange m).map fun j => (i, j)).length = l.length * m := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih, List.length_cons]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [aux, List.length_finRange]
    rw [hlen] at h1
    exact h1
  obtain ⟨C, hsup, hdiag, hdeg, hbar⟩ := hbuild (m * m)
  refine ⟨fun u v => C v u, fun u v huv => hsup v (hmax v) u huv,
    fun v => hdiag v (hmax v),
    fun u v huv hne k hk => hdeg v (hmax v) u huv hne k hk,
    fun u v => congrFun (hbar v (hmax v)) u⟩

/-- Right-descent recurrence for ANY `P` satisfying `IsKLFamily m P` and ANY right descent `s` of `v`! -/
theorem kl_right_recurrence {m : Nat} {P : Perm m → Perm m → Poly} (hKL : IsKLFamily m P)
    (v : Perm m) (s : Fin (m - 1))
    (hs : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val) (u : Perm m) :
    let vs := swapAdj v s
    P u v = polySub (mulCPrimeRight (fun y => P y vs) s u)
      (permSum fun z =>
        if BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
           (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
          polyScale (P z vs ((invLen vs - invLen z - 1) / 2))
            (polyShift ((invLen v - invLen z) / 2) (P u z))
        else polyZero) := by
  rcases hKL with ⟨hsup, hdiag, hdeg, hbar⟩
  intro vs
  let term (z : Perm m) : Hecke m :=
    if BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
       (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
      fun w => polyScale (P z vs ((invLen vs - invLen z - 1) / 2))
                 (polyShift ((invLen v - invLen z) / 2) (P w z))
    else fun _ => polyZero
  let H : Hecke m := fun w => polySub (mulCPrimeRight (fun y => P y vs) s w) (permSum fun z => term z w)
  have ⟨hH_sup, hH_diag, hH_deg, hH_bar⟩ :=
    kl_right_step_valid v s hs (fun y w => P w y)
      (fun y _ w hw => hsup w y hw)
      (fun y _ => hdiag y)
      (fun y _ w hw hne => hdeg w y hw hne)
      (fun y _ => funext fun w => hbar w y)
  have hH_sup' : ∀ w, ¬ BruhatLe w v → H w = polyZero := hH_sup
  have hH_diag' : H v = polyOne := hH_diag
  have hH_deg' : ∀ w, BruhatLe w v → w ≠ v → ∀ k, 2 * k ≥ invLen v - invLen w → H w k = 0 := hH_deg
  have hH_bar' : qBarH (invLen v) H = H := hH_bar
  let D : Hecke m := fun w => polySub (P w v) (H w)
  have hD0 : ∀ w, D w = polyZero := by
    apply kl_bar_unique v D
    · intro w hw; dsimp only [D]; rw [hsup w v hw, hH_sup' w hw]; apply poly_ext; intro k; simp [polySub, polyZero]
    · dsimp only [D]; rw [hdiag v, hH_diag']; apply poly_ext; intro k; simp [polySub, polyZero]
    · intro w hw hne k hk; dsimp only [D, polySub]; rw [hdeg w v hw hne k hk, hH_deg' w hw hne k hk]; rfl
    · dsimp only [D]; rw [qBarH_sub, hH_bar']
      have hPv : qBarH (invLen v) (fun w => P w v) = fun w => P w v := funext fun w => hbar w v
      rw [hPv]
  have hu0 := hD0 u
  apply poly_ext; intro k
  have hk := congrFun hu0 k
  dsimp only [D, H, polySub, polyZero] at hk
  have hterm_eq : (permSum fun z => term z u) k =
      (permSum fun z =>
        if BruhatLe z vs ∧ z ≠ vs ∧ (invLen vs - invLen z) % 2 = 1 ∧
           (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
          polyScale (P z vs ((invLen vs - invLen z - 1) / 2))
            (polyShift ((invLen v - invLen z) / 2) (P u z))
        else polyZero) k :=
    congrFun (permSum_eq_of_eq _ _ (fun z => by dsimp only [term]; split <;> rfl)) k
  rw [hterm_eq] at hk; unfold polySub; omega

/-- Right-descent invariance: if `s ∈ D_R(v)` then `P (swapAdj u s) v = P u v` for ALL `u`! -/
theorem kl_right_invariance {m : Nat} {P : Perm m → Perm m → Poly} (hKL : IsKLFamily m P)
    (v : Perm m) (s : Fin (m - 1))
    (hs : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val) (u : Perm m) :
    P (swapAdj u s) v = P u v := by
  suffices h : ∀ d (v : Perm m), invLen v = d → ∀ (s : Fin (m - 1)),
      (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val → ∀ u,
      P (swapAdj u s) v = P u v from h (invLen v) v rfl s hs u
  intro d
  have hstrong : ∀ N (d : Nat), d ≤ N → ∀ (v : Perm m), invLen v = d → ∀ (s : Fin (m - 1)),
      (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val → ∀ u,
      P (swapAdj u s) v = P u v := by
    intro N; induction N with
    | zero =>
      intro d hd v hv s hs; have := invLen_swapAdj_lt v s hs; omega
    | succ N ih =>
      intro d hd v hv s hs u
      rw [kl_right_recurrence hKL v s hs (swapAdj u s), kl_right_recurrence hKL v s hs u]
      rw [mulCPrimeRight_sym]
      congr 1
      apply permSum_eq_of_eq; intro z
      by_cases hcond : BruhatLe z (swapAdj v s) ∧ z ≠ swapAdj v s ∧
          (invLen (swapAdj v s) - invLen z) % 2 = 1 ∧
          (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val
      · simp only [hcond]
        have hlen_vs := invLen_swapAdj_lt v s hs
        have hlen_z := invLen_le_of_bruhatLe hcond.1
        rw [ih (invLen z) (by omega) z rfl s hcond.2.2.2 u]
      · simp only [hcond, ite_false]
  exact hstrong d d (Nat.le_refl _)

/-- Left-descent invariance: if `t ∈ D_L(v)` then `P (swapLeft u t) v = P u v` for ALL `u`! -/
theorem kl_left_invariance {m : Nat} {P : Perm m → Perm m → Poly} (hKL : IsKLFamily m P)
    (v : Perm m) (t : Fin (m - 1))
    (ht : (v.inv ⟨t.val + 1, by omega⟩).val < (v.inv ⟨t.val, by omega⟩).val) (u : Perm m) :
    P (swapLeft u t) v = P u v := by
  have hleft_rec : ∀ (v : Perm m) (t : Fin (m - 1)),
      (v.inv ⟨t.val + 1, by omega⟩).val < (v.inv ⟨t.val, by omega⟩).val → ∀ u,
      P u v = polySub (mulCPrimeLeft (fun y => P y (swapLeft v t)) t u)
        (permSum fun z =>
          if BruhatLe z (swapLeft v t) ∧ z ≠ swapLeft v t ∧
             (invLen (swapLeft v t) - invLen z) % 2 = 1 ∧
             (z.inv ⟨t.val + 1, by omega⟩).val < (z.inv ⟨t.val, by omega⟩).val then
            polyScale (P z (swapLeft v t) ((invLen (swapLeft v t) - invLen z - 1) / 2))
              (polyShift ((invLen v - invLen z) / 2) (P u z))
          else polyZero) := by
    rcases hKL with ⟨hsup, hdiag, hdeg, hbar⟩
    intro v t ht u
    let tv := swapLeft v t
    let term (z : Perm m) : Hecke m :=
      if BruhatLe z tv ∧ z ≠ tv ∧ (invLen tv - invLen z) % 2 = 1 ∧
         (z.inv ⟨t.val + 1, by omega⟩).val < (z.inv ⟨t.val, by omega⟩).val then
        fun w => polyScale (P z tv ((invLen tv - invLen z - 1) / 2))
                   (polyShift ((invLen v - invLen z) / 2) (P w z))
      else fun _ => polyZero
    let H : Hecke m := fun w => polySub (mulCPrimeLeft (fun y => P y tv) t w) (permSum fun z => term z w)
    have ⟨hH_sup, hH_diag, hH_deg, hH_bar⟩ :=
      kl_left_step_valid v t ht (fun y w => P w y)
        (fun y _ w hw => hsup w y hw) (fun y _ => hdiag y)
        (fun y _ w hw hne => hdeg w y hw hne) (fun y _ => funext fun w => hbar w y)
    have hH_sup' : ∀ w, ¬ BruhatLe w v → H w = polyZero := hH_sup
    have hH_diag' : H v = polyOne := hH_diag
    have hH_deg' : ∀ w, BruhatLe w v → w ≠ v → ∀ k, 2 * k ≥ invLen v - invLen w → H w k = 0 := hH_deg
    have hH_bar' : qBarH (invLen v) H = H := hH_bar
    let D : Hecke m := fun w => polySub (P w v) (H w)
    have hD0 : ∀ w, D w = polyZero := by
      apply kl_bar_unique v D
      · intro w hw; dsimp only [D]; rw [hsup w v hw, hH_sup' w hw]; apply poly_ext; intro k; simp [polySub, polyZero]
      · dsimp only [D]; rw [hdiag v, hH_diag']; apply poly_ext; intro k; simp [polySub, polyZero]
      · intro w hw hne k hk; dsimp only [D, polySub]; rw [hdeg w v hw hne k hk, hH_deg' w hw hne k hk]; rfl
      · dsimp only [D]; rw [qBarH_sub, hH_bar']; rw [show qBarH (invLen v) (fun w => P w v) = fun w => P w v from funext fun w => hbar w v]
    have hu0 := hD0 u
    apply poly_ext; intro k
    have hk := congrFun hu0 k
    dsimp only [D, H, polySub, polyZero] at hk
    have hterm_eq : (permSum fun z => term z u) k =
        (permSum fun z =>
          if BruhatLe z tv ∧ z ≠ tv ∧ (invLen tv - invLen z) % 2 = 1 ∧
             (z.inv ⟨t.val + 1, by omega⟩).val < (z.inv ⟨t.val, by omega⟩).val then
            polyScale (P z tv ((invLen tv - invLen z - 1) / 2))
              (polyShift ((invLen v - invLen z) / 2) (P u z))
          else polyZero) k :=
      congrFun (permSum_eq_of_eq _ _ (fun z => by dsimp only [term]; split <;> rfl)) k
    rw [hterm_eq] at hk; dsimp only [tv] at hk; unfold polySub; omega
  have hstrong : ∀ N (d : Nat), d ≤ N → ∀ (v : Perm m), invLen v = d → ∀ (t : Fin (m - 1)),
      (v.inv ⟨t.val + 1, by omega⟩).val < (v.inv ⟨t.val, by omega⟩).val → ∀ u,
      P (swapLeft u t) v = P u v := by
    intro N; induction N with
    | zero => intro d hd v hv t ht; have := invLen_swapLeft_lt v t ht; omega
    | succ N ih =>
      intro d hd v hv t ht u
      rw [hleft_rec v t ht (swapLeft u t), hleft_rec v t ht u, mulCPrimeLeft_sym]
      congr 1; apply permSum_eq_of_eq; intro z
      by_cases hcond : BruhatLe z (swapLeft v t) ∧ z ≠ swapLeft v t ∧
          (invLen (swapLeft v t) - invLen z) % 2 = 1 ∧
          (z.inv ⟨t.val + 1, by omega⟩).val < (z.inv ⟨t.val, by omega⟩).val
      · simp only [hcond]
        have hlen_tv := invLen_swapLeft_lt v t ht
        have hlen_z := invLen_le_of_bruhatLe hcond.1
        rw [ih (invLen z) (by omega) z rfl t hcond.2.2.2 u]
      · simp only [hcond, ite_false]
  exact hstrong (invLen v) (invLen v) (Nat.le_refl _) v rfl t ht u

/-- Necessary descent conditions for `μ(z, v) ≠ 0` when `invLen v - invLen z ≥ 3` is odd (Warrington Fact 5)! -/
theorem mu_zero_of_missing_right_descent {m : Nat} {P : Perm m → Perm m → Poly} (hKL : IsKLFamily m P)
    {z v : Perm m} (hzv : BruhatLe z v) (hgap : invLen v - invLen z ≥ 3)
    (hodd : (invLen v - invLen z) % 2 = 1)
    (s : Fin (m - 1))
    (hv : (v.f ⟨s.val + 1, by omega⟩).val < (v.f ⟨s.val, by omega⟩).val)
    (hz : (z.f ⟨s.val, by omega⟩).val < (z.f ⟨s.val + 1, by omega⟩).val) :
    P z v ((invLen v - invLen z - 1) / 2) = 0 := by
  rw [← kl_right_invariance hKL v s hv z]
  have hzs_le : BruhatLe (swapAdj z s) v := (lifting_right s hzv hz hv).1
  have hlen_zs : invLen (swapAdj z s) = invLen z + 1 := invLen_swapAdj_gt z s hz
  have hzs_ne : swapAdj z s ≠ v := fun e => by rw [e] at hlen_zs; omega
  exact hKL.2.2.1 (swapAdj z s) v hzs_le hzs_ne _ (by omega)

theorem mu_zero_of_missing_left_descent {m : Nat} {P : Perm m → Perm m → Poly} (hKL : IsKLFamily m P)
    {z v : Perm m} (hzv : BruhatLe z v) (hgap : invLen v - invLen z ≥ 3)
    (hodd : (invLen v - invLen z) % 2 = 1)
    (t : Fin (m - 1))
    (hv : (v.inv ⟨t.val + 1, by omega⟩).val < (v.inv ⟨t.val, by omega⟩).val)
    (hz : (z.inv ⟨t.val, by omega⟩).val < (z.inv ⟨t.val + 1, by omega⟩).val) :
    P z v ((invLen v - invLen z - 1) / 2) = 0 := by
  rw [← kl_left_invariance hKL v t hv z]
  have hsym : (swapLeft z t).symm = swapAdj z.symm t := Perm.ext fun _ => rfl
  have htz_le : BruhatLe (swapLeft z t) v := by
    apply bruhatLe_symm.mpr; rw [hsym]
    exact (lifting_right t (bruhatLe_symm.mp hzv) hz hv).1
  have hlen_tz : invLen (swapLeft z t) = invLen z + 1 := invLen_swapLeft_gt z t hz
  have htz_ne : swapLeft z t ≠ v := fun e => by rw [e] at hlen_tz; omega
  exact hKL.2.2.1 (swapLeft z t) v htz_le htz_ne _ (by omega)

/-- Constant term `P_{u, v}(0) = 1` for all `u ≤ v`, hence `P_{u, v} = 1` whenever `invLen v - invLen u ≤ 2`! -/
theorem kl_const_term_one {m : Nat} {P : Perm m → Perm m → Poly} (hKL : IsKLFamily m P)
    {u v : Perm m} (huv : BruhatLe u v) : P u v 0 = 1 := by
  suffices h : ∀ d (v u : Perm m), invLen v = d → BruhatLe u v → P u v 0 = 1 from
    h (invLen v) v u rfl huv
  intro d
  induction d with
  | zero =>
    intro v u hv huv
    have hvid := (invLen_eq_zero_iff v).mp hv
    have huid := bruhatLe_antisymm (hvid ▸ huv) (bruhatLe_id_left u)
    rw [huid, hvid, hKL.2.1]; rfl
  | succ d ih =>
    intro v u hv huv
    cases hfd : firstDescent v with
    | none =>
      have hvid := (firstDescent_none_iff v).mp hfd
      rw [hvid, invLen_id] at hv; omega
    | some s =>
      have hs := firstDescent_some_spec hfd
      have hlen_vs : invLen (swapAdj v s) = d := by have := invLen_swapAdj_lt v s hs; omega
      have hrec := congrFun (kl_right_recurrence hKL v s hs u) 0
      -- At k = 0, EVERY shifted term `polyShift sh _` with `sh ≥ 1` vanishes!
      have hsum0 : (permSum fun z =>
          if BruhatLe z (swapAdj v s) ∧ z ≠ swapAdj v s ∧ (invLen (swapAdj v s) - invLen z) % 2 = 1 ∧
             (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val then
            polyScale (P z (swapAdj v s) ((invLen (swapAdj v s) - invLen z - 1) / 2))
              (polyShift ((invLen v - invLen z) / 2) (P u z))
          else polyZero) 0 = 0 := by
        rw [permSum_apply]
        apply foldl_int_zero; intro z _
        by_cases hcond : BruhatLe z (swapAdj v s) ∧ z ≠ swapAdj v s ∧
            (invLen (swapAdj v s) - invLen z) % 2 = 1 ∧
            (z.f ⟨s.val + 1, by omega⟩).val < (z.f ⟨s.val, by omega⟩).val
        · rw [ite_pos hcond]; unfold polyScale polyShift
          have hlen_z := invLen_le_of_bruhatLe hcond.1
          have hpos : 0 < (invLen v - invLen z) / 2 := by omega
          simp [hpos]
        · rw [ite_neg hcond]; rfl
      dsimp only [polySub] at hrec
      rw [hsum0] at hrec
      rw [mulCPrimeRight_eq] at hrec
      by_cases hud : (u.f ⟨s.val + 1, by omega⟩).val < (u.f ⟨s.val, by omega⟩).val
      · simp only [hud, ite_true, polyAdd, polyShift, Nat.zero_lt_one, ite_true, Int.add_zero, Int.sub_zero] at hrec
        rw [hrec]
        exact ih (swapAdj v s) (swapAdj u s) hlen_vs (lifting_right_both_down s huv hud hs)
      · have hne : (u.f ⟨s.val, by omega⟩).val ≠ (u.f ⟨s.val + 1, by omega⟩).val := by
          intro e; have := congrArg u.inv (Fin.ext e); rw [u.left_inv, u.left_inv] at this
          have := congrArg Fin.val this; dsimp at this; omega
        have hu_lt : (u.f ⟨s.val, by omega⟩).val < (u.f ⟨s.val + 1, by omega⟩).val := by omega
        simp only [hud, ite_false, polyAdd, polyShift, Nat.zero_lt_one, ite_true, Int.zero_add, Int.sub_zero] at hrec
        rw [hrec]
        exact ih (swapAdj v s) u hlen_vs (lifting_right s huv hu_lt hs).2

theorem kl_base_le2 {m : Nat} {P : Perm m → Perm m → Poly} (hKL : IsKLFamily m P)
    {u v : Perm m} (huv : BruhatLe u v) (hgap : invLen v - invLen u ≤ 2) :
    P u v = polyOne := by
  by_cases heq : u = v
  · rw [heq]; exact hKL.2.1 v
  · apply poly_ext; intro k
    cases k with
    | zero => exact kl_const_term_one hKL huv
    | succ k =>
      unfold polyOne; simp only [Nat.succ_ne_zero, ite_false]
      exact hKL.2.2.1 u v huv heq (k + 1) (by omega)

end PatternMinerB61
