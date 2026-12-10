module

public import Init
public import MathsConjectures.Problems.PatternMinerB61.CertCheck0
public import MathsConjectures.Problems.PatternMinerB61.CertCheck1
public import MathsConjectures.Problems.PatternMinerB61.CertCheck2
public import MathsConjectures.Problems.PatternMinerB61.CertCheck3
public import MathsConjectures.Problems.PatternMinerB61.CertCheck4
public import MathsConjectures.Problems.PatternMinerB61.CertCheck5

@[expose] public section

namespace Proof
open PatternMinerB61 Spec

/-! ### Champion Counterexample to PatternMiner Conjecture B.6.1 (arXiv:2611.33966v1)

In `S_11`, let:
- `x = (1, 0, 7, 6, 5, 4, 3, 2, 10, 9, 8)` (0-based, length 19, packed = `9458109736705`)
- `w = (5, 7, 9, 10, 1, 3, 4, 0, 6, 8, 2)` (0-based, length 32, packed = `2774619236725`)

This interval `[x, w]` has:
- `x ≤ w` in Bruhat order, odd length gap `d = 32 - 19 = 13`;
- zero common entries `x(i) ≠ w(i)` for all `i ∈ Fin 11` (hence vacuously uncompressible);
- 4 cycles of `x⁻¹ ∘ w` (`{0,4}, {1,2,9,10,7}, {3,8}, {5,6}`), so `G(x,w) = (13 - 11 - 4 + 2)/2 = 0`;
- connected transposition graph for EVERY saturated Bruhat chain from `x` to `w` (explicit
  13-step chain + cut-invariance ruling out all 14 proper nonempty cycle-unions via `crossInv`);
- Kazhdan–Lusztig polynomial `P_{x,w}(q) = 1 + 12q + 49q² + 94q³ + 86q⁴ + 33q⁵ + 3q⁶`,
  so `[q^6] P_{x,w}(q) = 3 > 1`, refuting Conjecture B.6.1.
-/

private noncomputable def xPacked : Nat := 9458109736705
private noncomputable def wPacked : Nat := 2774619236725

private theorem xValid : isValidPerm xPacked = true := by decide
private theorem wValid : isValidPerm wPacked = true := by decide

private noncomputable def xW : Perm 11 := unpackPerm xPacked xValid
private noncomputable def wW : Perm 11 := unpackPerm wPacked wValid

private theorem xW_len : invLen xW = 19 := by
  rw [← invLenP_packPerm xW]; unfold xW; rw [packPerm_unpackPerm]; decide +kernel

private theorem wW_len : invLen wW = 32 := by
  rw [← invLenP_packPerm wW]; unfold wW; rw [packPerm_unpackPerm]; decide +kernel

private theorem xW_bruhat_wW : BruhatLe xW wW := by
  rw [← bruhatLeP_packPerm_iff]; unfold xW wW; rw [packPerm_unpackPerm, packPerm_unpackPerm]
  decide +kernel

private theorem xW_uncompressible_wW : Uncompressible xW wW := by
  intro i hi
  have hne : ∀ k : Fin 11, xW.f k ≠ wW.f k := by decide
  exact False.elim (hne i hi)

private theorem xW_genusZero_wW : GenusZero xW wW := by
  unfold GenusZero relPerm
  have hc : cycleCount (Perm.comp xW.symm wW) = 4 := by decide
  rw [xW_len, wW_len, hc]

private noncomputable def witnessChain : List (Fin 11 × Fin 11) :=
  [ (⟨0, by omega⟩, ⟨4, by omega⟩),
    (⟨1, by omega⟩, ⟨2, by omega⟩),
    (⟨2, by omega⟩, ⟨3, by omega⟩),
    (⟨2, by omega⟩, ⟨9, by omega⟩),
    (⟨3, by omega⟩, ⟨4, by omega⟩),
    (⟨3, by omega⟩, ⟨5, by omega⟩),
    (⟨3, by omega⟩, ⟨8, by omega⟩),
    (⟨4, by omega⟩, ⟨5, by omega⟩),
    (⟨5, by omega⟩, ⟨6, by omega⟩),
    (⟨6, by omega⟩, ⟨7, by omega⟩),
    (⟨6, by omega⟩, ⟨8, by omega⟩),
    (⟨8, by omega⟩, ⟨9, by omega⟩),
    (⟨9, by omega⟩, ⟨10, by omega⟩) ]

private noncomputable def isBruhatCoverB (u v : Perm 11) (a b : Fin 11) : Bool :=
  decide (a.val < b.val) &&
  decide ((u.f a).val < (u.f b).val) &&
  (List.finRange 11).all (fun c =>
    !(decide (a.val < c.val ∧ c.val < b.val ∧ (u.f a).val < (u.f c).val ∧ (u.f c).val < (u.f b).val))) &&
  decide (v = swapPos u a b)

private theorem isBruhatCover_of_bool {u v : Perm 11} {a b : Fin 11}
    (h : isBruhatCoverB u v a b = true) : IsBruhatCover u v a b := by
  unfold isBruhatCoverB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
             decide_eq_false_iff_not] at h
  refine ⟨h.1.1.1, h.1.1.2, fun c hac hcb ⟨h1, h2⟩ => ?_, h.2⟩
  exact h.1.2 c (List.mem_finRange c) ⟨hac, hcb, h1, h2⟩

private noncomputable def isSaturatedChainB : Perm 11 → Perm 11 → List (Fin 11 × Fin 11) → Bool
  | x, w, [] => decide (x = w)
  | x, w, (a, b) :: rest =>
    isBruhatCoverB x (swapPos x a b) a b && isSaturatedChainB (swapPos x a b) w rest

private theorem isSaturatedChain_of_bool {x w : Perm 11} {ch : List (Fin 11 × Fin 11)}
    (h : isSaturatedChainB x w ch = true) : IsSaturatedChain x w ch := by
  induction ch generalizing x with
  | nil => simpa [isSaturatedChainB, IsSaturatedChain] using h
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    simp only [isSaturatedChainB, Bool.and_eq_true] at h
    exact ⟨isBruhatCover_of_bool h.1, ih h.2⟩

private theorem witnessChain_valid : IsSaturatedChain xW wW witnessChain :=
  isSaturatedChain_of_bool (by decide)

private noncomputable def cycleCut (b0 b1 b2 b3 : Bool) (i : Fin 11) : Bool :=
  match i.val with
  | 0 | 4 => b0
  | 1 | 2 | 7 | 9 | 10 => b1
  | 3 | 8 => b2
  | _ => b3

private theorem cycleCut_crossInv_ne :
    ∀ b0 b1 b2 b3 : Bool,
      ¬ (b0 = b1 ∧ b0 = b2 ∧ b0 = b3) →
      crossInv wW (cycleCut b0 b1 b2 b3) ≠ crossInv xW (cycleCut b0 b1 b2 b3) := by
  decide

private theorem rel_steps :
    (relPerm xW wW).f ⟨0, by omega⟩ = ⟨4, by omega⟩ ∧
    (relPerm xW wW).f ⟨1, by omega⟩ = ⟨2, by omega⟩ ∧
    (relPerm xW wW).f ⟨2, by omega⟩ = ⟨9, by omega⟩ ∧
    (relPerm xW wW).f ⟨9, by omega⟩ = ⟨10, by omega⟩ ∧
    (relPerm xW wW).f ⟨10, by omega⟩ = ⟨7, by omega⟩ ∧
    (relPerm xW wW).f ⟨3, by omega⟩ = ⟨8, by omega⟩ ∧
    (relPerm xW wW).f ⟨5, by omega⟩ = ⟨6, by omega⟩ := by
  decide

private theorem xW_allChainsConnected_wW : AllChainsConnected xW wW := by
  refine ⟨⟨witnessChain, witnessChain_valid⟩, fun ch hch A ⟨iT, hiT⟩ ⟨iF, hiF⟩ => ?_⟩
  by_cases hex : ∃ e ∈ ch, A e.1 ≠ A e.2
  · exact hex
  · exfalso
    have hcut : ∀ e ∈ ch, A e.1 = A e.2 := by
      intro e he
      by_cases h : A e.1 = A e.2
      · exact h
      · exact False.elim (hex ⟨e, he, h⟩)
    have ⟨hcross, hinv⟩ := chain_disconnected_invariants hch hcut
    have ⟨hr0, hr1, hr2, hr9, hr10, hr3, hr5⟩ := rel_steps
    have hA4 : A ⟨4, by omega⟩ = A ⟨0, by omega⟩ := by rw [← hr0]; exact hinv ⟨0, by omega⟩
    have hA2 : A ⟨2, by omega⟩ = A ⟨1, by omega⟩ := by rw [← hr1]; exact hinv ⟨1, by omega⟩
    have hA9 : A ⟨9, by omega⟩ = A ⟨1, by omega⟩ := by rw [← hA2, ← hr2]; exact hinv ⟨2, by omega⟩
    have hA10 : A ⟨10, by omega⟩ = A ⟨1, by omega⟩ := by rw [← hA9, ← hr9]; exact hinv ⟨9, by omega⟩
    have hA7 : A ⟨7, by omega⟩ = A ⟨1, by omega⟩ := by rw [← hA10, ← hr10]; exact hinv ⟨10, by omega⟩
    have hA8 : A ⟨8, by omega⟩ = A ⟨3, by omega⟩ := by rw [← hr3]; exact hinv ⟨3, by omega⟩
    have hA6 : A ⟨6, by omega⟩ = A ⟨5, by omega⟩ := by rw [← hr5]; exact hinv ⟨5, by omega⟩
    have hA_eq : A = cycleCut (A ⟨0, by omega⟩) (A ⟨1, by omega⟩) (A ⟨3, by omega⟩) (A ⟨5, by omega⟩) := by
      funext k
      rcases k with ⟨kv, hk⟩
      match kv with
      | 0 => rfl
      | 1 => rfl
      | 2 => exact hA2
      | 3 => rfl
      | 4 => exact hA4
      | 5 => rfl
      | 6 => exact hA6
      | 7 => exact hA7
      | 8 => exact hA8
      | 9 => exact hA9
      | 10 => exact hA10
    have hnot_const : ¬ (A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∧
        A ⟨0, by omega⟩ = A ⟨3, by omega⟩ ∧ A ⟨0, by omega⟩ = A ⟨5, by omega⟩) := by
      rintro ⟨h01, h03, h05⟩
      have hall : ∀ k : Fin 11, A k = A ⟨0, by omega⟩ := by
        intro k; rw [hA_eq]; rcases k with ⟨kv, hk⟩
        match kv with
        | 0 | 4 => rfl
        | 1 | 2 | 7 | 9 | 10 => exact h01.symm
        | 3 | 8 => exact h03.symm
        | 5 | 6 => exact h05.symm
      have h1 := hall iT; rw [hiT] at h1
      have h2 := hall iF; rw [hiF] at h2
      rw [← h1] at h2; cases h2
    rw [hA_eq] at hcross
    exact cycleCut_crossInv_ne _ _ _ _ hnot_const hcross

private theorem dag_all_verified : ∀ nid < 1072, verifyNode dagTree nid = true := by
  intro nid hnid
  by_cases h0 : nid < 260
  · exact checkRange_sound certChunk0_ok nid (by omega) (by omega)
  · by_cases h1 : nid < 500
    · exact checkRange_sound certChunk1_ok nid (by omega) (by omega)
    · by_cases h2 : nid < 700
      · exact checkRange_sound certChunk2_ok nid (by omega) (by omega)
      · by_cases h3 : nid < 850
        · exact checkRange_sound certChunk3_ok nid (by omega) (by omega)
        · by_cases h4 : nid < 970
          · exact checkRange_sound certChunk4_ok nid (by omega) (by omega)
          · exact checkRange_sound certChunk5_ok nid (by omega) (by omega)

/-- Full disproof of PatternMiner Conjecture B.6.1 (arXiv:2611.33966v1). -/
theorem resolution : ¬ Spec.Statement := by
  intro hStmt
  obtain ⟨P, hKL⟩ := kl_exists 11
  have hle := hStmt 11 xW wW P hKL xW_bruhat_wW xW_uncompressible_wW
    xW_allChainsConnected_wW (by rw [xW_len, wW_len]) xW_genusZero_wW
  obtain ⟨hu, hv, hP⟩ := verifyDag_sound hKL dagTree 1072 dag_all_verified 1071 (by omega)
  have hroot_u : (getTree dagTree 1071).u = xPacked := by decide
  have hroot_v : (getTree dagTree 1071).v = wPacked := by decide
  have hroot_p6 : polyOfList (getTree dagTree 1071).poly 6 = 3 := by decide
  have hxu : unpackPerm (getTree dagTree 1071).u hu = xW := by
    apply Perm.ext; intro i; apply Fin.ext
    rw [← getP_packPerm _ i, ← getP_packPerm xW i, packPerm_unpackPerm]
    unfold xW; rw [packPerm_unpackPerm, hroot_u]
  have hwv : unpackPerm (getTree dagTree 1071).v hv = wW := by
    apply Perm.ext; intro i; apply Fin.ext
    rw [← getP_packPerm _ i, ← getP_packPerm wW i, packPerm_unpackPerm]
    unfold wW; rw [packPerm_unpackPerm, hroot_v]
  rw [hxu, hwv] at hP
  have hval : P xW wW 6 = 3 := by rw [hP, hroot_p6]
  rw [xW_len, wW_len] at hle
  change P xW wW 6 ≤ 1 at hle
  omega

end Proof
