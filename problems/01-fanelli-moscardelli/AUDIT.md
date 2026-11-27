# Independent Adversarial Referee Audit — Result #22 (`FanelliMoscardelliDisproof`)

- **Auditor Role:** Agent 4 (Independent Adversarial Referee)
- **Audit Date:** 2026-11-27
- **Target Claim:** Complete Lean 4.35.0 disproof (`¬ Spec.Statement`) of `FanelliMoscardelli.stability_threshold_tight` (`google-deepmind/formal-conjectures`, `FormalConjectures/Paper/ApproximatelyStableMatching.lean`; Fanelli & Moscardelli, ECAI 2025, `doi:10.3233/FAIA251234`, `hal-05368668`, Section 5).
- **Audited Artifact Paths:**
  - Spec: `lean/MathsConjectures/Problems/FanelliMoscardelliDisproof/Spec.lean`
  - Lock: `locks/FanelliMoscardelliDisproof.lock.json`
  - Proof modules: `lean/MathsConjectures/Problems/FanelliMoscardelliDisproof/{Common,Rigidity,Components,Bridges,Proof}.lean`
  - Receipt: `lean/MathsConjectures/Problems/FanelliMoscardelliDisproof/VERIFICATION_RECEIPT.json`
  - Upstream references:
    - `.candidate-artifacts/formal-conjectures/FormalConjectures/Paper/ApproximatelyStableMatching.lean`
    - `.candidate-artifacts/formal-conjectures/FormalConjecturesForMathlib/Combinatorics/Roommates.lean`

---

## Executive Verdict

| Field | Verdict |
|---|---|
| **Classification** | **`RESOLVED-LEAN`** (`DISPROVED`, local `KERNEL_OK`) |
| **Fidelity Level** | **`F2`** — Exact, faithful, bit-for-bit equivalent formalization of both the published ECAI 2025 Section 5 conjecture and upstream `FanelliMoscardelli.stability_threshold_tight` |
| **Evidence Level** | **`E2` (local)** — Fresh isolated Lean 4.35.0 build, `leanchecker --fresh` replay, zero-trust axiom/source audit, Lean non-vacuity/control proofs, and unpruned brute-force Python numerical verification all **PASS**; pending public Linux CI + `nanoda` second-kernel replay and external human/cross-model-family review |
| **Axioms Used** | Exact standard classical set: `[propext, Classical.choice, Quot.sound]` |
| **Blocking Findings** | **0** |
| **Non-Blocking Metadata Findings** | **2** (`verify_lean.py` `tools.actual` path probe quirk reporting `v4.36.0`; `CLAIM.json` `source_sha256` does not hash the local upstream `.lean` files) |

> **Honest Independence Disclosure:** Cross-model-family reviewers (Codex Ethan and Pi) hit ChatGPT quota limits during this verification cycle. Accordingly, this audit is an independent **same-model-family** adversarial verification; external cross-model-family and human mathematical review remain open obligations before any higher evidence classification.

---

## 1. Bit-for-Bit Spec Fidelity vs Upstream `formal-conjectures`

Every definition in `Spec.lean` (57 lines, `import Init` only) was audited line-by-line against `Roommates.lean` and `ApproximatelyStableMatching.lean`.

### 1.1 Definition-by-Definition Comparison

| Concept | `Spec.lean` | Upstream `Roommates.lean` / `ApproximatelyStableMatching.lean` | Equivalence Assessment |
|---|---|---|---|
| **Matchings** | `structure Matching (n : Nat)` with `val : Fin n → Fin n` and `involutive : ∀ i, val (val i) = i` (`Spec.lean:7-9`) | `abbrev Matching (α) := {μ : Equiv.Perm α // Function.Involutive μ}` specialized to `Fin n` (`Roommates.lean:39`) | **Exact canonical bijection.** Any involution `f : Fin n → Fin n` is uniquely a permutation `⟨f, f, inv, inv⟩ : Equiv.Perm (Fin n)`, and `Equiv.Perm` equality is pointwise. Fixed points represent single agents in both. |
| **Complete Profiles** | `structure CompleteProfile (n : Nat)` with `rank : Fin n → Fin n → Fin n`, `bijective : ∀ i, Injective (rank i) ∧ Surjective (rank i)`, `self_last : ∀ i, (rank i i).val + 1 = n` (`Spec.lean:14-19`) | `structure CompleteProfile (n : ℕ)` with `rank : Fin n → Equiv.Perm (Fin n)` and `self_last : ∀ i, (rank i i).val + 1 = n` (`Roommates.lean:93-97`) | **Exact canonical bijection.** `Equiv.ofBijective` maps `(rank i, bijective i)` bijectively to `Equiv.Perm (Fin n)`. `self_last` is character-for-character identical. |
| **One-Based Ranks** | `partnerRank p i j := (p.rank i j).val + 1` (`Spec.lean:23-24`) | `CompleteProfile.partnerRank p i j := (p.rank i j).val + 1` (`Roommates.lean:108-109`) | **Identical.** Singles receive rank `n`, matched partners receive ranks in `1..n-1`. |
| **`k`-Blocking Pair** | `i ≠ j ∧ μ.val i ≠ j ∧ partnerRank p i j + k ≤ partnerRank p i (μ.val i) ∧ partnerRank p j i + k ≤ partnerRank p j (μ.val j)` (`Spec.lean:29-33`) | `Roommates.IsKBlockingPair ⊤ p.partnerRank k μ i j`: `(⊤ : SimpleGraph (Fin n)).Adj i j ∧ μ.val i ≠ j ∧ rank i j + k ≤ rank i (μ.val i) ∧ rank j i + k ≤ rank j (μ.val j)` (`Roommates.lean:66-69`) | **Logically identical.** For the complete graph `⊤`, `⊤.Adj i j ↔ i ≠ j` (`SimpleGraph.top_adj`). Both use non-strict `+ k ≤` (gain at least `k` positions; at `k = 1`, equivalent to strict `<`). |
| **`k`-Stability** | `IsKStable p k μ := ∀ i j, ¬ IsKBlockingPair p k μ i j` (`Spec.lean:37-38`) | `IsKStable ⊤ p.partnerRank k μ := IsAcceptable ⊤ μ ∧ ∀ i j, ¬ IsKBlockingPair ⊤ p.partnerRank k μ i j` (`Roommates.lean:72-74`) | **Logically identical.** `IsAcceptable ⊤ μ` is `∀ i, μ i = i ∨ (⊤.Adj i (μ i))`, i.e. `∀ i, μ i = i ∨ i ≠ μ i`, which is tautologically `True` for every matching `μ`. |
| **Universal Bound & Stability Threshold `K(n)`** | `IsUniversalBound n k := 0 < k ∧ ∀ p, ∃ μ, IsKStable p k μ`; `IsStabilityThreshold n k := IsUniversalBound n k ∧ ∀ j, IsUniversalBound n j → k ≤ j` (`Spec.lean:42-48`) | `Roommates.stabilityThreshold n := Nat.find (exists_stabilityThreshold n)` where predicate is `0 < k ∧ ∀ p : CompleteProfile n, ∃ μ, IsKStable ⊤ p.partnerRank k μ` (`Roommates.lean:129-156`) | **Exact equivalence** for every `n, k : ℕ` (proof below). |
| **Conjecture Statement** | `∃ N₀ : Nat, 3 ≤ N₀ ∧ ∀ N : Nat, N₀ ≤ N → IsStabilityThreshold N ((N + 1) / 2)` (`Spec.lean:54-55`) | `∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, Roommates.stabilityThreshold N = (N + 1) / 2` (`ApproximatelyStableMatching.lean:41-43`) | **Exact logical equivalence.** `¬ Spec.Statement` implies `¬ FanelliMoscardelli.stability_threshold_tight`. |

### 1.2 Proof That `¬ Spec.Statement → ¬ FanelliMoscardelli.stability_threshold_tight`

Let `P(n, k)` denote the universal bound predicate `0 < k ∧ ∀ p, ∃ μ, IsKStable p k μ` (equivalent across `Spec` and `Roommates` via the canonical bijections above). In `Roommates.lean`, `exists_stabilityThreshold n` proves `∃ k, P(n, k)` unconditionally (witnessed by `k = n + 1` and `emptyMatching`), and `stabilityThreshold n := Nat.find (exists_stabilityThreshold n)`.

- If `Roommates.stabilityThreshold n = k`, then `P(n, k)` holds by `Nat.find_spec`, and for every `j` with `P(n, j)`, `k = Nat.find ... ≤ j` by `Nat.find_min'`. Hence `Spec.IsStabilityThreshold n k` holds.
- Conversely, if `Spec.IsStabilityThreshold n k` holds, then `stabilityThreshold n ≤ k` by `Nat.find_min'` (applied to `P(n, k)`) and `k ≤ stabilityThreshold n` by minimality of `k` (applied to `Nat.find_spec`), so `stabilityThreshold n = k`.

Therefore `∀ n k, Roommates.stabilityThreshold n = k ↔ Spec.IsStabilityThreshold n k`, and `¬ Spec.Statement` strictly refutes `FanelliMoscardelli.stability_threshold_tight` with zero edge-case gaps (including `0 < k` and non-emptiness for all `N ≥ 3`).

### 1.3 Non-Vacuity and Positive/Negative Controls Verified in Lean 4.35.0

In an isolated temporary Lean 4.35.0 file (compiled with `-DwarningAsError=true` and deleted after verification), the following control theorems were proved directly against `Spec.lean` with **zero `sorry` and zero `Classical.choice`**:

1. **Universal Non-Vacuity (`nonvacuity_all_odd`):** Constructed `canonicalProfile n : Spec.CompleteProfile n` (swapping `i` with `n - 1`) and proved `∀ m : Nat, Nonempty (Spec.CompleteProfile (2 * m + 1))` (axioms: `[propext, Quot.sound]`). The universal quantifier `∀ p : CompleteProfile (2 * m + 1)` is non-vacuous for every `m`.
2. **Sharp Negative Control at `m = 2`, `N = 5` (`not_universal_5_2`):** Constructed the explicit 5-agent profile `p5Profile : Spec.CompleteProfile 5` and exhaustively proved via `decide` over all `Fin 5 → Fin 5` involutions that `∀ μ : Spec.Matching 5, ¬ Spec.IsKStable p5Profile 2 μ`, yielding `¬ Spec.IsUniversalBound 5 2` (`K(5) ≥ 3`, axioms: `[propext, Quot.sound]`). This independently confirms in Lean 4.35.0 that the `hm : 3 ≤ m` threshold in `exists_m_stable_odd` is genuinely sharp and cannot be lowered to `m = 2`.
3. **Positive Control at `m = 2`, `N = 5`, `k = 3` (`p5_has_3stable`):** Proved `Spec.IsKStable p5Profile 3 mu5_3` for `μ = (0 1)(2 3)(4)` (axioms: `[propext, Quot.sound]`).

---

## 2. Fresh Isolated Lean 4.35.0 Replay, Axiom/Source Audit & Receipt Integrity

### 2.1 SHA-256 Hash Verification

All 9 locked and verified files match `locks/FanelliMoscardelliDisproof.lock.json` and `VERIFICATION_RECEIPT.json` byte-for-byte:

| File | Lines | SHA-256 (Independently Computed) | Matches Lock / Receipt |
|---|---:|---|---|
| `Spec.lean` | 57 | `a5d0bc1dcea9b298c2670344200d9b9d8f7302c2064436d734f51a2ca9bfc6f3` | Match (Lock + Receipt) |
| `Common.lean` | 889 | `fd39ba29d0495959681c55008732a504a0553f72161906df116ce156aeb12afa` | Match (Receipt) |
| `Rigidity.lean` | 634 | `5339e8d7f74e09918252b550c89547959a7ccb44ab21d959f171d9d51a71928b` | Match (Receipt) |
| `Components.lean` | 1,025 | `f78f9d82357911a191b11af37eef0cc0432c9ea62981ea5f495920cf219ff1e4` | Match (Receipt) |
| `Bridges.lean` | 1,316 | `c66c9be3cb4f33ffb46bbc9aaf11ffcdc491b1b4a01819ea536a77a71c8c8275` | Match (Receipt) |
| `Proof.lean` | 28 | `fab7c6cbfbd16f9ce57a87d8831f23441f7d9a143b4624d3d05533e59d642ac3` | Match (Receipt) |
| `lakefile.toml` | 6 | `0ce51664d2ee4ff1bddd96d966b05e6cdb861f7efc058e6075934753025a5047` | Match (Lock + Receipt) |
| `lake-manifest.json` | — | `54e3212e78483dc4757ac8f2d46714a92921a1bcc2e25eb1257918042d3e0acc` | Match (Lock + Receipt) |
| `lean-toolchain` | 1 | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | Match (Lock + Receipt) |
| **Total Lean LOC** | **3,949** | — | — |

### 2.2 Isolated Fresh Lean 4.35.0 Build & Kernel Replay

Executed in a fresh temporary copy of `lean/` with `.lake/` completely deleted:

- **Active Toolchain:** `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`, `Lake version 5.0.0-src+eb6cafb`, activated via `lean/lean-toolchain` (`leanprover/lean4:v4.35.0`).
- **Build `Spec`:** `lake build MathsConjectures.Problems.FanelliMoscardelliDisproof.Spec` — succeeded (2 jobs). `Spec.olean` SHA-256: `5a0c426d799d81ac7cc9dcb10441f4cded252e0899b2f0d9e48fea5f9299add4` (byte-identical to `VERIFICATION_RECEIPT.json`).
- **Build `Proof`:** `lake build MathsConjectures.Problems.FanelliMoscardelliDisproof.Proof` — succeeded (7 jobs). `Spec.olean` SHA-256 remained byte-identical (`5a0c426d799d81ac7cc9dcb10441f4cded252e0899b2f0d9e48fea5f9299add4`).
- **Fresh Kernel Replay:** `lake env leanchecker --fresh -v MathsConjectures.Problems.FanelliMoscardelliDisproof.Proof` — exited 0 with zero errors or warnings.
- **Direct Binding & Axiom Check** (compiled with `-DwarningAsError=true`):
  - `theorem audit_binding : ¬ Spec.Statement := Proof.resolution` — accepted by Lean 4.35.0 kernel.
  - `#print axioms Proof.resolution` → `[propext, Classical.choice, Quot.sound]`
  - `#print axioms audit_binding` → `[propext, Classical.choice, Quot.sound]`
- **External Imports:** Pure `Init` only (zero Mathlib, zero Std, zero external packages).

### 2.3 Source-Level Forbidden-Token Scan

Scanned all 6 `.lean` files (3,949 lines) with properly escaped regex for `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `._unsafe_rec`, `native_decide`, `syntax`, `macro`, `macro_rules`, `elab`, `opaque`, `extern`, `implemented_by`, `run_cmd`, `local notation`, `notation`, `scoped`, `set_option`, `@[implemented_by`, `@[extern`, `Lean.`, `MetaM`, `CoreM`, `Elab`:

- **Result:** **0 matches in code.** The sole regex match across all 3,949 lines is the English word `partial` inside the docstring on `Spec.lean:5` (`/-- A possibly partial matching on Fin n ... -/`).

### 2.4 Non-Blocking Metadata Quirks Found

1. **`VERIFICATION_RECEIPT.json` `tools.actual` reports `v4.36.0`:** Lines 524–525 record `/Users/heman10x/.elan/toolchains/leanprover--lean4---v4.36.0/bin/{lake,lean}`. Root cause confirmed in `scripts/verify_lean.py:263-267`: `resolve_tools()` probes `elan which lean` and `elan which lake` from `Path.cwd()` (the repo root, which has no `lean-toolchain` file and falls back to the user's global `stable` default `v4.36.0`). However, all actual build, harness, and `leanchecker` commands execute through the `elan` shims (`/Users/heman10x/.elan/bin/lake`) with `cwd` inside the isolated project copy containing `lean-toolchain = leanprover/lean4:v4.35.0`, which genuinely runs Lean 4.35.0 — independently proven by the byte-identical `Spec.olean` SHA-256 (`5a0c426d799d81ac7cc9dcb10441f4cded252e0899b2f0d9e48fea5f9299add4`) produced by our fresh Lean 4.35.0 build. *(Recommended tooling fix: pass `project_root` as `probe_cwd` in `verify_lean.py`.)*
2. **`CLAIM.json` `source_sha256` mismatch against local `.lean` files:** `CLAIM.json:14` records `"source_sha256": "659e9f9c66ee46f4d639511b357d75596bd260e4fdd33ae6517ec75348763e95"`, which matches neither `ApproximatelyStableMatching.lean` (`cd21f4a8b6911a13e62ed5eec916df331f78506367856f5824c0bfbf9f62986d`) nor `Roommates.lean` (`e24316b89cab9ceb72d8a410ee5ce424bee721de9b81a1f9eff711ff359a78ae`) nor `PRIOR_ART.json` (`6fc8299b...`). It likely hashes the external HAL PDF (`hal-05368668`), which is not committed locally and therefore could not be hash-checked offline. This does not affect the Lean proof or spec lock.

---

## 3. Mathematical Proof Audit & Independent Numerical Verification

### 3.1 Line-by-Line Audit of the 9-Lemma Proof Architecture

Every theorem across all five proof modules was inspected directly for hidden assumptions, edge-case loopholes, or vacuous hypotheses:

1. **`Common.lean` (889 lines):** Pure-`Init` finite sums/cardinalities over `List.finRange n`, `exists_perfect_matching_on` (strong induction on even `cardP S`), `cardP_matched_even` (involution bijection between `i < μ i` and `μ i < i`), `exists_max_HmMatching` (bounded `exists_max_nat` starting from `idMatching`), and rank/immunity primitives (`immune_no_block_left/right`, `matched_block_imp_Hm`, `not_Hm_single_matched_block_imp_f`). Clean, zero gaps.
2. **`Rigidity.lean` (634 lines — Lemmas 1–3):**
   - **Lemma 1 (`lemma1_U_ge_three` .. `lemma1_U_top_m_in_W`):** Establishes `|U| ≥ 3` odd, `U` independent in `H_m`, `f|_U : U → U` bijective with no 1- or 2-cycles, `r(f s, s) = 1`, `r(f s, z) ≥ m + 2` for `z ∈ U \ {s, f s, f² s}`, and exactly `m - 1` vertices of `W` in every `u ∈ U`'s top `m`.
   - **Lemma 2 (`lemma2_U_Hm_isolated`, `lemma2_L_le`, `lemma2_cardW_ge_four`):** Swapping any `U`–`W` edge of `H_m` into `M` yields another max `H_m`-matching `M'` whose `U'` omits `u` while retaining `f⁻¹(u)`, contradicting Lemma 1. Double-counting `(u, w)` with `r(u, w) ≤ m` gives `L(2m - 1) ≤ m(2m + 1)`, forcing `L ≤ m + 1` and `|W| ≥ 4` (for `m ≥ 3`).
   - **Simplified Lemma 3 (`lemma3_block_free_U`, `Rigidity.lean:512-632`):** Checked with extra hostility. Given `u ∈ U` and `s ∈ W`:
     - Any `a ∈ U \ {f s}` cannot block with `s` (by `not_Hm_single_matched_block_imp_f` + `U` `H_m`-isolated) or any matched `z ≠ s` (by `matched_block_imp_Hm` + `U` `H_m`-isolated).
     - When `v := f s ∈ U \ {u}`, since `f|_U` has no 1- or 2-cycles, `vp := f⁻¹(v)` and `f(v)` are distinct elements of `U \ {v}`, so some `v' ∈ {vp, f v}` lies in `U \ {u, v}`. Matching `(v, v')` and pairing the remaining even set:
       - If `v' = vp`: `r(v, μ v) = 1`, and `1 ≤ m` holds automatically (because `vp ≠ v` in `Fin (2 * m + 1)` forces `2m + 1 ≥ 2`, hence `m ≥ 1`), so `r(v, z) + m ≤ 1` is impossible.
       - If `v' = f v`: `r(v, μ v) = m + 1`, so `r(v, z) + m ≤ m + 1` forces `r(v, z) = 1`, hence `z = vp ∈ U`, so `z ≠ s` is matched (`r(z, μ z) ≤ 2m`), yet `r(z, v) = r(vp, f vp) = m + 1` yields `r(z, v) + m = 2m + 1 > 2m`, contradiction.
     - Airtight and genuinely clean.
3. **`Components.lean` (1,025 lines — Lemmas 4–5):**
   - `lemma4_universal_R_blocking`, `lemma4_R_imp_Hm`, `lemma4_ruleA`, `lemma4_R_iff_Hm`: Proves `R p M w s ↔ Hm p w s` for all `w, s ∈ W`.
   - `CompRel` is proved to be an equivalence relation via 3-edge swap `hasHmPM_three_swap`.
   - `lemma4_comp_dichotomy`: Cleanly splits on whether `{v, M v}` lies in a triangle (`IsCliqueComp`, `K_{2c}`) or not (`IsBipComp`, `K_{c, c}` with `c ≥ 2`, or `K_2` subsumed under `IsCliqueComp`).
   - `lemma5_no_us_block`, `lemma5_A_structure`, `lemma5_A_edge_bichromatic`: Every `w ∈ A` lies in an isolated `K_2` `{w, M w}` with unique top-`m` `U`-entry `f(M w)`, `r(M w, w) = 1`, and `f(w) ≠ f(M w)` if both endpoints are in `A`.
4. **`Bridges.lean` (1,316 lines — Lemmas 6–9 & Main Odd Theorem):**
   - `master_bridge_blocks` (`Bridges.lean:10-217`): Unified 4-vertex matching surgery leaving `s` single, matching `(u, w)` and `(x, y)` (with `x` immune via `r(x, y) ≤ m`), `H_m`-PM on `W \ {w, x, y, s}`, and Lemma 3 block-free pairing on `U \ {u}`. Properly eliminates all vertices outside `{u, w, y, s}` and the pairs `(u, w)` (matched) and `(u, y)` (`U` `H_m`-isolated).
   - `lemma6_cross_bridge` & `lemma6_exception`: Proves at most one cross-component exception `x = M(f s)` per `s`, and only when `f(s) ∈ B` lies in an isolated `K_2` (`IsK2B`).
   - `lemma7_intra_bip`: Inside `K_{c, c}` (`c ≥ 2`), chooses the two worst `SideB` neighbors `y₁, y₂` of `x₂`, orients `(w, s)` with `r(w, s) ≥ m + 1` (valid since `SideB` is independent!), and applies `hasHmPM_intra_bip` (exhaustively covering 0-, 1-, and 2-leftover cases for `M w, M s ∈? {x₁, x₂}`) + `master_bridge_blocks` to prove `r(x₂, x₁) ≥ (c - 1) + m`.
   - `lemma8_collapse` (`Bridges.lean:1058-1159`): Two-pass handshaking sum comparison. Pass 1 forces `L = 3` and eliminates all `B`-vertices in cliques (killing `IsK2B`); Pass 2 tightens `lemma8_bound_bip` from `m + 3` to `m + 2` and eliminates all `B`-vertices in bipartite components, forcing `L = 3`, `A = W`, and all `H_m[W]`-components equal to isolated `K_2` edges.
   - `lemma9_kill_A_eq_W` (`Bridges.lean:1163-1305`): Color propagation via `master_bridge_blocks` forces `f(w') = f(M a)` for all `w' ∈ Oall(a)`. Bichromaticity bounds `|V_u| ≤ m - 1`, while `|Oall(M b)| = m - 2` forces every non-empty `V_u` to have size `m - 1`, partitioning `W` (size `2m - 2`) into two classes `V_{u₁}, V_{u₂}` of size `m - 1`. At `m ≥ 3`, `|V_{u₂}| = m - 1 ≥ 2`, so picking `a ∈ V_{u₁}` and `y ∈ V_{u₂} \ {M a}` yields `r(a, y) ≤ m` and `r(y, a) ≤ m`, forcing a forbidden `H_m`-edge `{a, y} ∉ M`. At `m = 2`, `|V_{u₂} \ {M a}| = 0`, pinpointing the exact mechanism by which `N = 5` escapes.
5. **`Proof.lean` (28 lines):** Instantiates `m := max N₀ 3` so `N = 2m + 1 ≥ N₀`, applies `isUniversalBound_odd m hm3` to `IsStabilityThreshold (2m + 1) ((2m + 2) / 2)`, giving `m + 1 ≤ m`, contradiction.

### 3.2 Independent Numerical Verification (Unpruned Brute-Force + Adversarial Stress Test)

An independent Python script (written from scratch without importing `verify.py` and deleted after execution) directly evaluated `Spec.IsKStable` against:

1. **Unpruned Brute-Force Exhaustive Enumeration Over ALL Matchings (Involutions):**

| `N` | `m = (N-1)/2` | Profile Tested | Total Matchings Checked | `#(k_lo)-stable` | `k_hi`-Stable Witness Found | Implied Exact `K(N)` (with Lean Upper Bound) |
|---:|---:|---|---:|---:|---|---|
| 5 | 2 | Explicit `p5` (`W={0,1}, U={2,3,4}`) | 26 | `0` at `k = 2` | `(0, 2, 1, 3, 4)` at `k = 3` | **`K(5) = 3 = ⌈5/2⌉`** (escapes!) |
| 7 | 3 | Circulant offsets `[1,2,3,4,5,6]` | 232 | `0` at `k = 2` | `(0, 1, 2, 5, 6, 3, 4)` at `k = 3` | **`K(7) = 3 < 4`** |
| 9 | 4 | Circulant offsets `[1,2,3,8,4,5,6,7]` | 2,620 | `0` at `k = 3` | `(0, 2, 1, 3, 5, 4, 6, 8, 7)` at `k = 4` | **`K(9) = 4 < 5`** |
| 11 | 5 | Circulant offsets `[1,7,5,2,10,6,4,3,8,9]` | 35,696 | `0` at `k = 4` | `(0, 2, 1, 3, 8, 6, 5, 7, 4, 10, 9)` at `k = 5` | **`K(11) = 5 < 6`** |

*(Note: For `N = 9` and `N = 11`, the naive consecutive circulant `[1, 2, ..., N-1]` DOES admit `(m-1)`-stable matchings; the non-consecutive circulant offsets above are genuinely required and were verified exhaustively with zero pruning over all 2,620 and 35,696 involutions respectively.)*

2. **Independent `m`-Stable Existence Across Random and Adversarial Profiles (`m ∈ {3, 4, 5, 6}`):**
   - For each `m ∈ {3, 4, 5, 6}` (`N ∈ {7, 9, 11, 13}`): 100 uniform random profiles + 100 sparse-`H_m` (perturbed cyclic top-`m`) profiles + 100 Lemma-8/9-near-extremal profiles (`L = 3`, `A = W` structure) = **1,200 / 1,200 PASS** (every profile admitted a verified `m`-stable matching).

---

## 4. Scope Caveats, Limitations & Remaining Obligations

1. **Full Refutation Scope:** Proving `K(2m + 1) ≤ m < (2m + 2) / 2` for all `m ≥ 3` **completely disproves** `FanelliMoscardelli.stability_threshold_tight` (`∃ N₀ ≥ 3, ∀ N ≥ N₀, K(N) = (N + 1) / 2`), because every tail `[N₀, ∞)` contains infinitely many odd integers `2m + 1` with `m ≥ 3`.
2. **Open Follow-Up Questions Outside the Conjecture's Refutation:**
   - Exact values of `K(2m)` for **even** `N = 2m ≥ 8` are not determined by this disproof.
   - Lower bounds establishing exact values of `K(2m + 1)` for `m ≥ 6` (`N ≥ 13`) — i.e., whether `K(2m + 1) = m` for all `m ≥ 3` or drops further for large `m` — remain open follow-up questions (currently exact values are settled only through `K(7) = 3, K(9) = 4, K(11) = 5`).
3. **Remaining Verification Obligations (for `E2 → E3`):**
   - Public Linux CI `verify-lean.yml` run + `nanoda` (or second independent Lean kernel) replay after push.
   - Independent cross-model-family and external human mathematical review (`external_review` in `CLAIM.json` is currently empty).
   - Optional upstream Mathlib-bridged PR to `google-deepmind/formal-conjectures` (`FormalConjectures/Paper/ApproximatelyStableMatching.lean`) translating `Spec.CompleteProfile`/`Spec.Matching` to `Roommates.CompleteProfile`/`Roommates.Matching` and replacing the `sorry` with a disproof.
   - Fix `scripts/verify_lean.py` `resolve_tools()` to probe `elan which` from `project_root` rather than caller `cwd`, and align `CLAIM.json`'s `source_sha256` with a documented local artifact.
