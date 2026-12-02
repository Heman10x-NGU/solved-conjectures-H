# 06 · Disproof of PatternMiner Conjecture B.6.1 (Kazhdan–Lusztig Top Coefficient in S₁₁)

**Status:** `Disproved` · **Fidelity:** `F2` (Exact match to `arXiv:2611.33966v1` Conjecture B.6.1) · **Lean 4.35.0 (Pure `Init`)** · **7-Layer Verified + `leanchecker --fresh`**

> **Target Conjecture** (Z. Zeng, A. Hasan, Y. Yang, X. Meng & H. Kvinge, *PatternMiner: Automated Mathematical Discovery Through LLM-Guided Training and Interpretation of Small Models*, `arXiv:2611.33966v1`, 25 Nov 2026, Conjecture B.6.1):
>
> *For every uncompressible type-A interval `[x, w]` with connected transposition graph and odd length `d`, if `G(x, w) = 0`, then `[q^((d - 1)/2)] P_{x, w}(q) ≤ 1`.*

**Answer: No.** PatternMiner checked up to `S₁₀`; we disprove the conjecture unconditionally in the very next symmetric group `S₁₁` via the explicit interval (0-based one-line notation):

`x = (1, 0, 7, 6, 5, 4, 3, 2, 10, 9, 8)` (`ℓ(x) = 19`) · `w = (5, 7, 9, 10, 1, 3, 4, 0, 6, 8, 2)` (`ℓ(w) = 32`, `d = 13`)

- **Uncompressible:** zero common entries in both `(x, w)` and `(x⁻¹, w⁻¹)`.
- **Genus zero:** `x⁻¹ ∘ w` has `c = 4` cycles `(0 4)(1 2 9 10 7)(3 8)(5 6)`, so `G(x, w) = (13 − 11 − 4 + 2)/2 = 0`.
- **Universally connected:** explicit 13-step saturated Bruhat chain exists, and `crossInv(w, A) ≠ crossInv(x, A)` across all 14 proper nonempty cycle-unions proves **every** saturated chain from `x` to `w` has a connected transposition graph.
- **Kazhdan–Lusztig polynomial:** `P_{x, w}(q) = 1 + 12q + 49q² + 94q³ + 86q⁴ + 33q⁵ + 3q⁶`, giving **`[q⁶] P_{x, w}(q) = 3 > 1`**.

![PatternMiner Conjecture B.6.1 Counterexample in S11](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & SWAR DAG certificate architecture |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Kazhdan–Lusztig coefficient profile, `[q⁶] = 3` zoom, and 4-cycle genus-zero diagram |
| [`lean/`](./lean/) | Standalone pure-`Init` Lean 4.35.0 proof (12 modules, 7,984 lines, 1,525 owned theorems, 30.02s build) |
| [`verify.py`](./verify.py) | Independent from-scratch Python verifier (direct KL recurrence without precomputed DAG) |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent line-by-line adversarial audit & spec-fidelity check |

## Reproduce in 30 Seconds

```bash
cd lean
lake build MathsConjectures.Problems.PatternMinerB61.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.PatternMinerB61.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Classical.choice, Quot.sound]` only. Zero `sorry`, zero Mathlib, zero `native_decide`.
