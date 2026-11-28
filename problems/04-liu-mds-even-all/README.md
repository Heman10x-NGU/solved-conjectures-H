# 04 · Complete Even-q Classification of Self-Orthogonal `[q + 2, 3, q]` MDS Codes (Liu Conjecture 1)

**Status:** `Proved (Complete Classification)` · **Fidelity:** `F2` (Exact match to `arXiv:2611.30048v1` Conjecture 1 over arbitrary `F2Field (2^m)`) · **Lean 4.35.0 (Pure `Init`)** · **Kernel-Replayed (`leanchecker --fresh`)**

> **Target Conjecture** (Liu, *On Self-Orthogonal MDS Codes*, `arXiv:2611.30048v1`, Nov 2026, Conjecture 1):
>
> *"For an even `q ≥ 4`, there do not exist `q`-ary `[q + 2, 3]` self-orthogonal MDS codes."*

**Answer: False for every `q = 2ᵐ ≥ 16` (true only for `q ∈ {4, 8}`).** We prove the exact biconditional across **all** integers `m ≥ 2` and **all** characteristic-2 finite field structures `K : F2Field (2^m)`:

`HasCode (2^m) K  ↔  4 ≤ m`

- **Nonexistence (`q ∈ {4, 8}`):** Normalized projective frames (`1` at `q = 4`, `10` at `q = 8`) are obstructed by separating quadratic annihilators (`SmallImpossibility.lean`).
- **Existence (`q ∈ {16, 64}`):** Explicit Subiaco hyperovals (`d = 2`) transported across arbitrary `F2Field (2^m)` instances via finite-field isomorphism (`SmallCerts.lean`, `FieldTransport.lean`).
- **Infinite Existence (odd `m ≥ 5` and even `m ≥ 8`):** Uniform translation-hyperoval family with affine columns `(1, x, x^(2^i))` (`gcd(i, m) = 1`) plus two points at infinity, choosing `c ∉ im(y + y^(2^i))` for nonzero squared weights and proving `G Gᵀ = 0` via finite-field power sums (`TranslationBranch.lean`).

![Complete Even-q Classification of Liu Conjecture 1](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & 4-regime proof architecture |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Even-`q` phase wall (`q = 4, 8` vs `q ≥ 16`) & pure-`Init` algebraic decomposition |
| [`lean/`](./lean/) | Standalone pure-`Init` Lean 4.35.0 proof (7 modules, 4,113 lines, 606 theorems, 34.8s build) |
| [`verify.py`](./verify.py) | Independent Python verifier checking `q = 4, 8` annihilators and `q = 16, 32, 64, 128, 256` codes |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent statement-fidelity & trusted-computing-base audit |

## Reproduce

```bash
cd lean
lake build MathsConjectures.Problems.LiuMdsEvenAll.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.LiuMdsEvenAll.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Classical.choice, Quot.sound]` only. Zero `sorry`, zero Mathlib, zero `native_decide`.
