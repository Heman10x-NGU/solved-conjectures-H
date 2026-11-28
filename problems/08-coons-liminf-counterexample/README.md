# 08 · Disproof of Adjacent `liminf` Strict Ordering in Coons's `ℓ`-ary Partition Problem

**Status:** `Disproved` · **Fidelity:** `F2` (Exact match to `arXiv:2611.08109v1` Section 3) · **Lean 4.35.0 (Pure `Init`)** · **7-Layer Verified + `leanchecker --fresh`**

> **Target Question** (Michael Coons, *The Calkin–Wilf problems on `ℓ`-ary partition functions*, `arXiv:2611.08109v1`, 5 Nov 2026, Section 3 *Further remarks*, immediately following strict separation of adjacent upper growth exponents):
>
> *"What about the limit inferiors?" — Does strict separation `lim inf (log b_{ℓ, k}(n) / log n) < lim inf (log b_{ℓ, k+1}(n) / log n)` hold universally for all radices `ℓ ≥ 2` and adjacent digit caps `k ≥ ℓ − 1`?*

**Answer: No — even at a strictly positive growth exponent.** At radix **`ℓ = 4`** and adjacent caps **`k = 8`** and **`k + 1 = 9`**:

- **Identical Valleys:** Because digit `9 ≡ 1 (mod 4)` never fires on residues `n ≡ 2, 3 (mod 4)`, both sequences share the exact closed two-branch recurrence on `{4ᵗ − 1, 4ᵗ − 2}`, forcing **`b_{4,8}(4ᵗ − 1) = b_{4,9}(4ᵗ − 1) = 2^(t − 1)`** for every `t ≥ 1`.
- **Uniform Lower Floor:** For cap `8`, every residue mod `4` has at least two allowed digits in `[0, 8]`, yielding `b_{4,8}(n) ≥ 2^(t − 1)` on `[4ᵗ, 4^(t+1))`, hence `n ≤ 16 · b_{4,8}(n)²`.
- **Shared Positive Exponent:** **`lim inf (log b_{4,8}(n) / log n) = lim inf (log b_{4,9}(n) / log n) = 1/2`**, formalized without real numbers via rational separators `a/b < c/d`.

![Diverging limsup, Collapsing liminf = 1/2 at Radix 4, Caps 8 and 9](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & carry-transition proof |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Dual-envelope logarithmic growth plot (`b_{4,8}` vs `b_{4,9}`) and 4-step collapse schematic |
| [`lean/`](./lean/) | Standalone pure-`Init` Lean 4.35.0 proof (2 modules, 614 lines, 172 owned theorems, 5.98s build) |
| [`verify.py`](./verify.py) | Independent Python carry-transition & coin-change DP verifier (through `n = 16,383`) |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent line-by-line adversarial audit & spec-fidelity check |

## Reproduce in 6 Seconds

```bash
cd lean
lake build MathsConjectures.Problems.CoonsLiminf.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.CoonsLiminf.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Classical.choice, Quot.sound]` only. Zero `sorry`, zero Mathlib, zero `native_decide`.
