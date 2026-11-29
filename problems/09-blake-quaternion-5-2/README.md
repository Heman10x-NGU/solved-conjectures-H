# 09 · Proof of Sam Blake's Conjecture 5.2 (No Noncentral Quaternion Twists over `Q₈`)

**Status:** `Proved` · **Fidelity:** `F2` (Exact match to `arXiv:2611.19627v1` Definition 2.1 & Conjecture 5.2) · **Lean 4.35.0 (Constructive, `Std` Only)** · **7-Layer Verified + `leanchecker --fresh`**

> **Target Conjecture** (Sam Blake, *A Recursive Construction of Perfect and Odd Perfect Sequences of Unbounded Length over the Unit Quaternions*, `arXiv:2611.19627v1`, 14 Nov 2026, Conjecture 5.2):
>
> *No sequence of length `M ≥ 2` over `Q₈ = {±1, ±i, ±j, ±k}` has type `±i`, `±j`, or `±k`.*

**Answer: True — proved unconditionally for every `M ≥ 2` by a 5-line lag-1 parity obstruction.** Define the additive parity map `P : ℤ ⊕ ℤi ⊕ ℤj ⊕ ℤk → 𝔽₂²` by `P(a + bi + cj + dk) = ((b + d) mod 2, (c + d) mod 2)`. Restricted to `Q₈`, `P` is the quotient homomorphism `Q₈ → Q₈/{±1} ≅ 𝔽₂²`, so `P(xy*) = P(x) − P(y)`. Summing along off-peak lag `τ = 1` telescopes all internal terms:

`P(ϑ_s^u(1)) = P(w₀) − P(w_M) = P(w₀) − P(w₀u) = P(u) ≠ (0, 0)` for every `u ∈ {±i, ±j, ±k}`.

Thus `ϑ_s^u(1) ≠ 0`, ruling out every noncentral twist uniformly across all lengths `M ≥ 2` without Fourier analysis or divisibility restrictions.

![5-Line Lag-1 Parity Obstruction Proving Blake Conjecture 5.2](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & constructive proof |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Quotient map `Q₈ → 𝔽₂²` & lag-1 telescoping autocorrelation diagram |
| [`lean/`](./lean/) | Standalone constructive Lean 4.35.0 proof (2 modules, 153 lines, 32 owned theorems, 3.64s build) |
| [`verify.py`](./verify.py) | Independent 4-coordinate Hamilton-product verifier (28,080 word/twist pairs + 64 `Q₈` pairs) |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent line-by-line adversarial audit & spec-fidelity check |

## Reproduce in 5 Seconds

```bash
cd lean
lake build MathsConjectures.Problems.BlakeQuaternion5_2.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.BlakeQuaternion5_2.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Quot.sound]` only (constructive — zero `Classical.choice`, zero `sorry`, zero Mathlib, zero `native_decide`).
