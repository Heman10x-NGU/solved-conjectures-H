# 02 · Disproof of Nash Equilibrium Interchangeability & Convexity in Bayesian Security Games

**Status:** `Disproved` · **Fidelity:** `F2` (Exact match to IJCAI 2016 Theorem 2 with strict validity) · **Lean 4.35.0 (Pure `Init`)** · **Kernel-Replayed (`leanchecker --fresh`)**

> **Target Claim** (Yuqian Li, Vincent Conitzer & Dmytro Korzhyk, *Catcher-Evader Games*, IJCAI 2016 / `arXiv:1602.01896`, Theorem 2):
>
> *"The Nash equilibria (NE) of a Catcher-Evader game are interchangeable. That is, if `x` and `x'` are two Nash equilibrium strategy profiles, then so is `x''` where `x''_{0,ψ} = x_{0,ψ}` and `x''_{i,ψ} = x'_{i,ψ}` (`i ∈ N⁺`)."*

**Answer: False.** Independently confirming the exact-balance failure noted by Conitzer (`arXiv:2610.08796`, Oct 2026, citing *ChatGPT-6 Astra (2026)*), we pinpoint the flaw in the IJCAI 2016 proof (aggregate attack flow does not pin down per-type strategies when `n ≥ 2`), exhibit an explicit strictly positive `3 × 3` integer-payoff uniform-prior counterexample `g3x3`, and provide the **first kernel-verified Lean 4.35.0 refutation** (`Proof.resolution : ¬ Spec.Statement`) together with a kernel-verified proof that the BNE defender coverage set is **non-convex** (`Proof.bne_coverage_nonconvex`):

- Two exact rational BNEs (defender payoff `4/3`): `(c⁽⁰⁾, p⁽⁰⁾)` with `c⁽⁰⁾ = (11/14, 9/14, 8/14)` and `(c⁽³⁾, p⁽³⁾)` with `c⁽³⁾ = (19/39, 32/39, 27/39)`
- Both cross-pairings fail: `(c⁽⁰⁾, p⁽³⁾)` (type 0 prefers target 2: `30/14 > 29/14`) and `(c⁽³⁾, p⁽⁰⁾)` (type 2 prefers target 2: `90/39 > 67/39`)
- Midpoint `cᵐⁱᵈ = (695/1092, 799/1092, 690/1092)` admits **no BNE** (unique strict attacker BR `(e₂, e₀, e₂)` lets defender deviate to `(1, 0, 1)` for payoff `2 > 2075/1638`)

![Bayesian Security Interchangeability & Convexity Failure](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & explicit `3 × 3` counterexample |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Defender coverage simplex diagram & 2×2 interchangeability failure matrix |
| [`lean/`](./lean/) | Standalone pure-`Init` Lean 4.35.0 proof (2 modules, 884 lines, 204 theorems, 1.01s build) |
| [`verify.py`](./verify.py) | Independent exact-`Fraction` Python verifier confirming both BNEs, cross-pairings & midpoint |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent statement-fidelity & prior-art attribution audit |

## Reproduce in 5 Seconds

```bash
cd lean
lake build MathsConjectures.Problems.BayesianSecurityInterchangeability.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.BayesianSecurityInterchangeability.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Quot.sound]` only (constructive; no `Classical.choice`). Zero `sorry`, zero Mathlib, zero `native_decide`.
