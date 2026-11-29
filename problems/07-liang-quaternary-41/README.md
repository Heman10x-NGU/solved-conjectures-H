# 07 · Disproof & Sharp Threshold Repair for Kai Liang Conjecture 4.1 (Game `0.3122`)

**Status:** `Disproved + Repaired` · **Fidelity:** `F2` (Exact match to `arXiv:2611.29198v1` Conjecture 4.1) · **Lean 4.35.0 (Pure `Init`)** · **7-Layer Verified + `leanchecker --fresh`**

> **Target Conjecture** (Kai Liang, *Quaternary games with infinite misère quotients*, `arXiv:2611.29198v1`, Nov 2026, Section 4, Conjecture 4.1):
>
> *In the misère quaternary subtraction game `0.3122`, does the four-heap outcome slice `o(2, 2, x, y)` depend solely on the 98-state key `(x mod 7, y mod 7, [|x - y| ≤ 4])`?*

**Answer: No — and the exact sharp cutoff is `k = 3`.** Defining `ClassifiedFrom(k)` to mean that the 98-state key determines `o(2, 2, x, y)` on the quadrant `x, y ≥ k`, Lean 4.35.0 proves unconditionally:

`¬ ClassifiedFrom(0)  ∧  ∀ k ∈ ℕ, (ClassifiedFrom(k) ↔ 3 ≤ k)`

- **Explicit Counterexample (even for heaps `≥ 2`):** Both `(2, 2, 2, 7)` and `(2, 2, 2, 14)` carry the identical 98-state key `(2, 0, false)`, yet `o(2, 2, 2, 7) = N` (winning) while `o(2, 2, 2, 14) = P` (losing).
- **Exact Sharp Repair (`x, y ≥ 3`):** Period-7 folding at threshold 17 collapses the infinite four-heap game `(a, b, x, y)` (`a, b ≤ 2`) by strong induction on `a + b + x + y` to **5,184 kernel-checked transfer equations**, proving the 98-state table holds identically on `x, y ≥ 3`.

![Game 0.3122 Exact Outcome Slice and Sharp Cutoff k = 3](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & folding-induction proof |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Exact 15×15 outcome grid `o(2,2,x,y)`, mismatch boundary strip, and sharp `k = 3` schematic |
| [`lean/`](./lean/) | Standalone pure-`Init` Lean 4.35.0 proof (6 modules, 369 lines, 122 owned theorems, 24.58s build) |
| [`verify.py`](./verify.py) | Independent Python verifier (all 5,184 transfer equations + sharp cutoff `k = 3`) |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent line-by-line adversarial audit & spec-fidelity check |

## Reproduce in 25 Seconds

```bash
cd lean
lake build MathsConjectures.Problems.LiangQuaternary41.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.LiangQuaternary41.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Classical.choice, Quot.sound]` only. Zero `sorry`, zero Mathlib, zero `native_decide`.
