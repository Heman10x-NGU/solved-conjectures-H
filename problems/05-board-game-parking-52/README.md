# 05 · Universal Motzkin Formula for Backgammon Parking Functions (Clifton–Harris–Khaqan Q5.2)

**Status:** `Proved` · **Fidelity:** `F2` (Exact match to `arXiv:2611.29890v1` Section 5, Question 5.2) · **Lean 4.35.0 (Pure `Init`)** · **Kernel-Replayed (`leanchecker --fresh`)**

> **Target Open Question** (Alexander Clifton, Pamela E. Harris & Manahil Khaqan, *Board game parking functions*, `arXiv:2611.29890v1`, 22 Nov 2026, Section 5, Question 5.2):
>
> *"For fixed `k ∈ ℕ`, can `|Out_B⁻¹(1, 2, …, k, n, n − 1, …, k + 1)|` for `n > k` be expressed as a sum involving Motzkin numbers whose indices depend on `n`?"*

**Answer: Yes — unconditionally for every `k ∈ ℕ` and every `n > k`.** Let `Q⁽ᵏ⁾ₙ = |Out_B⁻¹(1, …, k, n, n − 1, …, k + 1)|` and let `Mₘ` be the `m`-th Motzkin number (OEIS A001006). We prove in pure Lean 4.35.0 that for every `k ∈ ℕ`, there exists an explicit finite list `polyTerms k` of integer coefficient–shift pairs `(c, s)` (with `k + 1 + s ≥ 0`, ensuring `n + s ≥ 0` for all `n > k`) such that `Q⁽ᵏ⁾ₙ = ∑ c · Mₙ₊ₛ`:

- `Q⁽⁰⁾ₙ = Mₙ` (`n ≥ 1`)
- `Q⁽¹⁾ₙ = Mₙ₊₁ − Mₙ` (`n ≥ 2`)
- `Q⁽²⁾ₙ = Mₙ₊₂ − 2Mₙ₊₁ + Mₙ − Mₙ₋₁` (`n ≥ 3`)
- `Q⁽³⁾ₙ = Mₙ₊₃ − 3Mₙ₊₂ + 3Mₙ₊₁ − 3Mₙ + 2Mₙ₋₁ − 2Mₙ₋₂` (`n ≥ 4`)

![Universal Shifted Motzkin Formula for Backgammon Parking](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & Catalan–Ballot recurrence proof |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Motzkin lattice path, Catalan ballot triangle, exact `Q⁽ᵏ⁾ₙ` table & 4-pillar proof |
| [`lean/`](./lean/) | Standalone pure-`Init` Lean 4.35.0 proof (9 modules, 7,156 lines, 1,601 theorems) |
| [`verify.py`](./verify.py) | Independent Python verifier (`brute_force=21`, `prefix_identity_boards=1944`, `motzkin_formula_cases=63`) |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent statement-fidelity & trusted-computing-base audit |

## Reproduce

```bash
cd lean
lake build MathsConjectures.Problems.BoardGameParking52.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.BoardGameParking52.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Classical.choice, Quot.sound]` only. Zero `sorry`, zero Mathlib, zero `native_decide`.
