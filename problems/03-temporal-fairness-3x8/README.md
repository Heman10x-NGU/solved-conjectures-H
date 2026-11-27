# 03 · Exact 3-Agent Threshold for Temporal Fair Division of Chores (`m_min(3) = 9`)

**Status:** `Proved` · **Fidelity:** `F2` (Exact match to `arXiv:2611.25892v1` Definition 2.1 & Section 7) · **Lean 4.35.0 (Pure `Init`)** · **Kernel-Replayed (`leanchecker --fresh`)**

> **Target Open Question** (Nicholas Teh, *Closing Gaps in Temporal Fair Division for Chores*, `arXiv:2611.25892v1`, 19 Nov 2026, Section 7):
>
> *"With three agents, nine chores suffice both for TEF1 nonexistence and for unbounded optimal factors (Theorem 3.1); what is the minimum number needed in each case?"*

**Answer: Exactly `9` chores in both cases.** We prove unconditionally in Lean 4.35.0 that every 3-agent, 8-chore additive nonnegative cost instance (and hence every `m ≤ 8`, extending to `ℝ≥0` by compactness over `3⁸` allocations) admits an exact (`1-`)TEF1 allocation. Combined with Teh's Theorem 3.1 at `m = 9`, this settles both thresholds simultaneously:

- **Minimum chores for 3-agent TEF1 nonexistence:** **`9`**
- **Minimum chores for 3-agent unbounded optimal TEF1 factor:** **`9`** (optimal factor is identically `1` for all `m ≤ 8`)

![Sharp TEF1 Phase Cliff at m = 9](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & order-theory proof architecture |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Optimal `α`-TEF1 phase cliff (`m = 1..9`) & 4-stage kernel proof compression schematic |
| [`lean/`](./lean/) | Standalone pure-`Init` Lean 4.35.0 proof (13 modules, 13,242 lines, 497 theorems, `decide +kernel`) |
| [`verify.py`](./verify.py) | Independent verifier checking Teh's Tables 2 & 3 deletions plus trimmed LRAT (`certificate.xz`, `order_sat.py`) |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent statement-fidelity & trusted-computing-base audit |

## Reproduce

```bash
cd lean
lake build MathsConjectures.Problems.TemporalFairness3x8.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.TemporalFairness3x8.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Classical.choice, Quot.sound]` only. Zero `sorry`, zero Mathlib, zero `native_decide`.
