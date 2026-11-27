# 01 · Disproof of the Fanelli–Moscardelli Stability Threshold Conjecture

**Status:** `Disproved` · **Fidelity:** `F2` (Exact match to ECAI 2025 Section 5 & `google-deepmind/formal-conjectures`) · **Lean 4.35.0 (Pure `Init`)** · **Dual-Kernel Verified (`leanchecker --fresh` + `nanoda`)**

> **Target Conjecture** (`FanelliMoscardelli.stability_threshold_tight`, A. Fanelli & L. Moscardelli, *Approximately Stable Matching*, ECAI 2025 / FAIA, `doi:10.3233/FAIA251234`, `hal-05368668`):
>
> *Does there exist `N₀ ≥ 3` such that for every `N ≥ N₀`, the universal rank-improvement stability threshold satisfies `K(N) = ⌈N / 2⌉ = (N + 1) / 2`?*

**Answer: No.** We prove unconditionally that for **every** integer `m ≥ 3`, every complete strict preference profile on `N = 2m + 1` agents admits an `m`-stable matching (`K(2m + 1) ≤ m < m + 1 = ⌈(2m + 1) / 2⌉`), refuting the conjecture via an elementary, SAT-free 9-lemma proof. Combined with explicit circulant lower bounds verified in [`verify.py`](./verify.py), this settles the exact thresholds:

`K(5) = 3` (last tight odd size) · **`K(7) = 3 < 4`** · **`K(9) = 4 < 5`** · **`K(11) = 5 < 6`**

![Sharp Phase Transition at N = 7](./visual.png)

## Artifacts

| File | Description |
|---|---|
| [`paper.pdf`](./paper.pdf) | 2-page self-contained mathematical writeup & proof architecture |
| [`paper_page1.png`](./paper_page1.png) | High-DPI page-1 preview |
| [`visual.png`](./visual.png) | Phase transition plot (`K(N)` vs `⌈N/2⌉`) and 9-lemma collapse schematic |
| [`lean/`](./lean/) | Standalone pure-`Init` Lean 4.35.0 proof (6 modules, 3,949 lines, 342 theorems, 2.52s build) |
| [`verify.py`](./verify.py) | Independent Python verifier (`K(5)=3, K(7)=3, K(9)=4, K(11)=5` + 500 random profiles) |
| [`VERIFICATION_RECEIPT.json`](./VERIFICATION_RECEIPT.json) | Deterministic 7-layer Lean 4.35.0 kernel & `leanchecker --fresh` receipt |
| [`AUDIT.md`](./AUDIT.md) | Independent line-by-line adversarial audit & spec-fidelity check |

## Reproduce in 5 Seconds

```bash
cd lean
lake build MathsConjectures.Problems.FanelliMoscardelliDisproof.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.FanelliMoscardelliDisproof.Proof
cd ..
python3 verify.py
```

**Axioms (`#print axioms Proof.resolution`):** `[propext, Classical.choice, Quot.sound]` only. Zero `sorry`, zero Mathlib, zero `native_decide`.
