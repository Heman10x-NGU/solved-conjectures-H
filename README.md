<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/hero-dark.svg">
    <img src="./assets/hero-light.svg" alt="solved-conjectures-H: Machine-Verified Resolutions of Open Mathematical Conjectures" width="100%">
  </picture>
</p>

<p align="center">
  <a href="./.github/workflows/verify.yml"><img src="https://img.shields.io/badge/Lean-4.35.0%20Pure%20Init-3fb950?style=flat-square&logo=lean" alt="Lean 4.35.0"></a>
  <img src="https://img.shields.io/badge/Sorry%20Count-0-3fb950?style=flat-square" alt="Zero Sorry">
  <img src="https://img.shields.io/badge/Kernels-leanchecker%20%2B%20nanoda-58a6ff?style=flat-square" alt="Dual Kernel">
  <a href="./LICENSE"><img src="https://img.shields.io/badge/Code-Apache%202.0-blue?style=flat-square" alt="Apache-2.0"></a>
  <a href="./LICENSE-CC.md"><img src="https://img.shields.io/badge/Papers-CC%20BY%204.0-8957e5?style=flat-square" alt="CC-BY-4.0"></a>
</p>

A curated, self-contained repository of **machine-verified proofs and disproofs of open mathematical conjectures**, formalized from first principles in **Lean 4.35.0** (`import Init` only — zero Mathlib dependencies, zero `sorry`, zero `native_decide`) and independently replayed on two distinct kernels (`leanchecker --fresh` and `nanoda`).

Each problem is released one at a time with a standalone Lean 4 package, a short mathematical paper (`paper.pdf`), a visual breakdown, an independent Python verifier, and a cryptographic SHA-256 provenance manifest.

---

## Verification Pipeline

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/pipeline-dark.svg">
    <img src="./assets/pipeline-light.svg" alt="4-Stage Verification Pipeline" width="100%">
  </picture>
</p>

---

## Verified Conjectures

| # | Problem & Source | Outcome | Key Result | Artifacts | Verification |
|---:|---|---|---|---|---|
| **01** | [**Fanelli–Moscardelli Stability Threshold Conjecture**](problems/01-fanelli-moscardelli/)<br><sub>ECAI 2025 (Section 5, `hal-05368668`) · DeepMind `formal-conjectures`</sub> | **`Disproved`** | Proves `K(2m + 1) ≤ m < ⌈(2m+1)/2⌉` for all `m ≥ 3` via a 9-lemma SAT-free proof, settling `K(7)=3, K(9)=4, K(11)=5`. | [Paper](problems/01-fanelli-moscardelli/paper.pdf) · [Lean](problems/01-fanelli-moscardelli/lean/) · [Verify](problems/01-fanelli-moscardelli/verify.py) | `Lean 4.35` · `342 thms` · `2.52s` · `leanchecker + nanoda` |
| **02** | [**Temporal Fair Division for Chores — 3-Agent Threshold**](problems/03-temporal-fairness-3x8/)<br><sub>Nicholas Teh, Oxford (`arXiv:2611.25892v1`, Section 7)</sub> | **`Proved`** | Proves every 3-agent, 8-chore additive nonnegative instance admits an exact `1`-TEF1 allocation, pinning both thresholds at `m = 9` (`10` `S₃×S₃` classes, `3,231` kernel RUP clauses). | [Paper](problems/03-temporal-fairness-3x8/paper.pdf) · [Lean](problems/03-temporal-fairness-3x8/lean/) · [Verify](problems/03-temporal-fairness-3x8/verify.py) | `Lean 4.35` · `497 thms` · `leanchecker --fresh` · `LRAT` |
| **03** | [**Self-Orthogonal `[q+2, 3, q]` MDS Codes — Complete Even-`q` Classification**](problems/04-liu-mds-even-all/)<br><sub>Shu Liu (`arXiv:2611.30048v1`, Conjecture 1)</sub> | **`Disproved + Classified`** | Proves `HasCode (2ᵐ) K ↔ 4 ≤ m` for every even `q = 2ᵐ ≥ 4` and every `F2Field (2ᵐ)`: holds at `q = 4, 8` (quadratic annihilators), fails for all `q ≥ 16` (Subiaco + translation hyperovals). | [Paper](problems/04-liu-mds-even-all/paper.pdf) · [Lean](problems/04-liu-mds-even-all/lean/) · [Verify](problems/04-liu-mds-even-all/verify.py) | `Lean 4.35` · `606 thms` · `34.8s` · `leanchecker --fresh` |
| **04** | [**Board Game Parking Functions — Universal Motzkin Formula**](problems/05-board-game-parking-52/)<br><sub>Clifton, Harris & Khaqan (`arXiv:2611.29890v1`, Question 5.2)</sub> | **`Proved`** | Proves unconditionally for every `k ∈ ℕ` and `n > k` that `|Out_B⁻¹(1..k, n..k+1)|` is an explicit finite integer linear combination of shifted Motzkin numbers via Catalan–Ballot recurrence and block-deletion bijection. | [Paper](problems/05-board-game-parking-52/paper.pdf) · [Lean](problems/05-board-game-parking-52/lean/) · [Verify](problems/05-board-game-parking-52/verify.py) | `Lean 4.35` · `1,601 thms` · `leanchecker --fresh` |

---

## Visual Highlights

<table>
  <tr>
    <td width="50%" valign="top">
      <a href="problems/01-fanelli-moscardelli/README.md">
        <img src="problems/01-fanelli-moscardelli/visual.png" alt="Fanelli-Moscardelli Phase Transition at N=7" width="100%"/>
      </a>
      <br/>
      <strong>01 · Fanelli–Moscardelli Disproof (ECAI 2025)</strong> — Sharp phase transition at <code>N = 7</code>: <code>K(5) = 3</code> matches <code>⌈5/2⌉</code>, then <code>K(2m+1) ≤ m</code> breaks the conjecture for every odd <code>N ≥ 7</code>.
    </td>
    <td width="50%" valign="top">
      <a href="problems/03-temporal-fairness-3x8/README.md">
        <img src="problems/03-temporal-fairness-3x8/visual.png" alt="Temporal Fair Division 3-Agent Phase Cliff at m=9" width="100%"/>
      </a>
      <br/>
      <strong>02 · Temporal Fair Division for Chores (Oxford, arXiv:2611.25892)</strong> — Sharp cliff at <code>m = 9</code>: exact <code>1</code>-TEF1 holds universally through <code>m = 8</code> (<code>3⁸</code> compactness + <code>10</code> canonical RUP classes), jumping to unbounded envy at <code>m = 9</code>.
    </td>
  </tr>
  <tr>
    <td width="50%" valign="top">
      <a href="problems/04-liu-mds-even-all/README.md">
        <img src="problems/04-liu-mds-even-all/visual.png" alt="Liu Conjecture 1 Complete Even-q Classification" width="100%"/>
      </a>
      <br/>
      <strong>03 · Self-Orthogonal MDS Codes (arXiv:2611.30048)</strong> — Complete even-<code>q</code> classification: impossible at <code>q = 4, 8</code>, exists for every <code>q = 2ᵐ ≥ 16</code> via Subiaco and translation hyperovals.
    </td>
    <td width="50%" valign="top">
      <a href="problems/05-board-game-parking-52/README.md">
        <img src="problems/05-board-game-parking-52/visual.png" alt="Universal Motzkin Formula for Backgammon Parking" width="100%"/>
      </a>
      <br/>
      <strong>04 · Board Game Parking Functions (arXiv:2611.29890, Q5.2)</strong> — Universal shifted Motzkin formula for every <code>k ≥ 0</code> and <code>n &gt; k</code> via Catalan–Ballot recurrence and block-deletion bijection (1,601 theorems).
    </td>
  </tr>
</table>

---

## Verify Everything Locally

Every problem under `problems/` is a self-contained Lean 4.35.0 package with **zero external library dependencies**:

```bash
# Example: verify Problem 01 from scratch (~2.5 seconds)
cd problems/01-fanelli-moscardelli/lean
lake build MathsConjectures.Problems.FanelliMoscardelliDisproof.Proof
lake env leanchecker --fresh -v MathsConjectures.Problems.FanelliMoscardelliDisproof.Proof
cd ..
python3 verify.py
```

Verify repository file integrity against the cryptographic manifest:

```bash
shasum -a 256 -c PROVENANCE.sha256
```

---

## Priority, Attribution & Licensing

This repository is dual-licensed to remain compatible with Mathlib / `google-deepmind/formal-conjectures` while enforcing strict academic and legal attribution:

- **Lean 4 proofs, Python verifiers, and scripts:** [Apache License 2.0](./LICENSE) with mandatory [NOTICE](./NOTICE) retention (Section 4(d)).
- **Papers (`paper.pdf`), figures (`visual.png`), and expositions:** [CC-BY-4.0](./LICENSE-CC.md).
- **Citation & Priority:** Use GitHub's **"Cite this repository"** button ([`CITATION.cff`](./CITATION.cff)). Every release is tagged, hashed in [`PROVENANCE.sha256`](./PROVENANCE.sha256), and archived via Zenodo DOI + Software Heritage (`SWHID`).
