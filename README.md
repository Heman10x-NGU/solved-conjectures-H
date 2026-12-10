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
  <a href="https://doi.org/10.5281/zenodo.25061749"><img src="https://zenodo.org/badge/DOI/10.5281/zenodo.25061749.svg" alt="DOI 10.5281/zenodo.25061749"></a>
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
| **05** | [**Coons's `ℓ`-ary Partition Problem — Adjacent `lim inf` Collapse**](problems/08-coons-liminf-counterexample/)<br><sub>Michael Coons (`arXiv:2611.08109v1`, Section 3)</sub> | **`Disproved`** | Proves at radix `ℓ = 4` with adjacent digit caps `8` and `9` that both lower logarithmic growth exponents equal `1/2` (`b_{4,8}(4ᵗ-1) = b_{4,9}(4ᵗ-1) = 2^(t-1)` and `n ≤ 16·b_{4,8}(n)²`), disproving universal strict `lim inf` separation. | [Paper](problems/08-coons-liminf-counterexample/paper.pdf) · [Lean](problems/08-coons-liminf-counterexample/lean/) · [Verify](problems/08-coons-liminf-counterexample/verify.py) | `Lean 4.35` · `172 thms` · `5.98s` · `leanchecker --fresh` |
| **06** | [**Bayesian Security Games — Equilibrium Interchangeability & Convexity**](problems/02-bayesian-security-interchangeability/)<br><sub>Li, Conitzer & Korzhyk (IJCAI 2016 / `arXiv:1602.01896`, Theorem 2) · Attr: Conitzer (`arXiv:2610.08796`)</sub> | **`Disproved`** | Explicit `3×3` uniform-prior integer-payoff counterexample refuting Nash equilibrium interchangeability and proving the Bayes–Nash defender coverage set is non-convex (constructive `[propext, Quot.sound]` only). | [Paper](problems/02-bayesian-security-interchangeability/paper.pdf) · [Lean](problems/02-bayesian-security-interchangeability/lean/) · [Verify](problems/02-bayesian-security-interchangeability/verify.py) | `Lean 4.35` · `204 thms` · `1.01s` · `leanchecker --fresh` |
| **07** | [**Unit Quaternion Sequences — Sam Blake Conjecture 5.2**](problems/09-blake-quaternion-5-2/)<br><sub>Sam Blake (`arXiv:2611.19627v1`, Conjecture 5.2)</sub> | **`Proved`** | Proves no sequence of length `M ≥ 2` over `Q₈ = {±1, ±i, ±j, ±k}` has noncentral type `±i, ±j, ±k` via a 5-line lag-1 parity obstruction using `Q₈ → Q₈/{±1} ≅ 𝔽₂²` (constructive `[propext, Quot.sound]` only). | [Paper](problems/09-blake-quaternion-5-2/paper.pdf) · [Lean](problems/09-blake-quaternion-5-2/lean/) · [Verify](problems/09-blake-quaternion-5-2/verify.py) | `Lean 4.35` · `32 thms` · `3.64s` · `leanchecker --fresh` |
| **08** | [**Misère Quaternary Game `0.3122` — Kai Liang Conjecture 4.1**](problems/07-liang-quaternary-41/)<br><sub>Kai Liang (`arXiv:2611.29198v1`, Conjecture 4.1)</sub> | **`Disproved + Repaired`** | Disproves the 98-state four-heap rule via `(2,2,2,7)` (`N`) vs. `(2,2,2,14)` (`P`), and proves the exact sharp threshold `ClassifiedFrom(k) ↔ 3 ≤ k` via period-7 folding and `5,184` kernel-checked transfer equations. | [Paper](problems/07-liang-quaternary-41/paper.pdf) · [Lean](problems/07-liang-quaternary-41/lean/) · [Verify](problems/07-liang-quaternary-41/verify.py) | `Lean 4.35` · `122 thms` · `24.6s` · `leanchecker --fresh` |
| **09** | [**PatternMiner Conjecture B.6.1 — Kazhdan–Lusztig Top Coefficient in `S₁₁`**](problems/06-patternminer-b61-counterexample/)<br><sub>Zeng, Hasan, Yang, Meng & Kvinge (`arXiv:2611.33966v1`, Conj. B.6.1)</sub> | **`Disproved`** | Disproves the genus-zero bound `[q^((d-1)/2)] P_{x,w}(q) ≤ 1` in `S₁₁` (`d = 13, c = 4, G = 0`, universally connected chains) with `[q⁶] P_{x,w}(q) = 3 > 1` via first-principles Hecke/KL formalization and 1,072-node SWAR DAG. | [Paper](problems/06-patternminer-b61-counterexample/paper.pdf) · [Lean](problems/06-patternminer-b61-counterexample/lean/) · [Verify](problems/06-patternminer-b61-counterexample/verify.py) | `Lean 4.35` · `1,525 thms` · `30.0s` · `leanchecker --fresh` |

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
  <tr>
    <td width="50%" valign="top">
      <a href="problems/08-coons-liminf-counterexample/README.md">
        <img src="problems/08-coons-liminf-counterexample/visual.png" alt="Coons l-ary Partition lim inf Collapse at 1/2" width="100%"/>
      </a>
      <br/>
      <strong>05 · Coons's <code>ℓ</code>-ary Partition <code>lim inf</code> Disproof (arXiv:2611.08109)</strong> — At base <code>4</code> with digit caps <code>8</code> and <code>9</code>, upper exponents diverge while both <code>lim inf</code> exponents collapse to <code>1/2</code>.
    </td>
    <td width="50%" valign="top">
      <a href="problems/02-bayesian-security-interchangeability/README.md">
        <img src="problems/02-bayesian-security-interchangeability/visual.png" alt="Bayesian Security Interchangeability and Non-Convexity Disproof" width="100%"/>
      </a>
      <br/>
      <strong>06 · Bayesian Security Games Disproof (IJCAI 2016)</strong> — Explicit <code>3×3</code> uniform-prior counterexample refuting Nash equilibrium interchangeability and proving non-convexity of the BNE defender coverage set.
    </td>
  </tr>
  <tr>
    <td width="50%" valign="top">
      <a href="problems/09-blake-quaternion-5-2/README.md">
        <img src="problems/09-blake-quaternion-5-2/visual.png" alt="Lag-1 Parity Obstruction Proving Blake Conjecture 5.2" width="100%"/>
      </a>
      <br/>
      <strong>07 · Unit Quaternion Sequences (arXiv:2611.19627, Conj. 5.2)</strong> — Five-line lag-1 parity obstruction via <code>Q₈ → Q₈/{±1} ≅ 𝔽₂²</code> ruling out every noncentral twist for all <code>M ≥ 2</code>.
    </td>
    <td width="50%" valign="top">
      <a href="problems/07-liang-quaternary-41/README.md">
        <img src="problems/07-liang-quaternary-41/visual.png" alt="Misere Quaternary Game 0.3122 Sharp Cutoff k = 3" width="100%"/>
      </a>
      <br/>
      <strong>08 · Misère Quaternary Game <code>0.3122</code> (arXiv:2611.29198, Conj. 4.1)</strong> — Disproved at <code>(2,2,2,7)</code> vs. <code>(2,2,2,14)</code> and sharply repaired: the 98-state rule holds on <code>x, y ≥ k</code> iff <code>k ≥ 3</code>.
    </td>
  </tr>
  <tr>
    <td width="50%" valign="top">
      <a href="problems/06-patternminer-b61-counterexample/README.md">
        <img src="problems/06-patternminer-b61-counterexample/visual.png" alt="PatternMiner Conjecture B.6.1 Counterexample in S11" width="100%"/>
      </a>
      <br/>
      <strong>09 · PatternMiner Conj. B.6.1 Disproof (arXiv:2611.33966)</strong> — First counterexample in <code>S₁₁</code> (genus 0, odd length 13, universally connected chains) with top Kazhdan–Lusztig coefficient <code>[q⁶] P_{x,w}(q) = 3 &gt; 1</code>.
    </td>
    <td width="50%" valign="top">
      <a href="problems/06-patternminer-b61-counterexample/paper.pdf">
        <img src="problems/06-patternminer-b61-counterexample/paper_page1.png" alt="PatternMiner Conj. B.6.1 Paper Page 1" width="100%"/>
      </a>
      <br/>
      <strong>09 · 2-Page Formal Paper</strong> — First-principles Lean 4.35 Hecke algebra / Kazhdan–Lusztig formalization and 1,072-node SWAR DAG certificate (1,525 theorems, 30.0s build).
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
