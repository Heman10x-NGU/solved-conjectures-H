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
      <a href="problems/01-fanelli-moscardelli/paper.pdf">
        <img src="problems/01-fanelli-moscardelli/paper_page1.png" alt="Fanelli-Moscardelli Paper Page 1" width="100%"/>
      </a>
      <br/>
      <strong>2-Page Formal Paper &amp; Proof Architecture</strong> — Complete 9-lemma proof summary, exact table for <code>N = 3..11</code>, and standalone Lean 4.35.0 module map.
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
