# Independent Adversarial Audit — `liu-mds-even-all`

## 1. Primary-Source Fidelity (`F2`)

- **Source**: Liu, `arXiv:2611.30048v1` (Nov 2026), Conjecture 1, frozen at `attempts/liu-mds-32/2611.30048v1.pdf` (`sha256: 81540e47285a766a2285f4ef447fafd57c70fd9463fcc4031464c7964df586cb`).
- **Verbatim conjecture**: *"For an even $q \ge 4$, there do not exist $q$-ary $[q + 2, 3]$ self-orthogonal MDS codes."*
- **Spec check**: [Spec.lean](./lean/MathsConjectures/Problems/LiuMdsEvenAll/Spec.lean) quantifies over ALL `m ≥ 2` and ALL characteristic-$2$ field structures `K : F2Field (2 ^ m)` (axiomatized directly from the commutative field laws plus `add a a = zero` with zero Mathlib), defines `Orth K G` (`G Gᵀ = 0`), `Arc K G` (all $\binom{q+2}{3}$ $3\times 3$ determinants nonzero, equivalent to $[q+2, 3, q]$ MDS), and proves the exact biconditional:
  `∀ m ≥ 2, ∀ K : F2Field (2^m), HasCode (2^m) K ↔ 4 ≤ m`.
- **Controls**: Includes 4 compile-time positive/negative controls over `gf2` (`Arc gf2 g2Arc`, `¬ Orth gf2 g2Arc`, `Orth gf2 g2Orth`, `¬ Arc gf2 g2Orth`).

## 2. Scope & Claim Calibration (`RESOLVED-LEAN`)

- This result completely settles Liu Conjecture 1 across **every** even prime power $q = 2^m \ge 4$: Conjecture 1 holds for $q \in \{4, 8\}$ ($m \in \{2, 3\}$) and fails for **every** $q = 2^m \ge 16$ ($m \ge 4$).
- It supersedes the single-point disproof at $q = 32$ (`results/liu-mds-32-counterexample/`) with a complete iff classification across all characteristic-2 finite fields.
- Liu Conjecture 2 (odd prime powers $q \ge 3$, $[q+1, (q-1)/2]$ codes) is a separate conjecture addressed partially by `results/liu-mds-odd-7/` and `results/liu-mds-odd-grs/`.

## 3. Verification & Trusted Computing Base (`E4`)

- **Lock**: `locks/LiuMdsEvenAll.lock.json` (Unix LF `Spec.lean`).
- **7-layer `verify_lean.py` receipt** (`VERIFICATION_RECEIPT.json`): `"verdict": "PROVED"`, `"passed": true`, `"errors": []`.
  - Layer 1 (`spec-hash-lock`): pass.
  - Layer 2 (`import-and-source-boundary`): pass (7 files scanned, 0 external imports).
  - Layer 3 (`clean-isolated-build`): pass (`Spec.olean` hash preserved byte-identically; `+Proof` 8 jobs built in `35.02s`).
  - Layer 4 (`kernel-type-binding`): pass (`theorem _kernel_bound : Spec.Statement := Proof.resolution`, `-DwarningAsError=true`).
  - Layer 5 (`axiom-and-environment-audit`): pass (`["propext", "Classical.choice", "Quot.sound"]` only; 792 owned constants, 606 owned theorems, 3,961 reachable constants, zero unsafe/partial/opaque bypasses).
  - Layer 6 (`fresh-stock-kernel-replay`): pass (`leanchecker --fresh -v` on `Proof` and per-module `leanchecker -v` across all 7 modules).
  - Layer 7 (`deterministic-receipt`): pass.
- **Standalone Python verification**: `results/liu-mds-even-all/verify.py` exits `0` (`ALL VERIFICATION CHECKS PASSED`), independently certifying every normalized frame at $q \in \{4, 8\}$ (1 and 10 quadratic-annihilator obstructions) and explicit self-orthogonal MDS generator matrices at $q \in \{16, 32, 64, 128, 256\}$.
- **Prior-art audit**: Checked in `results/liu-mds-even-all/PRIOR_ART.json` (complete query receipt, 0 failed queries, no competing Lean formalization or resolution of Liu Conjecture 1).
- **Outstanding obligations**: Independent second-kernel (Comparator/nanoda) replay and external mathematical review.
