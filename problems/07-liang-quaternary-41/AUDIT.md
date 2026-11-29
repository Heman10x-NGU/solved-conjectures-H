# Independent Adversarial Audit — `liang-quaternary-41`

## 1. Primary-Source Fidelity (`F2`)

- **Source**: Kai Liang, *Quaternary games with infinite misère quotients*, `arXiv:2611.29198v1` (Nov 2026), Section 4, Conjecture 4.1, frozen at `attempts/wave4-discovery/sources/2611.29198.tex` (`sha256: 53b067939d5dd4bae623dbb68e1708bd646d54212744e13e71508125ad64daab`).
- **Move rules check**: Quaternary octal-code notation `0.3122` allows taking $s$ tokens from a heap of size $h$ leaving $0$ heaps when $s \in \{1, 2\}$ (digits $d_1 = 3 = 1+2$, $d_2 = 1$, $d_3 = 2$, $d_4 = 2$: take $1$ leaving $0$ or $1$ heap; take $2$ leaving $0$ heaps only; take $3$ or $4$ leaving $1$ heap only). [Spec.lean](./lean/MathsConjectures/Problems/LiangQuaternary41/Spec.lean) encodes this exact move set in `smaller h`: `(h == s && s <= 2) || (s < h && s != 2)` for $s \in \{1, 2, 3, 4\}$.
- **Misère win condition**: `win k p` returns `true` when `moves p` is empty (no move available = previous player took the last move = next player wins in misère play) or some legal child is losing; with fuel `4 + x + y` equal to total heap size, every move strictly decreases total size so fuel `0` is only reached at terminal positions.
- **Exact statement check**: `OriginalConjecture := ClassifiedFrom 0`, and `Statement := ¬ ClassifiedFrom 0 ∧ (∀ k, ClassifiedFrom k ↔ 3 ≤ k)`. Witness-free specification with 7 compile-time controls (`win 0 [] = true`, `smaller 1..5`, `win 1 [1] = false`, `win 2 [2] = true`).

## 2. Scope & Claim Calibration (`RESOLVED-LEAN`)

- Disproves Liang Conjecture 4.1 unconditionally via the strictly positive pair `(2, 2, 2, 7)` ($\mathcal{N}$) vs. `(2, 2, 2, 14)` ($\mathcal{P}$), both carrying 98-type key `(2, 0, false)`.
- Completely classifies the quadrant threshold for the 98-type rule: `ClassifiedFrom k` holds **if and only if $k \ge 3$** (so the disproof holds even when restricted to positive heaps $x, y \ge 1$ or $x, y \ge 2$, and the conjectured 98-state table is exact on $x, y \ge 3$).

## 3. Verification & Trusted Computing Base (`E4`)

- **Lock**: `locks/LiangQuaternary41.lock.json` (`Spec.lean` Unix LF, SHA-256 `4f072ab26be56ee0f5eeb228f71550fe0b93badd41b08f20c1c435ec5f95e19b`).
- **7-layer `verify_lean.py` receipt** (`VERIFICATION_RECEIPT.json`): `"verdict": "PROVED"`, `"passed": true`, `"errors": []`.
  - Layer 1 (`spec-hash-lock`): pass.
  - Layer 2 (`import-and-source-boundary`): pass (6 files scanned, `Init` only).
  - Layer 3 (`clean-isolated-build`): pass (`Spec.olean` hash preserved byte-identically; `+Proof` 7 jobs built in `27.305s`, zero warnings).
  - Layer 4 (`kernel-type-binding`): pass (`theorem _kernel_bound : Spec.Statement := Proof.resolution`, `-DwarningAsError=true`).
  - Layer 5 (`axiom-and-environment-audit`): pass (`["propext", "Classical.choice", "Quot.sound"]` only; 151 owned constants, 122 owned theorems, 1,999 reachable constants, zero unsafe/partial/opaque bypasses).
  - Layer 6 (`fresh-stock-kernel-replay`): pass (`leanchecker --fresh` on `Proof` and per-module `leanchecker -v` across all 6 modules).
  - Layer 7 (`deterministic-receipt`): pass.
- **Standalone Python verification**: `results/liang-quaternary-41/verify.py` exits `0` (`PASS: 5,184 transfer equations; sharp lower cutoff 3`).
- **Prior-art audit**: `results/liang-quaternary-41/PRIOR_ART.json` plus targeted GitHub/arXiv checks confirm `solved-conjectures` #937/#939/#941/#944/#956–#958 cover other games (`0.3312`, `0.3123`) and three-heap slices, NOT the four-heap `0.3122` Conjecture 4.1.
- **Outstanding obligations**: Independent second-kernel (Comparator/nanoda) replay and external mathematical review.
