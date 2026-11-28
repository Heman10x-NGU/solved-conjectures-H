# Independent Adversarial Audit — `board-game-parking-52`

## 1. Primary-Source Fidelity (`F2`)

- **Source**: Alexander Clifton, Pamela E. Harris, and Manahil Khaqan, *Board game parking functions*, `arXiv:2611.29890v1` (22 Nov 2026), Section 5, Question 5.2, frozen at `attempts/wave4-discovery/sources/2611.29890.tex` (`sha256: bd61d38b4c198724a3043751c873e617f2ed5044a97d3ffb1fd045b66d24bfc7`).
- **Backgammon parking semantics check**: In `Spec.lean`, `backStep b car pref` parks `car` directly at 0-indexed spot `pref` when `b[pref]? = some 0`, and otherwise overwrites spot `pref` with `car` and bumps the displaced occupant `old` to the lowest-indexed empty spot `firstZeroAux b1 0`. Running cars `1, ..., n` from `List.replicate n 0` (`backOutcome n w`) over all `w ∈ allWords n n` reproduces `Out_B` verbatim.
- **Target permutation & Motzkin numbers**: `targetPerm n k` produces `[1, ..., k, n, n-1, ..., k+1]` (`[4,3,2,1]`, `[1,4,3,2]`, `[1,2,4,3]` at $n=4, k=0,1,2$); `motzkin n := motzkinAux n 0` counts Motzkin lattice paths (`H`, `U`, `D`) starting and ending at height `0` without dropping below `0` (`M_0 = 1, M_4 = 9, M_5 = 21`).
- **Exact statement check**: `Spec.Statement` is witness-free:
  `∀ k : Nat, ∃ terms : List (Int × Int), (∀ p ∈ terms, 0 ≤ (k : Int) + 1 + p.2) ∧ ∀ n : Nat, k < n → (outcomeCount n (targetPerm n k) : Int) = evalMotzkinSum terms n`.
  The non-negativity guard `0 ≤ k + 1 + p.2` guarantees that `n + s ≥ 0` for every $n > k$, eliminating `Int.toNat` truncation edge cases. Ten compile-time positive and negative `decide +kernel` controls (`motzkin 0/4/5`, `targetPerm 4 0/1/2`, `outcomeCount 4 (targetPerm 4 0/1/2) = 9/12/14`, `outcomeCount 4 (targetPerm 4 1) ≠ 9`) guard against encoding errors.

## 2. Scope & Claim Calibration (`RESOLVED-LEAN`)

- Resolves Clifton–Harris–Khaqan Question 5.2 completely and unconditionally for **all** $k \in \mathbb{N}$ and **all** $n > k$ (no finite cutoff, no unproved generating-function hypothesis, and the $k = 0$ Theorem 3.16 base case is itself formally proved from first principles in `MotzkinRec.lean` and `BackgammonRev.lean`).

## 3. Verification & Trusted Computing Base (`E4`)

- **Lock**: `locks/BoardGameParking52.lock.json` (`Spec.lean` Unix LF, SHA-256 `033639baca2c5b6f8d2c5934064df4f0ff7f24eb640d9024950c9752fc35e3b5`).
- **7-layer `verify_lean.py` receipt** (`VERIFICATION_RECEIPT.json`): `"verdict": "PROVED"`, `"passed": true`, `"errors": []`.
  - Layer 1 (`spec-hash-lock`): pass.
  - Layer 2 (`import-and-source-boundary`): pass (9 files scanned, `Init` only).
  - Layer 3 (`clean-isolated-build`): pass (`Spec.olean` hash preserved byte-identically; `+Proof` 10 jobs built in `28.404s`, zero warnings).
  - Layer 4 (`kernel-type-binding`): pass (`theorem _kernel_bound : Spec.Statement := Proof.resolution`, `-DwarningAsError=true`).
  - Layer 5 (`axiom-and-environment-audit`): pass (`["propext", "Classical.choice", "Quot.sound"]` only; 1,724 owned constants, 1,601 owned theorems, 4,128 reachable constants, zero unsafe/partial/opaque bypasses).
  - Layer 6 (`fresh-stock-kernel-replay`): pass (`leanchecker --fresh` on `Proof` and per-module `leanchecker -v` across all 9 modules).
  - Layer 7 (`deterministic-receipt`): pass.
- **Standalone Python verification**: `results/board-game-parking-52/verify.py` exits `0` (`PASS: brute_force=21, prefix_identity_boards=1944, motzkin_formula_cases=63 (k=0..5, n<=13)`).
- **Prior-art audit**: `results/board-game-parking-52/PRIOR_ART.json` (`complete: true`, 0 failed queries) confirms 0 hits for `2611.29890` or backgammon parking Question 5.2 in `1337isnot1337/solved-conjectures`, `trureturing`, or `formal-conjectures` (the `Motzkin` hits in `solved-conjectures` concern unrelated Motzkin density on compact groups).
- **Outstanding obligations**: Independent second-kernel (Comparator/nanoda) replay and external mathematical review.
