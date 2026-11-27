# Independent Adversarial Audit — `temporal-fairness-3x8`

## 1. Primary-Source Fidelity (`F2`)

- **Primary Source**: Nicholas Teh, *Closing Gaps in Temporal Fair Division for Chores*, `arXiv:2611.25892v1` (19 Nov 2026), frozen at `attempts/temporal-fairness-7/paper.html` (`sha256: 064f7cf1a38e2a77e90296c1e659579f7071fc4c363c8d5b49b4f8c433034b79`).
- **Verbatim Open Question (Section 7)**: *"With three agents, nine chores suffice both for TEF1 nonexistence and for unbounded optimal factors (Theorem 3.1); what is the minimum number needed in each case?"*
- **Definition Match**: Section 2 (Definition 2.1) defines an allocation $\pi : [m] \to [n]$ to be TEF1 iff for every round $t \in [m]$ and every pair of distinct agents $i \neq j$, $d_i(A_i^t) - \max(\{d_i(c) : c \in A_i^t\} \cup \{0\}) \le d_i(A_j^t)$. [Spec.lean](./lean/MathsConjectures/Problems/TemporalFairness3x8/Spec.lean) encodes this exact condition verbatim via `bundleCost`, `ownMax`, and `IsTEF1` using truncating `Nat` subtraction (exact because `ownMax ≤ bundleCost` unconditionally for nonnegative costs).
- **Integer vs. Nonnegative Real Costs**: `Spec.Statement` quantifies over `c : Fin 3 → Fin 8 → Nat`. Every nonnegative rational cost matrix reduces to `Nat` by scaling by the common denominator, and every nonnegative real cost matrix $c \in \mathbb{R}_{\ge 0}^{3 \times 8}$ follows immediately by compactness / finiteness of the $3^8$ allocations (approximating $c$ by rational matrices $c^{(k)} \to c$, some fixed allocation $a \in \{0,1,2\}^8$ is TEF1 for infinitely many $c^{(k)}$, and the weak linear inequalities in `IsTEF1` pass to the limit $k \to \infty$). In particular, `Spec.Statement` implies exact 1-TEF1 existence for all additive nonnegative real 3-agent instances with $m \le 8$.
- **Controls**: Includes a positive 8-chore control (`IsTEF1 8 unitCost8 cyclicAlloc8`) and a negative 9-chore control from Table 3 of `arXiv:2611.25892v1` (`¬ IsTEF1 9 table3Cost9 sampleAlloc9`).

## 2. Scope & Claim Calibration (`RESOLVED-LEAN`)

- Combined with Teh's Theorem 3.1 (`arXiv:2611.25892v1`, giving $m = 9$ counterexamples both for TEF1 nonexistence and for unbounded optimal $\alpha$-TEF1 factors), proving universal 1-TEF1 existence for $n = 3, m = 8$ completely resolves both halves of the Section 7 open question:
  - Minimum chores for 3-agent TEF1 nonexistence: **exact threshold $9$**.
  - Minimum chores for 3-agent unbounded optimal TEF1 factor: **exact threshold $9$** (since exact $1$-TEF1 always exists for $m \le 8$, the optimal factor is identically $1$ on all $m \le 8$).
- Supersedes our earlier intermediate bound `results/temporal-fairness-3x7/` ($m = 7$, which had narrowed the threshold to $\{8, 9\}$).
- Note that Teh's upper-bound construction at $m = 9$ is cited from Theorem 3.1 of `arXiv:2611.25892v1` (and independently checked in `results/temporal-fairness-3x8/verify.py` for both Table 2 and Table 3, including all 9 single-chore deletions of each); the Lean theorem formalizes the open lower bound (`m = 8` universal existence).

## 3. Verification & Trusted Computing Base (`E4`)

- **Lock**: `locks/TemporalFairness3x8.lock.json` (`Spec.lean` Unix LF, SHA-256 `602101704d8f3b0cddedd8845b4e167b8eadcc5a8fd0388475443a47686979e4`).
- **7-layer `verify_lean.py` receipt** (`VERIFICATION_RECEIPT.json`): `"verdict": "PROVED"`, `"passed": true`, `"errors": []`.
  - Layer 1 (`spec-hash-lock`): pass.
  - Layer 2 (`import-and-source-boundary`): pass (13 pure-`Init` files scanned, 0 external imports beyond `Init`/`Std`).
  - Layer 3 (`clean-isolated-build`): pass (`Spec.olean` hash preserved byte-identically; `+Proof` 14 jobs built cleanly in `388.687s` with 0 warnings).
  - Layer 4 (`kernel-type-binding`): pass (`theorem _kernel_bound : Spec.Statement := Proof.resolution`).
  - Layer 5 (`axiom-and-environment-audit`): pass (`["propext", "Classical.choice", "Quot.sound"]` only; `810` owned constants, `497` owned theorems, `3,047` reachable constants, zero `sorry`/`admit`/`native_decide`/`partial`/unsafe bypasses).
  - Layer 6 (`fresh-stock-kernel-replay`): pass (`leanchecker --fresh` on `Proof` in `320.148s` plus per-module `leanchecker -v` across all 13 modules).
  - Layer 7 (`deterministic-receipt`): pass.
- **Independent Computational Check**: `python results/temporal-fairness-3x8/verify.py` independently verifies (a) Table 3 prefix counts `[3,6,6,6,6,5,5,3,0]`, (b) TEF1 admissibility of all 18 single-chore 8-chore deletions of Table 2 (exponential costs) and Table 3, and (c) an independent unsymmetrized trimmed LRAT refutation (`302,823` input clauses, `23,764` derived clauses, `581,870` checked hints; `exit 0` in ~14s).
- **Prior-Art Audit**: `results/temporal-fairness-3x8/PRIOR_ART.json` (`complete: true`, `15 hits, 0 failed queries`) confirms zero competing resolutions of the 3-agent 8-chore TEF1 threshold in `1337isnot1337/solved-conjectures`, `the-omega-institute/trureturing`, `formal-conjectures`, or recent arXiv preprints.
- **Outstanding Obligations**: Independent second-kernel (Comparator/nanoda) replay and external mathematical review / author confirmation.
