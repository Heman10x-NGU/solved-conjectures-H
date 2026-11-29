# Adversarial Statement-Fidelity & Novelty Audit — Sam Blake Conjecture 5.2

- **Claim Classification**: `RESOLVED-LEAN` (full, unconditional universal theorem for all $M \ge 2$ and all six noncentral twists).
- **Statement-Fidelity Grade**: `F2` (clear, unambiguous primary-source definition from Definition 2.1 and Conjecture 5.2 of `arXiv:2611.19627v1`; exact Hamilton multiplication table; Euclidean integer indexing including negative lags; two-sided compile-time positive, negative, boundary, and group-law controls; independent 4-coordinate Python audit).
- **Evidence Level**: `E4` (independent 4-coordinate Hamilton-product check over 28,080 normalized word/twist pairs + paper table reproduction + 7-layer Lean 4.35.0 kernel check + `leanchecker --fresh` replay; ready for `E7` author outreach).

## 1. Primary-Source Equivalence Check (`Spec.lean` vs. `arXiv:2611.19627v1`)

| Paper Concept (`2611.19627v1.tex`, Def. `typedef`, Conj. `notypeconj`) | Formalization (`Spec.lean`) | Audit Result |
| :--- | :--- | :--- |
| Unit quaternion group $Q_8 = \{\pm 1, \pm i, \pm j, \pm k\}$, $ij=k, jk=i, ki=j, i^2=j^2=k^2=-1$ | `Axis` (`r, i, j, k`), `Q8` (`axis`, `neg`), `basisMul`, `mul` | Exact isomorphism with $Q_8$; independently cross-checked against 4-coordinate Hamilton product on all 64 ordered pairs in `verify.py`. |
| Conjugation $x \mapsto x^*$ (inversion on $Q_8$) | `conj x := ⟨x.axis, x.neg ^^ (x.axis != .r)⟩` | Exact; verified by compile-time `example` `∀ x : Q8, mul x (conj x) = one`. |
| Right $u$-twisted extension $\mathcal{E}_u[s]_{qM+r} = s_r u^q$ ($0 \le r < M, q \in \mathbb{Z}$) | `extend s u z := twist (s[(z % m).toNat]?.getD one) u (z / m)` with Euclidean `Int.ediv`/`Int.emod` and `u^q` via `q % 4` | Exact for all $z \in \mathbb{Z}$ (including negative $z$); for nonempty $s$, $0 \le z \bmod M < M$ so the default `one` is unreachable. |
| Twisted autocorrelation $\vartheta_s^u(\tau) = \sum_{m=0}^{M-1} s_m w_{m+\tau}^*$ | `corr (extend s u) lag a s.length` for each axis `a : Axis` (via `Nat.rec`) | Exact coordinate-by-coordinate quaternion sum in $\mathbb{Z}^4$. |
| Sequence $s$ has type $u$ iff $\vartheta_s^u(\tau) = 0$ for all $\tau \not\equiv 0 \pmod M$ | `HasType s u := ∀ lag : Int, lag % (s.length : Int) ≠ 0 → ∀ a : Axis, corr (extend s u) lag a s.length = 0` | Exact 1-to-1 match. |
| Conjecture 5.2: No sequence of length $M \ge 2$ over $Q_8$ has type $\pm i, \pm j$, or $\pm k$ | `∀ (s : List Q8) (u : Q8), 2 ≤ s.length → u.axis ≠ .r → ¬ HasType s u` | Exact 1-to-1 match; witness-free universal statement. |

## 2. Two-Sided Calibration & Controls

- Inside `Spec.lean`, compile-time `example`s verify:
  - **Boundary control**: $M = 1$ vacuously satisfies `HasType [one] u` for every $u \in Q_8$ (confirming `2 ≤ s.length` is strictly necessary).
  - **Positive control**: normalized quaternary word `[1, i]` has zero lag-1 correlation under central twist `1` (all four axes equal `0`).
  - **Negative control**: twisting `[1, i]` by `i` produces real component `1 ≠ 0` at lag `1`.
  - **Group law**: `mul x (conj x) = one` for all 8 elements of $Q_8$.
- Inside `verify.py`, an independent 4-coordinate Hamilton-product implementation checks:
  - All 64 ordered pairs of units in $Q_8$.
  - All 28,080 normalized word/twist pairs for $M \in \{2, 3, 4, 5\}$ across all 6 noncentral twists.
  - Paper Table calibration: reproduces the exact published counts of normalized perfect quaternary sequences (`2` at $M=2$, `8` at $M=4$).

## 3. Novelty & Prior-Art Check (2026-11-27)

- Source paper: `arXiv:2611.19627v1` (posted **14 Nov 2026**, only v1 exists).
- Forward citations (OpenAlex `W7235286641`, arXiv): only Blake's follow-up 2D array paper `arXiv:2611.20804`, whose Section 7 cites Proposition 5.1 (not any proof of Conjecture 5.2).
- Checked `1337isnot1337/solved-conjectures` (`7a1f4c29`), `the-omega-institute/trureturing`, `tamnd/arxiv`, `Clowdyffs/verified-conjectures`, zbMATH Open, and web search: **0 prior resolutions located as of 2026-11-27**.
