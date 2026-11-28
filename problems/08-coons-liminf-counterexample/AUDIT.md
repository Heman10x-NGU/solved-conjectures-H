# Adversarial Statement-Fidelity & Novelty Audit — Disproof of Coons's Adjacent `liminf` Question

- **Claim Classification**: `RESOLVED-LEAN` (full unconditional disproof `¬ Spec.Statement` of the universal strict adjacent lower-exponent ordering question in Michael Coons, `arXiv:2611.08109v1`, §3, *"What about the limit inferiors?"*).
- **Statement-Fidelity Grade**: `F2` (faithful 47-line pure-`Init` formalization in `Spec.lean`: exact least-significant-digit recursive counter `bCount ℓ k n` for finite-support $\ell$-ary expansions with digits $0 \le d_i \le k$, rational-separator formulation of strict $\liminf$ inequality equivalent by density of $\mathbb{Q}$ for positive sequences, completely witness-free — neither radix $4$, caps $8, 9$, nor exponent $1/2$ appear in `Spec.lean`; compile-time positive & negative controls verified).
- **Evidence Level**: `E4` (independent Python verifier `verify.py` checking all reachable carry transitions for both caps + full coin-change DP through $n = 16{,}383$ + 7-layer `scripts/verify_lean.py --claim disprove` + `leanchecker --fresh`, standard axioms `["propext", "Classical.choice", "Quot.sound"]` only).

## Novelty & Prior-Art Check (2026-11-27)
- Fail-closed prior-art check recorded in `PRIOR_ART.json` (`"complete": true`, 0 failed queries).
- Distinct from `trureturing`'s resolution of the adjacent `limsup` question at caps $5, 6$ (which explicitly left the `liminf` question outside its scope) and from IRSI's note on CW2 (first linear maximum threshold).
- Scope note: Our disproof establishes equality at positive exponent $1/2$ ($\ell = 4$, caps $8, 9$); the trivial zero-exponent case at smaller caps is elementary, so we claim specifically a kernel-verified negative answer to Coons's universal strict adjacent-`liminf` question at positive growth exponent.
