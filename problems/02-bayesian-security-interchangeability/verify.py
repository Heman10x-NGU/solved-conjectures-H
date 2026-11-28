#!/usr/bin/env python3
"""Independent exact-rational verification of the 3x3 counterexample refuting
Li–Conitzer–Korzhyk (IJCAI 2016 / arXiv:1602.01896), Theorem 2 (Interchangeability)
and proving non-convexity of the Bayes–Nash defender coverage set.
"""
from __future__ import annotations

from fractions import Fraction


M, N, R = 3, 3, 2
PI = [Fraction(1, 3)] * 3
D_U = [Fraction(0)] * 3
D_C = [Fraction(2)] * 3
A_U = [
    [Fraction(3), Fraction(4), Fraction(5)],
    [Fraction(5), Fraction(4), Fraction(4)],
    [Fraction(3), Fraction(5), Fraction(3)],
]
A_C = [
    [Fraction(0), Fraction(1), Fraction(0)],
    [Fraction(3), Fraction(2), Fraction(3)],
    [Fraction(-2), Fraction(1), Fraction(2)],
]


def attacker_util(c: list[Fraction], theta: int, t: int) -> Fraction:
    return A_U[theta][t] - (A_U[theta][t] - A_C[theta][t]) * c[t]


def defender_util(c: list[Fraction], p: list[list[Fraction]]) -> Fraction:
    return sum(
        PI[th] * sum(p[th][t] * (D_U[t] + (D_C[t] - D_U[t]) * c[t]) for t in range(M))
        for th in range(N)
    )


def verify_bne(c: list[Fraction], p: list[list[Fraction]]) -> tuple[bool, str]:
    if not (len(c) == M and sum(c) == R and all(0 <= x <= 1 for x in c)):
        return False, "invalid defender strategy"
    for th in range(N):
        if not (len(p[th]) == M and sum(p[th]) == 1 and all(x >= 0 for x in p[th])):
            return False, f"invalid attacker strategy for type {th}"
        utils = [attacker_util(c, th, t) for t in range(M)]
        mx = max(utils)
        for t in range(M):
            if p[th][t] > 0 and utils[t] != mx:
                return False, f"type {th} assigns positive mass to non-BR target {t} ({utils[t]} < {mx})"
    gains = [
        (D_C[t] - D_U[t]) * sum(PI[th] * p[th][t] for th in range(N))
        for t in range(M)
    ]
    for t in range(M):
        for s in range(M):
            if c[t] > 0 and c[s] < 1 and gains[s] > gains[t]:
                return False, f"defender can shift coverage from {t} to {s} ({gains[s]} > {gains[t]})"
    return True, "ok"


def main() -> None:
    # 1. Strict validity
    assert sum(PI) == 1 and all(x > 0 for x in PI)
    assert all(D_C[t] > D_U[t] for t in range(M))
    assert all(A_U[th][t] > A_C[th][t] for th in range(N) for t in range(M))

    # 2. Two exact rational BNEs
    c0 = [Fraction(11, 14), Fraction(9, 14), Fraction(8, 14)]
    p0 = [
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
    ]
    c3 = [Fraction(19, 39), Fraction(32, 39), Fraction(27, 39)]
    p3 = [
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]

    ok0, msg0 = verify_bne(c0, p0)
    ok3, msg3 = verify_bne(c3, p3)
    assert ok0, msg0
    assert ok3, msg3
    assert defender_util(c0, p0) == Fraction(4, 3)
    assert defender_util(c3, p3) == Fraction(4, 3)

    # 3. Interchangeability fails in both cross-pairings
    ok03, msg03 = verify_bne(c0, p3)
    ok30, msg30 = verify_bne(c3, p0)
    assert not ok03 and not ok30

    # 4. Non-convexity of BNE defender coverage set at midpoint c_mid = (c0 + c3)/2
    c_mid = [(c0[t] + c3[t]) / 2 for t in range(M)]
    assert c_mid == [Fraction(695, 1092), Fraction(799, 1092), Fraction(690, 1092)]
    br = []
    for th in range(N):
        utils = [attacker_util(c_mid, th, t) for t in range(M)]
        mx = max(utils)
        br.append([t for t in range(M) if utils[t] == mx])
    assert br == [[2], [0], [2]]
    p_mid = [
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    c_dev = [Fraction(1), Fraction(0), Fraction(1)]
    assert defender_util(c_mid, p_mid) == Fraction(4150, 3276)
    assert defender_util(c_dev, p_mid) == Fraction(2, 1)
    assert defender_util(c_mid, p_mid) < defender_util(c_dev, p_mid)

    print("PASS: g_3x3 strictly positive counterexample verified.")
    print(f"  (c0, p0) BNE = {ok0}, (c3, p3) BNE = {ok3}")
    print(f"  (c0, p3) fails: {msg03}")
    print(f"  (c3, p0) fails: {msg30}")
    print(f"  c_mid = {[str(x) for x in c_mid]}, unique BR = {br}, def payoff {defender_util(c_mid, p_mid)} < {defender_util(c_dev, p_mid)}")


if __name__ == "__main__":
    main()
