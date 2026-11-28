#!/usr/bin/env python3
"""Independent verification for Clifton-Harris-Khaqan Question 5.2 (arXiv:2611.29890v1).

Verifies:
1. Exact backgammon preimage counts |Out_B^{-1}(1..k, n..k+1)| by brute force (n <= 6)
   and backward dynamic programming (k <= 5, n <= 13).
2. Universal Catalan-Ballot recurrence:
     Q^{(k-1)}_{n+1} = Q^{(k)}_n + sum_{j=0}^{k-1} C_j * Q^{(k-1-j)}_{n-j}.
3. Universal Ballot-Number Theorem on all prefix-identity partial boards through r = 4, m = 4.
4. Explicit Laurent polynomial Motzkin expansion P_k(E) matching every (k, n) with k <= 5, n <= 13.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import product
from math import comb


def run_backgammon(w: tuple[int, ...], L: int | None = None) -> tuple[int, ...]:
    n = len(w) if L is None else L
    b = [0] * n
    for car, pref in enumerate(w, 1):
        if b[pref] == 0:
            b[pref] = car
        else:
            old = b[pref]
            b[pref] = car
            b[b.index(0)] = old
    return tuple(b)


def target_perm(n: int, k: int) -> tuple[int, ...]:
    return tuple(list(range(1, k + 1)) + list(range(n, k, -1)))


def motzkin_list(N: int) -> list[int]:
    @lru_cache(maxsize=None)
    def aux(step: int, h: int) -> int:
        if step == 0:
            return 1 if h == 0 else 0
        res = aux(step - 1, h) + aux(step - 1, h + 1)
        if h > 0:
            res += aux(step - 1, h - 1)
        return res
    return [aux(i, 0) for i in range(N + 1)]


def catalan(j: int) -> int:
    return comb(2 * j, j) // (j + 1)


def ballot(r: int, g: int) -> int:
    if g == 0:
        return 1
    if r == 0:
        return 0
    return sum(ballot(r - 1, q) for q in range(min(g, r - 1) + 1))


def count_backgammon_dp(pi: tuple[int, ...]) -> int:
    n = len(pi)

    @lru_cache(maxsize=None)
    def dp(board: tuple[int, ...], t: int) -> int:
        if t == 0:
            return 1
        p = board.index(t)
        total = 0
        b1 = list(board)
        b1[p] = 0
        total += dp(tuple(b1), t - 1)
        z0 = board.index(0) if 0 in board else n
        for q in range(z0):
            if q == p:
                continue
            b2 = list(board)
            b2[p] = board[q]
            b2[q] = 0
            total += dp(tuple(b2), t - 1)
        return total

    return dp(pi, n)


def build_motzkin_polys(max_k: int) -> list[dict[int, int]]:
    P: list[dict[int, int]] = [{0: 1}]
    for k in range(1, max_k + 1):
        cur: dict[int, int] = {}
        for sh, co in P[k - 1].items():
            cur[sh + 1] = cur.get(sh + 1, 0) + co
        for j in range(k):
            cj = catalan(j)
            for sh, co in P[k - 1 - j].items():
                cur[sh - j] = cur.get(sh - j, 0) - cj * co
        cur = {sh: co for sh, co in sorted(cur.items(), reverse=True) if co != 0}
        P.append(cur)
    return P


def main() -> None:
    M = motzkin_list(25)
    assert M[:10] == [1, 1, 2, 4, 9, 21, 51, 127, 323, 835]

    bf_checked = 0
    for n in range(1, 7):
        by_out: dict[tuple[int, ...], int] = {}
        for w in product(range(n), repeat=n):
            out = run_backgammon(w)
            by_out[out] = by_out.get(out, 0) + 1
        for k in range(n):
            pi = target_perm(n, k)
            assert by_out.get(pi, 0) == count_backgammon_dp(pi)
            bf_checked += 1

    board_checked = 0
    for r in range(0, 5):
        for m in range(1, 5):
            L = r + m
            if L ** r > 60000:
                continue
            counts: dict[tuple[int, ...], int] = {}
            for w in product(range(L), repeat=r):
                b = run_backgammon(w, L)
                counts[b] = counts.get(b, 0) + 1
            for b, cnt in counts.items():
                z0 = b.index(0)
                if list(b[:z0]) == list(range(1, z0 + 1)):
                    assert cnt == ballot(r, z0), f"Ballot mismatch at {b}: {cnt} != {ballot(r, z0)}"
                    board_checked += 1

    for r in range(0, 12):
        for g in range(0, r + 1):
            lhs = ballot(r + 1, g)
            rhs = sum(catalan(j) * ballot(r - j, g - j) for j in range(g + 1))
            assert lhs == rhs

    P = build_motzkin_polys(6)
    assert P[0] == {0: 1}
    assert P[1] == {1: 1, 0: -1}
    assert P[2] == {2: 1, 1: -2, 0: 1, -1: -1}
    assert P[3] == {3: 1, 2: -3, 1: 3, 0: -3, -1: 2, -2: -2}

    dp_checked = 0
    for k in range(0, 6):
        for sh in P[k]:
            assert k + 1 + sh >= 0
        for n in range(k + 1, 14):
            exact = count_backgammon_dp(target_perm(n, k))
            pred = sum(co * M[n + sh] for sh, co in P[k].items())
            assert exact == pred, f"Mismatch at k={k}, n={n}: {exact} != {pred}"
            dp_checked += 1

    print(
        f"PASS: brute_force={bf_checked}, prefix_identity_boards={board_checked}, "
        f"motzkin_formula_cases={dp_checked} (k=0..5, n<=13)"
    )


if __name__ == "__main__":
    main()
