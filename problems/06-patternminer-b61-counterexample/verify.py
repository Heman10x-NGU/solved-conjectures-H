#!/usr/bin/env python3
"""Independent verifier for the PatternMiner Conjecture B.6.1 counterexample
(Zeng, Hasan, Yang, Meng, Kvinge, arXiv:2611.33966v1, Appendix B.6.2).

Verifies from scratch (without reading any precomputed DAG):
  1. Valid permutations x, w in S_11 with ell(x)=19, ell(w)=32, d=13 (odd).
  2. Bruhat order x <= w via the full 11x11 prefix-rank criterion.
  3. Zero common entries in both (x, w) and (x^-1, w^-1) (vacuous uncompressibility).
  4. Relative permutation x^-1 w has c=4 cycles, giving genus G(x,w) = (13-11-4+2)/2 = 0.
  5. Explicit 13-step saturated Bruhat chain from x to w, AND all 14 proper nonempty
     cycle-unions A satisfy crossInv(x, A) != crossInv(w, A), proving EVERY saturated
     chain from x to w has a connected transposition graph.
  6. Exact Kazhdan-Lusztig polynomial P_{x,w}(q) = 1 + 12q + 49q^2 + 94q^3 + 86q^4 + 33q^5 + 3q^6
     (and identical for (x^-1, w^-1)), yielding [q^{(d-1)/2}] P_{x,w}(q) = [q^6] P_{x,w}(q) = 3 > 1.
"""

from __future__ import annotations

import itertools
from functools import lru_cache

X = (1, 0, 7, 6, 5, 4, 3, 2, 10, 9, 8)
W = (5, 7, 9, 10, 1, 3, 4, 0, 6, 8, 2)
M = 11

WITNESS_CHAIN = [
    (0, 4), (1, 2), (2, 3), (2, 9), (3, 4), (3, 5), (3, 8),
    (4, 5), (5, 6), (6, 7), (6, 8), (8, 9), (9, 10),
]


def inv_perm(p: tuple[int, ...]) -> tuple[int, ...]:
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def inv_len(p: tuple[int, ...]) -> int:
    return sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])


def prefix_ge(p: tuple[int, ...]) -> list[list[int]]:
    n = len(p)
    rows = []
    cur = [0] * n
    for i in range(n):
        nxt = list(cur)
        for j in range(p[i] + 1):
            nxt[j] += 1
        rows.append(nxt)
        cur = nxt
    return rows


def bruhat_le(u: tuple[int, ...], v: tuple[int, ...]) -> bool:
    ru = prefix_ge(u)
    rv = prefix_ge(v)
    return all(ru[i][j] <= rv[i][j] for i in range(len(u)) for j in range(len(u)))


def swap_pos(p: tuple[int, ...], a: int, b: int) -> tuple[int, ...]:
    lst = list(p)
    lst[a], lst[b] = lst[b], lst[a]
    return tuple(lst)


def swap_left(p: tuple[int, ...], t: int) -> tuple[int, ...]:
    return tuple(t + 1 if v == t else (t if v == t + 1 else v) for v in p)


def is_cover(u: tuple[int, ...], a: int, b: int) -> bool:
    if not (0 <= a < b < len(u) and u[a] < u[b]):
        return False
    return all(not (u[a] < u[c] < u[b]) for c in range(a + 1, b))


def cycles(p: tuple[int, ...]) -> list[list[int]]:
    seen = [False] * len(p)
    out = []
    for i in range(len(p)):
        if not seen[i]:
            cyc = []
            cur = i
            while not seen[cur]:
                seen[cur] = True
                cyc.append(cur)
                cur = p[cur]
            out.append(cyc)
    return out


def cross_inv(p: tuple[int, ...], cut: tuple[bool, ...]) -> int:
    return sum(
        1
        for i in range(len(p))
        for j in range(i + 1, len(p))
        if cut[i] != cut[j] and p[j] < p[i]
    )


def poly_trim(p: list[int]) -> tuple[int, ...]:
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def poly_add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    return poly_trim(res)


def poly_sub(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]
    return poly_trim(res)


def poly_shift(a: tuple[int, ...], s: int) -> tuple[int, ...]:
    if not a:
        return ()
    return (0,) * s + a


def poly_scale(a: tuple[int, ...], c: int) -> tuple[int, ...]:
    if c == 0 or not a:
        return ()
    return tuple(c * x for x in a)


def dr_mask(p: tuple[int, ...]) -> int:
    mask = 0
    for i in range(len(p) - 1):
        if p[i] > p[i + 1]:
            mask |= 1 << i
    return mask


def dl_mask(p: tuple[int, ...]) -> int:
    return dr_mask(inv_perm(p))


def enum_ge3(
    u: tuple[int, ...],
    vs: tuple[int, ...],
    req_dr: int,
    req_dl: int,
    lu: int,
    max_inv: int,
    want_par: int,
) -> list[tuple[int, ...]]:
    ru = prefix_ge(u)
    rv = prefix_ge(vs)
    out: list[tuple[int, ...]] = []
    cur_row = [0] * M
    perm = [0] * M

    def bt(pos: int, used: int, prev: int, inv_so_far: int) -> None:
        if pos == M:
            if inv_so_far >= lu and (inv_so_far & 1) == want_par:
                out.append(tuple(perm))
            return
        need_lt = pos > 0 and ((req_dr >> (pos - 1)) & 1) == 1
        ur = ru[pos]
        vr = rv[pos]
        for val in range(M):
            if (used >> val) & 1:
                continue
            if need_lt and not (prev > val):
                continue
            if ((req_dl >> val) & 1) and not ((used >> (val + 1)) & 1):
                continue
            add_inv = cur_row[val + 1] if val + 1 < M else 0
            if inv_so_far + add_inv > max_inv:
                continue
            ok = True
            for j in range(M):
                nv = cur_row[j] + (1 if j <= val else 0)
                if nv < ur[j] or nv > vr[j]:
                    ok = False
                    break
            if not ok:
                continue
            for j in range(val + 1):
                cur_row[j] += 1
            perm[pos] = val
            bt(pos + 1, used | (1 << val), val, inv_so_far + add_inv)
            for j in range(val + 1):
                cur_row[j] -= 1

    bt(0, 0, M, 0)
    return out


@lru_cache(maxsize=None)
def kl_poly(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    if not bruhat_le(u, v):
        return ()
    lu = inv_len(u)
    lv = inv_len(v)
    if lv - lu <= 2:
        return (1,)
    # Right-descent invariance shortcut
    for s in range(M - 1):
        if v[s] > v[s + 1] and u[s] < u[s + 1]:
            return kl_poly(swap_pos(u, s, s + 1), v)
    # Left-descent invariance shortcut
    iv = inv_perm(v)
    iu = inv_perm(u)
    for t in range(M - 1):
        if iv[t] > iv[t + 1] and iu[t] < iu[t + 1]:
            return kl_poly(swap_left(u, t), v)
    # Full Kazhdan-Lusztig recurrence at first right descent s of v
    s = next(i for i in range(M - 1) if v[i] > v[i + 1])
    vs = swap_pos(v, s, s + 1)
    us = swap_pos(u, s, s + 1)
    res = poly_add(poly_shift(kl_poly(u, vs), 1), kl_poly(us, vs))
    lvs = lv - 1
    # Covers z <. vs with s in D_R(z) and u <= z
    for a in range(M):
        for b in range(a + 1, M):
            z = swap_pos(vs, a, b)
            if inv_len(z) + 1 == lvs and z[s] > z[s + 1] and bruhat_le(u, z):
                res = poly_sub(res, poly_shift(kl_poly(u, z), 1))
    # Higher odd-gap z < vs with lvs - lz >= 3
    if lvs >= lu + 3:
        req_dr = dr_mask(vs) | (1 << s)
        req_dl = dl_mask(vs)
        for z in enum_ge3(u, vs, req_dr, req_dl, lu, lvs - 3, (lvs - 1) & 1):
            lz = inv_len(z)
            pzvs = kl_poly(z, vs)
            deg = (lvs - lz - 1) // 2
            mu = pzvs[deg] if deg < len(pzvs) else 0
            if mu != 0:
                res = poly_sub(res, poly_scale(poly_shift(kl_poly(u, z), (lv - lz) // 2), mu))
    return res


def main() -> None:
    assert sorted(X) == list(range(M)) and sorted(W) == list(range(M))
    lx, lw = inv_len(X), inv_len(W)
    d = lw - lx
    assert lx == 19 and lw == 32 and d == 13 and d % 2 == 1
    assert bruhat_le(X, W)

    # Vacuous uncompressibility in both (X, W) and (X^-1, W^-1)
    Xi, Wi = inv_perm(X), inv_perm(W)
    assert all(X[i] != W[i] for i in range(M))
    assert all(Xi[i] != Wi[i] for i in range(M))

    # Cycles and genus G(x, w) = 0
    rel = tuple(Xi[W[i]] for i in range(M))
    cycs = cycles(rel)
    assert len(cycs) == 4
    assert (d - M - len(cycs) + 2) == 0

    # Explicit saturated chain of length 13
    cur = X
    for a, b in WITNESS_CHAIN:
        assert is_cover(cur, a, b)
        cur = swap_pos(cur, a, b)
    assert cur == W

    # Every saturated chain is connected: all 14 proper nonempty cycle-unions fail crossInv equality
    checked_cuts = 0
    for bits in itertools.product((False, True), repeat=4):
        if len(set(bits)) == 1:
            continue
        cut = [False] * M
        for ci, cyc in enumerate(cycs):
            for vtx in cyc:
                cut[vtx] = bits[ci]
        cut_t = tuple(cut)
        assert cross_inv(X, cut_t) != cross_inv(W, cut_t)
        checked_cuts += 1
    assert checked_cuts == 14

    # Kazhdan-Lusztig polynomial for both (X, W) and (X^-1, W^-1)
    p_xw = kl_poly(X, W)
    p_inv = kl_poly(Xi, Wi)
    expected = (1, 12, 49, 94, 86, 33, 3)
    assert p_xw == expected, f"Expected {expected}, got {p_xw}"
    assert p_inv == expected, f"Expected {expected}, got {p_inv}"
    mu = p_xw[(d - 1) // 2]
    assert mu == 3 and mu > 1

    print(
        f"PASS: PatternMiner Conjecture B.6.1 counterexample verified "
        f"(m={M}, ell(x)={lx}, ell(w)={lw}, d={d}, c={len(cycs)}, G=0, "
        f"P_{{x,w}}(q)={list(p_xw)}, [q^6]P_{{x,w}}={mu} > 1)"
    )


if __name__ == "__main__":
    main()
