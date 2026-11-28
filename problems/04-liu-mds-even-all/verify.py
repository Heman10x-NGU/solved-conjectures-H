#!/usr/bin/env python3
"""Standalone verifier and certificate generator for Liu Conjecture 1 (all q = 2^m >= 4).

Verifies:
1. Below threshold (q = 4, 8): exhaustive normalized-frame enumeration + explicit quadratic annihilators.
2. Exceptional orders (q = 16, 64): Subiaco hyperovals with self-orthogonal multipliers.
3. Uniform translation family (odd m >= 5, even m >= 8): algebraic checks on m = 5, 7, 8.
4. Binary polynomial factorizations X^(2^m) + X = M(X) * Q(X) for m in {2, 3, 4, 6}.
"""
from functools import reduce
from itertools import combinations, combinations_with_replacement
from math import gcd
from operator import xor
from random import Random


class BinaryField:
    def __init__(self, m: int, modulus: int):
        self.m = m
        self.q = 1 << m
        self.modulus = modulus
        self._xt = [(a << 1) ^ (modulus if a << 1 >= self.q else 0)
                    for a in range(self.q)]
        self._inv = [0] * self.q
        for a in range(1, self.q):
            self._inv[a] = self.pow(a, self.q - 2)
            assert self.mul(a, self._inv[a]) == 1

    def mul(self, a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            b >>= 1
            a = self._xt[a]
        return res

    def pow(self, a: int, n: int) -> int:
        res = 1
        while n:
            if n & 1:
                res = self.mul(res, a)
            a = self.mul(a, a)
            n >>= 1
        return res

    def inv(self, a: int) -> int:
        return self._inv[a]


def poly_mul_f2(a: int, b: int) -> int:
    res = 0
    for i in range(b.bit_length()):
        if (b >> i) & 1:
            res ^= a << i
    return res


def poly_divmod_f2(a: int, b: int) -> tuple[int, int]:
    q = 0
    db = b.bit_length() - 1
    while a and a.bit_length() - 1 >= db:
        shift = (a.bit_length() - 1) - db
        q ^= 1 << shift
        a ^= b << shift
    return q, a


def det3(F: BinaryField, a, b, c) -> int:
    M = F.mul
    return reduce(
        xor,
        (M(a[i], M(b[(i + 1) % 3], c[(i + 2) % 3]) ^ M(c[(i + 1) % 3], b[(i + 2) % 3])) for i in range(3)),
    )


def verify_small_impossibility(m: int, modulus: int):
    F = BinaryField(m, modulus)
    q, M = F.q, F.mul

    def quad_coords(v):
        return [M(v[i], v[j]) for i, j in combinations_with_replacement(range(3), 2)]

    def eval_q(qf, v):
        return reduce(xor, (M(c, x) for c, x in zip(qf, quad_coords(v))))

    def solve_null_except(vecs, keep_idx):
        mat = [list(vecs[j]) for j in range(len(vecs)) if j != keep_idx]
        piv = []
        r = 0
        for col in range(6):
            t = next((i for i in range(r, len(mat)) if mat[i][col]), None)
            if t is None:
                continue
            mat[r], mat[t] = mat[t], mat[r]
            inv = F.inv(mat[r][col])
            mat[r] = [M(inv, x) for x in mat[r]]
            for i in range(len(mat)):
                if i != r and mat[i][col]:
                    fac = mat[i][col]
                    mat[i] = [x ^ M(fac, y) for x, y in zip(mat[i], mat[r])]
            piv.append(col)
            r += 1
        free = [c for c in range(6) if c not in piv]
        for fc in free:
            cand = [0] * 6
            cand[fc] = 1
            for row_idx, pc in enumerate(piv):
                cand[pc] = mat[row_idx][fc]
            if reduce(xor, (M(c, x) for c, x in zip(cand, vecs[keep_idx]))) != 0:
                return tuple(cand)
        return None

    base = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]

    def search(u, cols):
        if u == q:
            return [cols]
        out = []
        for v in range(2, q):
            if v == u:
                continue
            pt = (1, u, v)
            if all(det3(F, a, b, pt) != 0 for a, b in combinations(cols, 2)):
                out.extend(search(u + 1, cols + [pt]))
        return out

    frames = search(2, base)
    assert len(frames) == {4: 1, 8: 10}[q]
    certs = []
    for fr in frames:
        vs = [quad_coords(pt) for pt in fr]
        found = None
        for keep in range(len(fr)):
            qf = solve_null_except(vs, keep)
            if qf is not None:
                assert eval_q(qf, fr[keep]) != 0
                assert all(eval_q(qf, fr[j]) == 0 for j in range(len(fr)) if j != keep)
                found = (keep, qf)
                break
        assert found is not None
        certs.append(([pt[2] for pt in fr[4:]], found[0], found[1]))
    print(f"q={q} (m={m}) normalized frames={len(frames)} quadratic-annihilator certificates=PASS")
    return certs


def subiaco_witness(m: int, modulus: int):
    F = BinaryField(m, modulus)
    q, P, M = F.q, F.pow, F.mul
    for d in range(1, q):
        if P(d, 4) == d:
            continue
        try:
            ys = []
            for x in range(q):
                den = P(x, 2) ^ M(d, x) ^ 1
                if not den:
                    raise ZeroDivisionError
                num = P(x, 4) ^ x ^ M(1 ^ d ^ P(d, 2), P(x, 3) ^ P(x, 2))
                ys.append(P(x, q // 2) ^ M(M(P(d, 2), num), P(den, q - 3)))
        except ZeroDivisionError:
            continue
        break
    else:
        raise AssertionError("No admissible Subiaco parameter")

    cols = [(1, x, y) for x, y in enumerate(ys)] + [(0, 1, 0), (0, 0, 1)]
    rows = [[M(v[i], v[j]) for v in cols] for i, j in combinations_with_replacement(range(3), 2)]
    piv = []
    for j in range(q + 2):
        r = len(piv)
        if r == 6:
            break
        t = next((t for t in range(r, 6) if rows[t][j]), None)
        if t is None:
            continue
        rows[r], rows[t] = rows[t], rows[r]
        inv = F.inv(rows[r][j])
        rows[r] = [M(inv, v) for v in rows[r]]
        for t in range(6):
            if t != r:
                a = rows[t][j]
                rows[t] = [v ^ M(a, w) for v, w in zip(rows[t], rows[r])]
        piv.append(j)
    assert len(piv) == 6
    rng = Random(q)
    while True:
        ws = [0 if j in piv else rng.randrange(1, q) for j in range(q + 2)]
        for j, row in zip(piv, rows):
            ws[j] = reduce(xor, (M(w, a) for w, a in zip(ws, row)), 0)
        if all(ws):
            break
    scales = [P(w, q // 2) for w in ws]
    scaled = [tuple(M(s, a) for a in v) for v, s in zip(cols, scales)]
    verify_code(F, scaled, f"Subiaco d={d}")
    return ys, scales


def translation_witness(m: int, modulus: int):
    F = BinaryField(m, modulus)
    q, P, M = F.q, F.pow, F.mul
    i = 2 if m % 2 else m // 2 - (1 if m % 4 == 0 else 2)
    assert 2 <= i and 2 * i < m and gcd(i, m) == 1
    r = 1 << i
    img = {y ^ P(y, r) for y in range(q)}
    c = min(set(range(q)) - img)
    cols = [(1, x, P(x, r)) for x in range(q)] + [(0, 1, 0), (0, 0, 1)]
    ws = [c ^ P(x, q - 3) ^ P(x, q - 1 - 2 * r) for x in range(q)] + [1, 1]
    assert all(ws)
    scales = [P(w, q // 2) for w in ws]
    scaled = [tuple(M(s, a) for a in v) for v, s in zip(cols, scales)]
    verify_code(F, scaled, f"translation i={i} c={c}")
    return scaled


def verify_code(F: BinaryField, cols, label: str):
    q, M = F.q, F.mul
    assert len(cols) == q + 2
    for r1, r2 in combinations_with_replacement(range(3), 2):
        assert reduce(xor, (M(c[r1], c[r2]) for c in cols)) == 0
    # Slope check for affine part + non-zero infinity check
    aff = cols[:q]
    norm_aff = [(M(c[1], F.inv(c[0])), M(c[2], F.inv(c[0]))) for c in aff]
    assert all(c[0] != 0 for c in aff)
    xs = [p[0] for p in norm_aff]
    ys = [p[1] for p in norm_aff]
    assert len(set(xs)) == q and len(set(ys)) == q
    for i in range(q):
        slopes = {M(ys[j] ^ ys[i], F.inv(xs[j] ^ xs[i])) for j in range(q) if j != i}
        assert len(slopes) == q - 1 and 0 not in slopes
    assert cols[q][0] == cols[q][2] == cols[q+1][0] == cols[q+1][1] == 0
    assert det3(F, cols[q], cols[q + 1], cols[0]) != 0
    print(f"q={q} (m={F.m}) {label}: gram=0 arc=PASS")


def main():
    for m, mod in [(2, 0x7), (3, 0xB), (4, 0x13), (6, 0x43)]:
        xq_x = (1 << (1 << m)) ^ 2
        quot, rem = poly_divmod_f2(xq_x, mod)
        assert rem == 0 and poly_mul_f2(mod, quot) == xq_x
        print(f"m={m} mod=0x{mod:x} divides X^{1<<m}+X: PASS")

    verify_small_impossibility(2, 0x7)
    verify_small_impossibility(3, 0xB)
    subiaco_witness(4, 0x13)
    subiaco_witness(6, 0x43)

    for m, mod in [
        (5, 0x25),
        (7, 0x83),
        (8, 0x11B),
    ]:
        translation_witness(m, mod)

    print("ALL VERIFICATION CHECKS PASSED")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all certificate checks execute")
    main()
