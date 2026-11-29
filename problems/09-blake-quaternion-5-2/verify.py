#!/usr/bin/env python3
"""Independent exact 4-coordinate Hamilton-product verifier for Blake Conjecture 5.2 (arXiv:2611.19627v1)."""
from __future__ import annotations

from itertools import product


def mul(a, b):
    w, x, y, z = a
    s, i, j, k = b
    return (
        w * s - x * i - y * j - z * k,
        w * i + x * s + y * k - z * j,
        w * j - x * k + y * s + z * i,
        w * k + x * j - y * i + z * s,
    )


def conj(a):
    w, x, y, z = a
    return (w, -x, -y, -z)


ONE = (1, 0, 0, 0)
ZERO = (0, 0, 0, 0)
UNITS = [tuple(s * int(i == j) for j in range(4)) for i in range(4) for s in (1, -1)]


def extended(word, u, n):
    q, r = divmod(n, len(word))
    a = word[r]
    for _ in range(q % 4):
        a = mul(a, u)
    return a


def corr(word, u, lag):
    return tuple(
        map(
            sum,
            zip(*(mul(x, conj(extended(word, u, m + lag))) for m, x in enumerate(word))),
        )
    )


def parity(v):
    _, x, y, z = v
    return (x + z) % 2, (y + z) % 2


def main():
    for a, b in product(UNITS, repeat=2):
        assert mul(a, conj(a)) == ONE
        assert parity(mul(a, conj(b))) == tuple(x ^ y for x, y in zip(parity(a), parity(b)))
    assert corr((ONE, UNITS[2]), ONE, 1) == ZERO
    total = 0
    for length in range(2, 6):
        checked = 0
        for tail in product(UNITS, repeat=length - 1):
            word = (ONE,) + tail
            for u in UNITS[2:]:
                v = corr(word, u, 1)
                assert parity(v) == parity(u) and v != ZERO
                checked += 1
        total += checked
        print(f"[PASS] M={length}: {checked} normalized word/twist pairs, lag-1 parity == P(u) != 0")
    sample = (UNITS[7], UNITS[2], UNITS[5], ONE)
    for u, n in product(UNITS, range(-16, 17)):
        assert extended(sample, u, n + len(sample)) == mul(extended(sample, u, n), u)
    for length, expected in ((2, 2), (4, 8)):
        count = sum(
            all(corr((ONE,) + tail, ONE, t) == ZERO for t in range(1, length))
            for tail in product(UNITS[:4], repeat=length - 1)
        )
        assert count == expected
        print(f"[PASS] Calibration M={length}: {count} normalized perfect quaternary sequences (matches paper)")
    print(f"[PASS] Total checked: {total} normalized word/twist cases + all 64 Q8 pairs + negative-index twists")


if __name__ == "__main__":
    main()
