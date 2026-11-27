"""Rebuild the eight-chore formula and check each trimmed LRAT step by unit propagation."""
from itertools import product
import lzma
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from order_sat import instance


def counts(matrix):
    m = len(matrix[0])
    totals = []
    for t in range(1, m + 1):
        valid = 0
        for word in product(range(3), repeat=t):
            for k, i in enumerate(word):
                row = matrix[i]
                bundles = [[row[s] for s in range(k+1) if word[s] == j] for j in range(3)]
                residual = sum(bundles[i]) - max(bundles[i])
                if any(residual > sum(bundle) for bundle in bundles):
                    break
            else:
                valid += 1
        totals.append(valid)
    return totals


def check_certificate(base, path):
    clauses = dict(enumerate(base, start=1))
    previous_id = len(base)
    learned = hints_used = 0
    with lzma.open(path, 'rt', encoding='ascii') as proof:
        for line in proof:
            index, *rest = map(int, line.split())
            split = rest.index(0)
            claim = tuple(rest[:split])
            hints = rest[split+1:-1]
            if rest[-1] != 0 or index <= previous_id or not hints:
                raise ValueError(f'malformed step {index}')
            previous_id = index
            true = {-literal for literal in claim}
            for k, hint in enumerate(hints):
                premise = clauses[hint]
                remaining = [x for x in premise if -x not in true]
                if not remaining and k == len(hints)-1:
                    break
                if len(remaining) != 1 or remaining[0] in true:
                    raise ValueError(f'invalid propagation at {index} using {hint}')
                true.add(remaining[0])
            else:
                raise ValueError(f'no contradiction for {index}')
            learned += 1
            hints_used += len(hints)
            clauses[index] = claim
    if learned == 0 or clauses[previous_id]:
        raise ValueError('missing empty clause')
    return learned, hints_used


def main():
    table3 = [[2,1,2,2,8,8,4,8,8], [2,3,1,3,3,5,5,5,5], [5,2,1,2,10,5,10,10,10]]
    if counts(table3) != [3,6,6,6,6,5,5,3,0]:
        raise ValueError('Table 3 prefix control failed')
    table2 = [[2,0,1,3,5,6,4,7,7], [1,2,0,3,4,6,5,7,7], [3,1,0,2,5,4,6,7,7]]
    for matrix in (table3, [[3**e for e in row] for row in table2]):
        for k in range(9):
            truncated = [row[:k]+row[k+1:] for row in matrix]
            if counts(truncated)[-1] == 0:
                raise ValueError('eight-chore control failed')
    cnf = instance()
    learned, hints = check_certificate(cnf, Path(__file__).with_name('certificate.xz'))
    print(f'PASS: {len(cnf)} input clauses, {learned} derived clauses, {hints} checked hints')


if __name__ == '__main__':
    main()
