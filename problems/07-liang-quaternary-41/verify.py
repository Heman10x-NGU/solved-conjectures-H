"""Validate the finite transfer certificate and the sharp quadrant threshold."""
from functools import cache
from itertools import product


def moves(state):
    for i, heap in enumerate(state):
        for take in (1, 2, 3, 4):
            if (heap == take and take <= 2) or (heap > take and take != 2):
                yield state[:i] + (heap - take,) + state[i + 1:]


def outcome(children):
    values = list(children)
    return not values or not all(values)


@cache
def raw(state):
    return outcome(raw(child) for child in moves(state))


def reduce7(value):
    return value if value < 13 else 13 + (value - 13) % 7


def predicted(state):
    a, b, x, y = state
    low = reduce7(min(x, y))
    return raw((a, b, low, low + reduce7(abs(y - x))))


keys = {}
for a, b, low, gap in product(range(3), range(3), range(24), range(24)):
    high = low + gap
    state = (a, b, low, high)
    assert predicted(state) == outcome(predicted(child) for child in moves(state))
    if a == b == 2 and low >= 3:
        for x, y in ((low, high), (high, low)):
            key = x % 7, y % 7, gap <= 4
            assert keys.setdefault(key, predicted(state)) == predicted(state)

assert raw((2, 2, 2, 7)) and not raw((2, 2, 2, 14))
print("PASS: 5,184 transfer equations; sharp lower cutoff 3")
