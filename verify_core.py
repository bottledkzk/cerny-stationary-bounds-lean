"""Check the cycle expansion of Appendix A by constructing original reset words."""

from collections import deque
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, count, permutations, product

from verify import (check_stationarity, configuration_cost_bound, coverage_radius,
                    is_reset, pair_graph_depth, shortest_reset)


def common_degree(defect):
    """Degree of gcd(D(X), X**length-1) over the rationals."""
    a = [Fraction(-1)] + [Fraction(0)] * (len(defect) - 1) + [Fraction(1)]
    b = list(map(Fraction, defect))
    while b and not b[-1]:
        b.pop()
    while b:
        while len(a) >= len(b):
            shift = len(a) - len(b)
            ratio = a[-1] / b[-1]
            for i, value in enumerate(b):
                a[shift + i] -= ratio * value
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return len(a) - 1


def orbit_pairs(actions, length):
    """One shortest suffix for every pair accessible from a pair on the cycle."""
    parents = {pair: None for pair in combinations(range(length), 2)}
    queue = deque(parents)
    while queue:
        pair = queue.popleft()
        for index, action in enumerate(actions):
            new = tuple(sorted((action[pair[0]], action[pair[1]])))
            if new[0] != new[1] and new not in parents:
                parents[new] = pair, index
                queue.append(new)
    return parents


def inverse(action, target):
    return frozenset(q for q, image in enumerate(action) if image in target)


def extending_block(actions, length, pairs, target):
    pair = next(pair for pair in pairs if (pair[0] in target) != (pair[1] in target))
    back = []
    while pairs[pair] is not None:
        pair, letter = pairs[pair]
        back.append(letter)
    rotated = target
    for letter in back:
        rotated = inverse(actions[letter], rotated)
    assert len(rotated) == len(target)
    for index in range(length):
        larger = inverse(actions[1], rotated)
        if len(larger) > len(target):
            return [1] + [0] * index + list(reversed(back)), larger, len(back)
        rotated = inverse(actions[0], rotated)
    raise AssertionError("No positive cyclic shift for a mixed suffix")


def tier_counts(r, outside):
    return [min(r - 2, 2 * e - 1) for e in range(outside, 0, -1)]


def outside_profile(actions, length):
    r = len(actions[0])
    reached = set(range(length))
    profile = []
    while len(reached) < r:
        profile.append(r - len(reached))
        larger = reached | {letter[q] for q in reached for letter in actions}
        assert len(larger) > len(reached)
        reached = larger
    return profile


def avoid_cost(rotation, jump, q):
    """Exact original-letter cost of avoiding q using the two return words."""
    ticket = count()
    queue = [(0, next(ticket), frozenset({q}))]
    visited = set()
    while queue:
        cost, _, target = heappop(queue)
        if not target:
            return cost
        if target in visited:
            continue
        visited.add(target)
        for action, length in ((rotation, 1), (jump, 2)):
            previous = inverse(action, target)
            if previous not in visited:
                heappush(queue, (cost + length, next(ticket), previous))
    raise AssertionError("No word avoids the given state")


def core_word(rotation, jump, length):
    r = len(jump)
    actions = rotation, jump
    pairs = orbit_pairs(actions, length)
    destination = max(range(r), key=jump.count)
    target = inverse(jump, {destination})
    assert len(target) >= 2
    depths, blocks = [], []
    while len(target) < r:
        block, target, depth = extending_block(actions, length, pairs, target)
        blocks.append(block)
        depths.append(depth)
    multiplicities = [min(r - 2, 2 * e - 1) for e in outside_profile(actions, length)]
    assert all(d <= len(multiplicities) for d in depths)
    for j, limit in enumerate(multiplicities):
        assert sum(d > j for d in depths) <= limit
    word = [letter for block in reversed(blocks) for letter in block] + [1]
    assert is_reset(actions, word)
    return word


def family(length, outside, kind, second=0):
    """Cycle order is y,x,s,... . One or two chains and the omitted e follow."""
    r = length + outside
    rotate = [(i + 1) % length for i in range(length)]
    a = rotate + list(range(length, r)) + [length - 2]
    if kind == 2:
        base = rotate
    else:
        base = [(i + 2) % length for i in range(length)]
        base[1], base[-1] = base[-1], base[1]
    z = 1 if kind == 3 else 2
    changes = {0: length - 1, length - 2: z, length - 1: length}
    if kind != 2:
        changes.update({length - 2: 3, 3: z})
    first_end = r - second
    b = [changes.get(q, q) for q in base] + list(range(length + 1, first_end)) + [r]
    if second:
        return_to = b[2]
        b[2] = first_end
        b.extend([*range(first_end + 1, r), return_to])
    b.append(r)
    return tuple(a), tuple(b)


def translate(macros):
    raw = [0]
    for letter in macros:
        raw.extend([1, 0] if letter else [0])
    return raw


def check_family():
    # Independently computed full powerset BFS, in I, II, III order.
    exact = {(7, 5): (13, 13, 14), (8, 8): (16, 20, 18), (11, 5): (17, 22, 20)}
    for length, outside in [*exact, (11, 11), (40, 40), (41, 20), (12, 6)]:
        r = length + outside
        totals = []
        for kind in (1, 2, 3):
            a, b = family(length, outside, kind)
            check_stationarity((a, b), [1, 3 if kind == 3 else 1] + [2] * (r - 1))
            assert (len(set(a)), len(set(b))) == (r, r - 1)
            jump = tuple(a[b[i]] for i in range(r))
            rotate = a[:r]
            assert len(set(jump)) == r - 2
            defect = [jump.count(q) - 1 for q in range(r)]
            expected = [0] * r
            for q in (1, length - 1):
                expected[q] = -1
            for q in (length - 2, 2 if kind == 3 else 3):
                expected[q] = 1
            assert defect == expected
            if kind == 3 and length % 3 == 0:
                assert common_degree(defect[:length]) == 3
                continue
            assert common_degree(defect[:length]) == 1
            macros = core_word(rotate, jump, length)
            raw = translate(macros)
            bound = 3 + (r - 2) * (length + 1) + 2 * sum(tier_counts(r, outside))
            assert is_reset((a, b), raw) and len(raw) <= bound <= r**2
            if (length, outside) in exact:
                word = shortest_reset((a, b))
                assert is_reset((a, b), word) and len(word) == exact[length, outside][kind - 1]
            if (length, outside) == (41, 20):
                assert coverage_radius((a, b), 1, 0) == (59 if kind == 2 else 40)
                assert pair_graph_depth((a, b), 1, 0) == (38 if kind == 2 else 21)
                assert bound == 3281 and len(raw) == (667, 409, 916)[kind - 1]
            if kind == 2:
                assert avoid_cost(rotate, jump, r - 1) == 2 * outside + length - 1
            if outside == length:
                assert bound == r**2 - 1
            totals.append(len(raw))
        print(f"cycle {length}, outside {outside}: certified word lengths {totals}")


def check_two_chains():
    length = 8
    for outside in (7, 40, 41):
        r = length + outside
        for kind in (1, 2, 3):
            a, b = family(length, outside, kind, second=outside // 2)
            check_stationarity((a, b), [1, 3 if kind == 3 else 1] + [2] * (r - 1))
            jump = tuple(a[b[i]] for i in range(r))
            actions = a[:r], jump
            defect = [jump.count(q) - 1 for q in range(r)]
            assert not any(defect[length:]) and common_degree(defect[:length]) == 1
            profile = outside_profile(actions, length)
            assert profile == list(range(outside, 0, -2))
            bound = 3 + (r - 2) * (length + 1)
            actual_bound = bound + 2 * sum(min(r - 2, 2 * e - 1) for e in profile)
            closed_bound = bound + outside * (outside + 1)
            word = translate(core_word(*actions, length))
            assert is_reset((a, b), word) and len(word) <= actual_bound <= closed_bound <= r**2
            if outside == 40:
                print(f"two chains, n=49, case {kind}: profile bound {actual_bound}, word {len(word)}")


def check_small_cores():
    counts = {}
    for r in range(3, 6):
        eligible = cuts = 0
        for length in range((r + 1) // 2, r):
            for rest in permutations(range(length, r)):
                rotate = tuple((i + 1) % length for i in range(length)) + rest
                cycle = set(range(length))
                for jump in product(range(r), repeat=r):
                    defect = [jump.count(q) - 1 for q in range(r)]
                    if any(defect[length:]) or not any(defect[:length]):
                        continue
                    if common_degree(defect[:length]) != 1 or cycle.isdisjoint(jump[:length]):
                        continue
                    reached = cycle.copy()
                    while True:
                        larger = reached | {action[q] for q in reached for action in (rotate, jump)}
                        if reached == larger:
                            break
                        reached = larger
                    if len(reached) != r:
                        continue
                    eligible += 1
                    pairs = orbit_pairs((rotate, jump), length)
                    for mask in range(1, 2**r - 1):
                        target = {q for q in range(r) if mask & (1 << q)}
                        word, larger, depth = extending_block((rotate, jump), length, pairs, target)
                        direct = target
                        for letter in reversed(word):
                            direct = inverse((rotate, jump)[letter], direct)
                        assert direct == larger and len(direct) > len(target) and depth <= r - length
                        cuts += 1
                    core_word(rotate, jump, length)
        counts[r] = (eligible, cuts)
    assert counts == {3: (4, 24), 4: (87, 1218), 5: (1222, 36660)}
    print("small cores (systems, proper cuts)", counts)


def capped_budget(n, light, radius):
    m = n - 1
    total = 2 * m if light else 2 * m + 2
    return int(light) + sum(min(configuration_cost_bound(n, light, t), radius + t % 2)
                            for t in range(3, total))


def check_radii():
    # Monotonicity makes these adjacent passing/failing radii definitive.
    for n, limits in ((17, (9, 9)), (62, (36, 35)), (101, (59, 58)), (1001, (591, 591))):
        for light, radius in zip((True, False), limits):
            assert capped_budget(n, light, radius) <= (n - 1)**2
            assert capped_budget(n, light, radius + 1) > (n - 1)**2
    print("crossed radius and mass budgets: exact cutoffs verified")


if __name__ == "__main__":
    check_family()
    check_two_chains()
    check_small_cores()
    check_radii()
