"""Independent finite checks for the stationary-weight bound. Python standard library."""

from collections import deque
from itertools import permutations, product
from math import gcd


def subset_images(letter):
    images = [0] * (1 << len(letter))
    for mask in range(1, len(images)):
        bit = mask & -mask
        images[mask] = images[mask ^ bit] | (1 << letter[bit.bit_length() - 1])
    return images


def shortest_reset(letters):
    """BFS from the full set. A first visit to a singleton gives a shortest word."""
    tables = [subset_images(letter) for letter in letters]
    start = len(tables[0]) - 1
    queue, parents = deque([start]), {start: None}
    while queue:
        current = queue.popleft()
        if current & (current - 1) == 0:
            word = []
            while parents[current] is not None:
                current, letter = parents[current]
                word.append(letter)
            return list(reversed(word))
        for i, table in enumerate(tables):
            target = table[current]
            if target not in parents:
                queue.append(target)
                parents[target] = current, i
    return None


def is_reset(letters, word):
    states = set(range(len(letters[0])))
    for c in word:
        states = {letters[c][q] for q in states}
    return len(states) == 1


def levels(weights, target):
    masses = {0}
    for weight in weights:
        masses |= {weight + x for x in masses}
    return {v for v in masses if weights[target] <= v < sum(weights)}


def best_bound(n, count):
    by_cut = min((n-1-k)*count + 2**(k+2)-2*k-4 for k in range(n))
    by_layer = sum(min(count, 2**(j+1)-2) for j in range(1, n))
    assert by_cut == by_layer
    return by_cut


def suffix_bound(n, count):
    return min((n-j)*count + 2**j-2 for j in range(2, n+1))


def check_stationarity(letters, weights):
    for target in range(len(weights)):
        incoming = sum(weights[i] for t in letters for i, q in enumerate(t) if q == target)
        assert incoming == len(letters) * weights[target]


def pair_distance(letters, x, y):
    """BFS on unordered state pairs, including the diagonal."""
    queue = deque([(tuple(sorted((x, y))), 0)])
    seen = {queue[0][0]}
    while queue:
        (x, y), distance = queue.popleft()
        if x == y:
            return distance
        for letter in letters:
            pair = tuple(sorted((letter[x], letter[y])))
            if pair not in seen:
                seen.add(pair)
                queue.append((pair, distance + 1))
    return None


def inverse_images(letter):
    fibres = [0] * len(letter)
    for state, target in enumerate(letter):
        fibres[target] |= 1 << state
    pre = [0] * (1 << len(letter))
    for mask in range(1, len(pre)):
        bit = mask & -mask
        pre[mask] = pre[mask ^ bit] | fibres[bit.bit_length() - 1]
    return pre


def inverse_change_costs(letters, weights):
    """Shortest length that changes each subset's mass, using exact integers."""
    count = 1 << len(weights)
    masses = [0] * count
    neutral_parents = [[] for _ in range(count)]
    costs = [None] * count
    for mask in range(1, count):
        bit = mask & -mask
        masses[mask] = masses[mask ^ bit] + weights[bit.bit_length() - 1]
    for letter in letters:
        preimages = inverse_images(letter)
        for mask in range(1, count):
            pre = preimages[mask]
            if masses[mask] == masses[pre]:
                neutral_parents[pre].append(mask)
            else:
                costs[mask] = 1
    queue = deque(i for i, cost in enumerate(costs) if cost == 1)
    while queue:
        mask = queue.popleft()
        for pred in neutral_parents[mask]:
            if costs[pred] is None:
                costs[pred] = costs[mask] + 1
                queue.append(pred)
    return masses, costs


def pair_graph_depth(letters, x, y):
    """First depth at which the graph of images of a pair is non-bipartite."""
    edges = {(min(x, y), max(x, y))}
    frontier = edges.copy()
    depth = 0
    while frontier:
        adjacent = [set() for _ in letters[0]]
        for left, right in edges:
            adjacent[left].add(right)
            adjacent[right].add(left)
        colour = {}
        for root, neighbours in enumerate(adjacent):
            if not neighbours or root in colour:
                continue
            colour[root] = 0
            queue = deque([root])
            while queue:
                left = queue.popleft()
                for right in adjacent[left]:
                    if right not in colour:
                        colour[right] = 1 - colour[left]
                        queue.append(right)
                    elif colour[right] == colour[left]:
                        return depth
        frontier = {tuple(sorted((t[left], t[right])))
                    for left, right in frontier for t in letters} - edges
        edges.update(frontier)
        depth += 1
    return None


def coverage_radius(letters, x, y):
    reached = {x, y}
    radius = 0
    while len(reached) < len(letters[0]):
        larger = reached | {t[q] for t in letters for q in reached}
        if reached == larger:
            return None
        reached = larger
        radius += 1
    return radius


def configuration_cost_bound(n, light, mass):
    m = n - 1
    if mass % 2:
        total = 2*m if light else 2*n
        return min(m, min(mass, total-mass) + int(light))
    level = mass // 2
    return max(level, m-level) if light else max(1, level-1, m-level)


def check_bonus_cycle(letters):
    n = len(letters[0])
    pre_a, pre_b = map(inverse_images, letters)
    mass = [mask.bit_count() + (mask & 1) for mask in range(1 << n)]
    cycle = [1]
    while letters[1][cycle[-1]] != 1:
        cycle.append(letters[1][cycle[-1]])
    length = len(cycle)
    costs = []
    for target in range(1, (1 << n)-1):
        assert mass[pre_b[target]] == mass[target]
        assert mass[pre_a[target]] - mass[target] == ((target >> 2) & 1) - ((target >> 1) & 1)
        seen = {target}
        front = {target}
        cost = 0
        while all(mass[s] <= mass[target] for s in front):
            front = {pre[s] for pre in (pre_a, pre_b) for s in front} - seen
            assert front
            seen.update(front)
            cost += 1
        costs.append(cost)
    assert max(costs) <= n
    if length <= n-2:
        assert sum(c >= n for c in costs) <= 2
        assert sum(c >= n-1 for c in costs) <= 6
    else:
        # Reproduce the constructive long-cycle proof, counting actual letters.
        target = pre_a[1]
        used = 1
        assert mass[target] == 2 and target & 1 == 0
        while target != (1 << n)-1:
            rotated = target
            for i in range(length):
                larger = pre_a[rotated]
                if mass[larger] > mass[target]:
                    break
                rotated = pre_b[rotated]
            else:
                raise AssertionError("No cyclic rise from a proper checkpoint")
            assert mass[larger] == mass[target] + 1 and larger & 1
            if mass[target] == 3:
                assert i + 1 <= length - 1
            target = larger
            used += i + 1
        assert used <= (n-1)**2


def check_configurations():
    """All labelled ordinary-edge completions with x=0, y=1, s=2 fixed."""
    expected = {4: (12, [8, 8, 10]), 5: (180, [148, 148, 132]),
                6: (5040, [4032, 4032, 4236])}
    for n, (per_case, synchronizing) in expected.items():
        generated = [0, 0, 0]
        checked = [0, 0, 0]
        m = n-1
        for case in range(3):
            light = case != 2
            weights = (1 if light else 3, 1, *([2] * (n-2)))
            boundary = (1, 2 if light else 0)
            targets = boundary + tuple(range(3, n))*2
            for ordinary in set(permutations(targets)):
                exceptional_b = (2, 0) if case == 1 else (0, 2)
                letters = ((2, 0) + ordinary[:n-2], exceptional_b + ordinary[n-2:])
                generated[case] += 1
                check_stationarity(letters, weights)
                word = shortest_reset(letters)
                if word is None:
                    continue
                checked[case] += 1
                rho = coverage_radius(letters, 0, 1)
                depth = pair_graph_depth(letters, 0, 1)
                assert rho is not None and depth is not None and depth <= rho+1
                masses, costs = inverse_change_costs(letters, weights)
                for mass, cost in zip(masses[1:-1], costs[1:-1]):
                    assert cost <= configuration_cost_bound(n, light, mass)
                    assert cost <= rho + mass % 2
                overhead = m if light else m//2
                assert len(word) <= 5*m*m//4 - overhead
                if 2*rho <= m:
                    assert len(word) <= m*m
                if case == 2 and len(set(letters[1])) == n:
                    check_bonus_cycle(letters)
        assert generated == [per_case]*3 and checked == synchronizing
        print(f"{n} states, fixed configurations: {generated} completions, {checked} synchronizing")

    for n in range(4, 151):
        m = n-1
        light_sum = 1 + sum(configuration_cost_bound(n, True, k) for k in range(3, 2*m))
        mixed_sum = sum(configuration_cost_bound(n, False, k) for k in range(3, 2*n))
        assert light_sum == 5*m*m//4-m and mixed_sum == 5*m*m//4-m//2


def check_long_orbits():
    """Check the sharp layer costs and the word on the V_n colouring."""
    for n in range(5, 18, 2):
        h = (n-1)//2
        weights = (1, 1, *([2]*(n-2)))
        letters = ((2, 0, *range(3, n), 2), (2, 0, *range(3, n), 1))
        check_stationarity(letters, weights)
        assert pair_graph_depth(letters, 0, 1) == n-1
        masses, costs = inverse_change_costs(letters, weights)
        maxima = {}
        for mass, cost in zip(masses[1:-1], costs[1:-1]):
            maxima[mass] = max(maxima.get(mass, 0), cost)
        assert all(maxima[k] == configuration_cost_bound(n, True, k) for k in maxima)
        assert sum(cost for k, cost in maxima.items() if k >= 2) == 5*h*h-2
        certificate = [0] + ([1]*(n-3) + [0])*(n-2)
        assert is_reset(letters, certificate) and len(shortest_reset(letters)) == len(certificate)
    print("V_n colouring, odd n=5..17: depth n-1, all layer maxima and exact reset lengths verified")

    # The permutation here has a 14-cycle and a separate fixed point.
    p = (2, 0, *range(3, 14), 1, 14)
    t = (2, 0, *range(3, 13), 14, 2, 13)
    letters = (p, t)
    check_stationarity(letters, (1, 1, *([2]*13)))
    assert coverage_radius(letters, 0, 1) == 12
    assert pair_graph_depth(letters, 0, 1) == 13
    assert len(shortest_reset(letters)) == 49
    print("15 states, two permutation cycles: coverage 12, odd depth 13, shortest reset 49")


def check_compatible_paths():
    letters = ((2,0,3,4,5,4,7,7), (0,2,1,3,6,5,6,2))
    weights = (1,1,2,2,2,2,2,2)
    check_stationarity(letters, weights)
    assert [len(set(t)) for t in letters] == [6,6]
    pre = [inverse_images(t) for t in letters]
    masses = [sum(u for i, u in enumerate(weights) if mask & (1 << i)) for mask in range(256)]
    difficult = (1 << 6) | (1 << 7)
    assert pre[0][1 << 7] == difficult
    layer = {difficult}
    maxima = []
    for _ in range(10):
        maxima.append(max(masses[mask] for mask in layer))
        layer = {table[mask] for table in pre for mask in layer}
    assert maxima == [4,4,4,4,5,5,5,5,5,6]
    target = 1 << 4
    blocks = ("a","baabaaa","aaabab","aaabbaab")
    reached = [masses[target]]
    for block in blocks:
        for c in reversed(block):
            target = pre["ab".index(c)][target]
        reached.append(masses[target])
    word = ["ab".index(c) for c in "".join(reversed(blocks))]
    assert reached == [2,4,6,10,14] and target == 255
    assert is_reset(letters, word) and len(word) == len(shortest_reset(letters)) == 22
    print("8 states: a seed needs 9 steps for two units; compatible blocks 1,7,6,8 reset in 22")

    for length in range(5, 18, 2):
        n = length + 2
        f, e = length, length + 1
        # Ring order starts at y=0, x=1, s=2.
        a = tuple(range(1, length-1)) + (2, e, length-1, e)
        b = tuple((q+1) % length for q in range(length)) + (f, f)
        check_stationarity((a,b), (1,1,*([2]*length)))
        assert sorted(set(b)) == list(range(n-1)) and len(set(a)) == n-2
        h = [b[a[q]] for q in range(n-1)]
        assert h.count(1) == 0 and h.count(3) == 2 and len(set(h)) == n-2 and h[f] != f
        assert pair_graph_depth((a,b), 0, 1) == length-1
        assert coverage_radius((a,b), 0, 1) == length
        reset = shortest_reset((a,b))
        assert len(reset) <= 3 + (n-3)*(n-1) + 2 < (n-1)**2
        if n == 15:
            assert len(reset) == 31
    print("Two singular letters on odd rings 5..17: induced core, depths and reset bounds verified")


def parity_checks():
    n = 15
    fixed = tuple(range(2, n))
    chain = (*range(3, n), 1)
    light = (1, 1, *([2] * (n-2)))
    mixed = (3, 1, *([2] * (n-2)))
    examples = [
        (((2, 0) + fixed, (0, 2) + chain), light, 58),
        (((2, 0) + fixed, (2, 0) + chain), light, 92),
        (((2, 0) + chain, (0, 2, 0) + tuple(range(3, n))), mixed, 38),
    ]
    for i, (letters, weights, expected) in enumerate(examples, 1):
        check_stationarity(letters, weights)
        assert all({t[0], t[1]} == {0, 2} for t in letters)
        d = pair_distance(letters, 0, 1)
        assert d == 2
        q = weights.index(max(weights))
        budget = (sum(weights) - weights[q] + 1) // 2
        bound = min(budget * (n-j+d) + 2**j-2 for j in range(2, n+1))
        assert bound == (183 if weights == light else 196)
        old = suffix_bound(n, len(levels(weights, q)))
        assert old == (290 if weights == light else 300)

        masses, costs = inverse_change_costs(letters, weights)
        for mass, cost in zip(masses[1:-1], costs[1:-1]):
            if mass % 2:
                assert cost <= d
            elif weights == light:
                assert cost <= max(mass//2, n-1-mass//2)
            else:
                assert cost <= max(1, mass//2-1, n-mass//2-1)
        word = shortest_reset(letters)
        assert len(word) == expected and is_reset(letters, word)
        print(f"15-state case {i}: pair distance {d}, old bound {old}, parity bound {bound}, shortest {expected}")

    delayed = ((2, 0, *range(3, n), 2), (2, 0, *range(3, n), 1))
    check_stationarity(delayed, light)
    assert pair_distance(delayed, 0, 1) == 92
    word = shortest_reset(delayed)
    assert len(word) == 170 and is_reset(delayed, word)
    masses, costs = inverse_change_costs(delayed, light)
    maxima = {}
    for mass, cost in zip(masses[1:-1], costs[1:-1]):
        if mass >= max(light):
            maxima[mass] = max(maxima.get(mass, 0), cost)
    assert sum(maxima.values()) == 243
    print("15-state delayed pair: shortest pair merge 92, sum of mass maxima 243, shortest reset 170")

    triangle = ((2, 0, *range(3, n), 2), (2, 0, 1, *range(3, n)))
    check_stationarity(triangle, light)
    b = triangle[1]
    pair_images = [{0, 1}, {b[0], b[1]}, {b[b[0]], b[b[1]]}]
    assert pair_images == [{0, 1}, {0, 2}, {1, 2}]
    assert pair_distance(triangle, 0, 1) == 17
    masses, costs = inverse_change_costs(triangle, light)
    assert all(cost <= 2 for mass, cost in zip(masses, costs) if mass % 2)
    word = shortest_reset(triangle)
    assert len(word) == 38 and is_reset(triangle, word)
    print("15-state triangle: odd-pair graph has a triangle at depth 2, pair merge 17, shortest reset 38")

    cap = 8
    runs = tuple(tuple(b * cap + (min(q % cap + 1, cap - 1) if q // cap == b else 0)
                       for q in range(2*cap)) for b in range(2))
    check_stationarity(runs, (64, 32, 16, 8, 4, 2, 1, 1)*2)
    word = shortest_reset(runs)
    assert len(word) == 2 and is_reset(runs, word)
    print("16-state run-length automaton: shortest reset 2; fair integer weights checked")


def three_state_check():
    """Enumerate every labelled ordered pair of letters on three states."""
    letters = list(product(range(3), repeat=3))
    checked = 0
    for first, second in product(letters, repeat=2):
        pair = (first, second)
        edges = [[sum(t[i] == j for t in pair) for j in range(3)] for i in range(3)]
        weights = []
        for root in range(3):
            x, y = [q for q in range(3) if q != root]
            trees = (edges[x][root]*edges[y][root] + edges[x][y]*edges[y][root]
                     + edges[y][x]*edges[x][root])
            weights.append(trees)
        if min(weights) == 0:
            continue
        weights = [v // gcd(*weights) for v in weights]
        check_stationarity(pair, weights)
        word = shortest_reset(pair)
        if word is not None:
            assert is_reset(pair, word)
            for q in range(3):
                count = len(levels(weights, q))
                assert len(word) <= suffix_bound(3, count) <= best_bound(3, count)
            checked += 1
    print(f"3 states: 729 labelled binary automata, {checked} strongly connected and synchronizing")
    assert checked == 240


def main():
    three_state_check()
    for n in range(2, 56):
        for e in range(n - 1):
            count = n-1+e
            if 2**(e+3) <= n+e**2+3*e+5:
                assert best_bound(n, count) <= (n-1)**2
            if 2**(e+2) <= n+e**2+e+1:
                assert suffix_bound(n, count) <= (n-1)**2
    assert best_bound(16, 17) == 226
    assert best_bound(17, 18) == 256
    assert best_bound(41, 43) == 1600

    nine = ((2,6,7,1,5,4,1,0,0), (8,2,1,3,0,4,3,5,0))
    check_stationarity(nine, [2]*3 + [1]*6)
    count = len(levels([2]*3 + [1]*6, 0))
    word = shortest_reset(nine)
    assert count == 10 and suffix_bound(9,count) == 64 and best_bound(9,count) == 68
    assert word is not None and len(word) == 28 and is_reset(nine, word)
    print(f"9-state example: {count} levels, suffix bound 64, shortest {len(word)}")

    n = 17
    weighted_example = (
        (5, 7, 1, 0, 0, 0, 10, 0, 11, 4, 9, 6, 10, 15, 6, 15, 2),
        (14, 16, 12, 1, 3, 4, 2, 1, 3, 2, 2, 13, 9, 11, 8, 8, 13),
    )
    weights = [2]*3 + [1]*14
    check_stationarity(weighted_example, weights)
    count = len(levels(weights, 0))
    word = shortest_reset(weighted_example)
    assert count == 18 and word is not None and is_reset(weighted_example, word) and len(word) == 12
    assert suffix_bound(n, count) == 246
    print(f"17-state three-doubled example: {count} levels, suffix bound 246, shortest {len(word)}")

    collapse = tuple(range(n-1)) + (0,)
    rotation = tuple((q+1) % n for q in range(n))
    critical = (collapse, rotation)
    uniform_letter_weights = [2]*(n-1) + [1]
    check_stationarity(critical, uniform_letter_weights)
    count = len(levels(uniform_letter_weights, 0))
    word = shortest_reset(critical)
    assert word is not None and is_reset(critical, word) and len(word) == (n-1)**2
    assert count == 31 and best_bound(n, count) == 424
    assert suffix_bound(n, count) == 402
    print(f"C_17: {count} levels, suffix bound 402, separate tier bound 424, shortest {len(word)}")
    parity_checks()
    check_configurations()
    check_long_orbits()
    check_compatible_paths()


if __name__ == "__main__":
    main()
