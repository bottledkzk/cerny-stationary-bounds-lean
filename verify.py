"""Independent finite checks for the stationary-weight bound. Python standard library."""

from collections import deque
from itertools import product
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


if __name__ == "__main__":
    main()
