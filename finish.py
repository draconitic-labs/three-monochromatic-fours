"""Finish the packing test on graph6 representatives plus four-clique extensions."""

import sys
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path


def read(line):
    assert ord(line[0]) - 63 == 14
    bits = iter((ord(c) - 63 >> i & 1) for c in line[1:] for i in range(5, -1, -1))
    rows = [0] * 14
    for j in range(14):
        for i in range(j):
            if next(bits):
                rows[i] |= 1 << j
                rows[j] |= 1 << i
    return tuple(rows)


def complement(G):
    return tuple(16383 ^ r ^ (1 << i) for i, r in enumerate(G))


def reindex(bits, perm):
    return sum(((bits >> j) & 1) << i for i, j in enumerate(perm))


def profile(G):
    degrees = [r.bit_count() for r in G]
    return sorted(
        (degrees[i], sorted(degrees[j] for j in range(14) if r >> j & 1))
        for i, r in enumerate(G)
    )


# Complements with equal profiles among the 17 cores. Each permutation is
# checked edge by edge below. One suffices because all extensions of a
# labeled core occur before the deletion of surplus vertices.
PERMS = {
    (24981, 106367): (13, 12, 10, 11, 9, 6, 8, 5, 4, 7, 3, 1, 2, 0),
    (59574, 72799): (13, 12, 10, 11, 7, 8, 9, 3, 6, 2, 5, 4, 1, 0),
}


def ext_groups(text):
    H = defaultdict(list)
    for line in text.splitlines():
        i, *X = map(int, line.split())
        assert len(X) == 4 and X == sorted(X) and min(X) >= 0 and max(X) < 16384
        H[i].append(tuple(X))
    assert len(H) == 17 and sum(map(len, H.values())) == 16646
    for i, A in H.items():
        assert len(set(A)) == len(A)
        if i == 73348:
            # Delete one surplus vertex in each of the 16384 cases sharing
            # this triple of neighborhoods. A packing in the smaller graph suffices.
            t = (441, 630, 3087)
            A = [a for a in A if not set(t).issubset(a)]
            assert len(H[i]) - len(A) == 16384
            A.append(t)
        H[i] = sorted(A)
    assert sum(map(len, H.values())) == 263
    return H


@lru_cache(maxsize=2000)
def edges(U, x, c):
    return tuple(
        (1 << i) | (1 << j)
        for i, j in combinations(range(14), 2)
        if x >> i & 1 and x >> j & 1 and (U[i] >> j & 1) == c
    )


def reserve(lists, used=0):
    """Choose one core edge from every list, all vertex-disjoint."""
    if not lists:
        return True
    return any(not (z & used) and reserve(lists[1:], used | z) for z in lists[0])


def find(U, A, B, c):
    """A is red. B has color c. Each mask lists red neighbors in U."""
    options = []
    for (i, x), (j, y) in combinations(enumerate(A + B), 2):
        red = edges(U, x & y, 1)
        blue = edges(U, 16383 ^ (x | y), 0)
        if j < len(A):
            required = [red]
        elif i >= len(A):
            required = [red if c else blue]
        else:
            required = [red, blue]
        if all(required):
            options.append(((1 << i) | (1 << j), required))

    # Every pair in a triple uses different outside vertices. For a pair
    # with an unknown color we reserve *both* possible core edges now.
    options.sort(key=lambda item: len(item[1]))
    for (x, X), (y, Y), (z, Z) in combinations(options, 3):
        if x & y or (x | y) & z:
            continue
        if reserve(sorted(X + Y + Z, key=len)):
            return len(X + Y + Z) - 3
    return None


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    data = Path(sys.argv[1]).read_bytes()
    assert (
        sha256(data).hexdigest()
        == "0a2924525a85c48e955e866a822fc3d9b564ec2a9fbec154c919babe429fab3c"
    )
    ex = ext_groups(Path(sys.argv[2]).read_text())
    cores = {i: read(l) for i, l in enumerate(data.decode().splitlines()) if i in ex}
    assert len(cores) == len(ex)
    total = Counter()
    for k, U in cores.items():
        A = ex[k]
        tally = Counter()

        def test(a, b, c, U=U, k=k, tally=tally):
            v = find(U, a, b, c)
            assert v, (k, a, b, c)
            tally[c, v] += 1

        for a, b in combinations_with_replacement(A, 2):
            test(a, b, 1)
        for j, V in cores.items():
            if j < k:
                continue
            W = complement(V)
            if profile(U) == profile(W):
                p = PERMS[k, j]
                assert sorted(p) == list(range(14))
                assert tuple(reindex(W[i], p) for i in p) == U
                print("opposite", k, j)
                for a, b in product(A, ex[j]):
                    test(a, tuple(16383 ^ reindex(x, p) for x in b), 0)
        print(k, len(A), tally, flush=True)
        total += tally
    assert total == {(1, 1): 4365, (0, 1): 528, (1, 2): 136, (1, 3): 3}
    print("All", sum(total.values()), "cases passed.", total)


if __name__ == "__main__":
    main()
