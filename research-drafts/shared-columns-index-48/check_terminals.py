from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys


WITNESSES = {
    6: [
        [4, 8, 12, 16, 20, 27, 31, 33, 34, 37, 38],
        [5, 9, 12, 17, 20, 26, 31, 32, 34, 37, 39],
        [6, 10, 12, 18, 20, 25, 31, 32, 33, 38, 39],
        [5, 6, 8, 16, 27, 32, 37, 38, 40, 48, 59],
    ],
    7: [
        [1, 2, 3, 4, 5, 8, 9, 32, 33, 46, 47],
        [1, 2, 3, 4, 6, 8, 10, 64, 66, 77, 79],
        [3, 5, 9, 32, 47, 66, 77, 97, 98, 103, 107],
        [1, 5, 9, 32, 33, 36, 40, 64, 77, 97, 108],
    ],
}


def pivot_rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            i = vector.bit_length()
            if i not in pivots:
                pivots[i] = vector
                break
            vector ^= pivots[i]
    return len(pivots)


def check_all(path):
    spectra = {}
    for line in path.read_text().splitlines():
        if line.startswith('terminal '):
            _, rank, *data = line.split()
            rank = int(rank)
            assert rank not in spectra
            spectra[rank] = dict(tuple(map(int, pair.split('='))) for pair in data)
    assert set(spectra) == {6, 7, 8}
    for rank, d in sorted(spectra.items()):
        active = set(d) - {0}
        assert d[0] == 3 and pivot_rank(active) == rank
        assert all(abs(d[u]) <= 2 for u in active)
        assert sum(value*value for value in d.values()) <= 60
        for a, b, c in combinations(active, 3):
            assert not {a^b, a^c, b^c, a^b^c} <= active
        inverse = [sum((-1)**((u & y).bit_count()%2)*value for u, value in d.items())
                   for y in range(1 << rank)]
        assert all(value >= 0 and value % 16 == 0 for value in inverse)
        assert sum(inverse) == 3*(1 << rank)
        if rank == 8:
            section = active
        else:
            section = {u for u in active if d[u] % 2 and (rank == 6 or not u & 16)}
        counts = Counter(sum((u & v).bit_count()%2 for u in section) for v in range(1 << rank))
        if rank == 8:
            assert len(section) == 45 and counts == {0: 1, 16: 45, 24: 210}
            assert 17*max(counts) < 10*len(section)
            print(f"rank {rank} inverse values {dict(sorted(Counter(v//16 for v in inverse).items()))}, column weight sum obstruction")
            continue
        copies = 1 << (rank - 6)
        assert len(section) == 27 and counts == {0: copies, 12: 36*copies, 16: 27*copies}
        indices = list(combinations_with_replacement(range(rank), 2))
        # Use the monomial values at a point as a row, transposing the
        # evaluation matrix relative to the original verifier.
        rows = {u: sum(((u>>i&1)*(u>>j&1)) << index
                       for index, (i, j) in enumerate(indices)) for u in section}
        expected = {6:20, 7:21}[rank]
        assert pivot_rank(rows.values()) == expected
        certified = set()
        for witness in WITNESSES[rank]:
            assert len(witness) == len(set(witness)) == 11 and set(witness) <= section
            moment_xor = 0
            for u in witness:
                moment_xor ^= rows[u]
            assert moment_xor == 0
            certified |= section - set(witness)
        assert certified == section
        print(f"rank {rank} inverse values {dict(sorted(Counter(v//16 for v in inverse).items()))}, quadratic rank {expected} and four odd dual witnesses")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_all(Path(sys.argv[1]))
