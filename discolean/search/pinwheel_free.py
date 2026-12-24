"""Search tilings of small grids for ones with no static pinwheel (Dawson 1995,
Def. 1.3, either chirality) that are not binarily composable.

usage: python3 pinwheel_free.py K   the fewest tiles, up to K, of such a tiling
                                    of a grid of area at most 30

`python3 pinwheel_free.py 8` prints the eight tiles of `Eight.lean` and finds
none with seven or fewer.
"""
import sys
from functools import lru_cache
from itertools import permutations


def tilings(W, H, kmax):
    grid = [[-1] * W for _ in range(H)]
    tiles = []

    def first_empty():
        for y in range(H):
            for x in range(W):
                if grid[y][x] < 0:
                    return x, y
        return None

    def rec():
        p = first_empty()
        if p is None:
            yield list(tiles)
            return
        if len(tiles) == kmax:
            return
        x0, y0 = p
        for x1 in range(x0 + 1, W + 1):
            if grid[y0][x1 - 1] >= 0:
                break
            for y1 in range(y0 + 1, H + 1):
                if any(grid[y1 - 1][x] >= 0 for x in range(x0, x1)):
                    break
                i = len(tiles)
                for y in range(y0, y1):
                    for x in range(x0, x1):
                        grid[y][x] = i
                tiles.append((x0, y0, x1, y1))
                yield from rec()
                tiles.pop()
                for y in range(y0, y1):
                    for x in range(x0, x1):
                        grid[y][x] = -1
    yield from rec()


def binary(tiles):
    @lru_cache(None)
    def comp(S):
        ts = [tiles[i] for i in S]
        if len(ts) == 1:
            return True
        x0 = min(t[0] for t in ts); x1 = max(t[2] for t in ts)
        y0 = min(t[1] for t in ts); y1 = max(t[3] for t in ts)
        for c in range(x0 + 1, x1):
            if all(t[2] <= c or t[0] >= c for t in ts):
                L = frozenset(i for i in S if tiles[i][2] <= c)
                if comp(L) and comp(S - L):
                    return True
        for c in range(y0 + 1, y1):
            if all(t[3] <= c or t[1] >= c for t in ts):
                T = frozenset(i for i in S if tiles[i][3] <= c)
                if comp(T) and comp(S - T):
                    return True
        return False
    return comp(frozenset(range(len(tiles))))


def closure(n, R):
    R = [row[:] for row in R]
    for k in range(n):
        for i in range(n):
            if R[i][k]:
                for j in range(n):
                    if R[k][j]:
                        R[i][j] = True
    return R


def orders(tiles):
    n = len(tiles)
    # le[i][j]: i left of j (right edge of i meets left edge of j in a segment)
    le = [[i == j for j in range(n)] for i in range(n)]
    # bl[i][j]: i below j (y grows down: top edge of i meets bottom edge of j)
    bl = [[i == j for j in range(n)] for i in range(n)]
    for i, a in enumerate(tiles):
        for j, b in enumerate(tiles):
            if a[2] == b[0] and min(a[3], b[3]) > max(a[1], b[1]):
                le[i][j] = True
            if a[1] == b[3] and min(a[2], b[2]) > max(a[0], b[0]):
                bl[i][j] = True
    return closure(n, le), closure(n, bl)


def has_pinwheel(tiles):
    n = len(tiles)
    le, bl = orders(tiles)
    # Dawson Def 1.3, first chirality, centre d:
    # a<=b, c<=e, c<|a, e<|b, d<|a, d<=b, c<=d, e<|d
    for a, b, c, d, e in permutations(range(n), 5):
        if (le[a][b] and le[c][e] and bl[c][a] and bl[e][b] and bl[d][a]
                and le[d][b] and le[c][d] and bl[e][d]):
            return True
    return False


def mirror(tiles, W):
    return [(W - t[2], t[1], W - t[0], t[3]) for t in tiles]


def pinwheel_any(tiles, W):
    return has_pinwheel(tiles) or has_pinwheel(mirror(tiles, W))


if __name__ == "__main__":
    kmax = int(sys.argv[1])
    best = None
    for W in range(1, kmax + 1):
        for H in range(1, kmax + 1):
            if W * H > 30:
                continue
            for ts in tilings(W, H, kmax):
                if best is not None and len(ts) > best[0]:
                    continue
                if not binary(ts) and not pinwheel_any(ts, W):
                    if best is None or len(ts) < best[0]:
                        best = (len(ts), W, H, ts)
                        print(best, flush=True)
    # sanity: the canonical pinwheel has a pinwheel; the seven tiles too
    pin = [(0, 0, 2, 1), (2, 0, 3, 2), (1, 1, 2, 2), (0, 1, 1, 3), (1, 2, 3, 3)]
    seven = [(0, 0, 1, 2), (1, 0, 3, 1), (3, 0, 4, 3), (1, 1, 2, 2), (2, 1, 3, 3),
             (0, 2, 2, 4), (2, 3, 4, 4)]
    print("pinwheel", pinwheel_any(pin, 3), binary(pin))
    print("seven", pinwheel_any(seven, 4), binary(seven))
    print("best", best)
