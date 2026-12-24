"""Test: a grid tiling is guillotine (binarily composable) iff some resolution
of its four-way crossings leaves no windmill.

A wall is a maximal straight run of tile edges inside the rectangle. At a
crossing one wall passes through and the other breaks. A windmill is four
walls, each ending in the interior of the next, turning one way:
  H right end on V, V bottom end on H', H' left end on V', V' top end on H
or the mirror image (left/right swapped).

usage: windmill.py W H            all tilings of a W x H grid
       windmill.py W H N seed     N random tilings (random guillotine-free-biased
                                  splits) of a W x H grid
"""
import random
import sys
from functools import lru_cache
from itertools import product

sys.setrecursionlimit(10000)


def tilings(W, H):
    grid = [[-1] * W for _ in range(H)]
    tiles = []

    def rec(start):
        for p in range(start, W * H):
            y, x = divmod(p, W)
            if grid[y][x] < 0:
                break
        else:
            yield list(tiles)
            return
        x0, y0 = x, y
        for x1 in range(x0 + 1, W + 1):
            if grid[y0][x1 - 1] >= 0:
                break
            for y1 in range(y0 + 1, H + 1):
                if any(grid[y1 - 1][xx] >= 0 for xx in range(x0, x1)):
                    break
                i = len(tiles)
                for yy in range(y0, y1):
                    for xx in range(x0, x1):
                        grid[yy][xx] = i
                tiles.append((x0, y0, x1, y1))
                yield from rec(p)
                tiles.pop()
                for yy in range(y0, y1):
                    for xx in range(x0, x1):
                        grid[yy][xx] = -1
    yield from rec(0)


def guillotine(tiles):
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


def edges(tiles, W, H):
    g = [[0] * W for _ in range(H)]
    for i, (x0, y0, x1, y1) in enumerate(tiles):
        for y in range(y0, y1):
            for x in range(x0, x1):
                g[y][x] = i
    # hor[y][x]: unit edge from (x,y) to (x+1,y), interior y
    hor = {(x, y) for y in range(1, H) for x in range(W) if g[y - 1][x] != g[y][x]}
    ver = {(x, y) for x in range(1, W) for y in range(H) if g[y][x - 1] != g[y][x]}
    return hor, ver


def walls_of(hor, ver, W, H, through):
    """Walls after resolving crossings: through[(x,y)] is 'h' or 'v', the wall
    that passes. Returns horizontal walls (y, x0, x1) and vertical (x, y0, y1)."""
    hw = []
    for y in range(1, H):
        x = 0
        while x < W:
            if (x, y) in hor:
                x0 = x
                while x < W and (x, y) in hor:
                    x += 1
                    if x < W and (x, y) in hor and through.get((x, y)) == 'v':
                        break
                hw.append((y, x0, x))
            else:
                x += 1
    vw = []
    for x in range(1, W):
        y = 0
        while y < H:
            if (x, y) in ver:
                y0 = y
                while y < H and (x, y) in ver:
                    y += 1
                    if y < H and (x, y) in ver and through.get((x, y)) == 'h':
                        break
                vw.append((x, y0, y))
            else:
                y += 1
    return hw, vw


def has_windmill(hw, vw):
    # point p is in the interior of a vertical wall (x, y0, y1) if y0 < p.y < y1
    def vat(x, y):
        return [k for k, (vx, a, b) in enumerate(vw) if vx == x and a < y < b]

    def hat(x, y):
        return [k for k, (hy, a, b) in enumerate(hw) if hy == y and a < x < b]
    for mirror in (False, True):
        for i, (y, a, b) in enumerate(hw):
            ex = a if mirror else b          # H's right end (mirror: left)
            for j in vat(ex, y):
                vx, c, d = vw[j]             # V's bottom end at (vx, d)
                for k in hat(vx, d):
                    y2, e, f = hw[k]
                    ex2 = f if mirror else e  # H' left end (mirror: right)
                    for m in vat(ex2, y2):
                        vx2, g0, g1 = vw[m]   # V' top end at (vx2, g0) on H
                        if g0 == y and a < vx2 < b:
                            return True
    return False


def windmill_free_resolution(tiles, W, H):
    hor, ver = edges(tiles, W, H)
    crosses = [(x, y) for x in range(1, W) for y in range(1, H)
               if (x - 1, y) in hor and (x, y) in hor and (x, y - 1) in ver and (x, y) in ver]
    for choice in product('hv', repeat=len(crosses)):
        hw, vw = walls_of(hor, ver, W, H, dict(zip(crosses, choice)))
        if not has_windmill(hw, vw):
            return True
    return False


def random_tiling(W, H, rng):
    grid = [[-1] * W for _ in range(H)]
    tiles = []
    for p in range(W * H):
        y, x = divmod(p, W)
        if grid[y][x] >= 0:
            continue
        xm = x
        while xm < W and grid[y][xm] < 0:
            xm += 1
        x1 = rng.randint(x + 1, min(xm, x + rng.choice([1, 2, 2, 3, 4])))
        ym = y
        while ym < H and all(grid[ym][xx] < 0 for xx in range(x, x1)):
            ym += 1
        y1 = rng.randint(y + 1, min(ym, y + rng.choice([1, 2, 2, 3, 4])))
        for yy in range(y, y1):
            for xx in range(x, x1):
                grid[yy][xx] = len(tiles)
        tiles.append((x, y, x1, y1))
    return tiles


if __name__ == "__main__":
    W, H = int(sys.argv[1]), int(sys.argv[2])
    if len(sys.argv) > 3:
        rng = random.Random(int(sys.argv[4]))
        source = (random_tiling(W, H, rng) for _ in range(int(sys.argv[3])))
    else:
        source = tilings(W, H)
    n = bad = nong = 0
    skipped = 0
    for ts in source:
        if len(sys.argv) > 3:
            hor, ver = edges(ts, W, H)
            nc = sum(1 for x in range(1, W) for y in range(1, H) if (x - 1, y) in hor
                     and (x, y) in hor and (x, y - 1) in ver and (x, y) in ver)
            if nc > 10:
                skipped += 1
                continue
        n += 1
        g = guillotine(ts)
        nong += not g
        if g != windmill_free_resolution(ts, W, H):
            bad += 1
            if bad <= 5:
                print("MISMATCH guillotine=%s" % g, ts, flush=True)
    print(f"{W}x{H}: {n} tilings ({skipped} skipped, >10 crossings), {nong} not guillotine, {bad} mismatches", flush=True)
