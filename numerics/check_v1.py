#!/usr/bin/env python3
"""Exact computation of L(n), L_S(n), v_1([n]), and V_1(n) for n=1..9,
matching Erdos872R177 GameKernel / GameValue / OriginalValue."""
from functools import lru_cache

def comparable(x, y):
    return (x % y == 0) or (y % x == 0)

def compute_orig(n):
    board = frozenset(range(2, n + 1))
    @lru_cache(None)
    def val(who, live):
        if not live:
            return 0
        nxt = 1 - who
        vals = [1 + val(nxt, frozenset(y for y in live if not comparable(x, y))) for x in live]
        return max(vals) if who == 1 else min(vals)
    return val(1, board), val(0, board)

def compute_v1_and_V1(n):
    full = frozenset(range(1, n + 1))
    elems = list(range(1, n + 1))
    downsets = []
    for mask in range(1 << n):
        D = frozenset(elems[i] for i in range(n) if (mask >> i) & 1)
        ok = True
        for x in D:
            for y in range(1, x + 1):
                if x % y == 0 and y not in D:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            downsets.append(D)

    def v1(D):
        Dlist = sorted(D)
        upsets = []
        for mask in range(1 << len(Dlist)):
            U = frozenset(Dlist[i] for i in range(len(Dlist)) if (mask >> i) & 1)
            ok = True
            for u in U:
                for v in Dlist:
                    if v % u == 0 and v not in U:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                upsets.append(U)

        @lru_cache(None)
        def gv(phase, stage, live):
            if not live:
                return 0
            if stage == "beforeErase":
                best = -1
                for U in upsets:
                    val = gv(phase, "actorAction", live - U)
                    if val > best:
                        best = val
                return best
            if phase == ("opening", 0):
                return gv(("regular", 0), "beforeErase", live)
            if phase[0] == "opening":
                r = phase[1]
                best = gv(("regular", 0), "beforeErase", live)
                for x in live:
                    live2 = frozenset(y for y in live if not comparable(x, y))
                    val = 1 + gv(("opening", r - 1), "beforeErase", live2)
                    if val > best:
                        best = val
                return best
            if phase == ("regular", 1):
                best = gv(("regular", 0), "beforeErase", live)
                for x in live:
                    live2 = frozenset(y for y in live if not comparable(x, y))
                    val = 1 + gv(("regular", 0), "beforeErase", live2)
                    if val > best:
                        best = val
                return best
            best = 10000
            for x in live:
                live2 = frozenset(y for y in live if not comparable(x, y))
                val = 1 + gv(("regular", 1), "beforeErase", live2)
                if val < best:
                    best = val
            return best

        return gv(("opening", 1), "beforeErase", D)

    v1_full = v1(full)
    V1 = max(v1(D) for D in downsets)
    return v1_full, V1, len(downsets)

if __name__ == "__main__":
    print("n | L | LS | v1([n]) | V1(n) | 1+V1 | LS<=1+V1 | L<=V1 | #downsets")
    for n in range(1, 10):
        L, LS = compute_orig(n)
        v1f, V1, nd = compute_v1_and_V1(n)
        assert LS <= 1 + V1 and L <= V1 and LS <= 1 + v1f
        print(f"{n} | {L} | {LS:2d} | {v1f:7d} | {V1:5d} | {1+V1:4d} | {str(LS<=1+V1):8s} | {str(L<=V1):5s} | {nd}")
