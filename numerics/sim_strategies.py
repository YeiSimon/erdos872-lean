#!/usr/bin/env python3
"""Simulate the explicit Prolonger strategies of Prop 7.1 and Prop 8.2
against adversarial Shortener heuristics for n in {36, 42, 65, 100, 200, 300}."""
import random

def is_prime(k):
    if k < 2: return False
    for d in range(2, int(k ** 0.5) + 1):
        if k % d == 0: return False
    return True

def primes_in(lo_excl, hi_incl):
    return [p for p in range(lo_excl + 1, hi_incl + 1) if is_prime(p)]

def comp(a, b):
    return (a % b == 0) or (b % a == 0)

def sim_game(n, first_short_move, short_mode):
    avail = set(range(2, n + 1))
    A = set()
    def play(x):
        assert x in avail, f"{x} not legal!"
        A.add(x)
        avail.difference_update({y for y in avail if comp(x, y)})

    B3 = primes_in(n // 6, n // 3)
    B5 = primes_in(n // 6, n // 5)
    if first_short_move is None:
        u, band = 3, B3
        play(6)
        turn = 0
    else:
        x = first_short_move
        play(x)
        if x == 2:
            u, band = 3, B5
            play(15)
            turn = 0
        elif x == 3:
            u, band = 5, B5
            play(10)
            turn = 0
        elif x % 6 == 0:
            u, band = 3, B3
            turn = 1
        else:
            u, band = 3, B3
            play(6)
            turn = 0

    rng = random.Random(42 + n + (first_short_move or 0))
    while avail:
        if turn == 1:
            live_band = [p for p in band if p in avail]
            if live_band:
                play(u * live_band[0])
            else:
                play(min(avail))
        else:
            if short_mode == "band_first":
                live_band = [p for p in band if p in avail]
                play(live_band[0] if live_band else min(avail))
            elif short_mode == "smallest":
                play(min(avail))
            else:
                play(rng.choice(sorted(avail)))
        turn = 1 - turn
    return len(A), len(B3), len(B5), len(primes_in(1, n))

if __name__ == "__main__":
    for n in [36, 42, 65, 100, 200, 300]:
        pi_n = len(primes_in(1, n))
        B3 = primes_in(n // 6, n // 3)
        B5 = primes_in(n // 6, n // 5)
        b71 = pi_n + len(B3) // 2
        b82p = pi_n + (max(0, len(B5) - 1) // 2)
        min_l = 10 ** 9
        for mode in ["band_first", "smallest", "rand"]:
            sz, _, _, _ = sim_game(n, None, mode)
            min_l = min(min_l, sz)
            assert sz >= b71, f"Prop 7.1 fail n={n} mode={mode}: {sz} < {b71}"
        test_xs = (
            [2, 3, 4, 5, 6, 12, 18, 25]
            + (B3[:2] if B3 else [])
            + ([4 * B3[0]] if B3 and 4 * B3[0] <= n else [])
            + ([5 * B5[0]] if B5 and 5 * B5[0] <= n else [])
        )
        min_ls = 10 ** 9
        for x in sorted(set(t for t in test_xs if 2 <= t <= n)):
            for mode in ["band_first", "smallest", "rand"]:
                sz, _, _, _ = sim_game(n, x, mode)
                min_ls = min(min_ls, sz)
                assert sz >= b82p, f"Prop 8.2 fail n={n} x={x} mode={mode}: {sz} < {b82p}"
        print(f"n={n:3d} pi={pi_n:2d} |B3|={len(B3):2d} |B5|={len(B5):2d} b71={b71:2d} min_sim_L={min_l:2d} b82+={b82p:2d} min_sim_LS={min_ls:2d} ALL PASS")
