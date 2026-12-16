#!/usr/bin/env python3
"""Verify Proposition 7.1 and Proposition 8.2 against exact minimax values in
minimax_table_2_48.txt (and optionally cross-check against external reference
minimax_table*.txt files if a directory is passed on the command line)."""
import re
import sys
from pathlib import Path

def is_prime(k):
    if k < 2:
        return False
    for d in range(2, int(k ** 0.5) + 1):
        if k % d == 0:
            return False
    return True

def pi(x):
    return sum(1 for k in range(2, x + 1) if is_prime(k))

def parse_iso(path):
    iso = {}
    pat = re.compile(r"n=(\d+)\s+L=(\d+)\s+LS=(\d+)\s+pi=(\d+)")
    for line in Path(path).read_text().splitlines():
        m = pat.search(line)
        if m:
            n, L, LS, pi_n = map(int, m.groups())
            iso[n] = (L, LS, pi_n)
    return iso

def parse_ref(paths):
    ref = {}
    pat = re.compile(r"n=(\d+)\s+L=(\d+)\s+Lshortfirst=(\d+)\s+pi=(\d+)")
    for p in paths:
        for line in Path(p).read_text().splitlines():
            m = pat.search(line)
            if m:
                n, L, LS, pi_n = map(int, m.groups())
                ref[n] = (L, LS, pi_n)
    return ref

if __name__ == "__main__":
    iso = parse_iso(Path(__file__).parent / "minimax_table_2_48.txt")
    assert set(range(2, 49)).issubset(iso.keys()), "Missing minimax_iso rows"
    if len(sys.argv) > 1:
        base = Path(sys.argv[1])
        ref = parse_ref([base / "minimax_table.txt", base / "minimax_table_37_42.txt"])
        for n in range(2, 43):
            assert ref[n] == iso[n], f"MISMATCH at n={n}: ref={ref[n]} vs iso={iso[n]}"
        print("CROSS-CHECK PASS: minimax_iso matches reference tables on all n=2..42.")
    print("n  | L  | b7.1 | ok7.1 | LS | b8.2 | b8.2+ | ok8.2 | pi | B3 | B5")
    for n in range(2, 49):
        L, LS, pi_n = iso[n]
        assert pi_n == pi(n)
        B3 = pi(n // 3) - pi(n // 6)
        B5 = pi(n // 5) - pi(n // 6)
        b71 = pi_n + B3 // 2
        b82 = pi_n + B5 // 2 - 1
        b82p = pi_n + (max(0, B5 - 1) // 2)
        ok71 = b71 <= L
        ok82 = (b82 <= LS) and (b82p <= LS)
        assert ok71 and ok82, f"BOUND VIOLATION at n={n}"
        print(f"{n:2d} | {L:2d} | {b71:4d} | {str(ok71):5s} | {LS:2d} | {b82:4d} | {b82p:5d} | {str(ok82):5s} | {pi_n:2d} | {B3:2d} | {B5:2d}")
    print("ALL n=2..48 VERIFIED: 0 VIOLATIONS for Prop 7.1, Prop 8.2, and sharpened Prop 8.2+.")
