#!/usr/bin/env python3
r"""
Workstream 2 Lab: Multi-Prime Linearly Independent Valuations & Single-Prime Reverse-Slope
Reduction for Non-Coprime Bennett-Pillai Equations a^x - b^y = c (gcd(a, b) > 1).

Tests:
1. Over all non-coprime (a, b) in [2, 300]^2 (gcd(a, b) > 1):
   - Mechanism 1 (M1): exists distinct primes p, q | gcd(a, b) with v_p(a)*v_q(b) != v_p(b)*v_q(a)
     -> guarantees <= 1 positive solution for BOTH signs c != 0 (in Z \ {0}).
   - Mechanism 2 (M2): exists prime p | gcd(a, b) with a^(v_p(b)) <= b^(v_p(a))
     -> guarantees <= 1 positive solution for every c >= 1.
   - Coverage statistics and exhaustive collision checks over (x, y) in [1, 15]^2.
2. Sharpness against known non-coprime Bennett exceptions (6,2,4), (15,6,9), (280,5,275), (6,3,1215).
3. Concrete Lean sanity-check triples with bases > 3600.
"""

from __future__ import annotations

import math
import pathlib
import time

HERE = pathlib.Path(__file__).resolve().parent


def factor_primes(n: int) -> dict[int, int]:
    rem = n
    out: dict[int, int] = {}
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            c = 0
            while rem % d == 0:
                rem //= d
                c += 1
            out[d] = c
        d += 1
    if rem > 1:
        out[rem] = out.get(rem, 0) + 1
    return out


def vp(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def check_m1_m2(a: int, b: int) -> tuple[bool, bool]:
    g = math.gcd(a, b)
    if g <= 1:
        return False, False
    primes = sorted(factor_primes(g).keys())
    m1 = False
    for i in range(len(primes)):
        p = primes[i]
        for j in range(i + 1, len(primes)):
            q = primes[j]
            if vp(a, p) * vp(b, q) != vp(b, p) * vp(a, q):
                m1 = True
                break
        if m1:
            break
    # Avoid gigantic exact pow by comparing logs, then confirm exact integers
    m2 = False
    log_a = math.log(a)
    log_b = math.log(b)
    for p in primes:
        ua, wb = vp(a, p), vp(b, p)
        if wb * log_a <= ua * log_b + 1e-12:
            if pow(a, wb) <= pow(b, ua):
                m2 = True
                break
    return m1, m2


def main() -> int:
    t0 = time.time()
    max_base = 300
    noncoprime_pairs = 0
    m1_count = 0
    m2_count = 0
    union_count = 0
    m1_collisions = 0
    m2_collisions = 0

    for a in range(2, max_base + 1):
        for b in range(2, max_base + 1):
            g = math.gcd(a, b)
            if g <= 1:
                continue
            noncoprime_pairs += 1
            m1, m2 = check_m1_m2(a, b)
            if m1:
                m1_count += 1
            if m2:
                m2_count += 1
            if m1 or m2:
                union_count += 1

            # Exhaustive collision check on (x, y) in [1, 15]^2
            if m1 or m2:
                seen_pos: dict[int, tuple[int, int]] = {}
                seen_all: dict[int, tuple[int, int]] = {}
                for x in range(1, 16):
                    ax = pow(a, x)
                    for y in range(1, 16):
                        diff = ax - pow(b, y)
                        if diff != 0:
                            if m1:
                                if diff in seen_all:
                                    m1_collisions += 1
                                seen_all[diff] = (x, y)
                            if m2 and diff > 0:
                                if diff in seen_pos:
                                    m2_collisions += 1
                                seen_pos[diff] = (x, y)

    assert m1_collisions == 0, f"Unexpected M1 collision: {m1_collisions}"
    assert m2_collisions == 0, f"Unexpected M2 collision: {m2_collisions}"

    # Verify known non-coprime Bennett exceptions lie outside M1 union M2 (sharpness of cone)
    exceptions = [
        (6, 2, 1, 1, 2, 5, 4),
        (15, 6, 1, 1, 2, 3, 9),
        (280, 5, 1, 1, 2, 7, 275),
        (6, 3, 4, 4, 5, 8, 1215),
    ]
    exception_audit = []
    for a, b, x1, y1, x2, y2, c in exceptions:
        assert pow(a, x1) - pow(b, y1) == c
        assert pow(a, x2) - pow(b, y2) == c
        m1, m2 = check_m1_m2(a, b)
        assert not m1 and not m2, (a, b, m1, m2)
        g_primes = sorted(factor_primes(math.gcd(a, b)).keys())
        ray_ok = all(vp(a, p) * x1 == vp(b, p) * y1 < vp(c, p) for p in g_primes)
        assert ray_ok
        exception_audit.append((a, b, c, m1, m2, ray_ok))

    # Concrete > 3600 examples for Lean sanity checks
    a_ex, b_ex = 12 * 311, 18 * 211  # 3732, 3798
    assert a_ex == 3732 and b_ex == 3798 and math.gcd(a_ex, b_ex) == 6
    assert vp(a_ex, 2) == 2 and vp(b_ex, 2) == 1
    assert vp(a_ex, 3) == 1 and vp(b_ex, 3) == 2
    assert vp(a_ex, 2) * vp(b_ex, 3) != vp(b_ex, 2) * vp(a_ex, 3)

    elapsed = time.time() - t0
    lines = [
        "=" * 78,
        "WORKSTREAM 2: MULTI-PRIME & REVERSE-SLOPE NON-COPRIME PILLAI AUDIT",
        "=" * 78,
        f"Base range [2, {max_base}]^2:",
        f"  noncoprime_pairs = {noncoprime_pairs}",
        f"  mechanism_1_both_signs (linearly independent 2-prime valuations) = {m1_count} ({100.0*m1_count/noncoprime_pairs:.2f}%)",
        f"  mechanism_2_pos_c (single-prime reverse slope a^wb <= b^ua) = {m2_count} ({100.0*m2_count/noncoprime_pairs:.2f}%)",
        f"  union_M1_or_M2_pos_c = {union_count} ({100.0*union_count/noncoprime_pairs:.2f}%)",
        f"  m1_collisions_15x15 = {m1_collisions}",
        f"  m2_collisions_15x15 = {m2_collisions}",
        "Known non-coprime Bennett exceptions vs Reduction Cone (a, b, c, M1, M2, ray_and_vc_lock):",
    ]
    for row in exception_audit:
        lines.append(f"  {row}")
    lines.append(f"Sanity > 3600 M1 pair: a={a_ex}, b={b_ex}, gcd={math.gcd(a_ex, b_ex)}, v2=({vp(a_ex,2)},{vp(b_ex,2)}), v3=({vp(a_ex,3)},{vp(b_ex,3)})")
    lines.append(f"Elapsed_seconds = {elapsed:.2f}")
    report = "\n".join(lines) + "\n"
    (HERE / "multi_prime_asymmetric_pillai_lab_output.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
