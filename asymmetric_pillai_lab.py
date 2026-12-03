#!/usr/bin/env python3
"""
Task 1 Lab: Asymmetric Valuation gcd(a, b) > 1 Bennett-Pillai Infinite Families.

Verifies both:
1. Family A1 (unbounded c >= 1, general odd prime p >= 3):
     a = p^(r*w) * (m^r + 1),  b = p^w * m
   where p >= 3 prime, w >= 1, r >= 2, m >= 2, p | (2 * m^r + 1).
   Here gcd(a, b) = p^w >= p > 1 and v_p(a) = r*w != w = v_p(b).
   Every two-solution collision is impossible for ANY unbounded c >= 1.

2. Family A2 (Pade-driven arbitrary composite s >= 2, asymmetric v_q(a) != v_q(b)):
     a = s^(r*k) * (t^(r*k) + 1),  b = s^k * t^k
   where k >= 3, t >= 7, s >= 2, r >= 2, 1 <= c <= 3 * s^(2*r*k) * t^(r*k).
"""

from __future__ import annotations

import math
import pathlib

HERE = pathlib.Path(__file__).resolve().parent


def vp(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_factors(n: int) -> list[int]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def verify_family_a1() -> dict:
    # Check 2 * 9^dx > 12 * dx^2 for all dx >= 1
    ineq_ok = all(2 * (9 ** dx) > 12 * (dx ** 2) for dx in range(1, 51))
    assert ineq_ok

    # Verify odd-prime LTE samples for p in {3, 5, 11}
    lte_checks = []
    for p in (3, 5, 11):
        # pick A, B with p | (A - B), p nmid A, p nmid B
        B = 2 if p != 2 else 3
        A = B + p * 2  # v_p(A - B) = 1
        for q in (1, 2, p, p + 1, p * p, 2 * p):
            assert vp(A ** q - B ** q, p) == vp(A - B, p) + vp(q, p)
        lte_checks.append((p, A, B, True))

    # Concrete instances exceeding a, b > 3600
    samples = []
    for p, w, r, m in [
        (3, 4, 2, 46),   # b = 3726 > 3600, a = 13889637, gcd = 81, vp: 8 != 4
        (3, 3, 2, 134),  # b = 3618 > 3600, a = 3^6 * (134^2 + 1), gcd = 27, vp: 6 != 3
        (5, 3, 3, 33),   # b = 4125 > 3600, 2*33^3+1 = 71875 = 5*14375, gcd = 125, vp: 9 != 3
        (11, 2, 2, 37),  # b = 4477 > 3600, 2*37^2+1 = 2739 = 11*249, gcd = 121, vp: 4 != 2
    ]:
        assert is_prime(p) and p >= 3
        M0 = m ** r
        assert (2 * M0 + 1) % p == 0
        assert M0 % p != 0 and (M0 + 1) % p != 0
        a = (p ** (r * w)) * (M0 + 1)
        b = (p ** w) * m
        g = math.gcd(a, b)
        assert g == p ** w and g > 1
        assert vp(a, p) == r * w and vp(b, p) == w and vp(a, p) != vp(b, p)
        assert a > 3600 and b > 3600
        # Exhaustive small-exponent uniqueness sanity check (1 <= x, y <= 8)
        diffs: dict[int, tuple[int, int]] = {}
        for x in range(1, 9):
            for y in range(1, 9):
                val = a ** x - b ** y
                if val > 0:
                    if val in diffs:
                        raise AssertionError(f"Collision at {(p,w,r,m)}: {diffs[val]} vs {(x,y)}")
                    diffs[val] = (x, y)
        samples.append({
            "p": p,
            "w": w,
            "r": r,
            "m": m,
            "a": a,
            "b": b,
            "gcd": g,
            "vp_a": vp(a, p),
            "vp_b": vp(b, p),
            "beyond_3600": (a > 3600 and b > 3600),
            "small_box_collisions": 0,
        })

    return {
        "ineq_2_mul_9pow_gt_12_dx2_for_1_to_50": ineq_ok,
        "lte_checks": lte_checks,
        "samples": samples,
    }


def verify_family_a2() -> dict:
    # Check 40 * r * k < r * 7^(r * k) for k >= 3, r >= 2
    bound_ok = all(40 * r * k < r * (7 ** (r * k)) for k in range(3, 12) for r in range(2, 8))
    assert bound_ok

    samples = []
    for k, t, s, r in [
        (3, 7, 2, 2),
        (3, 7, 6, 2),  # composite s=6 -> gcd = 216, coprime(6, 7)=1
        (3, 7, 2, 3),
        (4, 11, 6, 2),
    ]:
        m = t ** (r * k)
        M = m + 1
        g = s ** (r * k)
        a = g * M
        b = (s ** k) * (t ** k)
        c_hi = 3 * (g ** 2) * m
        gcd_ab = math.gcd(a, b)
        assert gcd_ab % (s ** k) == 0 and gcd_ab > 1

        # Exact classification inside x <= 10, y <= 10 for 1 <= c <= c_hi
        sols_by_c: dict[int, list[tuple[int, int]]] = {}
        for x in range(1, 11):
            for y in range(1, 11):
                c = a ** x - b ** y
                if 1 <= c <= c_hi:
                    sols_by_c.setdefault(c, []).append((x, y))

        expected = {a - b ** y: [(1, y)] for y in range(1, r + 1)}
        expected[a ** 2 - b ** (2 * r)] = [(2, 2 * r)]
        assert sols_by_c == expected, f"Mismatch for {(k,t,s,r)}: {sols_by_c} vs {expected}"

        x1_max = max(a - b ** y for y in range(1, r + 1))
        c_2_2r = a ** 2 - b ** (2 * r)
        c_2_2rm1 = a ** 2 - b ** (2 * r - 1)
        assert x1_max < c_2_2r <= c_hi < c_2_2rm1

        val_pairs = []
        if math.gcd(s, t) == 1:
            for q in prime_factors(s):
                vq_a = vp(a, q)
                vq_b = vp(b, q)
                assert vq_b == k * vp(s, q)
                assert vq_a >= r * k * vp(s, q)
                assert vq_b < vq_a
                val_pairs.append((q, vq_a, vq_b))

        samples.append({
            "k": k,
            "t": t,
            "s": s,
            "r": r,
            "a": a,
            "b": b,
            "gcd": gcd_ab,
            "prime_valuations_on_s": val_pairs,
            "x1_max_c": x1_max,
            "c_2_2r": c_2_2r,
            "c_hi": c_hi,
            "c_2_2rm1": c_2_2rm1,
            "classified_count": len(sols_by_c),
        })

    return {
        "pade_cutoff_40rk_lt_r7pow_ok": bound_ok,
        "samples": samples,
    }


def main() -> int:
    res1 = verify_family_a1()
    res2 = verify_family_a2()
    lines = [
        "=" * 78,
        "TASK 1: ASYMMETRIC VALUATION gcd(a, b) > 1 PILLAI INFINITE FAMILIES",
        "=" * 78,
        "[Family A1: Odd-Prime Asymmetric, Unbounded c >= 1]",
        f"  ineq_2_mul_9pow_gt_12_dx2_for_1_to_50 = {res1['ineq_2_mul_9pow_gt_12_dx2_for_1_to_50']}",
        f"  lte_checks = {res1['lte_checks']}",
    ]
    for row in res1["samples"]:
        lines.append(f"  sample: {row}")
    lines.append("[Family A2: Pade-Driven Arbitrary Composite s >= 2, Asymmetric Valuations]")
    lines.append(f"  pade_cutoff_40rk_lt_r7pow_ok = {res2['pade_cutoff_40rk_lt_r7pow_ok']}")
    for row in res2["samples"]:
        lines.append(f"  sample: {row}")
    report = "\n".join(lines) + "\n"
    (HERE / "asymmetric_pillai_lab_output.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
