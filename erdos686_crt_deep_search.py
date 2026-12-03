#!/usr/bin/env python3
"""
Task 2-1: Smooth-Ratio CRT & Linear-System Deep Search for Erdos #686 (N in {4, 25}, k in {3, 5, 6, 7}).

Mathematical Principle:
When prod_{i=1}^k (m1 + i) = N * prod_{j=1}^k (m2 + j) with m1 >= m2 + k,
every prime p > k divides at most one factor on each side and with the same valuation.
Thus there is a bijection pi in S_k such that each ratio
    r_j = (m1 + pi(j)) / (m2 + j) = u_j / v_j
consists strictly of k-smooth integers (all prime factors <= k) and prod_{j=1}^k r_j = N.

Whenever two ratios r_1 != r_2 occur, solving the 2x2 linear system
    m1 + i1 = r1 * (m2 + j1),   m1 + i2 = r2 * (m2 + j2)
determines (m1, m2) algebraically for ANY scale (m2 -> infinity, including 10^12..10^20)!
"""

from __future__ import annotations

import bisect
import math
import pathlib
import time

HERE = pathlib.Path(__file__).resolve().parent


def primes_up_to(limit: int) -> list[int]:
    out = []
    for n in range(2, limit + 1):
        if all(n % d != 0 for d in range(2, int(n ** 0.5) + 1)):
            out.append(n)
    return out


def gen_smooth_numbers_with_exps(primes: list[int], limit: int) -> list[tuple[int, tuple[int, ...]]]:
    """Generate all (n, exp_tuple) <= limit whose prime factors lie in `primes`, sorted by n."""
    items: list[tuple[int, tuple[int, ...]]] = [(1, (0,) * len(primes))]
    for p_idx, p in enumerate(primes):
        new_items: list[tuple[int, tuple[int, ...]]] = []
        for x, exps in items:
            v = x
            e = 0
            while v <= limit:
                new_exps = list(exps)
                new_exps[p_idx] = e
                new_items.append((v, tuple(new_exps)))
                v *= p
                e += 1
        items = new_items
    items.sort(key=lambda t: t[0])
    return items


def smooth_rationals_near_target(
    primes: list[int],
    smooth_limit: int,
    target: float,
    rel_tol: float,
    max_den: int,
) -> list[tuple[float, int, int, tuple[int, ...]]]:
    """Enumerate reduced k-smooth rationals (float_val, u, v, exp_tuple) near `target`."""
    items = gen_smooth_numbers_with_exps(primes, smooth_limit)
    smooth_vals = [it[0] for it in items]
    lo_mul = target * (1.0 - rel_tol)
    hi_mul = target * (1.0 + rel_tol)

    seen: dict[tuple[int, int], tuple[float, int, int, tuple[int, ...]]] = {}
    for v, ev in items:
        if v > max_den:
            break
        u_lo = max(1, math.floor(lo_mul * v))
        u_hi = min(smooth_limit, math.ceil(hi_mul * v))
        idx = bisect.bisect_left(smooth_vals, u_lo)
        while idx < len(items) and smooth_vals[idx] <= u_hi:
            u, eu = items[idx]
            if math.gcd(u, v) == 1:
                key = (u, v)
                if key not in seen:
                    diff_exp = tuple(a - b for a, b in zip(eu, ev))
                    seen[key] = (u / v, u, v, diff_exp)
            idx += 1
    out = sorted(seen.values(), key=lambda t: t[0])
    return out


def block_prod(m: int, k: int) -> int:
    res = 1
    for i in range(1, k + 1):
        res *= m + i
    return res


def check_candidate_pair(
    r1: tuple[int, int],
    r2: tuple[int, int],
    k: int,
    N: int,
    hits: list[tuple[int, int, int, int]],
    checked_pairs: set[tuple[tuple[int, int], tuple[int, int]]],
) -> int:
    """Solve m2 from r1 != r2 across all shifts i1,i2,j1,j2 in 1..k using exact integers."""
    if r1 == r2:
        return 0
    pair_key = (r1, r2) if r1 < r2 else (r2, r1)
    if pair_key in checked_pairs:
        return 0
    checked_pairs.add(pair_key)

    p1, q1 = r1
    p2, q2 = r2
    den = p1 * q2 - p2 * q1
    if den == 0:
        return 0
    q12 = q1 * q2
    p1q2 = p1 * q2
    p2q1 = p2 * q1
    checked = 0
    for j1 in range(1, k + 1):
        t1 = p1q2 * j1
        for j2 in range(1, k + 1):
            if j1 == j2:
                continue
            rhs_base = t1 - p2q1 * j2
            for i1 in range(1, k + 1):
                for i2 in range(1, k + 1):
                    if i1 == i2:
                        continue
                    checked += 1
                    num = (i1 - i2) * q12 - rhs_base
                    if num % den == 0:
                        m2 = num // den
                        if m2 >= 0 and (p1 * (m2 + j1)) % q1 == 0:
                            m1 = (p1 * (m2 + j1)) // q1 - i1
                            if m1 >= m2 + k and block_prod(m1, k) == N * block_prod(m2, k):
                                hits.append((N, k, m1, m2))
    return checked


def add_exp(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(x + y for x, y in zip(a, b))


def sub_exp(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(x - y for x, y in zip(a, b))


def factor_exp(n: int, primes: list[int]) -> tuple[int, ...]:
    exps = []
    rem = n
    for p in primes:
        c = 0
        while rem % p == 0:
            rem //= p
            c += 1
        exps.append(c)
    assert rem == 1, f"{n} not smooth for {primes}"
    return tuple(exps)


def smooth_ratio_deep_search() -> dict:
    """
    Search unbounded-scale smooth ratio products prod_{j=1}^k r_j = N for N in {4, 25}, k in {3, 5, 6, 7}.
    Uses exact prime-exponent tuples and integer 2x2 linear systems + Stormer adjacent rational pairs.
    """
    results = {}
    for N in (4, 25):
        for k in (3, 5, 6, 7):
            primes = sorted(set(primes_up_to(k)) | {p for p in (2, 3, 5, 7) if N % p == 0})
            target_exp = factor_exp(N, primes)
            target = N ** (1.0 / k)
            smooth_lim = 200_000 if k <= 5 else 150_000
            max_den = 50_000 if k <= 5 else 30_000
            rats = smooth_rationals_near_target(primes, smooth_lim, target, rel_tol=0.12, max_den=max_den)

            hits: list[tuple[int, int, int, int]] = []
            checked_pairs: set[tuple[tuple[int, int], tuple[int, int]]] = set()
            linear_systems_checked = 0

            # 1) Stormer adjacent smooth-pair linear systems near N^(1/k) (largest m2 scale!)
            tight = [r for r in rats if abs(r[0] - target) <= 0.03]
            for idx in range(len(tight)):
                r1 = (tight[idx][1], tight[idx][2])
                for step in range(1, min(15, len(tight) - idx)):
                    r2 = (tight[idx + step][1], tight[idx + step][2])
                    linear_systems_checked += check_candidate_pair(r1, r2, k, N, hits, checked_pairs)

            # 2) Meet-in-the-middle exact product tuples via integer exponent-vector hashing
            prod_tuples_found = 0
            if k == 3:
                exp_map: dict[tuple[int, ...], tuple[int, int]] = {r[3]: (r[1], r[2]) for r in rats}
                for a_idx, (_, p1, q1, e1) in enumerate(rats):
                    if p1 > N * q1:
                        break
                    for b_idx in range(a_idx, len(rats)):
                        _, p2, q2, e2 = rats[b_idx]
                        e3 = sub_exp(target_exp, add_exp(e1, e2))
                        if e3 in exp_map:
                            r3 = exp_map[e3]
                            prod_tuples_found += 1
                            r1, r2 = (p1, q1), (p2, q2)
                            linear_systems_checked += check_candidate_pair(r1, r2, k, N, hits, checked_pairs)
                            if r2 != r3:
                                linear_systems_checked += check_candidate_pair(r1, r3, k, N, hits, checked_pairs)
            elif k == 5:
                band = sorted(tight, key=lambda r: abs(r[0] - target))[:250]
                pair_map: dict[tuple[int, ...], tuple[tuple[int, int], tuple[int, int]]] = {}
                for i in range(len(band)):
                    ri, ei = (band[i][1], band[i][2]), band[i][3]
                    for j in range(i, len(band)):
                        rj, ej = (band[j][1], band[j][2]), band[j][3]
                        e2 = add_exp(ei, ej)
                        if e2 not in pair_map:
                            pair_map[e2] = (ri, rj)
                pair_items = list(pair_map.items())
                for _, p5, q5, e5 in band:
                    r5 = (p5, q5)
                    need_4 = sub_exp(target_exp, e5)
                    for e2, (r1, r2) in pair_items:
                        need_2 = sub_exp(need_4, e2)
                        if need_2 in pair_map:
                            prod_tuples_found += 1
                            r3, r4 = pair_map[need_2]
                            for ra, rb in ((r1, r2), (r1, r3), (r1, r5), (r3, r4)):
                                linear_systems_checked += check_candidate_pair(ra, rb, k, N, hits, checked_pairs)
            else:
                # k in (6, 7) on closest band around N^(1/k)
                sub = sorted(tight, key=lambda r: abs(r[0] - target))[:90]
                tri_map: dict[tuple[int, ...], tuple[tuple[int, int], tuple[int, int], tuple[int, int]]] = {}
                for i in range(len(sub)):
                    ri, ei = (sub[i][1], sub[i][2]), sub[i][3]
                    for j in range(i, len(sub)):
                        rj, ej = (sub[j][1], sub[j][2]), sub[j][3]
                        e2 = add_exp(ei, ej)
                        for l in range(j, len(sub)):
                            rl, el = (sub[l][1], sub[l][2]), sub[l][3]
                            e3 = add_exp(e2, el)
                            if e3 not in tri_map:
                                tri_map[e3] = (ri, rj, rl)
                tri_items = list(tri_map.items())
                if k == 6:
                    for e3, (r1, r2, r3) in tri_items:
                        need = sub_exp(target_exp, e3)
                        if need in tri_map:
                            prod_tuples_found += 1
                            r4, r5, r6 = tri_map[need]
                            for ra, rb in ((r1, r2), (r1, r4), (r4, r5)):
                                linear_systems_checked += check_candidate_pair(ra, rb, k, N, hits, checked_pairs)
                else:
                    for _, p7, q7, e7 in sub:
                        r7 = (p7, q7)
                        rem = sub_exp(target_exp, e7)
                        for e3, (r1, r2, r3) in tri_items:
                            need = sub_exp(rem, e3)
                            if need in tri_map:
                                prod_tuples_found += 1
                                r4, r5, r6 = tri_map[need]
                                for ra, rb in ((r1, r2), (r1, r4), (r1, r7)):
                                    linear_systems_checked += check_candidate_pair(ra, rb, k, N, hits, checked_pairs)

            results[f"N={N},k={k}"] = {
                "smooth_rationals_count": len(rats),
                "tight_band_count": len(tight),
                "prod_tuples_found": prod_tuples_found,
                "unique_pairs_checked": len(checked_pairs),
                "linear_systems_checked": linear_systems_checked,
                "witnesses": hits,
            }
    return results


def direct_kth_root_sieve(max_m2: int = 100_000) -> dict:
    """Direct exact-integer bracket probe up to max_m2 for N in {4, 25}, k in {3, 5, 6, 7}."""
    results = {}
    for N in (4, 25):
        for k in (3, 5, 6, 7):
            hits = []
            inv_k = 1.0 / k
            scale = N ** inv_k
            half = 0.5 * (k + 1)
            for m2 in range(0, max_m2 + 1):
                target = N * block_prod(m2, k)
                est = int(scale * (m2 + half) - half)
                for cand in (est - 1, est, est + 1):
                    if cand >= m2 + k and block_prod(cand, k) == target:
                        hits.append((N, k, cand, m2))
            results[f"N={N},k={k}"] = {"max_m2": max_m2, "witnesses": hits}
    return results


def main() -> int:
    t0 = time.time()
    smooth_res = smooth_ratio_deep_search()
    sieve_res = direct_kth_root_sieve(max_m2=100_000)
    elapsed = time.time() - t0
    lines = [
        "=" * 78,
        "TASK 2-1: ERDOS #686 (N in {4, 25}, k in {3, 5, 6, 7}) CRT & SMOOTH-RATIO SEARCH",
        "=" * 78,
        "[Mode 1: Smooth-Ratio Linear System & Product-Tuple Solver (unbounded scale)]",
    ]
    for key, val in smooth_res.items():
        lines.append(f"  {key}: {val}")
    lines.append("[Mode 2: Direct Exact-Product Sieve (m2 <= 100,000)]")
    for key, val in sieve_res.items():
        lines.append(f"  {key}: {val}")
    lines.append(f"Elapsed_seconds = {elapsed:.2f}")
    report = "\n".join(lines) + "\n"
    (HERE / "erdos686_crt_deep_search_output.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
