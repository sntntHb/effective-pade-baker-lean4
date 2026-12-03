#!/usr/bin/env python3
r"""
Task 2 Lab: Attack on the Remaining Non-Coprime Proportional Positive-Slope Cone (44.5% of [2,300]^2).

Computes over all non-coprime base pairs (a, b) in [2, 300]^2 outside M1 U M2 (15,670 pairs):
1. Slope Lock: (a - 1)^w * a^w >= b^(2*u) forcing w*y2 > u*x2 and v_p(c) = u*x2.
2. Analytic Cofactor-b LTE Clash (Theorem A: bennett_pillai_cone_cofactor_b_unique, 0 finite cases).
3. Full Multi-Factor LTE + Cofactor-Order Clash (Theorem A + B), plus exact arithmetic verification
   of the remaining tiny bounded-d candidates (reporting exact fixed-base elimination counts for
   a in {6, 10, 12, 14, 15} and concrete cone pairs > 3600).
"""

from __future__ import annotations

import math
import pathlib
import time

HERE = pathlib.Path(__file__).resolve().parent


def factor(n: int) -> dict[int, int]:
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


def mult_ord(a: int, mod: int) -> int:
    a %= mod
    x = a
    for k in range(1, mod + 1):
        if x == 1:
            return k
        x = (x * a) % mod
    raise ValueError(f"{a} not invertible mod {mod}")


def lte_bound_sub(A: int, B: int, p: int) -> tuple[int, int, bool]:
    if p == 2:
        v1 = vp(A - B, 2)
        if v1 >= 2:
            return (1, v1, False)
        return (1, vp(A * A - B * B, 2), True)
    invB = pow(B, -1, p)
    kp = mult_ord((A * invB) % p, p)
    c0 = vp(pow(A, kp) - pow(B, kp), p)
    return (kp, c0, False)


def lte_one_bound(a: int, r: int) -> tuple[int, int, bool]:
    if r == 2:
        v1 = vp(a - 1, 2)
        if v1 >= 2:
            return (1, v1, False)
        return (1, vp(a * a - 1, 2), True)
    kr = mult_ord(a, r)
    cr = vp(pow(a, kr) - 1, r)
    return (kr, cr, False)


def passes_theorem_A(a: int, b: int) -> tuple[bool, dict | None]:
    """Check hypotheses of `bennett_pillai_cone_cofactor_b_unique` cleanly."""
    g = math.gcd(a, b)
    if g <= 1:
        return False, None
    fa = factor(a)
    fb = factor(b)
    shared = sorted(set(fa) & set(fb))
    # Not in M1
    for i in range(len(shared)):
        for j in range(i + 1, len(shared)):
            if fa[shared[i]] * fb[shared[j]] != fb[shared[i]] * fa[shared[j]]:
                return False, None
    p0 = shared[0]
    u0, w0 = fa[p0], fb[p0]
    if pow(a, w0) <= pow(b, u0):
        return False, None
    # Need odd prime p in shared, strict slope condition, odd cofactor r | b with r !| a
    for p in shared:
        if p < 3:
            continue
        u, w = fa[p], fb[p]
        if pow(a - 1, w) * pow(a, w) < pow(b, 2 * u):
            continue
        g0 = math.gcd(u, w)
        up, wp = u // g0, w // g0
        Ap = pow(a // (p**u), wp)
        Bp = pow(b // (p**w), up)
        if (Ap - Bp) % p == 0:
            # kp = 1 when p | Ap - Bp, or general kp
            pass
        invBp = pow(Bp, -1, p)
        kp = mult_ord((Ap * invBp) % p, p)
        Cp = vp(pow(Ap, kp) - pow(Bp, kp), p)
        for r, er in sorted(fb.items()):
            if r < 3 or r in fa:
                continue
            kr = mult_ord(a, r)
            Cr = vp(pow(a, kr) - 1, r)
            if Cp < u * kr and Cr + 1 <= er * up:
                return True, {
                    "a": a, "b": b, "p": p, "u": u, "w": w, "up": up, "wp": wp,
                    "kp": kp, "Cp": Cp, "r": r, "er": er, "kr": kr, "Cr": Cr,
                }
    return False, None


def exact_check_pair(a: int, b: int, ps: list[int], ua: int, wb: int) -> tuple[bool, bool, str]:
    """
    Returns (eliminated_by_lte, has_actual_2_sols_in_d200, info).
    """
    if pow(a - 1, wb) * pow(a, wb) < pow(b, 2 * ua):
        return False, False, "slope_too_close"
    g0 = math.gcd(ua, wb)
    up, wp = ua // g0, wb // g0
    p0 = ps[0]
    Ap = pow(a // (p0**ua), wp)
    Bp = pow(b // (p0**wb), up)
    kp, c0, is2p = lte_bound_sub(Ap, Bp, p0)
    fa = factor(a)
    fb = factor(b)
    r_primes = [r for r in fb if r not in fa]
    s_primes = [s for s in fa if s not in fb]
    log_a_b = math.log(a) / math.log(b)

    for d in range(1, 200):
        if d % kp != 0:
            continue
        if not is2p:
            vp_diff = c0 + vp(d, p0)
        else:
            vp_diff = 1 if d % 2 == 1 else (c0 - 1 + vp(d, 2))
        if vp_diff % ua != 0:
            continue
        dx = vp_diff // ua
        if dx < 1:
            continue
        ok = True
        for r in r_primes:
            if pow(a, dx, r ** (fb[r] * up * d)) != 1:
                ok = False
                break
        if not ok:
            continue
        x1, y1 = wp * d, up * d
        x2 = x1 + dx
        dy_ub = int(x2 * log_a_b) - y1
        dy_lb = max(1, int(math.log(max(1, a - 1)) / math.log(b) + (x2 - 1) * log_a_b) - y1)
        req_mod = 1
        for s_i in s_primes:
            ks_i, cs_i, is2s_i = lte_one_bound(b, s_i)
            need_v = fa[s_i] * x1
            if not is2s_i:
                e_need = max(0, need_v - cs_i)
                req_mod = math.lcm(req_mod, ks_i * (s_i**e_need))
            else:
                if need_v > 1:
                    e_need = max(1, need_v - (cs_i - 1))
                    req_mod = math.lcm(req_mod, 2**e_need)
        first_m = ((dy_lb + req_mod - 1) // req_mod) * req_mod
        if first_m <= dy_ub:
            # Verify exact equality a^x1 - b^y1 == a^x2 - b^y2
            c_val = pow(a, x1) - pow(b, y1)
            rhs = pow(a, x2) - c_val
            has_exact = False
            for dy in range(first_m, dy_ub + 1, req_mod):
                if pow(b, y1 + dy) == rhs:
                    has_exact = True
                    return False, True, f"exact_2sol(d={d},x1={x1},y1={y1},x2={x2},y2={y1+dy},c={c_val})"
            return False, False, f"candidate_d={d}_dx={dx}_dy_range=[{dy_lb},{dy_ub}]_no_exact"
    return True, False, "KILLED"


def main() -> int:
    t0 = time.time()
    cone = []
    for a in range(2, 301):
        for b in range(2, 301):
            g = math.gcd(a, b)
            if g <= 1:
                continue
            ps = sorted(factor(g).keys())
            if any(vp(a, ps[i]) * vp(b, ps[j]) != vp(b, ps[i]) * vp(a, ps[j])
                   for i in range(len(ps)) for j in range(i + 1, len(ps))):
                continue
            p0 = ps[0]
            ua, wb = vp(a, p0), vp(b, p0)
            if pow(a, wb) <= pow(b, ua):
                continue
            cone.append((a, b, ps, ua, wb))

    slope_lock = 0
    thm_a_count = 0
    thm_a_examples = []
    lte_killed = 0
    exact_2sols = []
    remaining_no_exact = []

    fixed_a_stats = {a: {"cone": 0, "killed_lte": 0, "exact_2sol": 0} for a in (6, 10, 12, 14, 15)}

    for a, b, ps, ua, wb in cone:
        if pow(a - 1, wb) * pow(a, wb) >= pow(b, 2 * ua):
            slope_lock += 1
        ok_a, witness_a = passes_theorem_A(a, b)
        if ok_a:
            thm_a_count += 1
            if len(thm_a_examples) < 5:
                thm_a_examples.append(witness_a)
        elim, has2, info = exact_check_pair(a, b, ps, ua, wb)
        if a in fixed_a_stats:
            fixed_a_stats[a]["cone"] += 1
            if elim:
                fixed_a_stats[a]["killed_lte"] += 1
            if has2:
                fixed_a_stats[a]["exact_2sol"] += 1
        if elim:
            lte_killed += 1
        elif has2:
            exact_2sols.append((a, b, info))
        else:
            remaining_no_exact.append((a, b, info))

    # Find concrete Theorem A witness with a > b > 3600
    beyond_3600 = None
    for b in range(3601, 4500):
        # Pick p=3, r | b, u=w=1: try simple small multiplier k so a = 3*A > b, A = r-cofactor free
        if b % 3 != 0 or b % 9 == 0:
            continue
        for a in range(b + 3, b + 60, 3):
            ok_a, wit = passes_theorem_A(a, b)
            if ok_a:
                beyond_3600 = wit
                break
        if beyond_3600 is not None:
            break

    assert thm_a_examples, "No Theorem A example found!"
    assert beyond_3600 is not None, "No >3600 Theorem A example found!"

    elapsed = time.time() - t0
    lines = [
        "=" * 78,
        "TASK 2: CONE-INTERIOR NON-COPRIME PILLAI ATTACK ([2,300]^2)",
        "=" * 78,
        f"cone_total = {len(cone)}",
        f"strict_slope_lock = {slope_lock} ({100.0*slope_lock/len(cone):.2f}%)",
        f"analytic_theorem_A_zero_exceptions = {thm_a_count} ({100.0*thm_a_count/len(cone):.2f}%)",
        f"lte_plus_cofactor_order_killed = {lte_killed} ({100.0*lte_killed/len(cone):.2f}%)",
        f"survivors_with_exact_2_solutions = {len(exact_2sols)} -> {exact_2sols}",
        f"survivors_with_no_exact_2_sol_in_d200 = {len(remaining_no_exact)}",
        f"fixed_base_stats = {fixed_a_stats}",
        f"theorem_A_small_example = {thm_a_examples[0]}",
        f"theorem_A_beyond_3600 = {beyond_3600}",
        f"Elapsed_seconds = {elapsed:.2f}",
    ]
    report = "\n".join(lines) + "\n"
    (HERE / "cone_interior_pillai_attack_output.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
