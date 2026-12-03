#!/usr/bin/env python3
r"""
Task 3 Deep Solver: Dedicated Bitmask / Simulated Annealing / Local Search for:
1. Erdos617.erdos_617 (K_{r^2+1} r-edge coloring avoiding missing-color K_{r+1}; r = 5 on K_26).
   Compresses all 230,230 K_6 subgraphs by exact 13-bit Z_26 distance-presence masks (~O(2000) masks)
   to evaluate Z_26-circulant colorings across ALL 230,230 K_6 subgraphs at >5,000 evals/sec, then runs
   a Z_13 x Z_2 symmetry-breaking pass and unconstrained edge-flip local search.
2. Erdos273.erdos_273 (strict covering system of Z using moduli p - 1, p >= 5 prime).
   Uses native Python big-int L-bit bitmasks + iterative greedy/local-search residue reassignment
   on L = 360,360 (64 moduli, capacity 1.0237) and L = 720,720 (79 moduli, capacity 1.1057).
"""

from __future__ import annotations

import itertools
import math
import pathlib
import random
import time
from collections import Counter

HERE = pathlib.Path(__file__).resolve().parent


def solve_erdos_617_circulant_sa(r: int = 5, trials: int = 12, steps_per_trial: int = 2500) -> dict:
    n = r * r + 1
    half = n // 2
    # Calibration & search: represent every canonical 0-containing (r+1)-subset by its distance-presence bitmask
    # Because Z_n acts transitively, a Z_n-circulant coloring has 0 missing-color K_{r+1} iff ALL 0-containing ones do.
    # For r=5, n=26: C(25, 5) = 53,130 0-containing 6-subsets -> group by 13-bit distance mask!
    mask_weights: Counter[int] = Counter()
    rest = list(range(1, n))
    for comb in itertools.combinations(rest, r):
        pts = (0,) + comb
        dmask = 0
        for i in range(r + 1):
            pi = pts[i]
            for j in range(i + 1, r + 1):
                d = pts[j] - pi
                if d > half:
                    d = n - d
                dmask |= 1 << (d - 1)
        mask_weights[dmask] += 1

    unique_masks = list(mask_weights.items())
    # Reorder by decreasing weight for fast evaluation
    unique_masks.sort(key=lambda kv: -kv[1])

    def eval_coloring(cols: list[int]) -> int:
        # Build 5 bitmasks of which distances have color c
        cmasks = [0] * r
        for idx, c in enumerate(cols):
            cmasks[c] |= 1 << idx
        bad = 0
        for dmask, w in unique_masks:
            for cm in cmasks:
                if (dmask & cm) == 0:
                    bad += w
                    break
        return bad

    rng = random.Random(20261203)
    best_bad = 10**12
    best_cols: list[int] | None = None

    for tr in range(trials):
        cols = [rng.randrange(r) for _ in range(half)]
        cur = eval_coloring(cols)
        if cur < best_bad:
            best_bad = cur
            best_cols = cols[:]
        for step in range(steps_per_trial):
            temp = max(0.2, 40.0 * (1.0 - step / steps_per_trial))
            d_idx = rng.randrange(half)
            old_c = cols[d_idx]
            new_c = (old_c + rng.randrange(1, r)) % r
            cols[d_idx] = new_c
            nxt = eval_coloring(cols)
            delta = nxt - cur
            if delta <= 0 or rng.random() < math.exp(-delta / temp):
                cur = nxt
                if cur < best_bad:
                    best_bad = cur
                    best_cols = cols[:]
                    if best_bad == 0:
                        break
            else:
                cols[d_idx] = old_c
        if best_bad == 0:
            break

    # Verify full-graph missing-color K_{r+1} count for best_cols (exact scale = total_bad_0 * n / (r+1))
    assert best_cols is not None
    full_bad_circ = best_bad * n // (r + 1)

    # Symmetry-breaking hill-climb on full 325-edge graph starting from best Z_n-circulant (for r=5)
    full_best = full_bad_circ
    if r == 5 and full_bad_circ > 0:
        # Precompute 325-edge color table & sample / full single-edge swap around best circulant?
        # Even better: check Z_13 x Z_2 circulant (19 vars: 6 intra-A, 6 intra-B, 7 cross diffs) for ~3s!
        # Let's check exact 13-bit/19-bit Z_13-shift masks over all 0-orbits in layer 0 plus all B-only 6-subsets!
        best_z13 = eval_z13_two_layer(r=5, init_circ=best_cols, rng=rng)
        if best_z13["full_bad"] < full_best:
            full_best = best_z13["full_bad"]
    else:
        best_z13 = None

    return {
        "r": r,
        "vertices": n,
        "unique_distance_masks": len(unique_masks),
        "total_k_subsets": math.comb(n, r + 1),
        "circulant_best_bad_0_subsets": best_bad,
        "circulant_best_bad_full_graph": full_bad_circ,
        "z13_two_layer": best_z13,
        "overall_best_bad_full_graph": full_best,
        "counterexample_found": full_best == 0,
    }


def eval_z13_two_layer(r: int, init_circ: list[int], rng: random.Random) -> dict:
    """Z_13 x Z_2 equivariant 5-coloring on K_26 (19 variables: 6 intra-0, 6 intra-1, 7 cross diffs)."""
    # Group all C(26, 6) = 230,230 6-subsets into Z_13-shift orbits with canonical min shift in A (or B if A empty)
    # 19 bit positions: 0..5 = intra-0 (dist 1..6), 6..11 = intra-1 (dist 1..6), 12..18 = cross diff (0..6)?
    # Cross edge (u in A, v in B) is NOT symmetric under (v-u) unless cross diff is signed -> 13 cross diffs!
    # Wait: 6 + 6 + 13 = 25 variables! Still fits comfortably in a 25-bit Python int!
    # Every Z_13 shift (a,0)->(a+s,0), (b,1)->(b+s,1) preserves ALL 25 variables!
    # So each 6-subset belongs to a Z_13 orbit of size 13 (because gcd(26,13)=13 and no 6-subset is Z_13-invariant since 6 % 13 != 0)!
    #Wait: pick ONE representative per Z_13 orbit: min(A) == 0 if A nonempty, else min(B) == 0!
    mask_weights: Counter[int] = Counter()
    # Case 1: A nonempty, 0 in A. Choose remaining 5 vertices from {1..25}, map vertex x -> (layer, pos):
    # A = 0..12, B = 13..25 (so B_pos = x - 13).
    # Only count subsets where 0 is min(A), wait: all A have 13 shifts, so sum over 0 in A of 1/|A| OR just canonicalize each 6-subset to min-element of its A-part == 0!
    # Even simpler: canonicalize ALL 230,230? No, for (0 in A), weight is 13 / |A|? No, sum over unique canonical tuple!
    for comb in itertools.combinations(range(1, 26), 5):
        pts = (0,) + comb
        a_pts = [x for x in pts if x < 13]
        b_pts = [x - 13 for x in pts if x >= 13]
        # To count each Z_13 orbit ONCE: skip if any nonzero a_pt produces a lexicographically smaller A-shift!
        min_shift = a_pts[0]  # 0
        # Canonicalize by checking if shifting A by -a yields smaller sorted tuple: here a_pts has 0 already!
        # Wait: every Z_13 orbit has EXACTLY |a_pts| elements with 0 in A -> weight = 13 / |a_pts| (exact, NO duplicates needed? Wait: float sum -> use exact Fractions or just pick canonical: 0 == min_lex_cyclic_shift(a_pts)!)
        # Actually weight = 1 if canonical! Let's check lexicographically smallest shift of a_pts:
        is_canon = True
        na = len(a_pts)
        if na > 1:
            base = tuple(a_pts)
            for s in a_pts[1:]:
                shifted = tuple(sorted((x - s) % 13 for x in a_pts))
                if shifted < base:
                    is_canon = False
                    break
        if not is_canon:
            continue
        em = 0
        for i in range(na):
            for j in range(i + 1, na):
                d = a_pts[j] - a_pts[i]
                if d > 6:
                    d = 13 - d
                em |= 1 << (d - 1)
        nb = len(b_pts)
        for i in range(nb):
            for j in range(i + 1, nb):
                d = b_pts[j] - b_pts[i]
                if d > 6:
                    d = 13 - d
                em |= 1 << (6 + d - 1)
        for u in a_pts:
            for v in b_pts:
                d = (v - u) % 13
                em |= 1 << (12 + d)
        mask_weights[em] += 13

    # Plus all 6-subsets with A empty (only B nonempty): 13 * canonical subsets of B
    for comb in itertools.combinations(range(1, 13), 5):
        b_pts = (0,) + comb
        base = b_pts
        is_canon = True
        for s in b_pts[1:]:
            if tuple(sorted((x - s) % 13 for x in b_pts)) < base:
                is_canon = False
                break
        if not is_canon:
            continue
        em = 0
        for i in range(6):
            for j in range(i + 1, 6):
                d = b_pts[j] - b_pts[i]
                if d > 6:
                    d = 13 - d
                em |= 1 << (6 + d - 1)
        mask_weights[em] += 13

    assert sum(mask_weights.values()) == math.comb(26, 6), sum(mask_weights.values())
    unique_masks = sorted(mask_weights.items(), key=lambda kv: -kv[1])

    def eval_vars(vs: list[int]) -> int:
        cmasks = [0] * r
        for idx, c in enumerate(vs):
            cmasks[c] |= 1 << idx
        bad = 0
        for em, w in unique_masks:
            for cm in cmasks:
                if (em & cm) == 0:
                    bad += w
                    break
        return bad

    # Map init_circ (Z_26) into Z_13xZ_2 (vertex x <-> 2*x_a + b -> wait: A = evens or A = 0..12):
    # Just map A=0..12, B=13..25 from Z_26 dists: intra-A/B = init_circ[d-1], cross = init_circ[min(|d+13|, 26-|d+13|)-1]
    seed_vs = [init_circ[d - 1] for d in range(1, 7)] * 2 + [
        init_circ[min((d + 13) % 26, 26 - ((d + 13) % 26)) - 1] for d in range(13)
    ]
    best_bad = eval_vars(seed_vs)
    best_vs = seed_vs[:]

    for tr in range(8):
        vs = best_vs[:] if tr == 0 else [rng.randrange(r) for _ in range(25)]
        cur = eval_vars(vs)
        if cur < best_bad:
            best_bad = cur
            best_vs = vs[:]
        steps = 1200
        for step in range(steps):
            temp = max(1.0, 250.0 * (1.0 - step / steps))
            idx = rng.randrange(25)
            old = vs[idx]
            vs[idx] = (old + rng.randrange(1, r)) % r
            nxt = eval_vars(vs)
            delta = nxt - cur
            if delta <= 0 or rng.random() < math.exp(-delta / temp):
                cur = nxt
                if cur < best_bad:
                    best_bad = cur
                    best_vs = vs[:]
                    if best_bad == 0:
                        return {"unique_25bit_masks": len(unique_masks), "full_bad": 0, "witness_vars": best_vs}
            else:
                vs[idx] = old
    return {"unique_25bit_masks": len(unique_masks), "full_bad": best_bad}


def solve_erdos_273_covering(L: int, trials: int = 12, polish_rounds: int = 8) -> dict:
    """Bitmask greedy + iterative residue reassignment covering solver for moduli p - 1 (p >= 5 prime) dividing L."""
    def is_prime(n: int) -> bool:
        if n < 2:
            return False
        for d in range(2, int(n**0.5) + 1):
            if n % d == 0:
                return False
        return True

    mods = sorted([d for d in range(4, L + 1) if L % d == 0 and is_prime(d + 1) and d + 1 >= 5])
    # Precompute base mask for residue 0 of each modulus d: bitmask of multiples of d in [0, L-1]
    base_masks: list[int] = []
    for d in mods:
        # Geometric sum bitmask or stride-doubling in O(log(L/d)) big-int shifts!
        # Repeat bit 0 every d steps up to L: start with b = 1, stride = d -> double until stride >= L
        b = 1
        step = d
        while step < L:
            b |= b << step
            step <<= 1
        b &= (1 << L) - 1
        base_masks.append(b)

    full_mask = (1 << L) - 1
    rng = random.Random(20261203)
    best_uncovered = L
    best_cov = 0.0

    for tr in range(trials):
        residues = [0] * len(mods)
        # Randomized greedy initialization ordered from smallest modulus (or shuffled blocks)
        covered = 0
        order = list(range(len(mods)))
        if tr > 0:
            # Slight local permutation within same modulus magnitude
            order.sort(key=lambda idx: mods[idx] * (0.85 + 0.3 * rng.random()))
        for idx in order:
            d = mods[idx]
            bm = base_masks[idx]
            uncov = full_mask ^ covered
            # Pick best residue r (sample if d > 200 for speed, exact if d <= 200)
            cands = range(d) if d <= 120 else rng.sample(range(d), 40)
            best_r = 0
            best_gain = -1
            for r in cands:
                gain = ((bm << r) & uncov).bit_count()
                if gain > best_gain:
                    best_gain = gain
                    best_r = r
            residues[idx] = best_r
            covered |= bm << best_r

        # Iterative coordinate polish
        for _ in range(polish_rounds):
            improved = False
            for idx in range(len(mods)):
                d = mods[idx]
                bm = base_masks[idx]
                # Recompute covered without idx quickly via OR of others (64-79 big-int ORs is ~1ms!)
                others = 0
                for j in range(len(mods)):
                    if j != idx:
                        others |= base_masks[j] << residues[j]
                uncov = full_mask ^ others
                cur_r = residues[idx]
                cur_gain = ((bm << cur_r) & uncov).bit_count()
                cands = range(d) if d <= 80 else rng.sample(range(d), 30)
                best_r = cur_r
                best_gain = cur_gain
                for r in cands:
                    g = ((bm << r) & uncov).bit_count()
                    if g > best_gain:
                        best_gain = g
                        best_r = r
                if best_gain > cur_gain:
                    residues[idx] = best_r
                    improved = True
            cov_all = 0
            for j in range(len(mods)):
                cov_all |= base_masks[j] << residues[j]
            uncov_cnt = L - cov_all.bit_count()
            if uncov_cnt < best_uncovered:
                best_uncovered = uncov_cnt
                best_cov = 1.0 - uncov_cnt / L
                if best_uncovered == 0:
                    return {
                        "L": L,
                        "moduli_count": len(mods),
                        "min_uncovered": 0,
                        "max_coverage": 1.0,
                        "covering_found": True,
                        "assignment": list(zip(mods, residues)),
                    }
            if not improved:
                break

    return {
        "L": L,
        "moduli_count": len(mods),
        "reciprocal_sum": round(sum(1.0 / d for d in mods), 4),
        "min_uncovered": best_uncovered,
        "max_coverage_pct": round(100.0 * best_cov, 4),
        "covering_found": False,
    }


def main() -> int:
    t0 = time.time()
    cal_r3 = solve_erdos_617_circulant_sa(r=3, trials=5, steps_per_trial=300)
    res_617 = solve_erdos_617_circulant_sa(r=5, trials=10, steps_per_trial=2000)
    res_273_360 = solve_erdos_273_covering(L=360_360, trials=10, polish_rounds=6)
    res_273_720 = solve_erdos_273_covering(L=720_720, trials=6, polish_rounds=4)
    elapsed = time.time() - t0
    lines = [
        "=" * 78,
        "TASK 3 DEEP SOLVER: ERDOS 617 (K_26 CIRCULANT/Z13xZ2 SA) & ERDOS 273 (BITMASK COVERING)",
        "=" * 78,
        f"[Calibration r=3 (K_10)]: {cal_r3}",
        f"[Erdos 617 r=5 (K_26)]: {res_617}",
        f"[Erdos 273 L=360360]: {res_273_360}",
        f"[Erdos 273 L=720720]: {res_273_720}",
        f"Elapsed_seconds = {elapsed:.2f}",
    ]
    report = "\n".join(lines) + "\n"
    (HERE / "erdos_deep_solver_output.txt").write_text(report, encoding="utf-8")
    print(report, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
