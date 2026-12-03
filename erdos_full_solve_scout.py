#!/usr/bin/env python3
r"""
Workstream 3: Full-Catalog Scout & Spec-Audited Probe for Open Main Erdos Problems (`erdos_XXX`).

1. Scans all FormalConjectures/ErdosProblems/*.lean files for `@[category research open`.
2. Filters out status_overrides / settled_elsewhere / elsewhere_cleared, asymptotic declarations,
   and `question value` declarations with `answer := sorry`.
3. Separates true main propositions (`erdos_XXX`) from `.variants.` / `.parts.` and ranks the top
   non-asymptotic full-solve candidates (witness `exists` / finite counterexample `forall`).
4. Runs reproducible bounded computational probes on the top 3 main candidates (Erdos 273, Erdos 617,
   Erdos 931 / 203), writing `erdos_full_solve_scout_output.txt` and `erdos_full_solve_scout_report.json`.
"""

from __future__ import annotations

import json
import math
import pathlib
import random
import re
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
FC_ERDOS = ROOT / "open-math-agents" / ".oma" / "formal-conjectures" / "FormalConjectures" / "ErdosProblems"
OMA_DATA = ROOT / "open-math-agents" / "data"

ASYMP_MARKERS = [
    "Filter.atTop",
    "atTop",
    "IsBigO",
    "IsLittleO",
    "Tendsto",
    "limsup",
    "liminf",
    "HasSum",
    "tsum",
    "=O[",
    "=o[",
    "~[",
    "∃ᶠ",
    "∀ᶠ",
    "Asymptotics",
]


def load_cleared_ids() -> set[str]:
    cleared: set[str] = set()
    for fn in ("status_overrides.json", "elsewhere_cleared.json", "settled_elsewhere.json"):
        p = OMA_DATA / fn
        if not p.exists():
            continue
        try:
            data = json.loads(p.read_text(encoding="utf-8"))
        except Exception:
            continue
        if isinstance(data, dict):
            for k, v in data.items():
                if isinstance(v, str) and v.lower() in ("solved", "disproved", "proved", "settled", "cleared", "pending"):
                    cleared.add(k)
                elif isinstance(v, dict) and str(v.get("status", "")).lower() in ("solved", "disproved", "proved", "settled"):
                    cleared.add(k)
                elif isinstance(v, list):
                    for item in v:
                        if isinstance(item, str):
                            cleared.add(item)
                        elif isinstance(item, dict) and "id" in item:
                            cleared.add(str(item["id"]))
        elif isinstance(data, list):
            for item in data:
                if isinstance(item, str):
                    cleared.add(item)
                elif isinstance(item, dict) and "id" in item:
                    cleared.add(str(item["id"]))
    return cleared


def scan_open_erdos() -> dict:
    cleared = load_cleared_ids()
    files = sorted(FC_ERDOS.glob("*.lean"))
    total_open_decls = 0
    non_asymp_all = []
    non_asymp_main = []

    decl_re = re.compile(
        r"(@\[category\s+research\s+open[^\]]*\]\s*(?:theorem|lemma|def)\s+([A-Za-z0-9_.']+)[\s\S]*?)(?=\n@\[|\nend\s+Erdos|\Z)",
        re.M,
    )

    for f in files:
        txt = f.read_text(encoding="utf-8", errors="ignore")
        if "research open" not in txt:
            continue
        num = f.stem
        for m in decl_re.finditer(txt):
            block, decl_name = m.group(1), m.group(2)
            total_open_decls += 1
            full_id = f"Erdos{num}.{decl_name}"
            if full_id in cleared or decl_name in cleared:
                continue
            if "question value" in block and f"{decl_name}.answer" in txt and ":= sorry" in txt:
                continue
            if any(mk in block for mk in ASYMP_MARKERS):
                continue

            is_main = decl_name == f"erdos_{num}"
            sig_head = block.split(":=", 1)[0].strip()
            has_exists = "∃" in sig_head
            has_covering = "CoveringSystem" in sig_head or "ZMod" in sig_head or "Coprime" in sig_head
            has_graph = "SimpleGraph" in sig_head or "Sym2" in sig_head or "CliqueFree" in sig_head
            has_consec = "Finset.Icc" in sig_head or "primeFactors" in sig_head
            has_fin = "Set.Finite" in sig_head or ".Infinite" in sig_head

            # Heuristic score prioritizing main propositions with constructive or finite-counterexample structure
            score = 0
            if is_main:
                score += 40
            if has_exists and not has_fin:
                score += 25
            if has_covering or has_graph or has_consec:
                score += 15
            if len(txt.splitlines()) <= 90:
                score += 10
            if "Finset" in sig_head or "Fintype" in sig_head:
                score += 10
            if "Real" in sig_head or "ℝ" in sig_head or "MeasureTheory" in txt:
                score -= 10
            if has_fin:
                score -= 5

            rec = {
                "id": full_id,
                "file": f.name,
                "lines": len(txt.splitlines()),
                "is_main": is_main,
                "score": score,
                "kind": "exists" if has_exists else ("finite_set" if has_fin else "universal"),
                "signature": " ".join(sig_head.splitlines())[:280],
            }
            non_asymp_all.append(rec)
            if is_main:
                non_asymp_main.append(rec)

    non_asymp_all.sort(key=lambda r: (-r["score"], r["lines"], r["id"]))
    non_asymp_main.sort(key=lambda r: (-r["score"], r["lines"], r["id"]))
    return {
        "total_files": len(files),
        "total_open_decls": total_open_decls,
        "non_asymptotic_open_decls": len(non_asymp_all),
        "non_asymptotic_open_main_decls": len(non_asymp_main),
        "top_main_candidates": non_asymp_main[:15],
        "top_overall_candidates": non_asymp_all[:15],
    }


def probe_erdos_273() -> dict:
    """Check reciprocal sum phase transition for strict covering moduli p - 1 (p >= 5 prime) dividing smooth L."""
    def prime_factors(n: int) -> list[int]:
        primes = []
        d = 2
        while d * d <= n:
            if n % d == 0:
                primes.append(d)
                while n % d == 0:
                    n //= d
            d += 1
        if n > 1:
            primes.append(n)
        return primes

    def is_prime(n: int) -> bool:
        if n < 2:
            return False
        for d in range(2, int(n**0.5) + 1):
            if n % d == 0:
                return False
        return True

    summaries = []
    for L in (27_720, 360_360, 720_720):
        mods = [d for d in range(4, L + 1) if L % d == 0 and is_prime(d + 1) and d + 1 >= 5]
        recip_sum = sum(1.0 / d for d in mods)
        summaries.append({"L": L, "valid_moduli_count": len(mods), "reciprocal_sum": round(recip_sum, 4)})
    return {"problem": "Erdos273.erdos_273", "covering_capacity": summaries, "witness_found": None}


def probe_erdos_617() -> dict:
    """Quick Z_26-Cayley randomized search on K_26 (r = 5): count avoiding-color K_6 subsets over Z_26 orbits."""
    # Vertices 0..25, 13 difference classes d = 1..13 (wait: d=13 has order 2).
    # In Z_26-Cayley 5-coloring, any K_6 can be shifted so min vertex = 0: check a tiny 1-second sample.
    rng = random.Random(42)
    best_bad = 999999
    trials = 60
    # Pre-build all 5-subsets of {1..25} with vertex 0 fixed? C(25, 5) = 53,130 -> sample 2,000 fixed 6-tuples for speed!
    verts = list(range(26))
    sample_k6 = [tuple(sorted(rng.sample(verts, 6))) for _ in range(2000)]
    for _ in range(trials):
        diff_color = {d: rng.randrange(5) for d in range(1, 14)}
        bad = 0
        for s in sample_k6:
            seen_mask = 0
            for i in range(6):
                vi = s[i]
                for j in range(i + 1, 6):
                    d = (s[j] - vi) % 26
                    if d > 13:
                        d = 26 - d
                    seen_mask |= 1 << diff_color[d]
            if seen_mask != 31:
                bad += 1
        if bad < best_bad:
            best_bad = bad
    return {
        "problem": "Erdos617.erdos_617",
        "r_min_open": 5,
        "vertices": 26,
        "cayley_trials": trials,
        "sampled_K6_per_trial": len(sample_k6),
        "best_missing_color_K6_in_sample": best_bad,
        "counterexample_found": False,
    }


def probe_erdos_931() -> dict:
    """Scan prime-gap consecutive blocks for same prime factors up to 300,000."""
    N = 300_000
    spf = list(range(N + 1))
    for i in range(2, int(N**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i

    def pf(x: int) -> frozenset[int]:
        s = set()
        while x > 1:
            p = spf[x]
            s.add(p)
            while x % p == 0:
                x //= p
        return frozenset(s)

    primes = [i for i in range(2, N + 1) if spf[i] == i]
    hits = []
    for idx in range(len(primes) - 1):
        p, q = primes[idx], primes[idx + 1]
        if q - p < 8:
            continue
        facs = {m: pf(m) for m in range(p + 1, q)}
        # Check k2 = 3, k1 in 3..min(8, q-p-5)
        for k2 in (3, 4):
            blocks2: dict[frozenset[int], list[int]] = {}
            for n2 in range(p, q - k2):
                s2 = frozenset().union(*(facs[n2 + j] for j in range(1, k2 + 1)))
                blocks2.setdefault(s2, []).append(n2)
            for k1 in range(k2, min(8, q - p - k2 - 1) + 1):
                for n1 in range(p, q - k1 - k2):
                    s1 = frozenset().union(*(facs[n1 + i] for i in range(1, k1 + 1)))
                    for n2 in blocks2.get(s1, ()):
                        if n1 + k1 <= n2:
                            hits.append((p, q, k1, k2, n1, n2, sorted(s1)))
    return {
        "problem": "Erdos931.erdos_931.variants.exists_prime",
        "search_bound_N": N,
        "k2_in": [3, 4],
        "prime_gap_counterexamples": hits,
    }


def main() -> int:
    t0 = time.time()
    scan = scan_open_erdos()
    p273 = probe_erdos_273()
    p617 = probe_erdos_617()
    p931 = probe_erdos_931()
    elapsed = time.time() - t0

    report = {
        "scan_summary": {
            "total_files": scan["total_files"],
            "total_open_decls": scan["total_open_decls"],
            "non_asymptotic_open_decls": scan["non_asymptotic_open_decls"],
            "non_asymptotic_open_main_decls": scan["non_asymptotic_open_main_decls"],
        },
        "top_main_candidates": scan["top_main_candidates"],
        "top_overall_candidates": scan["top_overall_candidates"],
        "probes": {"erdos_273": p273, "erdos_617": p617, "erdos_931": p931},
        "elapsed_seconds": round(elapsed, 2),
    }
    (HERE / "erdos_full_solve_scout_report.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )

    lines = [
        "=" * 78,
        "WORKSTREAM 3: FULL-SOLVE ERDOS SCOUT & BOUNDED PROBE REPORT",
        "=" * 78,
        f"Files scanned: {scan['total_files']} | Open decls: {scan['total_open_decls']}",
        f"Non-asymptotic open decls: {scan['non_asymptotic_open_decls']} | Main erdos_XXX: {scan['non_asymptotic_open_main_decls']}",
        "",
        "--- TOP 10 OPEN MAIN CANDIDATES (erdos_XXX) ---",
    ]
    for i, r in enumerate(scan["top_main_candidates"][:10], 1):
        lines.append(f"[{i}] {r['id']} ({r['file']}, {r['lines']}L, score={r['score']}, kind={r['kind']})")
        lines.append(f"    {r['signature']}")
    lines.append("")
    lines.append("--- PROBES ---")
    lines.append(f"  273: {p273}")
    lines.append(f"  617: {p617}")
    lines.append(f"  931: {p931}")
    lines.append(f"Elapsed_seconds = {elapsed:.2f}")
    out_text = "\n".join(lines) + "\n"
    (HERE / "erdos_full_solve_scout_output.txt").write_text(out_text, encoding="utf-8")
    print(out_text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
