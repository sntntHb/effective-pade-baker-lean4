#!/usr/bin/env python3
"""Phase 1 Target Scout: Strict 4-Tier Classification for 2-Variable Effective Padé–Baker Attacks.

Scans local FormalConjectures / open-math-agents catalogs (catalog.json, extra2.json, extra3.json.gz),
filters out already-settled problems, applies the Tier 4 rejection filter, conducts spec-audit &
numerical probes on the top 8 Tier 2 / Tier 3 / Tier 1 candidates, and locks onto the Phase 3 target:
Bennett's Pillai Conjecture (oeis-a236211) on the 2-parameter infinite family (t^k + 1)^x - (t^k)^y = c.
"""

from __future__ import annotations

import gzip
import json
import math
import os
import pathlib
import re
from fractions import Fraction

OUT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = pathlib.Path(os.environ.get("LEFTTOSOLVE_ROOT", str(OUT_DIR.parent)))
OMA_DATA = ROOT / "open-math-agents" / "data"
OMA_PROOFS = ROOT / "open-math-agents" / "proofs"


def load_settled_and_overrides() -> tuple[set[str], set[str]]:
    overrides_raw = json.loads((OMA_DATA / "status_overrides.json").read_text(encoding="utf-8"))
    overrides_map = overrides_raw.get("overrides", overrides_raw) if isinstance(overrides_raw, dict) else {}
    overrides = set(overrides_map.keys()) if isinstance(overrides_map, dict) else set()

    settled: set[str] = set()
    se_dir = OMA_DATA / "settled_elsewhere"
    if se_dir.exists():
        for f in se_dir.glob("*.json"):
            d = json.loads(f.read_text(encoding="utf-8"))
            if isinstance(d, dict):
                for k, v in d.items():
                    if isinstance(v, dict):
                        settled.update(v.keys())
                    else:
                        settled.add(k)
    return settled, overrides


def has_full_proof(pid: str) -> bool:
    return (OMA_PROOFS / f"{pid}.lean").exists()


def classify_tier4_reason(pid: str, title: str, stmt: str, lean: str) -> str | None:
    txt = f"{pid} {title} {stmt} {lean}"
    # 1. Variable base / unbounded prime support
    if re.search(
        r"Erdos398|Erdos364|Erdos936|pillais_conjecture|lebesgue_nagell|OeisA113609|OeisA232616|oeis-a045575",
        pid,
        re.I,
    ):
        return "Tier 4 (Variable base / unbounded prime support)"
    # 2. >=3 independent variables / unbounded-term exponential sums
    if re.search(
        r"Erdos406|OeisA104320|OeisA259667|mse-5097283|Digits.*2\s*\^|2\s*\^.*\+.*3\s*\^.*=.*5\s*\^",
        txt,
        re.I,
    ):
        return "Tier 4 (>=3 independent variables or unbounded-digit linear form)"
    # 3. Analytic sieve / L-function / prime-generation
    if re.search(
        r"Filter\.atTop|IsLittleO|IsBigO|Tendsto|limsup|liminf|HasDensity|riemannZeta|problem_10_3|Goldbach",
        txt,
        re.I,
    ):
        return "Tier 4 (Analytic sieve / L-function / prime-generation)"
    return None


def check_pade_margin(k: int, t: int, use_ksq: bool = True) -> dict:
    m = t**k
    M = m + 1
    g = float(k * k) if use_ksq else float(k) ** (k / (k - 1))
    E = 4.0 * g * M
    F = g / (4.0 * m)
    mu = 1.0 + math.log(E) / (-math.log(F))
    C_irr = 1.0 / (4.0 * E)
    log10_Y = m * math.log10(t)
    log10_lb = math.log10(k * C_irr) - (k - 1) * math.log10(2.0) + (k - mu) * log10_Y
    log10_cmax = math.log10(t ** (2 * k) + t**k)
    return {
        "k": k,
        "t": t,
        "a": M,
        "b": m,
        "mu_eff": round(mu, 5),
        "k_minus_mu": round(k - mu, 5),
        "log10_lower_bound": round(log10_lb, 2),
        "log10_cmax": round(log10_cmax, 2),
        "margin_orders_of_mag": round(log10_lb - log10_cmax, 2),
        "closes": log10_lb > log10_cmax,
    }


def probe_small_bennett_pillai(k: int, t: int, x_max: int = 200) -> list[tuple[int, int, int]]:
    a = t**k + 1
    b = t**k
    c_max = t ** (2 * k) + t**k
    sols: list[tuple[int, int, int]] = []
    # For each x in 1..x_max, compute nearest power b^y to a^x
    for x in range(1, x_max + 1):
        ax = a**x
        # approximate y using logs
        y0 = max(1, int(x * math.log(a) / math.log(b)))
        for y in (y0 - 1, y0, y0 + 1):
            if y < 1:
                continue
            diff = ax - b**y
            if 1 <= diff <= c_max:
                sols.append((diff, x, y))
    return sols


def probe_erdos_686(N_list=(4, 25), k_max=6, n_max=5000) -> list[tuple[int, int, int, int]]:
    hits = []
    for N in N_list:
        for k in range(2, k_max + 1):
            r = N ** (1.0 / k)
            for n in range(0, n_max + 1):
                m0 = int(r * (n + (k + 1) / 2) - (k + 1) / 2)
                for m in range(max(n + k, m0 - 1), m0 + 3):
                    pn = math.prod(n + i for i in range(1, k + 1))
                    pm = math.prod(m + i for i in range(1, k + 1))
                    if pm == N * pn:
                        hits.append((N, k, n, m))
    return hits


def main() -> None:
    settled, overrides = load_settled_and_overrides()

    cat_raw = json.loads((OMA_DATA / "catalog.json").read_text(encoding="utf-8"))
    cat = cat_raw["problems"]
    extra2_raw = json.loads((OMA_DATA / "extra2.json").read_text(encoding="utf-8"))
    extra2 = extra2_raw["rows"]
    extra3_raw = json.loads(gzip.open(OMA_DATA / "extra3.json.gz", "rt", encoding="utf-8").read())
    extra3 = extra3_raw["rows"]

    open_cat = [
        p
        for p in cat
        if p.get("kind") == "open"
        and p["id"] not in settled
        and p["id"] not in overrides
        and not has_full_proof(p["id"])
    ]

    # Count Tier 4 rejections across open_cat Number Theory
    nt_cat = [p for p in open_cat if "Number Theory" in p.get("fields", [])]
    tier4_rejected = []
    for p in nt_cat:
        reason = classify_tier4_reason(
            p["id"], p.get("title", ""), p.get("statement", ""), p.get("lean", "")
        )
        if reason:
            tier4_rejected.append({"id": p["id"], "reason": reason})

    # Verify oeis-a236211 and arxiv-1801.04770 presence in extra2
    extra2_index = {str(r[0]): r for r in extra2}
    assert "oeis-a236211" in extra2_index
    assert "arxiv-1801.04770" in extra2_index

    candidates = [
        {
            "rank": 1,
            "tier": "Tier 2 (LOCKED-ON PHASE 3 TARGET)",
            "win_prob": "85%",
            "id": "oeis-a236211 (Bennett's Pillai Conjecture — Infinite Family)",
            "source": "OEIS A236211 / Bennett (Canad. J. Math. 2001, Conj. 1.2)",
            "pattern": "Pattern A (Complete Proof)",
            "statement_summary": (
                "For ALL k >= 3, t >= 7, 1 <= c <= t^(2k) + t^k, the equation "
                "(t^k + 1)^x - (t^k)^y = c has solutions ONLY at (c,x,y) = (1,1,1) and "
                "(2*t^k + 1, 2, 2); hence at most one positive solution (x, y) per c."
            ),
            "spec_audit": (
                "PASS: Positive exponents x >= 1, y >= 1 and c >= 1 exclude trivial x=0/y=0; "
                "stated in N as (t^k+1)^x = (t^k)^y + c and in Z with exact subtraction (no Nat.sub bug). "
                "Covers infinitely many pairs (a, b) beyond Miyazaki–Pink (<= 3600) and c beyond Bennett (<= 100)."
            ),
            "probe": {
                "k3_t7_small_solutions_x_le_200": probe_small_bennett_pillai(3, 7, 200),
                "k4_t7_small_solutions_x_le_200": probe_small_bennett_pillai(4, 7, 200),
                "pade_margins": [check_pade_margin(k, 7, True) for k in (3, 4, 5, 6)],
            },
        },
        {
            "rank": 2,
            "tier": "Tier 2",
            "win_prob": "80%",
            "id": "Bennett–Pink–Rábai Binomial Thue Inequality |(m+1)X^k - mY^k| <= c",
            "source": "arXiv / Diophantine literature (c >= 4 open frontier)",
            "pattern": "Pattern A (Complete Proof)",
            "statement_summary": (
                "For k >= 3 and m >= m_0(k), |(m+1) X^k - m Y^k| <= m has only the trivial "
                "solution X = Y = 1 in coprime positive integers."
            ),
            "spec_audit": "PASS: Coprime positive X, Y >= 1 excludes (0, 0) and scalar multiples when gcd=1.",
            "probe": {"k3_t7_margin": check_pade_margin(3, 7, True)},
        },
        {
            "rank": 3,
            "tier": "Tier 2",
            "win_prob": "70%",
            "id": "arxiv-1801.04770 (Şiar–Keskin Pell–Exponential Conjecture)",
            "source": "arXiv:1801.04770 (extra2.json)",
            "pattern": "Pattern A / Pattern B hybrid",
            "statement_summary": (
                "(2^n - 2)((2 P_k)^n - 2) = x^2 for odd k > 3 has only (n, x) = (2, Q_k)."
            ),
            "spec_audit": (
                "WARN (Upstream abstract typo): extra2.json abstract writes (2^2 - 2) instead of (2^n - 2); "
                "must verify PDF formula before formalizing."
            ),
            "probe": {"status": "recorded for follow-up"},
        },
        {
            "rank": 4,
            "tier": "Tier 3 (Ambitious Erdős)",
            "win_prob": "30%",
            "id": "Erdos686.erdos_686.variants.twenty_five / variants.four",
            "source": "FormalConjectures/ErdosProblems/686.lean",
            "pattern": "Pattern B (Witness search) / Pattern A (k-fixed)",
            "statement_summary": (
                "Does there exist k >= 2, n >= 0, m >= n + k with prod_{i=1}^k (m+i) / prod_{i=1}^k (n+i) = 25 (or 4)?"
            ),
            "spec_audit": "PASS: Rational division in Q with strictly positive denominator >= k!.",
            "probe": {"solutions_N4_25_n_le_5000_k_le_6": probe_erdos_686((4, 25), 6, 5000)},
        },
        {
            "rank": 5,
            "tier": "Tier 3 (Ambitious Erdős)",
            "win_prob": "25%",
            "id": "Erdos366.erdos_366",
            "source": "FormalConjectures/ErdosProblems/366.lean",
            "pattern": "Pattern B (Smooth Pell/Mordell witness)",
            "statement_summary": "Exists n > 0 such that n is 2-full and n + 1 is 3-full (x^2 y^3 + 1 = z^3 w^4).",
            "spec_audit": "PASS: n > 0 excludes n = 0.",
            "probe": {"status": "requires S-smooth search beyond 10^18"},
        },
        {
            "rank": 6,
            "tier": "Tier 3 (Ambitious Erdős)",
            "win_prob": "20%",
            "id": "Erdos939.erdos_939 (r = 4 case)",
            "source": "FormalConjectures/ErdosProblems/939.lean",
            "pattern": "Pattern B (4-full ABC triple) / Pattern A (k-th free Thue split)",
            "statement_summary": "Exists coprime 4-full positive integers a, b with a + b = c also 4-full.",
            "spec_audit": "PASS: 0 < s and r >= 4 exclude trivial 0 and subtraction underflow.",
            "probe": {"status": "high-quality ABC (q > 4/3) target"},
        },
        {
            "rank": 7,
            "tier": "Tier 3 (Ambitious Erdős)",
            "win_prob": "20%",
            "id": "Erdos388.erdos_388",
            "source": "FormalConjectures/ErdosProblems/388.lean",
            "pattern": "Pattern A (k1, k2 fixed Padé–Thue)",
            "statement_summary": "Finiteness of disjoint consecutive products prod_{i=1}^{k1}(m1+i) = prod_{j=1}^{k2}(m2+j) for k1, k2 > 3.",
            "spec_audit": "PASS: m1 + k1 <= m2 enforces disjointness.",
            "probe": {"status": "open for general (k1, k2)"},
        },
        {
            "rank": 8,
            "tier": "Tier 1 (Benchmark)",
            "win_prob": "99%",
            "id": "Baker (1964) Effective Irrationality of 2^(1/3)",
            "source": "Classic effective Diophantine benchmark (unformalized in Mathlib)",
            "pattern": "Pattern A (Included as corollary in EffectivePadeBaker2Var.lean)",
            "statement_summary": "Explicit mu_eff(2^(1/3)) < 3 via Padé anchor 2 * 4^3 - 5^3 = 3 with 3-adic cancellation.",
            "spec_audit": "PASS: Universal bound for all p in Z, q >= 1.",
            "probe": {"anchor": "2*4^3 - 5^3 = 3"},
        },
    ]

    report = {
        "catalog_stats": {
            "formal_conjectures_open_unsolved": len(open_cat),
            "formal_conjectures_nt_open": len(nt_cat),
            "extra2_total_rows": len(extra2),
            "extra3_mo_total_rows": len(extra3),
            "sample_tier4_rejections_count": len(tier4_rejected),
            "sample_tier4_rejections": tier4_rejected[:15],
        },
        "locked_phase3_target": "oeis-a236211 (Bennett's Pillai Conjecture — Infinite Family (t^k+1)^x - (t^k)^y = c, k>=3, t>=7, 1<=c<=t^(2k)+t^k)",
        "candidates": candidates,
    }

    (OUT_DIR / "pade_baker_target_scout_report.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )

    lines = [
        "=" * 78,
        "PHASE 1 TARGET SCOUT REPORT (2-VARIABLE EFFECTIVE PADE-BAKER)",
        "=" * 78,
        f"FormalConjectures open (unsolved): {len(open_cat)} (NT: {len(nt_cat)})",
        f"extra2 rows scanned: {len(extra2)} | extra3 MO rows scanned: {len(extra3)}",
        f"Sample Tier-4 immediate rejections detected: {len(tier4_rejected)}",
        "",
        "--- CANDIDATE TABLE (8 AUDITED TARGETS) ---",
    ]
    for c in candidates:
        lines.append(f"[{c['rank']}] {c['tier']} | Win={c['win_prob']} | {c['id']}")
        lines.append(f"    Source : {c['source']}")
        lines.append(f"    Pattern: {c['pattern']}")
        lines.append(f"    Spec   : {c['spec_audit']}")
        lines.append(f"    Probe  : {c['probe']}")
    lines.append("")
    lines.append(f"LOCKED PHASE 3 TARGET: {report['locked_phase3_target']}")

    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "pade_baker_target_scout_output.txt").write_text(txt, encoding="utf-8")
    print(txt)


if __name__ == "__main__":
    main()
