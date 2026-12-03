#!/usr/bin/env python3
"""Track B: Literature audit, arXiv:1801.04770 verification, and gcd(a, b) > 1 Pillai open families."""

from __future__ import annotations

import json
import math
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
EXTRA2 = HERE.parent / "open-math-agents" / "data" / "extra2.json"


def check_arxiv_1801_04770() -> dict:
    # Check exact extra2 entry if available locally
    raw_entry = None
    if EXTRA2.exists():
        data = json.loads(EXTRA2.read_text(encoding="utf-8"))
        rows = data.get("rows", []) if isinstance(data, dict) else data
        for r in rows:
            if isinstance(r, list) and r and r[0] == "arxiv-1801.04770":
                raw_entry = r
                break

    # Pell & Pell-Lucas: P_0=0, P_1=1, Q_0=2, Q_1=2, X_{k+1} = 2*X_k + X_{k-1}
    P = [0, 1]
    Q = [2, 2]
    for _ in range(15):
        P.append(2 * P[-1] + P[-2])
        Q.append(2 * Q[-1] + Q[-2])

    # Verify (2^n - 2)((2*P_k)^n - 2) = Q_k^2 for n = 2 and check n = 3..10 for odd k in {5, 7, 9, 11}
    n2_verified = []
    higher_n_hits = []
    for k in (5, 7, 9, 11):
        val_n2 = (2**2 - 2) * ((2 * P[k]) ** 2 - 2)
        n2_verified.append((k, val_n2 == Q[k] ** 2))
        for n in range(3, 13):
            v = (2**n - 2) * ((2 * P[k]) ** n - 2)
            r = math.isqrt(v)
            if r * r == v:
                higher_n_hits.append((k, n, r))
    return {
        "extra2_typo_present": (
            "(2^2-2)((2P_k)^n-2)" in json.dumps(raw_entry)
            if raw_entry is not None
            else "skipped_standalone"
        ),
        "n2_pell_lucas_identity_ok": n2_verified,
        "higher_n_hits_n3_12": higher_n_hits,
        "tier_classification": "Tier 4 as general family over varying k (base 2*P_k diverges with k)",
    }


def check_pillai_noncoprime_b1() -> dict:
    # Family B1: (3^v * (m + 1))^x - (3^v * m)^y = c, v >= 1, m >= 4, m ≡ 1 (mod 3), ANY c >= 1.
    # Verify all 48 finite triples (m, n, dx) in {4,7,10} x {2,4,6,8} x {1,2,3,4} fail the 3 v-free inequalities:
    #   (I)  2 * 3^dx <= (2*m + 1) * n
    #   (II) 2 * m^n < (2*m + 1) * n * (m + 1)^dx
    #   (III) 3 * m * m^(n + dx) < (m + 1)^(n + dx)
    surviving_48 = []
    for m in (4, 7, 10):
        for n in (2, 4, 6, 8):
            for dx in (1, 2, 3, 4):
                c1 = 2 * (3**dx) <= (2 * m + 1) * n
                c2 = 2 * (m**n) < (2 * m + 1) * n * ((m + 1) ** dx)
                c3 = 3 * m * (m ** (n + dx)) < (m + 1) ** (n + dx)
                if c1 and c2 and c3:
                    surviving_48.append((m, n, dx))

    # Sharpness witness: m = 1, v = 1 -> a = 6, b = 3, c = 1215
    bennett_ex = (6**4 - 3**4 == 1215, 6**5 - 3**8 == 1215)
    return {
        "family_B1": "a = 3^v*(m+1), b = 3^v*m, v >= 1, m >= 4, m % 3 == 1, unbounded c >= 1",
        "gcd_a_b": "3^v >= 3",
        "finite_48_triples_surviving": surviving_48,
        "sharpness_m1_v1_6_3_1215": bennett_ex,
    }


def check_pillai_noncoprime_b2() -> dict:
    # Family B2: (s^k * (t^k + 1))^x - (s^k * t^k)^y = c, k >= 3, t >= 7, s >= 2, 1 <= c <= s^(2k)*(t^(2k)+t^k).
    samples = []
    for k, t, s in ((3, 7, 2), (3, 7, 6), (4, 7, 10)):
        g = s**k
        a = g * (t**k + 1)
        b = g * (t**k)
        c1 = g
        c2 = (g**2) * (2 * (t**k) + 1)
        assert a**1 - b**1 == c1 and a**2 - b**2 == c2
        samples.append({"k": k, "t": t, "s": s, "gcd": g, "a": a, "b": b, "c_sol1": c1, "c_sol2": c2})
    return {
        "family_B2": "a = s^k*(t^k+1), b = s^k*t^k, k>=3, t>=7, s>=2, 1 <= c <= s^(2k)*(t^(2k)+t^k)",
        "samples": samples,
    }


def main() -> None:
    lines = []
    lines.append("=" * 78)
    lines.append("TRACK B: NON-COPRIME PILLAI OPEN FAMILIES & ARXIV:1801.04770 AUDIT")
    lines.append("=" * 78)
    lines.append("Literature summary:")
    lines.append("  - Coprime Pillai / ternary: Bennett (Canad. J. Math. 53, 2001), Scott-Styer (Publ. Math. Debrecen 88, 2016) rely on Matveev/Baker.")
    lines.append("  - Non-coprime Pillai gcd(a, b) > 1: general uniqueness remains OPEN beyond exceptional lists and bounded parameter sweeps.")

    ax = check_arxiv_1801_04770()
    lines.append(f"[arXiv:1801.04770 Siar-Keskin] {ax}")

    b1 = check_pillai_noncoprime_b1()
    lines.append(f"[Open Non-Coprime Family B1 (unbounded c >= 1)] {b1}")

    b2 = check_pillai_noncoprime_b2()
    lines.append(f"[Open Non-Coprime Family B2 (arbitrary gcd = s^k)] {b2}")

    out_text = "\n".join(lines) + "\n"
    (HERE / "pillai_arxiv_open_audit_output.txt").write_text(out_text, encoding="utf-8")
    print(out_text)


if __name__ == "__main__":
    main()
