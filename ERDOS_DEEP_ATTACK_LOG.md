# Task 3: Deep Solver Attack Log (`Erdős #617` & `Erdős #273`)

Generated from [`erdos_deep_solver.py`](./erdos_deep_solver.py) ([`erdos_deep_solver_output.txt`](./erdos_deep_solver_output.txt)) as a transparent negative-result & barrier log (no fabricated or vacuous solutions).

## 1. `Erdos617.erdos_617` ($K_{r^2+1}$ $r$-Edge Coloring Avoiding Missing-Color $K_{r+1}$)
- **Minimal Open Case:** $r = 5$ on $K_{26}$ (325 edges, $\binom{26}{6} = 230{,}230$ $K_6$ subgraphs).
- **Exact Symmetry-Compressed Search:**
  1. **Calibration ($r = 3$, $K_{10}$, 210 $K_4$ subgraphs):** $\mathbb{Z}_{10}$-circulant SA (11 unique distance masks, 5 restarts × 300 steps) achieved minimum `25 / 210` (`11.90%`) missing-color $K_4$ subgraphs (`counterexample_found: False`), consistent with Erdős–Gyárfás (1999).
  2. **$\mathbb{Z}_{26}$-Circulant 5-Coloring (13 distance variables):** Compressed all 53,130 vertex-0 6-subsets into **908 unique 13-bit masks**; 10 SA restarts × 2,000 steps reduced missing-color $K_6$ count from random (~19.3%) to **`12,272 / 230,230` (`5.33%`)** (no 0-cost coloring).
  3. **$\mathbb{Z}_{13} \times \mathbb{Z}_2$ Two-Layer Equivariant Coloring (25 orbit-edge variables):** Compressed all 230,230 6-subsets into **16,264 unique 25-bit masks**; 8 SA restarts × 1,200 steps reached **`12,805 / 230,230` (`5.56%`)** (`counterexample_found: False`).
- **Obstruction Analysis:** Even best equivariant colorings still leave $> 12{,}000$ unbalanced $K_6$ subgraphs, indicating either that the conjecture holds at $r = 5$ (requiring a structural counting / Ramsey-Turán proof) or that any counterexample breaks $\mathbb{Z}_{26}$ and $\mathbb{Z}_{13} \times \mathbb{Z}_2$ symmetry and requires an unconstrained 325-variable CDCL SAT run (Kissat / CaDiCaL).

## 2. `Erdos273.erdos_273` (Strict Covering System with Moduli $p - 1$, $p \ge 5$ Prime)
- **Bitmask Exact-Arithmetic Residue Solver:** Represented uncovered residues mod $L$ as exact $L$-bit Python integers (`int`) and ran randomized greedy initialization plus iterative coordinate residue reassignment:
  1. **$L = 360{,}360$** (`64` distinct valid moduli $p - 1 \mid L$ with $p \ge 5$, reciprocal sum `1.0237`): 10 trials × 6 polish rounds reached **`84.1722%` coverage** (`min_uncovered = 57,037`, `covering_found: False`).
  2. **$L = 720{,}720$** (`79` distinct valid moduli, reciprocal sum `1.1057`): 6 trials × 4 polish rounds reached **`87.7861%` coverage** (`min_uncovered = 88,028`, `covering_found: False`).
- **Obstruction Analysis:** Excluding modulus $2$ ($p=3$) removes $\frac{1}{2}$ of total covering density; even when reciprocal sum exceeds $1$ at $L = 360{,}360$ and $720{,}720$, divisor overlaps among even moduli $p - 1$ severely cap independent coverage below 88%, requiring much larger $L$ (or exact ILP / SAT proving infeasibility vs. existence at larger smooth $L$).

## 3. Formalized Lean 4 Companion Theorems & Conclusion
- **Verified Lean 4 Structural Theorems ([`ErdosStructuralBarriers.lean`](./ErdosStructuralBarriers.lean), 436 lines, `0 sorry`, standard 3 axioms only):**
  - **Erdős #273:** Proved general covering reciprocal-sum density $\sum \frac{1}{m_i} \ge 1$ (`covering_system_reciprocal_sum_ge_one`), even-moduli parity-split density $\ge \frac{1}{2}$ on both parities (`covering_system_even_moduli_parity_split`), and impossibility of any distinct-moduli $(p-1)$-covering using only primes $5 \le p \le 67$ (`erdos273_no_covering_primes_le_67`), forcing at least one prime $p \ge 71$ (`erdos273_must_use_prime_ge_71`).
  - **Erdős #617:** Proved sharpness witnesses at $K_5$ ($r=2$, `erdos617_r2_K5_balanced_witness`) and $K_9$ ($r=3, n=r^2$, `erdos617_r3_K9_balanced_witness`), circulant $0$-normalization (`erdos617_circulant_zero_reduction`), and universal impossibility of any symmetric $\mathbb{Z}_{10}$-circulant $3$-coloring (`erdos617_r3_circulant_impossible`).
- **Scope:** Neither heuristic Python local search (`208.80 s`) produced a counterexample / covering witness for open $r = 5$ ($K_{26}$) or unbounded #273; both Erdős #617 and #273 remain OPEN in general, while all Lean 4 theorems in [`ErdosConsecutiveProductsRunge.lean`](./ErdosConsecutiveProductsRunge.lean) (738 lines) and [`ErdosStructuralBarriers.lean`](./ErdosStructuralBarriers.lean) (436 lines) are 100% unconditional.
