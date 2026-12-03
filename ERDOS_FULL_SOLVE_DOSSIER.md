# Workstream 3: Full-Solve Open Erdős Problem Scout & Spec-Audit Dossier

Generated from [`erdos_full_solve_scout.py`](./erdos_full_solve_scout.py) ([`erdos_full_solve_scout_output.txt`](./erdos_full_solve_scout_output.txt), [`erdos_full_solve_scout_report.json`](./erdos_full_solve_scout_report.json)) scanning all **1,024** files in `FormalConjectures/ErdosProblems/`.

## 1. Full Corpus Triage
- **Files scanned:** `1,024`
- **Declarations tagged `@[category research open`:** `850`
- **After filtering overrides, solved/cleared entries, `question value` (`sorry` answers), and asymptotic declarations (`Filter.atTop`, `IsBigO`, `IsLittleO`, `Tendsto`, `limsup`, `liminf`, `HasSum`, `tsum`, `∃ᶠ`, `∀ᶠ`):**
  - Non-asymptotic open declarations: `347`
  - **Non-asymptotic open main propositions (`erdos_XXX`):** `158`

No fake or vacuous solution was found; every top candidate below passed manual spec-audit inspection against the original `erdosproblems.com` statement.

---

## 2. Top 3 Full-Solve Open Main Targets (Spec-Audited)

### Target 1: `Erdos617.erdos_617` (`617.lean`, Finite Disproof Candidate at `r = 5`)
- **Statement (`617.lean`):** For `r ≥ 3`, every `r`-edge coloring of $K_{r^2+1}$ contains an $(r+1)$-vertex subset $S$ missing at least one color on its induced $K_{r+1}$.
- **Spec Audit:** **PASS (genuine OPEN problem).** $r = 3, 4$ were proved by Erdős–Gyárfás (1999); $r = 5$ ($K_{26}$, 325 edges) is the minimal open case. A single explicit 5-edge coloring of $K_{26}$ where every 6-subset hits all 5 colors would be a complete, 100% finite Lean 4 disproof of `erdos_617`.
- **Bounded Probe (`erdos_full_solve_scout.py`):** Over 60 random $\mathbb{Z}_{26}$-Cayley 5-colorings sampling 2,000 6-subsets per trial, the best found coloring still had `221 / 2000` missing-color $K_6$ subgraphs (`counterexample_found: False`). Full resolution requires multi-start SAT (Kissat/CaDiCaL) or large-scale simulated annealing / Tabu search on 325 edge variables.

### Target 2: `Erdos273.erdos_273` (`273.lean`, Constructive Covering System Witness)
- **Statement (`273.lean`):** Does there exist a `StrictCoveringSystem ℤ` whose moduli are all of the form $p - 1$ for primes $p \ge 5$?
- **Spec Audit:** **PASS (genuine OPEN problem).** Note that `erdos_273.variants.three` ($p \ge 3$, allowing modulus $2$) is solved, while excluding modulus $2$ leaves the problem open.
- **Bounded Probe (`erdos_full_solve_scout.py`):** Reciprocal-sum capacity $\sum_{p \ge 5,\, (p-1)\mid L} \frac{1}{p-1}$ passes the threshold $1$ between $L = 27{,}720$ (`34` moduli, `0.9626`) and $L = 360{,}360$ (`64` moduli, `1.0237`), reaching `1.1057` at $L = 720{,}720$ (`79` moduli). Constructing an actual covering requires solving a large exact-cover / CP-SAT instance modulo $L \ge 360{,}360$.

### Target 3: `Erdos850.erdos_850` (`850.lean`) & `Erdos931.erdos_931.variants.exists_prime` (`931.lean`)
- **Statements:**
  - `Erdos850.erdos_850`: Does there exist $x \neq y$ in $\mathbb{N}$ such that $\operatorname{primeFactors}(x+i) = \operatorname{primeFactors}(y+i)$ for $i = 0, 1, 2$?
  - `Erdos931.erdos_931.variants.exists_prime`: If $\prod_{i=1}^{k_1}(n_1+i)$ and $\prod_{j=1}^{k_2}(n_2+j)$ ($3 \le k_2 \le k_1$, $n_1 + k_1 \le n_2$) have the same prime factors, must a prime lie in $[n_1, n_2]$?
- **Spec Audit:** **PASS.** In `850.lean`, `(0, 1)` fails at `x + 1 = 1` vs `y + 1 = 2`; any witness requires a triple of Erdős–Woods / ABC-quality radical coincidences.
- **Bounded Probe (`erdos_full_solve_scout.py`):** Exhaustive prime-gap scan up to $N = 300{,}000$ for `Erdos931.variants.exists_prime` ($k_2 \in \{3, 4\}$, $k_2 \le k_1 \le 8$) found `0` prime-gap counterexamples (`[]`).

---

## 3. Conclusion for Workstream 3
- Within the current local budget, none of the genuinely open `erdos_XXX` main propositions admitted a quick small-scale witness or counterexample, and we explicitly refrain from fabricating partial or vacuous claims.
- Next dedicated computational campaign (outside single-session CPU bounds): Kissat/CP-SAT runs targeting `Erdos617.erdos_617` ($K_{26}$ 5-coloring) and `Erdos273.erdos_273` ($L \in \{360{,}360,\, 720{,}720,\, 1{,}441{,}440\}$).
