# Publication & Platform Compatibility Guide (`effective-pade-baker-lean4`)

## 1. Catalog & Platform Compatibility Audit (`lefttosolve` / `unsolved-science`)

An explicit audit of the local problem catalogs shows that none of the open entries below is closed in full generality by infinite-family or fixed-block theorems alone:

| Catalog / File | Entry ID | Catalog Scope | Current Formalization Scope | Submission Verdict |
|---|---|---|---|---|
| `open-math-agents/data/extra2.json` | `oeis-a236211` | General Bennett Conjecture 1.2 for **all** $a > 1, b > 1, c > 0$ outside the finite exception list | Unconditional uniqueness/classification on coprime (`t^k+1, t^k`), symmetric $\gcd(a,b)>1$ (`B1`/`B2`), and asymmetric-valuation (`A1`/`A2`) infinite families ($a, b > 3600$, unbounded $c \ge 1$ in `B1`/`A1`) | **Do NOT submit as Closed** (partial infinite families; general Bennett Conjecture 1.2 remains OPEN) |
| `open-math-agents/data/catalog.json` | `Erdos686.erdos_686`, `variants.four`, `variants.twenty_five` | Existence / classification across **all** $k \ge 2$ | Unconditional Runge exclusions for fixed block lengths $k \in \{4, 6, 8\}$ ($N = 4$) and $k \in \{2, 4, 6, 8\}$ ($N = 25$), plus >9.1M CRT linear-system checks (`witnesses = []`) | **Do NOT submit as Closed** |
| `open-math-agents/data/catalog.json` | `Erdos388.erdos_388`, `variants.classification`, `variants.general` | Equal disjoint consecutive products across **all** $k_1, k_2 > 3$ | Unconditional exclusion for equal lengths $k_1 = k_2 \ge 1$, $(k_1, k_2) = (6, 4)$, and $(k_1, k_2) = (8, 4)$ | **Do NOT submit as Closed** |
| `unsolved-science/web/data/shards/formal-sciences.json` | `MATH-10398` ("Pillai's conjecture") | General $A x^m - B y^n = C$ with varying bases & exponents (already audited via `spec_audit` `davegoldblatt-pillai-degenerate-families.json`) | Fixed-family Pillai/Bennett uniqueness ($a^x - b^y = c$); `oeis-a236211` and Erdős #686/#388 are absent from `unsolved-science` | **Do NOT submit as a `solution`** |

### Recommendation
Publish `effective-pade-baker-lean4` directly as a **standalone GitHub repository + Zenodo DOI software archive** framing its verified contributions accurately:
1. A pure-algebraic 2-variable effective $(n, n)$-Padé irrationality & Thue–Baker lower-bound library in Lean 4.33.1 (`EffectivePadeBaker2Var.lean`, zero complex analysis / `MeasureTheory`).
2. Unconditional Lean 4 resolution (`0 sorry`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]` only; 9 modules, 10,986 lines, 1,391 declarations) of infinite coprime (general composite bases inside the open Miyazaki–Pink 2025 Conjecture 1.2 regime), symmetric $\gcd(a,b) > 1$, strictly asymmetric-valuation ($v_p(a) \neq v_p(b)$), multi-prime linearly independent valuation ($v_p(a)v_q(b) \neq v_p(b)v_q(a)$), reverse-slope ($a^{v_p(b)} \le b^{v_p(a)}$), and cone-interior cofactor-$b$/cofactor-$a$ LTE Bennett–Pillai families beyond bounded sweeps ($a, b > 3600$), plus complete $c \ge 1$ Lean 4 classifications of all 6 exact 2-solution pairs in $[2,300]^2$ and exact zero-float verification of 15,670 / 15,670 cone pairs (`cone_unclassified = 0`).
3. Unconditional fixed-block Runge exclusions for Erdős #686 ($k \in \{2, 4, 6, 8\}$) and Erdős #388 (`(6,4)` & `(8,4)`), unconditional Lean 4 structural barriers for Erdős #273 ($p \ge 71$ required) and #617 ($K_5, K_9, \mathbb{Z}_{10}$-circulant impossibility), plus clearly separated computational barrier logs (`ERDOS_DEEP_ATTACK_LOG.md`).

---

## 2. Step-by-Step GitHub + Zenodo DOI Release Runbook

Run the commands below from inside the `effective-pade-baker-lean4` repository root:

### Step 1: Initialize Git & Verify Clean Repository State
```bash
cd effective-pade-baker-lean4
git init -b main
git status
```
Confirm `.gitignore` excludes `.lake/`, `*.olean`, `*.ilean`, `*.c`, `*.o`, `__pycache__/`, `_audit_tmp.lean`, and `*.log` before staging:
```bash
git add .
git status
git commit -m "feat: pure-algebraic Lean 4 Padé-Baker engine, non-coprime/asymmetric Bennett-Pillai families, and Erdős Runge exclusions"
```

### Step 2: Create Public GitHub Repository & Push (`gh` CLI)
```bash
gh auth status
gh repo create sntntHb/effective-pade-baker-lean4 --public --source=. --remote=origin --push \
  --description "Pure-algebraic 2-variable Padé-Baker lower bounds and non-coprime / asymmetric-valuation Bennett-Pillai infinite families in Lean 4"
```
Wait for GitHub Actions workflow `.github/workflows/lean_action_ci.yml` (`Verify Lean 4 Proofs & Audit`) to finish green on `main`:
```bash
gh run watch
```

### Step 3: Link Zenodo & Mint Concept/Version DOI
1. Open [Zenodo GitHub Settings](https://zenodo.org/account/settings/github/) and toggle **ON** for `sntntHb/effective-pade-baker-lean4`. (Zenodo reads `.zenodo.json` automatically on release.)
2. Create GitHub Release `v1.0.0`:
```bash
gh release create v1.0.0 \
  --title "v1.0.0 — Pure-Algebraic Effective Padé–Baker & Non-Coprime Bennett–Pillai Families (Lean 4.33.1)" \
  --notes "9 Lean 4 modules (10,986 lines, 1,391 declarations, 0 sorry, 0 warnings, standard axioms [propext, Classical.choice, Quot.sound] only). While at most 2 solutions is proved (Bennett 2001; Scott-Styer 2015), Pillai's conjecture, general Bennett Conjecture 1.2 (at most 1 solution, even as of Miyazaki-Pink 2025 arXiv:2403.20037), and general Erdős #686/#388/#617/#273 remain open in full generality."
```
3. Copy the minted version DOI (and concept DOI) from Zenodo (`10.5281/zenodo.XXXXXXX`), then update:
   - `CITATION.cff` (uncomment `# doi: 10.5281/zenodo.XXXXXXX`)
   - `README.md` (replace the `DOI-pending_(Zenodo)-lightgrey` badge with the Zenodo SVG badge)
   Commit and push to `main`:
```bash
git add CITATION.cff README.md
git commit -m "docs: record Zenodo DOI in CITATION.cff and README badge"
git push
```
