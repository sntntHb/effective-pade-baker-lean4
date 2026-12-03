# X (Twitter) Announcement Drafts

All drafts follow strict factual accuracy:
- Never claim general Pillai's conjecture or general Bennett Conjecture 1.2 is solved (both remain OPEN).
- Report exact verified artifact metrics: 9 modules, 10,986 lines, 1,391 declarations, `0 sorry`, `0 warnings`, standard Lean 4.33.1 axioms `[propext, Classical.choice, Quot.sound]` only, zero complex analysis / `MeasureTheory` / `native_decide`.
- Reflect Miyazaki–Pink (2025, `arXiv:2403.20037`): $\le 2$ solutions is proved (Bennett 2001 / Scott–Styer 2015), whereas Conjecture 1.2 ($\le 1$ solution, 11 known exceptional triples) remains OPEN in full generality for both $\gcd(a,b)=1$ and $\gcd(a,b)>1$; general Erdős #686/#388/#617/#273 also remain OPEN.

---

## Pattern 1: Single Post (Japanese)

Lean 4 で純代数的 2変数 $(n,n)$-Padé 近似による実効下界ライブラリと、Bennett–Pillai 型指数方程式 $a^x - b^y = c$ の未解決領域（一般合成数互いに素族、対称 $\gcd>1$、非対称付値 $v_p(a)\neq v_p(b)$、2素数一次独立付値、逆勾配、比例・正勾配円錐内部の補因子 LTE 衝突）の無限族一意性・全解分類を形式証明し公開しました（[GitHub Repo URL] / DOI: [Zenodo DOI]）。

- 9 モジュール計 10,986 行 / 1,391 宣言
- `0 sorry`・`0 warnings`・標準 3 公理のみ（複素解析・`MeasureTheory`・`native_decide` 不使用）
- 無条件普遍勾配ロック＋2進/奇素数LTE＋有限-$d$切断により、`[2,300]^2` 残余円錐 15,670 組の完全整数分類（未分類 0 組、厳密 2 解 6 組の $\forall c \ge 1$ 完全分類を Lean 4 証明）＋ Erdős #686/#388 Runge 排除・#273/#617 構造障壁定理を収録

※2 解以下は証明済み（Bennett 2001 / Scott–Styer 2015）ですが、ピライ予想、高々 1 解の一般ベネット予想 1.2（Miyazaki–Pink 2025 時点でも $\gcd(a,b)=1, >1$ ともに一般には未解決）、および一般の Erdős #686/#388/#617/#273 全体は引き続き OPEN です。

---

## Pattern 1: Single Post (English)

Released a pure-algebraic Lean 4.33.1 formalization of effective 2-variable $(n,n)$-Padé bounds and unconditional uniqueness/classification on infinite Bennett–Pillai families ($a^x - b^y = c$) covering general composite coprime bases, symmetric $\gcd(a,b)>1$, asymmetric $v_p(a)\neq v_p(b)$, linearly independent 2-prime valuations, reverse-slope pairs, and full cone-interior universal LTE / finite-$d$ locks: [GitHub Repo URL] (DOI: [Zenodo DOI]).

- 9 modules, 10,986 lines, 1,391 declarations
- `0 sorry`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]` only (no complex analysis, no `MeasureTheory`, no `native_decide`)
- Includes `BennettPillaiConeComplete.lean` (1,875 lines; classifying all 6 exact 2-solution pairs for all $c \ge 1$ & residual strata, paired with 15,670 / 15,670 zero-float cone classification, `0` unclassified), Runge exclusions for Erdős #686 ($k \in \{2,4,6,8\}$) & #388 (`(6,4)`/`(8,4)`), and structural barriers for Erdős #273 & #617

Note: While $\le 2$ solutions is proved (Bennett 2001; Scott–Styer 2015), Pillai's conjecture, general Bennett Conjecture 1.2 ($\le 1$ solution, even as of Miyazaki–Pink 2025 `arXiv:2403.20037`), and general Erdős #686/#388/#617/#273 remain OPEN.

---

## Pattern 2: Technical Thread (Japanese, 4 Posts)

### 1/4
Lean 4 で純代数的 $(n,n)$-Padé 下界エンジンと、Bennett–Pillai 型指数方程式 $a^x - b^y = c$ の未解決領域（互いに素な一般合成数族・各種 $\gcd(a,b)>1$ 無限族・比例正勾配円錐の普遍 LTE ロック＆2 解全組分類）を形式化し、CI・Zenodo DOI 対応パッケージとして公開しました（9 モジュール 10,986 行 / 1,391 宣言 / `0 sorry` / 標準 3 公理のみ）。
Repo: [GitHub Repo URL] | DOI: [Zenodo DOI]

### 2/4
Miyazaki–Pink (2025, `arXiv:2403.20037`) 時点でも高々 1 解の Bennett 予想 1.2 は特定固定底（$a \in \{2, 13\}$ やフェルマー素数等）と有界探索を除き $\gcd(a,b)=1$・$>1$ ともに一般には未解決です。
今回、`BennettPillaiAsymmetricGcd.lean`（1,835 行）・`BennettPillaiMultiPrimeGcd.lean`（538 行）・`BennettPillaiConeFactorLock.lean`（1,087 行）に加え、新モジュール `BennettPillaiConeComplete.lean`（1,875 行）で補助仮定不要の普遍厳密勾配ロック・補因子 $a$ 素因子存在・2進/奇素数 LTE 上界・普遍有限 $d$ 切断を形式化し、厳密整数分類（15,670/15,670 組・未分類 0 組）と全厳密 2 解 6 組の $\forall c \ge 1$ 完全分類を完遂しました。

### 3/4
Mathlib には複素解析・補間行列式を要する一般 Baker/Matveev の対数線形形式定理がまだ未実装です。
そこで `EffectivePadeBaker2Var.lean`（2,225 行）では $(1-z)^{r/k}$ の明示的 $(n,n)$-Padé 近似式、1 次元平均値の定理の剰余評価、代数的 Wronskian 非零性、初等分母払いのみで実効指数下界を構築し、互いに素な一般合成数族 `BennettPillaiInfiniteFamily.lean`（826 行）や対称 $\gcd>1$ 族 `BennettPillaiNonCoprimeFamily.lean`（1,426 行）ともに対数線形形式ゼロで完結させました。

### 4/4
学術的位置づけと併設結果：
- 今回の証明は特定の無限パラメータ族・円錐内完全分類対象に対する無条件定理であり、一般のピライ予想やベネット予想 1.2 全体、および一般の Erdős #686/#388/#617/#273 自体は引き続き未解決（OPEN）です。
- 併設の `ErdosConsecutiveProductsRunge.lean`（738 行）では Erdős #686（$k \in \{2,4,6,8\}$ の平方比）および #388（等長・$(6,4)$・$(8,4)$）の不可能性を、さらに `ErdosStructuralBarriers.lean`（436 行）では Erdős #273（$p \ge 71$ 必須障壁）と #617（$\mathbb{Z}_{10}$ 循環 3 彩色不可能性等）の構造定理を形式化しています。

---

## Pattern 2: Technical Thread (English, 4 Posts)

### 1/4
Published a standalone Lean 4.33.1 formalization of effective 2-variable $(n,n)$-Padé lower bounds and unconditional uniqueness/classification on infinite coprime, non-coprime ($\gcd(a,b)>1$), and cone-interior Bennett–Pillai families ($a^x - b^y = c$), verified with CI and `Lean.collectAxioms` (9 modules, 10,986 lines, 1,391 declarations, `0 sorry`, `0 warnings`, standard 3 axioms only).
Repo: [GitHub Repo URL] | DOI: [Zenodo DOI]

### 2/4
Even after Miyazaki–Pink (2025, `arXiv:2403.20037`), Bennett Conjecture 1.2 ($\le 1$ solution) remains open in general for both $\gcd(a,b)=1$ and $\gcd(a,b)>1$ outside fixed special bases and bounded sweeps.
Completing our multi-prime valuation geometry (`BennettPillaiMultiPrimeGcd.lean`, 538 lines) and cone cofactor-$b$ LTE locks (`BennettPillaiConeFactorLock.lean`, 1,087 lines), `BennettPillaiConeComplete.lean` (1,875 lines) removes all auxiliary slope hypotheses via universal strict slope locks, cofactor-$a$ primes, 2-adic/odd-prime LTE upper bounds, and a universal finite-$d$ cutoff—classifying all 6 exact 2-solution pairs for all $c \ge 1$ alongside 15,670/15,670 zero-float cone classification (`0` unclassified).

### 3/4
Because Mathlib does not yet formalize Baker/Matveev linear forms in logarithms, `EffectivePadeBaker2Var.lean` (2,225 lines) builds a self-contained algebraic engine for $(1-z)^{r/k}$ using explicit $(n,n)$-Padé polynomials, 1D Mean Value Theorem remainder bounds, algebraic Wronskian non-vanishing, and elementary denominator clearing—resolving general composite coprime (`BennettPillaiInfiniteFamily.lean`, 826 lines) and symmetric non-coprime (`BennettPillaiNonCoprimeFamily.lean`, 1,426 lines) families with zero linear forms in logarithms.

### 4/4
Scope & companion results:
- These theorems prove unconditional uniqueness on infinite families and cone-interior strata, while Pillai's conjecture, general Bennett Conjecture 1.2, and general Erdős #686/#388/#617/#273 remain OPEN.
- `ErdosConsecutiveProductsRunge.lean` (738 lines) formalizes fixed-block Runge exclusions for Erdős #686 ($k \in \{2,4,6,8\}$) and Erdős #388 (`(6,4)` & `(8,4)`), and `ErdosStructuralBarriers.lean` (436 lines) formalizes unconditional barriers for Erdős #273 ($p \ge 71$ required) and Erdős #617 ($\mathbb{Z}_{10}$-circulant impossibility).
