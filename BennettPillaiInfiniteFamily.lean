import EffectivePadeBaker2Var

/-!
# Unconditional Resolution of an Infinite 2-Parameter Family of Bennett's Pillai Conjecture (`oeis-a236211`)

Using `EffectivePadeBaker2Var`, we prove unconditionally (0 `sorry`, standard 3 Lean axioms only)
that for **every** `k ≥ 3`, **every** `t ≥ 7`, and **every** `1 ≤ c ≤ t^(2*k) + t^k`, the exponential
Diophantine equation

$$(t^k + 1)^x - (t^k)^y = c$$

has solutions in positive integers `x, y ≥ 1` **if and only if** `(c, x, y) = (1, 1, 1)` or
`(c, x, y) = (2 * t^k + 1, 2, 2)`. In particular, for every such `(k, t, c)`, there is
**at most one** positive integer solution `(x, y)`.

In the literature, Bennett (2001, *Canad. J. Math.* 53) proved that `a^x - b^y = c` has at most two
positive solutions (extended to signed/generalized settings by Scott & Styer 2015, *J. Number Theory*
149) and formulated Conjecture 1.2: at most one solution outside 11 known exceptional triples.
Even as of Miyazaki & Pink (2025, *Math. Proc. Cambridge Philos. Soc.* 179(3), 737–784,
`arXiv:2403.20037`), Conjecture 1.2 remains open in full generality for both coprime (`gcd(a, b) = 1`)
and non-coprime (`gcd(a, b) > 1`) domains outside specific fixed bases (e.g., `a ∈ {2, 13}` and
Fermat primes) and bounded computational sweeps. Thus, while related Pillai-type uniqueness theorems
(e.g., Scott & Styer 2013, *J. Théor. Nombres Bordeaux* 25; Scott & Styer 2016, *Publ. Math.
Debrecen* 88) rely on Baker/Matveev linear forms in logarithms, this module unconditionally resolves
complete solution classification and uniqueness on an infinite 2-parameter **general composite-base
coprime** family inside that open domain using **purely algebraic `(n, n)`-Padé hypergeometric gaps**
(`EffectivePadeBaker2Var`), with zero linear forms in logarithms.

## Proof Architecture
1. **Uniform Effective Padé Exponent Gap (`uniform_mu_le_k_sub_eighth`):**
   With `γ = k^2` (`padeDenom_le_pow_two`), `m = t^k`, `M = m + 1`, we prove algebraically that
   `μ_eff(k, t) ≤ k - 1/8` uniformly for all `k ≥ 3, t ≥ 7`.
2. **Large-Exponent Elimination (`no_solution_of_x_gt_pow`):**
   Any hypothetical solution with `x > t^k` satisfies `y > x` (`Y = t^y ≥ t^(t^k + 1)`).
   Reducing `x mod k` (`exp_diff_mod_k_reduction`) and applying `effective_irrationality_rpow`
   gives `Y^(1/8) ≤ 4 * E * c ≤ t^(5*k)`, forcing `t^k < 40 * k`, which contradicts `40 * k < 7^k ≤ t^k`.
3. **Small-Exponent Classification (`small_x_classification`):**
   Applying the elementary binomial sandwich `m^x + x * m^(x - 1) ≤ (m + 1)^x < 3 * m^x ≤ m^(x + 1)`
   for `3 ≤ x ≤ m` eliminates all `3 ≤ x ≤ m`, leaving only `(1, 1, 1)` and `(2 * t^k + 1, 2, 2)`.
-/

namespace BennettPillaiInfiniteFamily

open EffectivePadeBaker2Var

/-! ## Step 1: Uniform Effective Padé Exponent Gap `μ ≤ k - 1/8` for `k ≥ 3, t ≥ 7` -/

private lemma nat_add_one_le_two_pow : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ']
      omega

private lemma uniform_poly_dom_large_k :
    ∀ k : ℕ, 4 ≤ k → (8 * k ^ 2) ^ 8 * k ^ (16 * k - 18) ≤ 4 ^ (8 * k - 9) * 7 ^ (k * (8 * k - 17)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hk1_le : k + 1 ≤ 2 * k := by omega
      have hk1_2pow : k + 1 ≤ 2 ^ k := nat_add_one_le_two_pow k (by omega)
      have h1 : (8 * (k + 1) ^ 2) ^ 8 ≤ 4 ^ 8 * (8 * k ^ 2) ^ 8 := by
        have hbase : 8 * (k + 1) ^ 2 ≤ 4 * (8 * k ^ 2) := by nlinarith
        calc
          (8 * (k + 1) ^ 2) ^ 8 ≤ (4 * (8 * k ^ 2)) ^ 8 := Nat.pow_le_pow_left hbase 8
          _ = 4 ^ 8 * (8 * k ^ 2) ^ 8 := mul_pow _ _ _
      have h2 : (k + 1) ^ (16 * (k + 1) - 18) ≤ 7 ^ (16 * k - 9) * k ^ (16 * k - 18) := by
        have hexp : 16 * (k + 1) - 18 = (16 * k - 18) + 16 := by omega
        have hstep1 : (k + 1) ^ (16 * k - 18) ≤ (2 * k) ^ (16 * k - 18) :=
          Nat.pow_le_pow_left hk1_le _
        have hstep2 : (k + 1) ^ 16 ≤ (2 ^ k) ^ 16 := Nat.pow_le_pow_left hk1_2pow 16
        have h2eq : 2 ^ (16 * k - 18) * (2 ^ k) ^ 16 = 4 ^ (16 * k - 9) := by
          rw [← pow_mul, ← pow_add]
          have he : 16 * k - 18 + k * 16 = 2 * (16 * k - 9) := by omega
          rw [he, pow_mul 2 2 (16 * k - 9)]
          norm_num
        have h4le7 : 4 ^ (16 * k - 9) ≤ 7 ^ (16 * k - 9) := Nat.pow_le_pow_left (by norm_num) _
        calc
          (k + 1) ^ (16 * (k + 1) - 18)
              = (k + 1) ^ (16 * k - 18) * (k + 1) ^ 16 := by rw [hexp, pow_add]
          _ ≤ (2 * k) ^ (16 * k - 18) * (2 ^ k) ^ 16 := Nat.mul_le_mul hstep1 hstep2
          _ = (2 ^ (16 * k - 18) * (2 ^ k) ^ 16) * k ^ (16 * k - 18) := by
              rw [mul_pow]; ring
          _ = 4 ^ (16 * k - 9) * k ^ (16 * k - 18) := by rw [h2eq]
          _ ≤ 7 ^ (16 * k - 9) * k ^ (16 * k - 18) := Nat.mul_le_mul_right _ h4le7
      have hexp4 : 8 * (k + 1) - 9 = 8 + (8 * k - 9) := by omega
      have hexp7 : (k + 1) * (8 * (k + 1) - 17) = (16 * k - 9) + k * (8 * k - 17) := by
        zify [show 17 ≤ 8 * k by omega, show 17 ≤ 8 * (k + 1) by omega,
          show 9 ≤ 16 * k by omega]
        ring
      calc
        (8 * (k + 1) ^ 2) ^ 8 * (k + 1) ^ (16 * (k + 1) - 18)
            ≤ (4 ^ 8 * (8 * k ^ 2) ^ 8) * (7 ^ (16 * k - 9) * k ^ (16 * k - 18)) :=
              Nat.mul_le_mul h1 h2
        _ = (4 ^ 8 * 7 ^ (16 * k - 9)) * ((8 * k ^ 2) ^ 8 * k ^ (16 * k - 18)) := by ring
        _ ≤ (4 ^ 8 * 7 ^ (16 * k - 9)) * (4 ^ (8 * k - 9) * 7 ^ (k * (8 * k - 17))) :=
              Nat.mul_le_mul_left _ ih
        _ = (4 ^ 8 * 4 ^ (8 * k - 9)) * (7 ^ (16 * k - 9) * 7 ^ (k * (8 * k - 17))) := by ring
        _ = 4 ^ (8 * (k + 1) - 9) * 7 ^ ((k + 1) * (8 * (k + 1) - 17)) := by
              rw [← pow_add, ← pow_add, hexp4, hexp7]

private lemma forty_mul_lt_seven_pow : ∀ k : ℕ, 3 ≤ k → 40 * k < 7 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ']
      omega

private lemma sixty_four_sq_le_seven_pow_two : ∀ k : ℕ, 3 ≤ k → 64 * k ^ 2 ≤ 7 ^ (2 * k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hexp, pow_add]
      calc
        64 * (k + 1) ^ 2 ≤ 64 * (2 * k ^ 2) := Nat.mul_le_mul_left 64 hsq
        _ = (64 * k ^ 2) * 2 := by ring
        _ ≤ 7 ^ (2 * k) * 7 ^ 2 := Nat.mul_le_mul ih (by norm_num)

private lemma uniform_int_margin {k t : ℕ} (hk : 3 ≤ k) (ht : 7 ≤ t) :
    let m : ℕ := t ^ k
    (4 * k ^ 2 * (m + 1)) ^ 8 * k ^ (2 * (8 * k - 9)) ≤ (4 * m) ^ (8 * k - 9) ∧
      k ^ 2 < 4 * m := by
  intro m
  have hm_ge_7k : 7 ^ k ≤ m := Nat.pow_le_pow_left ht k
  have hm_ge_343 : 343 ≤ m := le_trans (by norm_num : 343 ≤ 7 ^ 3) (le_trans (Nat.pow_le_pow_right (by norm_num) hk) hm_ge_7k)
  have hm_pos : 0 < m := by omega
  have hF_nat : k ^ 2 < 4 * m := by
    have hk2_lt_7k : ∀ j : ℕ, 3 ≤ j → j ^ 2 < 7 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j hj ihj =>
          calc
            (j + 1) ^ 2 ≤ 2 * j ^ 2 := by nlinarith
            _ < 7 * j ^ 2 := by nlinarith [show 1 ≤ j ^ 2 by nlinarith]
            _ < 7 * 7 ^ j := Nat.mul_lt_mul_of_pos_left ihj (by norm_num)
            _ = 7 ^ (j + 1) := (pow_succ' 7 j).symm
    have hlt := lt_of_lt_of_le (hk2_lt_7k k hk) hm_ge_7k
    omega
  refine ⟨?_, hF_nat⟩
  by_cases hk3 : k = 3
  · subst hk3
    have hexp : 2 * (8 * 3 - 9) = 30 := by norm_num
    have h15 : 8 * 3 - 9 = 15 := by norm_num
    rw [hexp, h15]
    have hbase : 343 * (m + 1) ≤ 344 * m := by omega
    have hm7 : 343 ^ 7 ≤ m ^ 7 := Nat.pow_le_pow_left hm_ge_343 7
    have hconst : (36 * 344) ^ 8 * 3 ^ 30 ≤ (4 * 343) ^ 15 := by norm_num
    have hmul_pos : 0 < 343 ^ 15 := by norm_num
    refine Nat.le_of_mul_le_mul_left ?_ hmul_pos
    calc
      343 ^ 15 * ((4 * 3 ^ 2 * (m + 1)) ^ 8 * 3 ^ 30)
          = 343 ^ 7 * (36 * (343 * (m + 1))) ^ 8 * 3 ^ 30 := by ring
      _ ≤ m ^ 7 * (36 * (344 * m)) ^ 8 * 3 ^ 30 := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul hm7 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hbase) 8))
      _ = m ^ 15 * ((36 * 344) ^ 8 * 3 ^ 30) := by ring
      _ ≤ m ^ 15 * (4 * 343) ^ 15 := Nat.mul_le_mul_left _ hconst
      _ = 343 ^ 15 * (4 * m) ^ 15 := by ring
  · have hk4 : 4 ≤ k := by omega
    have hm1_le : m + 1 ≤ 2 * m := by omega
    have hpoly := uniform_poly_dom_large_k k hk4
    have hm_pow : 7 ^ (k * (8 * k - 17)) ≤ m ^ (8 * k - 17) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hm_ge_7k (8 * k - 17)
    have hcomb1 : 4 * k ^ 2 * (m + 1) ≤ 8 * k ^ 2 * m := by
      calc
        4 * k ^ 2 * (m + 1) ≤ 4 * k ^ 2 * (2 * m) := Nat.mul_le_mul_left _ hm1_le
        _ = 8 * k ^ 2 * m := by ring
    have hexp1 : 2 * (8 * k - 9) = 16 * k - 18 := by omega
    have hexp2 : 8 + (8 * k - 17) = 8 * k - 9 := by omega
    rw [hexp1]
    calc
      (4 * k ^ 2 * (m + 1)) ^ 8 * k ^ (16 * k - 18)
          ≤ (8 * k ^ 2 * m) ^ 8 * k ^ (16 * k - 18) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcomb1 8)
      _ = m ^ 8 * ((8 * k ^ 2) ^ 8 * k ^ (16 * k - 18)) := by rw [mul_pow]; ring
      _ ≤ m ^ 8 * (4 ^ (8 * k - 9) * 7 ^ (k * (8 * k - 17))) := Nat.mul_le_mul_left _ hpoly
      _ ≤ m ^ 8 * (4 ^ (8 * k - 9) * m ^ (8 * k - 17)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm_pow)
      _ = 4 ^ (8 * k - 9) * (m ^ 8 * m ^ (8 * k - 17)) := by ring
      _ = 4 ^ (8 * k - 9) * m ^ (8 * k - 9) := by rw [← pow_add, hexp2]
      _ = (4 * m) ^ (8 * k - 9) := (mul_pow 4 m (8 * k - 9)).symm

/-- Uniform effective Padé irrationality exponent bound `μ_eff ≤ k - 1/8` for all `k ≥ 3, t ≥ 7`. -/
theorem uniform_mu_le_k_sub_eighth {k t : ℕ} (hk : 3 ≤ k) (ht : 7 ≤ t) :
    let m : ℕ := t ^ k
    let M : ℕ := m + 1
    let γ : ℝ := (k : ℝ) ^ 2
    let E : ℝ := 4 * γ * (M : ℝ)
    let F : ℝ := γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ))
    let μ : ℝ := 1 + Real.log E / (-Real.log F)
    F < 1 ∧ μ ≤ (k : ℝ) - 1 / 8 := by
  intro m M γ E F μ
  obtain ⟨hmarg_nat, hF_nat⟩ := uniform_int_margin hk ht
  have hm_pos : 0 < m := pow_pos (by omega) k
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hMR : (0 : ℝ) < M := by positivity
  have hkR : (0 : ℝ) < k := by positivity
  have hδ : ((M - m : ℕ) : ℝ) = 1 := by
    have : M - m = 1 := by dsimp [M]; omega
    rw [this, Nat.cast_one]
  have hF_eq : F = (k : ℝ) ^ 2 / (4 * (m : ℝ)) := by
    dsimp [F, γ]; rw [hδ]; ring
  have hF_pos : 0 < F := by rw [hF_eq]; positivity
  have hF_lt1 : F < 1 := by
    rw [hF_eq, div_lt_one (by positivity)]
    exact_mod_cast hF_nat
  have hE_pos : 0 < E := by dsimp [E, γ]; positivity
  have hneglogF : 0 < -Real.log F := neg_pos.mpr (Real.log_neg hF_pos hF_lt1)
  have hmargR :
      (4 * (k : ℝ) ^ 2 * ((m : ℝ) + 1)) ^ 8 * ((k : ℝ) ^ 2) ^ (8 * k - 9) ≤
        (4 * (m : ℝ)) ^ (8 * k - 9) := by
    have hR : ((4 * k ^ 2 * (m + 1)) ^ 8 * k ^ (2 * (8 * k - 9)) : ℝ) ≤ ((4 * m) ^ (8 * k - 9) : ℝ) := by
      exact_mod_cast hmarg_nat
    simpa [pow_mul] using hR
  have hpow_le1 : E ^ 8 * F ^ (8 * k - 9) ≤ 1 := by
    have hden_pos : (0 : ℝ) < (4 * (m : ℝ)) ^ (8 * k - 9) := by positivity
    rw [show E = 4 * (k : ℝ) ^ 2 * ((m : ℝ) + 1) by dsimp [E, γ, M]; push_cast; ring]
    rw [hF_eq, div_pow, mul_div_assoc', div_le_one hden_pos]
    exact hmargR
  have hlog : 8 * Real.log E + ((8 * k - 9 : ℕ) : ℝ) * Real.log F ≤ 0 := by
    have h1 := Real.log_le_log (by positivity) hpow_le1
    rw [Real.log_one, Real.log_mul (pow_pos hE_pos 8).ne' (pow_pos hF_pos _).ne',
      Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    exact h1
  have h8k9 : ((8 * k - 9 : ℕ) : ℝ) = 8 * (k : ℝ) - 9 := by
    rw [Nat.cast_sub (by omega : 9 ≤ 8 * k)]
    push_cast
    ring
  rw [h8k9] at hlog
  have hdiv : Real.log E / (-Real.log F) ≤ (k : ℝ) - 9 / 8 := by
    rw [div_le_iff₀ hneglogF]
    linarith
  refine ⟨hF_lt1, ?_⟩
  dsimp [μ]
  linarith

/-! ## Step 2: Large-Exponent Elimination (`x > t^k`) via `EffectivePadeBaker2Var` -/

private lemma one_add_pow_ge_linear (m : ℕ) :
    ∀ x : ℕ, 1 ≤ x → m ^ x + x * m ^ (x - 1) ≤ (m + 1) ^ x
  | 0, hx => by omega
  | 1, _ => by simp
  | x + 1, _ => by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have ih := one_add_pow_ge_linear m x (Nat.pos_of_ne_zero hx0)
        have hm_pow : m ^ (x + 1 - 1) = m * m ^ (x - 1) := by
          have : x + 1 - 1 = (x - 1) + 1 := by omega
          rw [this, pow_succ']
        calc
          m ^ (x + 1) + (x + 1) * m ^ (x + 1 - 1)
              = m * m ^ x + (x + 1) * (m * m ^ (x - 1)) := by rw [pow_succ', hm_pow]
          _ = m * (m ^ x + x * m ^ (x - 1)) + m * m ^ (x - 1) := by ring
          _ ≤ m * (m + 1) ^ x + (m + 1) ^ x := by
              refine Nat.add_le_add (Nat.mul_le_mul_left m ih) ?_
              have hle : m * m ^ (x - 1) = m ^ x := by rw [← pow_succ']; congr 1; omega
              rw [hle]
              exact Nat.pow_le_pow_left (Nat.le_succ m) x
          _ = (m + 1) ^ (x + 1) := by rw [pow_succ']; ring

private lemma sub_self_eq_geom_sum_ge_nat {a b k : ℕ} (hk : 1 ≤ k) (hab : b < a) :
    k * b ^ (k - 1) ≤ a ^ k - b ^ k := by
  have hba1 : b + 1 ≤ a := hab
  have hpow : (b + 1) ^ k ≤ a ^ k := Nat.pow_le_pow_left hba1 k
  have hlin : b ^ k + k * b ^ (k - 1) ≤ (b + 1) ^ k := one_add_pow_ge_linear b k hk
  omega

/-- Any solution with `x > t^k` is impossible by uniform Padé irrationality and `40 * k < 7^k`. -/
theorem no_solution_of_x_gt_pow {k t x y c : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hc1 : 1 ≤ c) (hc_hi : c ≤ t ^ (2 * k) + t ^ k)
    (heq : (t ^ k + 1) ^ x = (t ^ k) ^ y + c) (hx_gt : t ^ k < x) :
    False := by
  set m : ℕ := t ^ k
  set M : ℕ := m + 1
  have hm_ge_7k : 7 ^ k ≤ m := Nat.pow_le_pow_left ht k
  have hm_ge_343 : 343 ≤ m :=
    le_trans (by norm_num : 343 ≤ 7 ^ 3) (le_trans (Nat.pow_le_pow_right (by norm_num) hk) hm_ge_7k)
  have hm_pos : 0 < m := by omega
  have hM_pos : 0 < M := by omega
  have hx_ge : m + 1 ≤ x := hx_gt
  have hc_le_2m2 : c ≤ 2 * m ^ 2 := by
    have hm2 : t ^ (2 * k) = m ^ 2 := by dsimp [m]; rw [two_mul, pow_add, sq]
    nlinarith
  have hy_gt_x : x < y := by
    have hlin : m ^ x + x * m ^ (x - 1) ≤ M ^ x := one_add_pow_ge_linear m x (by omega)
    have hmx_lt : c < x * m ^ (x - 1) := by
      have hm2_le : m ^ 2 ≤ m ^ (x - 1) := Nat.pow_le_pow_right hm_pos (by omega : 2 ≤ x - 1)
      have hx3 : 3 ≤ x := by omega
      nlinarith
    have hm_lt : m ^ x < m ^ y := by omega
    by_contra hy_le
    have hyx : y ≤ x := not_lt.mp hy_le
    have := Nat.pow_le_pow_right hm_pos hyx
    omega
  have hy_ge : m + 1 ≤ y := by omega
  have heq_t : 1 * M ^ x = 1 * t ^ (k * y) + c := by
    calc
      1 * M ^ x = (t ^ k + 1) ^ x := by simp [M, m]
      _ = (t ^ k) ^ y + c := heq
      _ = 1 * t ^ (k * y) + c := by rw [← pow_mul, one_mul]
  have hred := exp_diff_mod_k_reduction (a := 1) (b := 1) (p := M) (q := t) (c := c)
    (k := k) (u := x) (v := k * y) (by omega) heq_t
  have hky_mod : (k * y) % k = 0 := Nat.mul_mod_right k y
  have hky_div : (k * y) / k = y := Nat.mul_div_cancel_left y (by omega)
  set r : ℕ := x % k
  set X : ℕ := M ^ (x / k)
  set Y : ℕ := t ^ y
  have hred_eq : M ^ r * X ^ k = Y ^ k + c := by
    simpa [r, X, Y, hky_mod, hky_div] using hred.1
  have hrk : r < k := hred.2.1
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero, one_mul] at hred_eq
    have hXY : Y < X := by
      by_contra hle
      have : X ^ k ≤ Y ^ k := Nat.pow_le_pow_left (not_lt.mp hle) k
      omega
    have hdiff := sub_self_eq_geom_sum_ge_nat (a := X) (b := Y) (k := k) (by omega) hXY
    have hc_ge : k * Y ^ (k - 1) ≤ c := by omega
    have hy_2k : 2 * k ≤ y := by
      have h40 := forty_mul_lt_seven_pow k hk
      omega
    have hm2_le_Y : m ^ 2 ≤ Y := by
      have : t ^ (2 * k) ≤ t ^ y := Nat.pow_le_pow_right (by omega) hy_2k
      have ht2k : t ^ (2 * k) = m ^ 2 := by dsimp [m]; rw [two_mul, pow_add, sq]
      exact ht2k ▸ this
    have hY2_le : Y ^ 2 ≤ Y ^ (k - 1) :=
      Nat.pow_le_pow_right (pow_pos (by omega) y) (by omega : 2 ≤ k - 1)
    have hbig : 3 * m ^ 4 ≤ c := by
      calc
        3 * m ^ 4 = 3 * (m ^ 2) ^ 2 := by ring
        _ ≤ 3 * Y ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hm2_le_Y 2)
        _ ≤ k * Y ^ (k - 1) := Nat.mul_le_mul hk hY2_le
        _ ≤ c := hc_ge
    nlinarith [show 1 ≤ m ^ 2 by nlinarith]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hY_pos : 1 ≤ Y := Nat.succ_le_of_lt (pow_pos (by omega : 0 < t) y)
    have hX_pos : 1 ≤ X := Nat.succ_le_of_lt (pow_pos hM_pos (x / k))
    have hγ_denom : ∀ n : ℕ, (padeDenom k n : ℝ) ≤ ((k : ℝ) ^ 2) ^ n := fun n => by
      have h := padeDenom_le_pow_two (k := k) (by omega) n
      have hR : (padeDenom k n : ℝ) ≤ ((k ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast h
      have hpow : ((k ^ (2 * n) : ℕ) : ℝ) = ((k : ℝ) ^ 2) ^ n := by
        push_cast; rw [pow_mul]
      exact hpow ▸ hR
    obtain ⟨hF_lt1, hμ_le⟩ := uniform_mu_le_k_sub_eighth hk ht
    set γ : ℝ := (k : ℝ) ^ 2
    set p : ℤ := ((t ^ r * X : ℕ) : ℤ)
    have hirr := effective_irrationality_rpow (k := k) (r := r) (m := m) (M := M) (γ := γ)
      hk hr1 hrk hm_pos (by dsimp [M]; omega) (by dsimp [γ]; positivity) hγ_denom
      hF_lt1 p Y hY_pos
    dsimp only at hirr
    set ν : ℝ := (r : ℝ) / k
    set θ : ℝ := ((m : ℝ) / (M : ℝ)) ^ ν
    set E : ℝ := 4 * γ * (M : ℝ)
    set F : ℝ := γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ))
    set μ : ℝ := 1 + Real.log E / (-Real.log F)
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hYR : (0 : ℝ) < Y := Nat.cast_pos.mpr hY_pos
    have hXR : (0 : ℝ) < X := Nat.cast_pos.mpr hX_pos
    have hkR : (0 : ℝ) < k := by positivity
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt1 : θ < 1 := by
      dsimp [θ]
      refine Real.rpow_lt_one (div_pos hmR hMR).le ((div_lt_one hMR).mpr (by exact_mod_cast (by omega : m < M)))
        (div_pos (by positivity) hkR)
    have hθk : θ ^ k = (m : ℝ) ^ r / (M : ℝ) ^ r := by
      dsimp [θ, ν]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hmR hMR).le]
      have hexp : ((r : ℝ) / (k : ℝ)) * (k : ℝ) = (r : ℝ) := by field_simp [hkR.ne']
      rw [hexp, Real.rpow_natCast, div_pow]
    set qrat : ℝ := (p : ℝ) / (Y : ℝ)
    have hqrat_pos : 0 < qrat := by
      dsimp [qrat, p]
      positivity
    have hmr_eq : (m : ℝ) ^ r = (t : ℝ) ^ (r * k) := by
      dsimp [m]
      push_cast
      rw [← pow_mul, mul_comm k r]
    have hdiff_k : qrat ^ k - θ ^ k = θ ^ k * (c : ℝ) / (Y : ℝ) ^ k := by
      have heqR : (M : ℝ) ^ r * (X : ℝ) ^ k = (Y : ℝ) ^ k + (c : ℝ) := by exact_mod_cast hred_eq
      dsimp [qrat, p]
      push_cast
      rw [div_pow, mul_pow, ← pow_mul, hθk, ← hmr_eq]
      have hsub : (X : ℝ) ^ k / (Y : ℝ) ^ k - 1 / (M : ℝ) ^ r = (c : ℝ) / ((M : ℝ) ^ r * (Y : ℝ) ^ k) := by
        have h1 : (M : ℝ) ^ r * (X : ℝ) ^ k - (Y : ℝ) ^ k = (c : ℝ) := by linarith
        field_simp [hMR.ne', hYR.ne']
        linarith
      calc
        (m : ℝ) ^ r * (X : ℝ) ^ k / (Y : ℝ) ^ k - (m : ℝ) ^ r / (M : ℝ) ^ r
            = (m : ℝ) ^ r * ((X : ℝ) ^ k / (Y : ℝ) ^ k - 1 / (M : ℝ) ^ r) := by ring
        _ = (m : ℝ) ^ r * ((c : ℝ) / ((M : ℝ) ^ r * (Y : ℝ) ^ k)) := by rw [hsub]
        _ = ((m : ℝ) ^ r / (M : ℝ) ^ r) * (c : ℝ) / (Y : ℝ) ^ k := by ring
    have hqrat_gt_θ : θ < qrat := by
      by_contra hle
      have hq_le : qrat ≤ θ := not_lt.mp hle
      have hpow_le : qrat ^ k ≤ θ ^ k := pow_le_pow_left₀ hqrat_pos.le hq_le k
      have hpos_rhs : 0 < θ ^ k * (c : ℝ) / (Y : ℝ) ^ k := by
        have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
        positivity
      linarith
    have hgeom : qrat ^ k - θ ^ k = (qrat - θ) * ∑ i ∈ Finset.range k, qrat ^ i * θ ^ (k - 1 - i) := by
      have hgen : ∀ (a b : ℝ) (n : ℕ),
          a ^ n - b ^ n = (a - b) * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) := by
        intro a b n
        induction n with
        | zero => simp
        | succ n ihn =>
            rw [Finset.sum_range_succ]
            simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
            have hshift :
                (∑ i ∈ Finset.range n, a ^ i * b ^ (n - i)) =
                  b * ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hik : i < n := Finset.mem_range.mp hi
              have hpow : b ^ (n - i) = b * b ^ (n - 1 - i) := by
                rw [← pow_succ']; congr 1; omega
              rw [hpow]; ring
            rw [hshift, mul_add, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← ihn]
            ring
      exact hgen qrat θ k
    have hsum_ge : (k : ℝ) * θ ^ (k - 1) ≤ ∑ i ∈ Finset.range k, qrat ^ i * θ ^ (k - 1 - i) := by
      have hterm : ∀ i ∈ Finset.range k, θ ^ (k - 1) ≤ qrat ^ i * θ ^ (k - 1 - i) := by
        intro i hi
        have hik : i ≤ k - 1 := Nat.lt_succ_iff.mp (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using Finset.mem_range.mp hi)
        have h1 : θ ^ (k - 1) = θ ^ i * θ ^ (k - 1 - i) := by
          rw [← pow_add]; congr 1; omega
        rw [h1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ_pos.le hqrat_gt_θ.le i) (pow_nonneg hθ_pos.le _)
      calc
        (k : ℝ) * θ ^ (k - 1) = ∑ _i ∈ Finset.range k, θ ^ (k - 1) := by simp
        _ ≤ ∑ i ∈ Finset.range k, qrat ^ i * θ ^ (k - 1 - i) := Finset.sum_le_sum hterm
    have hdiff_abs : |θ - qrat| ≤ (c : ℝ) / (Y : ℝ) ^ k := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqrat_gt_θ)]
      have hmul_le : (qrat - θ) * ((k : ℝ) * θ ^ (k - 1)) ≤ θ ^ k * (c : ℝ) / (Y : ℝ) ^ k := by
        calc
          (qrat - θ) * ((k : ℝ) * θ ^ (k - 1))
              ≤ (qrat - θ) * ∑ i ∈ Finset.range k, qrat ^ i * θ ^ (k - 1 - i) :=
                mul_le_mul_of_nonneg_left hsum_ge (sub_pos.mpr hqrat_gt_θ).le
          _ = qrat ^ k - θ ^ k := hgeom.symm
          _ = θ ^ k * (c : ℝ) / (Y : ℝ) ^ k := hdiff_k
      have hden_pos : 0 < (k : ℝ) * θ ^ (k - 1) := by positivity
      have hdiv : qrat - θ ≤ (θ ^ k * (c : ℝ) / (Y : ℝ) ^ k) / ((k : ℝ) * θ ^ (k - 1)) :=
        (le_div_iff₀ hden_pos).mpr hmul_le
      have hθk_eq : θ ^ k = θ * θ ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hsimp : (θ ^ k * (c : ℝ) / (Y : ℝ) ^ k) / ((k : ℝ) * θ ^ (k - 1)) =
          (θ / (k : ℝ)) * ((c : ℝ) / (Y : ℝ) ^ k) := by
        rw [hθk_eq]
        field_simp [hkR.ne', (pow_pos hθ_pos (k - 1)).ne', (pow_pos hYR k).ne']
      rw [hsimp] at hdiv
      have hθ_k_le1 : θ / (k : ℝ) ≤ 1 := by
        rw [div_le_one hkR]
        linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
      calc
        qrat - θ ≤ (θ / (k : ℝ)) * ((c : ℝ) / (Y : ℝ) ^ k) := hdiv
        _ ≤ 1 * ((c : ℝ) / (Y : ℝ) ^ k) := mul_le_mul_of_nonneg_right hθ_k_le1 (by positivity)
        _ = (c : ℝ) / (Y : ℝ) ^ k := one_mul _
    have hmax1 : max 1 ((8 / (γ * ((M - m : ℕ) : ℝ))) ^ (μ - 1)) = 1 := by
      have hδ1 : ((M - m : ℕ) : ℝ) = 1 := by
        have : M - m = 1 := by dsimp [M]; omega
        rw [this, Nat.cast_one]
      have hγ_ge9 : 9 ≤ γ := by
        dsimp [γ]
        exact_mod_cast (Nat.pow_le_pow_left hk 2 : 3 ^ 2 ≤ k ^ 2)
      have hbase_le1 : 8 / (γ * ((M - m : ℕ) : ℝ)) ≤ 1 := by
        rw [hδ1, mul_one, div_le_one (by linarith)]
        linarith
      have hE_gt1 : 1 < E := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        calc
          (1 : ℝ) < 4 * 9 * 1 := by norm_num
          _ ≤ 4 * γ * (M : ℝ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hγ_ge9 (by norm_num)) hM1 (by norm_num) (by positivity)
      have hF_pos : 0 < F := by
        dsimp [F, γ]
        rw [hδ1]
        positivity
      have hμ_gt1 : 1 < μ := by
        have hlogE : 0 < Real.log E := Real.log_pos hE_gt1
        have hneglogF : 0 < -Real.log F := neg_pos.mpr (Real.log_neg hF_pos hF_lt1)
        dsimp [μ]
        linarith [div_pos hlogE hneglogF]
      refine max_eq_left (Real.rpow_le_one (by rw [hδ1]; positivity) hbase_le1 (by linarith))
    have h_low : 1 / (4 * E * (Y : ℝ) ^ μ) ≤ (c : ℝ) / (Y : ℝ) ^ k := by
      have hirr' : 1 / (4 * E * (Y : ℝ) ^ μ) ≤ |θ - qrat| := by
        dsimp only [qrat]
        rwa [hmax1, mul_one] at hirr
      exact le_trans hirr' hdiff_abs
    have hY_pow_eighth : (Y : ℝ) ^ ((k : ℝ) - μ) ≤ 4 * E * (c : ℝ) := by
      have h1 : (Y : ℝ) ^ k ≤ 4 * E * (c : ℝ) * (Y : ℝ) ^ μ := by
        have hE_pos : 0 < E := by dsimp [E, γ]; positivity
        have hden1 : 0 < 4 * E * (Y : ℝ) ^ μ := by positivity
        have hden2 : 0 < (Y : ℝ) ^ k := pow_pos hYR k
        have hmul := (div_le_div_iff₀ hden1 hden2).mp h_low
        rw [one_mul] at hmul
        calc
          (Y : ℝ) ^ k ≤ (c : ℝ) * (4 * E * (Y : ℝ) ^ μ) := hmul
          _ = 4 * E * (c : ℝ) * (Y : ℝ) ^ μ := by ring
      rw [Real.rpow_sub hYR, Real.rpow_natCast, div_le_iff₀ (Real.rpow_pos_of_pos hYR μ)]
      exact h1
    have hY_ge1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY_pos
    have hY_eighth : (Y : ℝ) ^ ((1 : ℝ) / 8) ≤ (Y : ℝ) ^ ((k : ℝ) - μ) := by
      refine Real.rpow_le_rpow_of_exponent_le hY_ge1 ?_
      have hμ' : μ ≤ (k : ℝ) - 1 / 8 := hμ_le
      linarith
    have hEc_le : 4 * E * (c : ℝ) ≤ (m : ℝ) ^ 5 := by
      have h4E : 4 * E = 16 * (k : ℝ) ^ 2 * ((m : ℝ) + 1) := by
        dsimp [E, γ, M]; push_cast; ring
      have h_nat : 16 * k ^ 2 * (m + 1) * c ≤ m ^ 5 := by
        have h64 := sixty_four_sq_le_seven_pow_two k hk
        have hm2_ge : 64 * k ^ 2 ≤ m ^ 2 := by
          calc
            64 * k ^ 2 ≤ 7 ^ (2 * k) := h64
            _ = (7 ^ k) ^ 2 := by rw [two_mul, pow_add, sq]
            _ ≤ m ^ 2 := Nat.pow_le_pow_left hm_ge_7k 2
        have hm1_le : m + 1 ≤ 2 * m := by omega
        calc
          16 * k ^ 2 * (m + 1) * c
              ≤ 16 * k ^ 2 * (2 * m) * (2 * m ^ 2) := by
                refine Nat.mul_le_mul (Nat.mul_le_mul_left _ hm1_le) hc_le_2m2
          _ = (64 * k ^ 2) * m ^ 3 := by ring
          _ ≤ m ^ 2 * m ^ 3 := Nat.mul_le_mul_right _ hm2_ge
          _ = m ^ 5 := by ring
      rw [h4E]
      exact_mod_cast h_nat
    have hY8_le : (Y : ℝ) ≤ ((m : ℝ) ^ 5) ^ 8 := by
      have hY18 : (Y : ℝ) ^ ((1 : ℝ) / 8) ≤ (m : ℝ) ^ 5 := le_trans hY_eighth (le_trans hY_pow_eighth hEc_le)
      have hpow8 : ((Y : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 ≤ ((m : ℝ) ^ 5) ^ 8 :=
        pow_le_pow_left₀ (by positivity) hY18 8
      have hYid : ((Y : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = (Y : ℝ) := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hYR.le]
        norm_num
      rwa [hYid] at hpow8
    have hY_nat_le : Y ≤ t ^ (40 * k) := by
      have hm58 : ((m : ℝ) ^ 5) ^ 8 = ((t ^ (40 * k) : ℕ) : ℝ) := by
        dsimp [m]
        push_cast
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [hm58] at hY8_le
      exact_mod_cast hY8_le
    have hpow_cmp : t ^ y ≤ t ^ (40 * k) := hY_nat_le
    have hy_le_40k : y ≤ 40 * k := (Nat.pow_le_pow_iff_right (by omega : 1 < t)).mp hpow_cmp
    have h40 := forty_mul_lt_seven_pow k hk
    omega

/-! ## Step 3: Small-Exponent Classification (`1 ≤ x ≤ t^k`) -/

private lemma two_pow_pred_le_fact : ∀ i : ℕ, 2 ^ (i - 1) ≤ i.factorial
  | 0 => by simp
  | 1 => by simp
  | i + 1 => by
      by_cases hi : i = 0
      · subst hi; simp
      · have ih := two_pow_pred_le_fact i
        have h2 : 2 ≤ i + 1 := by omega
        have hexp : 2 ^ (i + 1 - 1) = 2 * 2 ^ (i - 1) := by
          have : i + 1 - 1 = (i - 1) + 1 := by omega
          rw [this, pow_succ']
        rw [hexp, Nat.factorial_succ]
        exact Nat.mul_le_mul h2 ih

private lemma choose_mul_fact_le_pow (m : ℕ) : ∀ i : ℕ, m.choose i * i.factorial ≤ m ^ i
  | 0 => by simp
  | i + 1 => by
      by_cases him : i + 1 ≤ m
      · have hdesc := Nat.descFactorial_eq_factorial_mul_choose m (i + 1)
        have hle : m.descFactorial (i + 1) ≤ m ^ (i + 1) := Nat.descFactorial_le_pow m (i + 1)
        linarith [hdesc, hle, mul_comm (m.choose (i + 1)) (i + 1).factorial]
      · have hgt : m < i + 1 := Nat.lt_of_not_ge him
        rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
        exact Nat.zero_le _

private lemma sum_two_pow_sub_lt (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Finset.Ico 1 (m + 1), 2 ^ (m - i)) < 2 * 2 ^ (m - 1) := by
  have heq : ∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.Ico 1 (n + 1), 2 ^ (n - i)) + 1 = 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1), Nat.sub_self, pow_zero]
        have hsum2 : (∑ i ∈ Finset.Ico 1 (n + 1), 2 ^ (n + 1 - i)) =
            2 * ∑ i ∈ Finset.Ico 1 (n + 1), 2 ^ (n - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
          have hexp : n + 1 - i = (n - i) + 1 := by omega
          rw [hexp, pow_succ']
        rw [hsum2]
        omega
  have h1 := heq m hm
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  omega

private lemma one_add_pow_lt_three_mul (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ m < 3 * m ^ m := by
  rw [add_comm m 1, add_pow, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_pow, Nat.sub_zero, Nat.cast_id]
  have hshift :
      (∑ i ∈ Finset.range m, 1 * m ^ (m - (i + 1)) * m.choose (i + 1)) =
        ∑ i ∈ Finset.Ico 1 (m + 1), m.choose i * m ^ (m - i) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_mul]
    rw [add_comm 1 i]
    ring
  rw [hshift]
  have h2_pos : 0 < 2 ^ (m - 1) := pow_pos (by norm_num) (m - 1)
  have hterm : ∀ i ∈ Finset.Ico 1 (m + 1),
      (m.choose i * m ^ (m - i)) * 2 ^ (m - 1) ≤ m ^ m * 2 ^ (m - i) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hch : m.choose i * 2 ^ (i - 1) ≤ m ^ i :=
      le_trans (Nat.mul_le_mul_left _ (two_pow_pred_le_fact i)) (choose_mul_fact_le_pow m i)
    have h2split : 2 ^ (m - 1) = 2 ^ (i - 1) * 2 ^ (m - i) := by
      rw [← pow_add]; congr 1; omega
    have hmsplit : m ^ m = m ^ i * m ^ (m - i) := by
      rw [← pow_add]; congr 1; omega
    calc
      (m.choose i * m ^ (m - i)) * 2 ^ (m - 1)
          = (m.choose i * 2 ^ (i - 1)) * (m ^ (m - i) * 2 ^ (m - i)) := by rw [h2split]; ring
      _ ≤ m ^ i * (m ^ (m - i) * 2 ^ (m - i)) := Nat.mul_le_mul_right _ hch
      _ = m ^ m * 2 ^ (m - i) := by rw [hmsplit]; ring
  have hsum_mul : (∑ i ∈ Finset.Ico 1 (m + 1), m.choose i * m ^ (m - i)) * 2 ^ (m - 1) <
      (2 * m ^ m) * 2 ^ (m - 1) := by
    calc
      (∑ i ∈ Finset.Ico 1 (m + 1), m.choose i * m ^ (m - i)) * 2 ^ (m - 1)
          = ∑ i ∈ Finset.Ico 1 (m + 1), (m.choose i * m ^ (m - i)) * 2 ^ (m - 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ Finset.Ico 1 (m + 1), m ^ m * 2 ^ (m - i) := Finset.sum_le_sum hterm
      _ = m ^ m * ∑ i ∈ Finset.Ico 1 (m + 1), 2 ^ (m - i) := (Finset.mul_sum _ _ _).symm
      _ < m ^ m * (2 * 2 ^ (m - 1)) := Nat.mul_lt_mul_of_pos_left (sum_two_pow_sub_lt m hm) (pow_pos hm m)
      _ = (2 * m ^ m) * 2 ^ (m - 1) := by ring
  have hsum_lt : ∑ i ∈ Finset.Ico 1 (m + 1), m.choose i * m ^ (m - i) < 2 * m ^ m :=
    Nat.lt_of_mul_lt_mul_right hsum_mul
  omega

/-- Exact classification for small exponents `1 ≤ x ≤ t^k`. -/
theorem small_x_classification {k t x y c : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hx1 : 1 ≤ x) (hx_le : x ≤ t ^ k)
    (hy1 : 1 ≤ y) (hc1 : 1 ≤ c) (hc_hi : c ≤ t ^ (2 * k) + t ^ k)
    (heq : (t ^ k + 1) ^ x = (t ^ k) ^ y + c) :
    (c = 1 ∧ x = 1 ∧ y = 1) ∨ (c = 2 * t ^ k + 1 ∧ x = 2 ∧ y = 2) := by
  set m : ℕ := t ^ k
  have hm_ge_343 : 343 ≤ m := by
    have h7k : 7 ^ k ≤ m := Nat.pow_le_pow_left ht k
    exact le_trans (by norm_num : 343 ≤ 7 ^ 3) (le_trans (Nat.pow_le_pow_right (by norm_num) hk) h7k)
  have hm2 : t ^ (2 * k) = m ^ 2 := by dsimp [m]; rw [two_mul, pow_add, sq]
  have hc_hi' : c ≤ m ^ 2 + m := hm2 ▸ hc_hi
  rcases (by omega : x = 1 ∨ x = 2 ∨ 3 ≤ x) with rfl | rfl | hx3
  · rw [pow_one] at heq
    rcases (by omega : y = 1 ∨ 2 ≤ y) with rfl | hy2
    · rw [pow_one] at heq
      have hc_eq : c = 1 := by omega
      exact Or.inl ⟨hc_eq, rfl, rfl⟩
    · have hm2_le : m ^ 2 ≤ m ^ y := Nat.pow_le_pow_right (by omega) hy2
      nlinarith
  · have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    rw [hsq] at heq
    rcases (by omega : y = 1 ∨ y = 2 ∨ 3 ≤ y) with rfl | rfl | hy3
    · rw [pow_one] at heq
      omega
    · have hc_eq : c = 2 * m + 1 := by omega
      exact Or.inr ⟨hc_eq, rfl, rfl⟩
    · have hm3_le : m ^ 3 ≤ m ^ y := Nat.pow_le_pow_right (by omega) hy3
      have hm3_gt : m ^ 2 + 2 * m + 1 < m ^ 3 := by nlinarith
      omega
  · exfalso
    have hlin : m ^ x + x * m ^ (x - 1) ≤ (m + 1) ^ x := one_add_pow_ge_linear m x (by omega)
    have hc_lt : c < x * m ^ (x - 1) := by
      have hm2_le : m ^ 2 ≤ m ^ (x - 1) := Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ x - 1)
      nlinarith
    have hmy_gt : m ^ x < m ^ y := by omega
    have hm1_lt_3m : (m + 1) ^ x < m ^ (x + 1) := by
      have hm1_m : (m + 1) ^ m < 3 * m ^ m := one_add_pow_lt_three_mul m (by omega)
      have h_mul_le : (m + 1) ^ x * m ^ (m - x) ≤ (m + 1) ^ m := by
        have hx_split : m = x + (m - x) := by omega
        calc
          (m + 1) ^ x * m ^ (m - x) ≤ (m + 1) ^ x * (m + 1) ^ (m - x) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
          _ = (m + 1) ^ (x + (m - x)) := (pow_add _ _ _).symm
          _ = (m + 1) ^ m := by rw [← hx_split]
      have h3m : 3 * m ^ m < m * m ^ m := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) m)
      have h_pow_lt : (m + 1) ^ x * m ^ (m - x) < (m * m ^ x) * m ^ (m - x) := by
        calc
          (m + 1) ^ x * m ^ (m - x) ≤ (m + 1) ^ m := h_mul_le
          _ < 3 * m ^ m := hm1_m
          _ < m * m ^ m := h3m
          _ = (m * m ^ x) * m ^ (m - x) := by
              have hx_split : x + (m - x) = m := by omega
              rw [mul_assoc, ← pow_add, hx_split]
      have hlt := Nat.lt_of_mul_lt_mul_right h_pow_lt
      rwa [← pow_succ'] at hlt
    have hmy_lt : m ^ y < m ^ (x + 1) := by omega
    have hy_gt_x : x < y := (Nat.pow_lt_pow_iff_right (by omega : 1 < m)).mp hmy_gt
    have hy_lt_x1 : y < x + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < m)).mp hmy_lt
    omega

/-! ## Step 4: Main Theorems and Non-Vacuous Sanity Checks -/

/-- Main Theorem (Exact Classification on the Infinite Family `k ≥ 3, t ≥ 7, 1 ≤ c ≤ t^(2*k) + t^k`):
`(t^k + 1)^x = (t^k)^y + c` in positive integers `x, y ≥ 1` holds iff `(c, x, y) = (1, 1, 1)` or
`(c, x, y) = (2 * t^k + 1, 2, 2)`. -/
theorem bennett_pillai_infinite_family_exact {k t x y c : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hc1 : 1 ≤ c) (hc_hi : c ≤ t ^ (2 * k) + t ^ k) :
    (t ^ k + 1) ^ x = (t ^ k) ^ y + c ↔
      (c = 1 ∧ x = 1 ∧ y = 1) ∨ (c = 2 * t ^ k + 1 ∧ x = 2 ∧ y = 2) := by
  constructor
  · intro heq
    by_cases hx_le : x ≤ t ^ k
    · exact small_x_classification hk ht hx1 hx_le hy1 hc1 hc_hi heq
    · exfalso
      exact no_solution_of_x_gt_pow hk ht hc1 hc_hi heq (not_le.mp hx_le)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · ring
    · ring

/-- Integer-subtraction form matching standard exponential Diophantine notation
`(t^k + 1)^x - (t^k)^y = c`. -/
theorem bennett_pillai_infinite_family_int {k t x y c : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hc1 : 1 ≤ c) (hc_hi : c ≤ t ^ (2 * k) + t ^ k) :
    ((t ^ k + 1 : ℕ) : ℤ) ^ x - ((t ^ k : ℕ) : ℤ) ^ y = (c : ℤ) ↔
      (c = 1 ∧ x = 1 ∧ y = 1) ∨ (c = 2 * t ^ k + 1 ∧ x = 2 ∧ y = 2) := by
  have heq_iff :
      (((t ^ k + 1 : ℕ) : ℤ) ^ x - ((t ^ k : ℕ) : ℤ) ^ y = (c : ℤ)) ↔
        ((t ^ k + 1) ^ x = (t ^ k) ^ y + c) := by
    constructor
    · intro h
      have hZ : (((t ^ k + 1) ^ x : ℕ) : ℤ) = (((t ^ k) ^ y + c : ℕ) : ℤ) := by
        push_cast at h ⊢
        linarith
      exact_mod_cast hZ
    · intro h
      have hZ : (((t ^ k + 1) ^ x : ℕ) : ℤ) = (((t ^ k) ^ y + c : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at hZ ⊢
      linarith
  rw [heq_iff]
  exact bennett_pillai_infinite_family_exact hk ht hx1 hy1 hc1 hc_hi

/-- Unconditional characterization of Bennett's Pillai equation on the infinite 2-parameter coprime
family `(t^k + 1)^x - (t^k)^y = c`: for every `k ≥ 3, t ≥ 7, 1 ≤ c ≤ t^(2*k) + t^k`, there is
at most one positive integer solution `(x, y)` (proved purely via `EffectivePadeBaker2Var` Padé gaps). -/
theorem bennett_pillai_conjecture_infinite_family {k t c x₁ y₁ x₂ y₂ : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hc1 : 1 ≤ c) (hc_hi : c ≤ t ^ (2 * k) + t ^ k)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (t ^ k + 1) ^ x₁ = (t ^ k) ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (t ^ k + 1) ^ x₂ = (t ^ k) ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := (bennett_pillai_infinite_family_exact hk ht hx₁ hy₁ hc1 hc_hi).mp heq₁
  have h2 := (bennett_pillai_infinite_family_exact hk ht hx₂ hy₂ hc1 hc_hi).mp heq₂
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨hc, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · have hm : 2 ≤ t ^ k := by
      have : 7 ^ 3 ≤ t ^ k := le_trans (Nat.pow_le_pow_right (by norm_num) hk) (Nat.pow_le_pow_left ht k)
      omega
    omega
  · have hm : 2 ≤ t ^ k := by
      have : 7 ^ 3 ≤ t ^ k := le_trans (Nat.pow_le_pow_right (by norm_num) hk) (Nat.pow_le_pow_left ht k)
      omega
    omega
  · exact ⟨rfl, rfl⟩

/-! ## Non-Vacuous Sanity Checks -/

/-- Sanity Check 1: `(7^3 + 1)^1 = (7^3)^1 + 1` is realized inside the family (`c = 1`). -/
theorem sanity_solution_1 :
    (7 ^ 3 + 1 : ℕ) ^ 1 = (7 ^ 3 : ℕ) ^ 1 + 1 ∧
      ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (7 ^ 3 + 1) ^ x = (7 ^ 3) ^ y + 1 → x = 1 ∧ y = 1 := by
  refine ⟨by norm_num, fun x y hx hy heq => ?_⟩
  have h := (bennett_pillai_infinite_family_exact (k := 3) (t := 7)
    (by norm_num) (by norm_num) hx hy (by norm_num) (by norm_num)).mp heq
  rcases h with ⟨_, rfl, rfl⟩ | ⟨hc, _, _⟩
  · exact ⟨rfl, rfl⟩
  · omega

/-- Sanity Check 2: `(7^3 + 1)^2 = (7^3)^2 + (2 * 7^3 + 1)` is realized inside the family. -/
theorem sanity_solution_2 :
    (7 ^ 3 + 1 : ℕ) ^ 2 = (7 ^ 3 : ℕ) ^ 2 + (2 * 7 ^ 3 + 1) ∧
      ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (7 ^ 3 + 1) ^ x = (7 ^ 3) ^ y + (2 * 7 ^ 3 + 1) →
        x = 2 ∧ y = 2 := by
  refine ⟨by norm_num, fun x y hx hy heq => ?_⟩
  have h := (bennett_pillai_infinite_family_exact (k := 3) (t := 7)
    (by norm_num) (by norm_num) hx hy (by norm_num) (by norm_num)).mp heq
  rcases h with ⟨hc, _, _⟩ | ⟨_, rfl, rfl⟩
  · omega
  · exact ⟨rfl, rfl⟩

/-- Sanity Check 3: Non-solution witness (`c = 2`, impossible mod `7^3` for `y ≥ 2` and impossible for `y = 1`). -/
theorem sanity_no_solution_c2 (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (7 ^ 3 + 1) ^ x ≠ (7 ^ 3) ^ y + 2 := by
  intro heq
  rcases (by omega : y = 1 ∨ 2 ≤ y) with rfl | hy2
  · have h := (bennett_pillai_infinite_family_exact (k := 3) (t := 7)
      (by norm_num) (by norm_num) hx (by norm_num : 1 ≤ 1) (by norm_num) (by norm_num)).mp heq
    omega
  · have hmod := consecutive_base_mod_cascade (m := 7 ^ 3) (x := x) (y := y) (c := 2)
      (by norm_num) hy2 (by norm_num) heq
    norm_num at hmod

/-- Sanity Check 4: Concrete large-base instance (`b = 16^3 = 4096`, `a = 4097`,
`c = 8193`), illustrating uniqueness proved purely via Padé gaps without linear forms in logarithms. -/
theorem sanity_large_base_4096 (x₁ y₁ x₂ y₂ : ℕ)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (16 ^ 3 + 1) ^ x₁ = (16 ^ 3) ^ y₁ + 8193)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (16 ^ 3 + 1) ^ x₂ = (16 ^ 3) ^ y₂ + 8193) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  bennett_pillai_conjecture_infinite_family (k := 3) (t := 16) (c := 8193)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hx₁ hy₁ heq₁ hx₂ hy₂ heq₂

end BennettPillaiInfiniteFamily
