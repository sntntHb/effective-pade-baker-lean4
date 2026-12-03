import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Lightweight 2-Variable Effective Padé–Baker Lower-Bound Infrastructure

Purely real/algebraic (zero complex analysis, zero `MeasureTheory`) effective Diophantine
approximation library for `(1 - z)^ν` (`ν = r / k`, `1 ≤ r < k`, `k ≥ 3`) and fixed-base
2-term exponential equations `a * p^u - b * q^v = c`.

## Main Components
1. **Explicit `(n, n)`-Padé Polynomials & Wronskian Non-Vanishing (`Section A–B`):**
   - `padeP`, `padeQ` in the positive `w = 1 - z` basis.
   - `pade_remainder_pos_and_le`: 1D Mean Value Theorem remainder bound
     `0 < padeP n ν w - w^ν * padeQ n ν w ≤ (1 - w)^(2*n + 1) / (4^n * w^(n + 1))`.
   - `pade_wronskian_identity` & `pade_adjacent_nonvanishing`: exact algebraic determinant
     `P_n(w) Q_{n+1}(w) - P_{n+1}(w) Q_n(w) = C_{n,ν} (1 - w)^(2n + 1) ≠ 0`.
2. **Elementary Integer Denominator Clearing (`Section C`):**
   - `padeDenom k n := k^n * ∏ p ∈ k.primeFactors, p^(padicValNat p n!)` with `padeDenom ≤ k^(2n)`.
   - `padeDenom_mul_coeff_int`: exact Eisenstein/Gauss clearing proof using `ZMod` and `padicValNat`.
3. **Effective Irrationality & Thue–Baker Power-Difference Lower Bounds (`Section D`):**
   - `effective_irrationality_of_pade_seq`: generic Padé sequence to explicit `|θ - p/q| ≥ C / q^μ`.
   - `effective_irrationality_rpow` & `effective_thue_power_lower_bound`: fully explicit computable
     constants `(μ, C_eff)` for `|M^r X^k - m^r Y^k|`.
   - `cbrt_730_729_effective_irrationality` & `fifth_root_33_32_effective_irrationality`:
     Tier 1 benchmarks (`μ_eff < 2.6 < 3` and `μ_eff < 3.5 < 5`).
4. **Exponential Residue-Class Reduction & Modular Cascade Bridge (`Section E`):**
   - `exp_diff_mod_k_reduction`, `one_add_pow_mod_sq`, `consecutive_base_mod_cascade`,
     `order_mod_periodic_sieve`, `padic_val_cascade_bound`.
-/

namespace EffectivePadeBaker2Var

open scoped BigOperators

/-! ## Section A: Generalized Binomial Coefficients and `(n, n)`-Padé Polynomials -/

/-- Generalized binomial coefficient `x * (x - 1) * ... * (x - j + 1) / j!` over `ℝ`. -/
noncomputable def genBinom (x : ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, (x - (i : ℝ))) / (j.factorial : ℝ)

/-- Generalized binomial coefficient over `ℚ`. -/
def genBinomQ (x : ℚ) (j : ℕ) : ℚ :=
  (∏ i ∈ Finset.range j, (x - (i : ℚ))) / (j.factorial : ℚ)

@[simp]
lemma genBinom_zero (x : ℝ) : genBinom x 0 = 1 := by
  simp [genBinom]

@[simp]
lemma genBinomQ_zero (x : ℚ) : genBinomQ x 0 = 1 := by
  simp [genBinomQ]

lemma genBinomQ_cast (x : ℚ) (j : ℕ) : (genBinomQ x j : ℝ) = genBinom (x : ℝ) j := by
  unfold genBinomQ genBinom
  push_cast
  rfl

lemma genBinom_succ (x : ℝ) (j : ℕ) :
    genBinom x (j + 1) = ((x - (j : ℝ)) / ((j + 1 : ℕ) : ℝ)) * genBinom x j := by
  unfold genBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hj1]

lemma genBinom_pos_of_lt {x : ℝ} {j : ℕ} (hj_pos : ∀ i < j, (i : ℝ) < x) :
    0 < genBinom x j := by
  unfold genBinom
  refine div_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos j))
  refine Finset.prod_pos fun i hi => ?_
  exact sub_pos.mpr (hj_pos i (Finset.mem_range.mp hi))

lemma genBinom_add_pos {n j : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hj : j ≤ n) :
    0 < genBinom ((n : ℝ) + ν) j := by
  refine genBinom_pos_of_lt (fun i hi => ?_)
  have : (i : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hi hj)
  linarith

lemma genBinom_sub_pos {n j : ℕ} {ν : ℝ} (hν1 : ν < 1) (hj : j ≤ n) :
    0 < genBinom ((n : ℝ) - ν) j := by
  refine genBinom_pos_of_lt (fun i hi => ?_)
  have : (i + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hi hj)
  linarith

lemma genBinom_natCast (m j : ℕ) : genBinom (m : ℝ) j = (m.choose j : ℝ) := by
  unfold genBinom
  by_cases hjm : j ≤ m
  · have hprod : (∏ i ∈ Finset.range j, ((m : ℝ) - (i : ℝ))) =
        ((∏ i ∈ Finset.range j, (m - i) : ℕ) : ℝ) := by
      push_cast
      refine Finset.prod_congr rfl fun i hi => ?_
      have him : i ≤ m := le_trans (le_of_lt (Finset.mem_range.mp hi)) hjm
      rw [Nat.cast_sub him]
    have hdesc : (∏ i ∈ Finset.range j, (m - i)) = j.factorial * m.choose j := by
      rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    rw [hprod, hdesc]
    push_cast
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hfac]
  · have hmj : m < j := Nat.lt_of_not_ge hjm
    have hzero_prod : (∏ i ∈ Finset.range j, ((m : ℝ) - (i : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hmj) (sub_self _)
    rw [hzero_prod, zero_div, Nat.choose_eq_zero_of_lt hmj, Nat.cast_zero]

lemma genBinom_mono_left {x y : ℝ} {j : ℕ} (hxy : x ≤ y)
    (hx : ∀ i ∈ Finset.range j, (i : ℝ) ≤ x) :
    genBinom x j ≤ genBinom y j := by
  unfold genBinom
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.prod_le_prod (fun i hi => sub_nonneg.mpr (hx i hi)) (fun i _ => sub_le_sub_right hxy _)

lemma genBinom_add_le_choose {n j : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hj : j ≤ n) :
    genBinom ((n : ℝ) + ν) j ≤ ((n + 1).choose j : ℝ) := by
  calc
    genBinom ((n : ℝ) + ν) j ≤ genBinom ((n + 1 : ℕ) : ℝ) j := by
      refine genBinom_mono_left ?_ (fun i hi => ?_)
      · push_cast; linarith
      · have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
        linarith
    _ = ((n + 1).choose j : ℝ) := genBinom_natCast (n + 1) j

lemma genBinom_sub_le_choose {n j : ℕ} {ν : ℝ} (_hν0 : 0 < ν) (hν1 : ν < 1) (hj : j ≤ n) :
    genBinom ((n : ℝ) - ν) j ≤ (n.choose j : ℝ) := by
  calc
    genBinom ((n : ℝ) - ν) j ≤ genBinom (n : ℝ) j := by
      refine genBinom_mono_left (by linarith) (fun i hi => ?_)
      have : (i + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hi) hj
      linarith
    _ = (n.choose j : ℝ) := genBinom_natCast n j

/-- `(n, n)`-Padé numerator polynomial `P_n(ν, w)` in the positive `w = 1 - z` basis. -/
noncomputable def padeP (n : ℕ) (ν w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), genBinom ((n : ℝ) + ν) j * genBinom ((n : ℝ) - ν) (n - j) * w ^ j

/-- `(n, n)`-Padé denominator polynomial `Q_n(ν, w)` in the positive `w = 1 - z` basis. -/
noncomputable def padeQ (n : ℕ) (ν w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), genBinom ((n : ℝ) - ν) j * genBinom ((n : ℝ) + ν) (n - j) * w ^ j

/-- `Polynomial ℝ` version of `padeP`. -/
noncomputable def padePPoly (n : ℕ) (ν : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (genBinom ((n : ℝ) + ν) j * genBinom ((n : ℝ) - ν) (n - j)) * Polynomial.X ^ j

/-- `Polynomial ℝ` version of `padeQ`. -/
noncomputable def padeQPoly (n : ℕ) (ν : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (genBinom ((n : ℝ) - ν) j * genBinom ((n : ℝ) + ν) (n - j)) * Polynomial.X ^ j

@[simp]
lemma eval_padePPoly (n : ℕ) (ν w : ℝ) : (padePPoly n ν).eval w = padeP n ν w := by
  simp [padePPoly, padeP, Polynomial.eval_finsetSum]

@[simp]
lemma eval_padeQPoly (n : ℕ) (ν w : ℝ) : (padeQPoly n ν).eval w = padeQ n ν w := by
  simp [padeQPoly, padeQ, Polynomial.eval_finsetSum]

lemma natDegree_padePPoly_le (n : ℕ) (ν : ℝ) : (padePPoly n ν).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hjn

lemma natDegree_padeQPoly_le (n : ℕ) (ν : ℝ) : (padeQPoly n ν).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hjn

private lemma sum_choose_add_mul_choose_sub (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (n + 1).choose j * n.choose (n - j)) = (2 * n + 1).choose n := by
  have hv := Nat.add_choose_eq (n + 1) n n
  have h2n : n + 1 + n = 2 * n + 1 := by omega
  rw [h2n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => (n + 1).choose i * n.choose k)] at hv
  exact hv.symm

lemma padeP_pos_and_le {n : ℕ} {ν w : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    0 < padeP n ν w ∧ padeP n ν w ≤ 2 * 4 ^ n := by
  constructor
  · unfold padeP
    refine Finset.sum_pos (fun j hj => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_pos (mul_pos (genBinom_add_pos hν0 hjn) (genBinom_sub_pos hν1 (Nat.sub_le n j))) (pow_pos hw0 j)
  · unfold padeP
    have h1 :
        (∑ j ∈ Finset.range (n + 1), genBinom ((n : ℝ) + ν) j * genBinom ((n : ℝ) - ν) (n - j) * w ^ j) ≤
          ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * (n.choose (n - j) : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hA := genBinom_add_le_choose hν0 hν1 hjn
      have hB := genBinom_sub_le_choose hν0 hν1 (Nat.sub_le n j)
      have hA_nn : 0 ≤ genBinom ((n : ℝ) + ν) j := (genBinom_add_pos hν0 hjn).le
      have hB_nn : 0 ≤ genBinom ((n : ℝ) - ν) (n - j) := (genBinom_sub_pos hν1 (Nat.sub_le n j)).le
      have hw_le : w ^ j ≤ 1 := pow_le_one₀ hw0.le hw1
      calc
        genBinom ((n : ℝ) + ν) j * genBinom ((n : ℝ) - ν) (n - j) * w ^ j
            ≤ genBinom ((n : ℝ) + ν) j * genBinom ((n : ℝ) - ν) (n - j) * 1 :=
              mul_le_mul_of_nonneg_left hw_le (mul_nonneg hA_nn hB_nn)
        _ = genBinom ((n : ℝ) + ν) j * genBinom ((n : ℝ) - ν) (n - j) := mul_one _
        _ ≤ ((n + 1).choose j : ℝ) * (n.choose (n - j) : ℝ) :=
              mul_le_mul hA hB hB_nn (Nat.cast_nonneg _)
    have h2 : (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * (n.choose (n - j) : ℝ)) =
        ((2 * n + 1).choose n : ℝ) := by
      exact_mod_cast sum_choose_add_mul_choose_sub n
    have h3 : ((2 * n + 1).choose n : ℝ) ≤ 2 * 4 ^ n := by
      have hnat : (2 * n + 1).choose n ≤ 2 ^ (2 * n + 1) := Nat.choose_le_two_pow (2 * n + 1) n
      have hR : ((2 * n + 1).choose n : ℝ) ≤ ((2 ^ (2 * n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hpow : ((2 ^ (2 * n + 1) : ℕ) : ℝ) = 2 * 4 ^ n := by
        push_cast
        rw [pow_succ, pow_mul]
        norm_num
        ring
      linarith
    exact le_trans h1 (h2 ▸ h3)

lemma padeQ_pos_and_le {n : ℕ} {ν w : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    0 < padeQ n ν w ∧ padeQ n ν w ≤ 2 * 4 ^ n := by
  constructor
  · unfold padeQ
    refine Finset.sum_pos (fun j hj => ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_pos (mul_pos (genBinom_sub_pos hν1 hjn) (genBinom_add_pos hν0 (Nat.sub_le n j))) (pow_pos hw0 j)
  · unfold padeQ
    have h1 :
        (∑ j ∈ Finset.range (n + 1), genBinom ((n : ℝ) - ν) j * genBinom ((n : ℝ) + ν) (n - j) * w ^ j) ≤
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((n + 1).choose (n - j) : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hA := genBinom_sub_le_choose hν0 hν1 hjn
      have hB := genBinom_add_le_choose hν0 hν1 (Nat.sub_le n j)
      have hA_nn : 0 ≤ genBinom ((n : ℝ) - ν) j := (genBinom_sub_pos hν1 hjn).le
      have hB_nn : 0 ≤ genBinom ((n : ℝ) + ν) (n - j) := (genBinom_add_pos hν0 (Nat.sub_le n j)).le
      have hw_le : w ^ j ≤ 1 := pow_le_one₀ hw0.le hw1
      calc
        genBinom ((n : ℝ) - ν) j * genBinom ((n : ℝ) + ν) (n - j) * w ^ j
            ≤ genBinom ((n : ℝ) - ν) j * genBinom ((n : ℝ) + ν) (n - j) * 1 :=
              mul_le_mul_of_nonneg_left hw_le (mul_nonneg hA_nn hB_nn)
        _ = genBinom ((n : ℝ) - ν) j * genBinom ((n : ℝ) + ν) (n - j) := mul_one _
        _ ≤ (n.choose j : ℝ) * ((n + 1).choose (n - j) : ℝ) :=
              mul_le_mul hA hB hB_nn (Nat.cast_nonneg _)
    have h2 : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((n + 1).choose (n - j) : ℝ)) =
        ((2 * n + 1).choose n : ℝ) := by
      have hv := Nat.add_choose_eq n (n + 1) n
      have h2n : n + (n + 1) = 2 * n + 1 := by omega
      rw [h2n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => n.choose i * (n + 1).choose k)] at hv
      exact_mod_cast hv.symm
    have h3 : ((2 * n + 1).choose n : ℝ) ≤ 2 * 4 ^ n := by
      have hnat : (2 * n + 1).choose n ≤ 2 ^ (2 * n + 1) := Nat.choose_le_two_pow (2 * n + 1) n
      have hR : ((2 * n + 1).choose n : ℝ) ≤ ((2 ^ (2 * n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hpow : ((2 ^ (2 * n + 1) : ℕ) : ℝ) = 2 * 4 ^ n := by
        push_cast
        rw [pow_succ, pow_mul]
        norm_num
        ring
      linarith
    exact le_trans h1 (h2 ▸ h3)

/-! ## Section B: Pure 1D MVT Remainder Bound and Exact Algebraic Wronskian Non-Vanishing -/

/-- Partial-fraction identity `∑_{i=0}^n (-1)^i C(n, i) / (x + i) = n! / ∏_{i=0}^n (x + i)`. -/
lemma sum_choose_neg_one_div :
    ∀ (n : ℕ) (x : ℝ), (∀ i ≤ n, x + (i : ℝ) ≠ 0) →
      (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) / (x + (i : ℝ))) =
        (n.factorial : ℝ) / ∏ i ∈ Finset.range (n + 1), (x + (i : ℝ))
  | 0, x, hx => by
      simp
  | n + 1, x, hx => by
      have hx0 : ∀ i ≤ n, x + (i : ℝ) ≠ 0 := fun i hi => hx i (Nat.le_succ_of_le hi)
      have hx1 : ∀ i ≤ n, (x + 1) + (i : ℝ) ≠ 0 := fun i hi => by
        have h := hx (i + 1) (Nat.succ_le_succ hi)
        push_cast at h ⊢
        intro h0
        apply h
        linarith
      have ih0 := sum_choose_neg_one_div n x hx0
      have ih1 := sum_choose_neg_one_div n (x + 1) hx1
      have hsplit :
          (∑ i ∈ Finset.range (n + 2), (-1 : ℝ) ^ i * ((n + 1).choose i : ℝ) / (x + (i : ℝ))) =
            (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) / (x + (i : ℝ))) -
              (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) / ((x + 1) + (i : ℝ))) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_zero, pow_zero, one_mul, add_zero]
        have hhead :
            (∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * ((n + 1).choose (i + 1) : ℝ) / (x + ((i + 1 : ℕ) : ℝ))) =
              (∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * (n.choose (i + 1) : ℝ) / (x + ((i + 1 : ℕ) : ℝ))) +
                (∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * (n.choose i : ℝ) / (x + ((i + 1 : ℕ) : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.choose_succ_succ']
          push_cast
          ring
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one,
          pow_zero, one_mul, add_zero]
        rw [hhead]
        have h1 :
            (∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) * (n.choose i : ℝ) / (x + ((i + 1 : ℕ) : ℝ))) =
              -(∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (n.choose i : ℝ) / ((x + 1) + (i : ℝ))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ']
          push_cast
          ring
        rw [h1]
        have hlast : (-1 : ℝ) ^ (n + 1) * 1 / (x + ((n + 1 : ℕ) : ℝ)) =
            -((-1 : ℝ) ^ n * 1 / ((x + 1) + (n : ℝ))) := by
          rw [pow_succ']
          push_cast
          ring
        rw [hlast]
        ring
      rw [hsplit, ih0, ih1]
      set P : ℝ := ∏ i ∈ Finset.range n, (x + 1 + (i : ℝ))
      have hprod_mid : (∏ i ∈ Finset.range (n + 1), (x + (i : ℝ))) = x * P := by
        rw [Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_comm]
        congr 1
        dsimp [P]
        refine Finset.prod_congr rfl fun i _ => ?_
        push_cast
        ring
      have hprod_mid2 : (∏ i ∈ Finset.range (n + 1), ((x + 1) + (i : ℝ))) = P * (x + (n : ℝ) + 1) := by
        rw [Finset.prod_range_succ]
        dsimp [P]
        congr 1
        ring
      have hprod_left : ∏ i ∈ Finset.range (n + 2), (x + (i : ℝ)) = x * P * (x + (n : ℝ) + 1) := by
        rw [Finset.prod_range_succ, hprod_mid]
        push_cast
        ring
      have hp1 : x * P ≠ 0 := by
        rw [← hprod_mid]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => hx0 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have hp2 : P * (x + (n : ℝ) + 1) ≠ 0 := by
        rw [← hprod_mid2]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => hx1 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      have hx_ne : x ≠ 0 := (mul_ne_zero_iff.mp hp1).1
      have hP_ne : P ≠ 0 := (mul_ne_zero_iff.mp hp1).2
      have hxn1 : x + (n : ℝ) + 1 ≠ 0 := (mul_ne_zero_iff.mp hp2).2
      rw [hprod_left, hprod_mid, hprod_mid2, Nat.factorial_succ]
      push_cast
      field_simp [hx_ne, hP_ne, hxn1]
      ring

/-- Euler–Beta prefactor `κ(n, ν) = ν * ∏_{m=1}^n (m^2 - ν^2) / (n!)^2`. -/
noncomputable def padeKappa (n : ℕ) (ν : ℝ) : ℝ :=
  (ν * ∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2)) / ((n.factorial : ℝ) ^ 2)

lemma padeKappa_pos_and_lt_one {n : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    0 < padeKappa n ν ∧ padeKappa n ν < 1 := by
  unfold padeKappa
  have hfac_pos : 0 < (n.factorial : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hprod_pos : 0 < ∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2) := by
    refine Finset.prod_pos fun m hm => ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    nlinarith
  have hprod_le : (∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2)) ≤ (n.factorial : ℝ) ^ 2 := by
    have hfac_prod : (n.factorial : ℝ) = ∏ m ∈ Finset.Icc 1 n, (m : ℝ) := by
      have hnat : ∀ q : ℕ, q.factorial = ∏ m ∈ Finset.Icc 1 q, m := fun q => by
        induction q with
        | zero => simp
        | succ k ih =>
            rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ← ih, mul_comm]
      simpa [Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℝ) (hnat n)
    rw [hfac_prod, ← Finset.prod_pow]
    refine Finset.prod_le_prod (fun m hm => ?_) (fun m _ => ?_)
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      nlinarith
    · nlinarith [sq_nonneg ν]
  refine ⟨div_pos (mul_pos hν0 hprod_pos) hfac_pos, ?_⟩
  rw [div_lt_one hfac_pos]
  calc
    ν * ∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2)
        < 1 * ∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2) := mul_lt_mul_of_pos_right hν1 hprod_pos
    _ = ∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2) := one_mul _
    _ ≤ (n.factorial : ℝ) ^ 2 := hprod_le

private lemma padeKappa_num_eq_symm_prod :
    ∀ (n : ℕ) (ν : ℝ),
      ν * ∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2) =
        (-1 : ℝ) ^ n * ∏ s ∈ Finset.range (2 * n + 1), (ν + ((s : ℝ) - (n : ℝ)))
  | 0, ν => by simp
  | n + 1, ν => by
      have ih := padeKappa_num_eq_symm_prod n ν
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hrange :
          (∏ s ∈ Finset.range (2 * (n + 1) + 1), (ν + ((s : ℝ) - ((n + 1 : ℕ) : ℝ)))) =
            (ν - ((n + 1 : ℕ) : ℝ)) *
              (∏ s ∈ Finset.range (2 * n + 1), (ν + ((s : ℝ) - (n : ℝ)))) *
              (ν + ((n + 1 : ℕ) : ℝ)) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ']
        have htop : ν + (((2 * n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = ν + ((n + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hbot : ν + (((0 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = ν - ((n + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hmid :
            (∏ s ∈ Finset.range (2 * n + 1), (ν + (((s + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)))) =
              ∏ s ∈ Finset.range (2 * n + 1), (ν + ((s : ℝ) - (n : ℝ))) := by
          refine Finset.prod_congr rfl fun s _ => ?_
          push_cast
          ring
        rw [htop, hbot, hmid]
        ring
      rw [hrange]
      calc
        ν * ((∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2)) * (((n + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2))
            = (ν * ∏ m ∈ Finset.Icc 1 n, ((m : ℝ) ^ 2 - ν ^ 2)) * (((n + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2) := by ring
        _ = ((-1 : ℝ) ^ n * ∏ s ∈ Finset.range (2 * n + 1), (ν + ((s : ℝ) - (n : ℝ)))) *
              (((n + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2) := by rw [ih]
        _ = (-1 : ℝ) ^ (n + 1) *
              ((ν - ((n + 1 : ℕ) : ℝ)) * (∏ s ∈ Finset.range (2 * n + 1), (ν + ((s : ℝ) - (n : ℝ)))) *
                (ν + ((n + 1 : ℕ) : ℝ))) := by
            rw [pow_succ']
            ring

private lemma symm_prod_split_at (n j : ℕ) (hj : j ≤ n) (ν : ℝ) :
    (∏ s ∈ Finset.range (2 * n + 1), (ν + ((s : ℝ) - (n : ℝ)))) =
      ((-1 : ℝ) ^ j * (j.factorial : ℝ) * genBinom ((n : ℝ) - ν) j) *
        (∏ i ∈ Finset.range (n + 1), ((i : ℝ) + (j : ℝ) + ν - (n : ℝ))) *
        (((n - j).factorial : ℝ) * genBinom ((n : ℝ) + ν) (n - j)) := by
  have hlen1 : j + (n + 1) + (n - j) = 2 * n + 1 := by omega
  rw [← hlen1, Finset.prod_range_add, Finset.prod_range_add]
  have h1 :
      (∏ s ∈ Finset.range j, (ν + ((s : ℝ) - (n : ℝ)))) =
        (-1 : ℝ) ^ j * (j.factorial : ℝ) * genBinom ((n : ℝ) - ν) j := by
    unfold genBinom
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [mul_assoc, mul_div_cancel₀ _ hfac]
    have hneg :
        (∏ s ∈ Finset.range j, (ν + ((s : ℝ) - (n : ℝ)))) =
          ∏ s ∈ Finset.range j, ((-1 : ℝ) * (((n : ℝ) - ν) - (s : ℝ))) := by
      refine Finset.prod_congr rfl fun s _ => ?_
      ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have h2 :
      (∏ i ∈ Finset.range (n + 1), (ν + (((j + i : ℕ) : ℝ) - (n : ℝ)))) =
        ∏ i ∈ Finset.range (n + 1), ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    ring
  have h3 :
      (∏ t ∈ Finset.range (n - j), (ν + (((j + (n + 1) + t : ℕ) : ℝ) - (n : ℝ)))) =
        ((n - j).factorial : ℝ) * genBinom ((n : ℝ) + ν) (n - j) := by
    unfold genBinom
    have hfac : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [mul_div_cancel₀ _ hfac]
    rw [← Finset.prod_range_reflect (fun t => ((n : ℝ) + ν) - (t : ℝ)) (n - j)]
    refine Finset.prod_congr rfl fun t ht => ?_
    have htn : t < n - j := Finset.mem_range.mp ht
    push_cast
    rw [Nat.cast_sub (by omega : t ≤ n - j - 1), Nat.cast_sub (by omega : 1 ≤ n - j),
      Nat.cast_sub (by omega : j ≤ n)]
    ring
  rw [h1, h2, h3]

lemma pade_prefactor_mul_partial_frac {n j : ℕ} (hj : j ≤ n) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    padeKappa n ν * (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (n.factorial : ℝ) /
        (∏ i ∈ Finset.range (n + 1), ((i : ℝ) + (j : ℝ) + ν - (n : ℝ))) =
      genBinom ((n : ℝ) + ν) (n - j) * genBinom ((n : ℝ) - ν) j := by
  have hprod_ne : (∏ i ∈ Finset.range (n + 1), ((i : ℝ) + (j : ℝ) + ν - (n : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    have h_eq : ν = ((n : ℤ) - (i : ℤ) - (j : ℤ) : ℤ) := by
      push_cast
      linarith
    have hint : ∃ z : ℤ, ν = (z : ℝ) := ⟨(n : ℤ) - (i : ℤ) - (j : ℤ), h_eq⟩
    rcases hint with ⟨z, hz⟩
    rcases le_or_gt z 0 with hz0 | hz1
    · have : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
      linarith
    · have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      linarith
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  unfold padeKappa
  rw [padeKappa_num_eq_symm_prod, symm_prod_split_at n j hj ν]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - j) = 1 := by
    rw [← pow_add, ← pow_add]
    have heven : n + j + (n - j) = 2 * n := by omega
    rw [heven, pow_mul]
    norm_num
  have hsq_ne : (n.factorial : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hfac_ne
  rw [div_eq_iff hprod_ne]
  field_simp [hfac_ne, hsq_ne]
  have hreorg :
      (-1 : ℝ) ^ n * (-1 : ℝ) ^ j * (j.factorial : ℝ) * genBinom ((n : ℝ) - ν) j *
          ((n - j).factorial : ℝ) * genBinom ((n : ℝ) + ν) (n - j) * (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - j)) *
          ((n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ)) *
          (genBinom ((n : ℝ) - ν) j * genBinom ((n : ℝ) + ν) (n - j)) := by ring
  rw [hreorg, hsign, hch]
  ring

private noncomputable def padeAntideriv (n : ℕ) (ν w u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) * w ^ (n - j) *
      (u ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)) / ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)))

private lemma pade_denom_ne_zero {n i j : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    (i : ℝ) + (j : ℝ) + ν - (n : ℝ) ≠ 0 := by
  intro h0
  have hz : ν = (((n : ℤ) - (i : ℤ) - (j : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  rcases le_or_gt ((n : ℤ) - (i : ℤ) - (j : ℤ)) 0 with hz0 | hz1
  · have : (((n : ℤ) - (i : ℤ) - (j : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hz0
    linarith
  · have : (1 : ℝ) ≤ (((n : ℤ) - (i : ℤ) - (j : ℤ) : ℤ) : ℝ) := by exact_mod_cast hz1
    linarith

private lemma padeAntideriv_at_one (n : ℕ) {ν w : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    padeKappa n ν * padeAntideriv n ν w 1 = padeP n ν w := by
  unfold padeAntideriv padeP
  simp only [Real.one_rpow, one_div]
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => genBinom ((n : ℝ) + ν) j * genBinom ((n : ℝ) - ν) (n - j) * w ^ j) (n + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hinner :
      (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) * w ^ (n - j) *
            ((i : ℝ) + (j : ℝ) + ν - (n : ℝ))⁻¹) =
        ((n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * w ^ (n - j)) *
          (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) / (((j : ℝ) + ν - (n : ℝ)) + (i : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
    have heq : (i : ℝ) + (j : ℝ) + ν - (n : ℝ) = (j : ℝ) + ν - (n : ℝ) + (i : ℝ) := by ring
    rw [heq]
    ring
  rw [hinner]
  have hsum := sum_choose_neg_one_div n ((j : ℝ) + ν - (n : ℝ)) (fun i _ => by
    have := pade_denom_ne_zero (n := n) (i := i) (j := j) hν0 hν1
    intro h0; apply this; linarith)
  rw [hsum]
  have hprod_eq :
      (∏ i ∈ Finset.range (n + 1), ((j : ℝ) + ν - (n : ℝ) + (i : ℝ))) =
        ∏ i ∈ Finset.range (n + 1), ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [hprod_eq]
  have hpf := pade_prefactor_mul_partial_frac hjn hν0 hν1
  have hsub_eq : n + 1 - 1 - j = n - j := by omega
  have hsub_sub : n - (n - j) = j := Nat.sub_sub_self hjn
  rw [hsub_eq, hsub_sub]
  calc
    padeKappa n ν *
        ((n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * w ^ (n - j) *
          ((n.factorial : ℝ) / ∏ i ∈ Finset.range (n + 1), ((i : ℝ) + (j : ℝ) + ν - (n : ℝ))))
        = (padeKappa n ν * (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * (n.factorial : ℝ) /
            (∏ i ∈ Finset.range (n + 1), ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)))) * w ^ (n - j) := by ring
    _ = genBinom ((n : ℝ) + ν) (n - j) * genBinom ((n : ℝ) - ν) j * w ^ (n - j) := by rw [hpf]

private lemma padeAntideriv_at_w (n : ℕ) {ν w : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hw0 : 0 < w) :
    padeKappa n ν * padeAntideriv n ν w w = w ^ ν * padeQ n ν w := by
  unfold padeAntideriv padeQ
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hw_pow : ∀ j ∈ Finset.range (n + 1),
      w ^ (n - j) * w ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)) = w ^ ν * w ^ i := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Real.rpow_natCast w (n - j), ← Real.rpow_add hw0, ← Real.rpow_natCast w i, ← Real.rpow_add hw0]
    congr 1
    rw [Nat.cast_sub hjn]
    ring
  have hinner :
      (∑ j ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) * w ^ (n - j) *
            (w ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)) / ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)))) =
        ((n.choose i : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ n * w ^ ν * w ^ i) *
          (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) / (((i : ℝ) + ν - (n : ℝ)) + (j : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign_j : (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ j := by
      have hev : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      calc
        (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (2 * j) := by rw [hev, mul_one]
        _ = (-1 : ℝ) ^ (n - j + 2 * j) := (pow_add _ _ _).symm
        _ = (-1 : ℝ) ^ (n + j) := by congr 1; omega
        _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ j := pow_add _ _ _
    have heq : (i : ℝ) + (j : ℝ) + ν - (n : ℝ) = (i : ℝ) + ν - (n : ℝ) + (j : ℝ) := by ring
    have hwp : w ^ (n - j) * w ^ ((i : ℝ) + ν - (n : ℝ) + (j : ℝ)) = w ^ ν * w ^ i := by
      rw [← heq]
      exact hw_pow j hj
    rw [heq, mul_div_assoc', mul_assoc _ (w ^ (n - j)) _, hwp, hsign_j]
    ring
  rw [hinner]
  have hsum := sum_choose_neg_one_div n ((i : ℝ) + ν - (n : ℝ)) (fun j _ => by
    have := pade_denom_ne_zero (n := n) (i := i) (j := j) hν0 hν1
    intro h0; apply this; linarith)
  rw [hsum]
  have hprod_eq :
      (∏ j ∈ Finset.range (n + 1), ((i : ℝ) + ν - (n : ℝ) + (j : ℝ))) =
        ∏ j ∈ Finset.range (n + 1), ((j : ℝ) + (i : ℝ) + ν - (n : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ => by ring
  rw [hprod_eq]
  have hpf := pade_prefactor_mul_partial_frac hin hν0 hν1
  have hsign2 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - i) := by
    have hev : (-1 : ℝ) ^ (2 * i) = 1 := by rw [pow_mul]; norm_num
    calc
      (-1 : ℝ) ^ i * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n + i) := by rw [← pow_add, add_comm]
      _ = (-1 : ℝ) ^ (n - i + 2 * i) := by congr 1; omega
      _ = (-1 : ℝ) ^ (n - i) * (-1 : ℝ) ^ (2 * i) := pow_add _ _ _
      _ = (-1 : ℝ) ^ (n - i) := by rw [hev, mul_one]
  calc
    padeKappa n ν *
        ((n.choose i : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ n * w ^ ν * w ^ i *
          ((n.factorial : ℝ) / ∏ j ∈ Finset.range (n + 1), ((j : ℝ) + (i : ℝ) + ν - (n : ℝ))))
        = w ^ ν *
            (padeKappa n ν * (n.choose i : ℝ) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ n) * (n.factorial : ℝ) /
              (∏ j ∈ Finset.range (n + 1), ((j : ℝ) + (i : ℝ) + ν - (n : ℝ)))) * w ^ i := by ring
    _ = w ^ ν *
          (padeKappa n ν * (n.choose i : ℝ) * (-1 : ℝ) ^ (n - i) * (n.factorial : ℝ) /
            (∏ j ∈ Finset.range (n + 1), ((j : ℝ) + (i : ℝ) + ν - (n : ℝ)))) * w ^ i := by
        rw [hsign2]
    _ = w ^ ν * (genBinom ((n : ℝ) + ν) (n - i) * genBinom ((n : ℝ) - ν) i) * w ^ i := by rw [hpf]
    _ = w ^ ν * (genBinom ((n : ℝ) - ν) i * genBinom ((n : ℝ) + ν) (n - i) * w ^ i) := by ring

private lemma padeAntideriv_hasDerivAt (n : ℕ) {ν w u : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hu : 0 < u) :
    HasDerivAt (padeAntideriv n ν w) (u ^ (ν - (n : ℝ) - 1) * (1 - u) ^ n * (u - w) ^ n) u := by
  have hterm : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
      HasDerivAt
        (fun x => (n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) *
          w ^ (n - j) * (x ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)) / ((i : ℝ) + (j : ℝ) + ν - (n : ℝ))))
        ((n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) *
          w ^ (n - j) * u ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ) - 1)) u := by
    intro i _ j _
    set p : ℝ := (i : ℝ) + (j : ℝ) + ν - (n : ℝ)
    have hp_ne : p ≠ 0 := pade_denom_ne_zero hν0 hν1
    have hrpow : HasDerivAt (fun x : ℝ => x ^ p) (1 * p * u ^ (p - 1)) u :=
      (hasDerivAt_id u).rpow_const (Or.inl hu.ne')
    have hdiv : HasDerivAt (fun x : ℝ => x ^ p / p) ((1 * p * u ^ (p - 1)) / p) u := hrpow.div_const p
    have hsimp : (1 * p * u ^ (p - 1)) / p = u ^ (p - 1) := by field_simp [hp_ne]
    rw [hsimp] at hdiv
    exact hdiv.const_mul _
  have hsum :
      HasDerivAt (padeAntideriv n ν w)
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) *
            w ^ (n - j) * u ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ) - 1)) u := by
    have hsum' := HasDerivAt.sum fun i hi => HasDerivAt.sum fun j hj => hterm i hi j hj
    have hfun : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), fun x =>
        (n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) * w ^ (n - j) *
          (x ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)) / ((i : ℝ) + (j : ℝ) + ν - (n : ℝ)))) =
        padeAntideriv n ν w := by
      ext x
      simp [padeAntideriv, Finset.sum_apply]
    rwa [hfun] at hsum'
  have hfactor :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) *
            w ^ (n - j) * u ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ) - 1)) =
        u ^ (ν - (n : ℝ) - 1) * (1 - u) ^ n * (u - w) ^ n := by
    have hpow_split : ∀ i j : ℕ,
        u ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ) - 1) = u ^ (ν - (n : ℝ) - 1) * u ^ i * u ^ j := by
      intro i j
      rw [← Real.rpow_natCast u i, ← Real.rpow_natCast u j, ← Real.rpow_add hu, ← Real.rpow_add hu]
      congr 1
      ring
    have h1 :
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (-1 : ℝ) ^ i * u ^ i) = (1 - u) ^ n := by
      rw [sub_eq_add_neg, add_comm 1 (-u), add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one]
      ring
    have h2 :
        (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * w ^ (n - j) * u ^ j) =
          (u - w) ^ n := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    calc
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (n.choose j : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - j) *
            w ^ (n - j) * u ^ ((i : ℝ) + (j : ℝ) + ν - (n : ℝ) - 1))
          = (∑ i ∈ Finset.range (n + 1),
                (u ^ (ν - (n : ℝ) - 1) * ((n.choose i : ℝ) * (-1 : ℝ) ^ i * u ^ i)) *
                  (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * w ^ (n - j) * u ^ j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hpow_split i j]
            ring
      _ = (∑ i ∈ Finset.range (n + 1), u ^ (ν - (n : ℝ) - 1) * ((n.choose i : ℝ) * (-1 : ℝ) ^ i * u ^ i)) *
            (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * w ^ (n - j) * u ^ j) :=
          (Finset.sum_mul _ _ _).symm
      _ = u ^ (ν - (n : ℝ) - 1) *
            (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (-1 : ℝ) ^ i * u ^ i) *
            (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ (n - j) * w ^ (n - j) * u ^ j) := by
          rw [← Finset.mul_sum]
      _ = u ^ (ν - (n : ℝ) - 1) * (1 - u) ^ n * (u - w) ^ n := by rw [h1, h2]
  rwa [hfactor] at hsum

/-- Pure 1D MVT Padé remainder bound:
`0 < padeP n ν w - w^ν * padeQ n ν w ≤ (1 - w)^(2*n + 1) / (4^n * w^(n + 1))`. -/
theorem pade_remainder_pos_and_le {n : ℕ} {ν w : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hw0 : 0 < w) (hw1 : w < 1) :
    0 < padeP n ν w - w ^ ν * padeQ n ν w ∧
      padeP n ν w - w ^ ν * padeQ n ν w ≤ (1 - w) ^ (2 * n + 1) / (4 ^ n * w ^ (n + 1)) := by
  set u : ℝ → ℝ := fun t => 1 - (1 - w) * t
  set h : ℝ → ℝ := fun t => padeAntideriv n ν w (u t)
  have hu_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < u t := fun t ht => by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    dsimp [u]
    nlinarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h (-(1 - w) ^ (2 * n + 1) * t ^ n * (1 - t) ^ n * (u t) ^ (ν - (n : ℝ) - 1)) t := by
    intro t ht
    have hu_t : HasDerivAt u (-(1 - w)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - (1 - w) * x) (0 - (1 - w) * 1) t :=
        (hasDerivAt_const t 1).sub ((hasDerivAt_id t).const_mul (1 - w))
      simpa [u] using h1
    have hG := (padeAntideriv_hasDerivAt n (w := w) hν0 hν1 (hu_pos t ht)).comp t hu_t
    have h1u : 1 - u t = (1 - w) * t := by dsimp [u]; ring
    have huw : u t - w = (1 - w) * (1 - t) := by dsimp [u]; ring
    have hid :
        (u t) ^ (ν - (n : ℝ) - 1) * (1 - u t) ^ n * (u t - w) ^ n * -(1 - w) =
          -(1 - w) ^ (2 * n + 1) * t ^ n * (1 - t) ^ n * (u t) ^ (ν - (n : ℝ) - 1) := by
      rw [h1u, huw, mul_pow, mul_pow]
      have hpow : (1 - w) ^ n * (1 - w) ^ n * (1 - w) = (1 - w) ^ (2 * n + 1) := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      calc
        (u t) ^ (ν - (n : ℝ) - 1) * ((1 - w) ^ n * t ^ n) * ((1 - w) ^ n * (1 - t) ^ n) * -(1 - w)
            = -((1 - w) ^ n * (1 - w) ^ n * (1 - w)) * t ^ n * (1 - t) ^ n * (u t) ^ (ν - (n : ℝ) - 1) := by ring
        _ = -(1 - w) ^ (2 * n + 1) * t ^ n * (1 - t) ^ n * (u t) ^ (ν - (n : ℝ) - 1) := by rw [hpow]
    rwa [hid] at hG
  have hcont : ContinuousOn h (Set.Icc 0 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope h _ (by norm_num : (0 : ℝ) < 1) hcont
      (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 := hc.2
  have huc_pos : 0 < u c := hu_pos c (Set.Ioo_subset_Icc_self hc)
  have huc_ge : w ≤ u c := by dsimp [u]; nlinarith
  have hdiff :
      h 0 - h 1 = (1 - w) ^ (2 * n + 1) * c ^ n * (1 - c) ^ n * (u c) ^ (ν - (n : ℝ) - 1) := by
    rw [sub_zero, div_one] at hslope
    linarith
  have hR_eq :
      padeP n ν w - w ^ ν * padeQ n ν w = padeKappa n ν * (h 0 - h 1) := by
    have h0_eq : u 0 = 1 := by simp [u]
    have h1_eq : u 1 = w := by simp [u]
    dsimp [h]
    rw [h0_eq, h1_eq, mul_sub, padeAntideriv_at_one n hν0 hν1, padeAntideriv_at_w n hν0 hν1 hw0]
  obtain ⟨hkap0, hkap1⟩ := padeKappa_pos_and_lt_one (n := n) hν0 hν1
  rw [hR_eq, hdiff]
  constructor
  · have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    positivity
  · have hc_prod : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * c - 1)]
    have hc_pow : c ^ n * (1 - c) ^ n ≤ 1 / 4 ^ n := by
      calc
        c ^ n * (1 - c) ^ n = (c * (1 - c)) ^ n := (mul_pow _ _ _).symm
        _ ≤ (1 / 4 : ℝ) ^ n := pow_le_pow_left₀ (mul_nonneg hc0.le (sub_pos.mpr hc1).le) hc_prod n
        _ = 1 / 4 ^ n := by rw [one_div, inv_pow, ← one_div]
    have huc_rpow : (u c) ^ (ν - (n : ℝ) - 1) ≤ (w ^ (n + 1))⁻¹ := by
      have hexp_neg : ν - (n : ℝ) - 1 < 0 := by linarith
      have h_le1 : (u c) ^ (ν - (n : ℝ) - 1) ≤ w ^ (ν - (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hw0 huc_ge hexp_neg.le
      have h_le2 : w ^ (ν - (n : ℝ) - 1) ≤ w ^ (-((n + 1 : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_ge hw0 hw1.le ?_
        push_cast
        linarith
      have h_eq : w ^ (-((n + 1 : ℕ) : ℝ)) = (w ^ (n + 1))⁻¹ := by
        rw [Real.rpow_neg hw0.le, Real.rpow_natCast]
      exact le_trans h_le1 (h_eq ▸ h_le2)
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hmain :
        (1 - w) ^ (2 * n + 1) * c ^ n * (1 - c) ^ n * (u c) ^ (ν - (n : ℝ) - 1) ≤
          (1 - w) ^ (2 * n + 1) / (4 ^ n * w ^ (n + 1)) := by
      calc
        (1 - w) ^ (2 * n + 1) * c ^ n * (1 - c) ^ n * (u c) ^ (ν - (n : ℝ) - 1)
            = (1 - w) ^ (2 * n + 1) * (c ^ n * (1 - c) ^ n) * (u c) ^ (ν - (n : ℝ) - 1) := by ring
        _ ≤ (1 - w) ^ (2 * n + 1) * (1 / 4 ^ n) * (w ^ (n + 1))⁻¹ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hc_pow (pow_nonneg h1w.le _))
              huc_rpow (Real.rpow_pos_of_pos huc_pos _).le (by positivity)
        _ = (1 - w) ^ (2 * n + 1) / (4 ^ n * w ^ (n + 1)) := by
            field_simp
    have hpos_rhs : 0 ≤ (1 - w) ^ (2 * n + 1) * c ^ n * (1 - c) ^ n * (u c) ^ (ν - (n : ℝ) - 1) := by
      have h1c : 0 < 1 - c := sub_pos.mpr hc1
      positivity
    calc
      padeKappa n ν * ((1 - w) ^ (2 * n + 1) * c ^ n * (1 - c) ^ n * (u c) ^ (ν - (n : ℝ) - 1))
          ≤ 1 * ((1 - w) ^ (2 * n + 1) * c ^ n * (1 - c) ^ n * (u c) ^ (ν - (n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hkap1.le hpos_rhs
      _ = (1 - w) ^ (2 * n + 1) * c ^ n * (1 - c) ^ n * (u c) ^ (ν - (n : ℝ) - 1) := one_mul _
      _ ≤ (1 - w) ^ (2 * n + 1) / (4 ^ n * w ^ (n + 1)) := hmain

private lemma poly_coeff_eq_zero_of_abs_eval_le_pow (P : Polynomial ℝ) (K δ : ℝ) (m : ℕ)
    (hK : 0 < K) (hδ : 0 < δ) (hbound : ∀ z ∈ Set.Ioo (0 : ℝ) δ, |P.eval z| ≤ K * z ^ m) :
    ∀ d < m, P.coeff d = 0 := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases hdeg : P.natDegree < d
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
    · have hd_le : d ≤ P.natDegree := le_of_not_gt hdeg
      set B : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h_coeff_bound : ∀ z ∈ Set.Ioo (0 : ℝ) (min 1 δ), |P.coeff d| ≤ (K + B) * z := by
        intro z hz
        have hz0 : 0 < z := hz.1
        have hz1 : z < 1 := lt_of_lt_of_le hz.2 (min_le_left _ _)
        have hzδ : z < δ := lt_of_lt_of_le hz.2 (min_le_right _ _)
        have heval : P.eval z = P.coeff d * z ^ d +
            ∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), P.coeff j * z ^ j := by
          rw [Polynomial.eval_eq_sum_range]
          have hsplit : Finset.range (P.natDegree + 1) =
              (Finset.range d ∪ {d}) ∪ Finset.Ico (d + 1) (P.natDegree + 1) := by
            ext j
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
            omega
          rw [hsplit, Finset.sum_union, Finset.sum_union]
          · have hlow : ∑ j ∈ Finset.range d, P.coeff j * z ^ j = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [ih j (Finset.mem_range.mp hj) (lt_trans (Finset.mem_range.mp hj) hd), zero_mul]
            simp [hlow]
          · simp
          · rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hj1
            simp only [Finset.mem_Ico] at hj2
            omega
        have htail_le :
            |∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), P.coeff j * z ^ j| ≤ B * z ^ (d + 1) := by
          calc
            |∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), P.coeff j * z ^ j|
                ≤ ∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), |P.coeff j * z ^ j| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), |P.coeff j| * z ^ (d + 1) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjd : d + 1 ≤ j := (Finset.mem_Ico.mp hj).1
                rw [abs_mul, abs_pow, abs_of_pos hz0]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0.le hz1.le hjd) (abs_nonneg _)
            _ = (∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), |P.coeff j|) * z ^ (d + 1) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ B * z ^ (d + 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz0.le _)
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                  (fun _ _ _ => abs_nonneg _)
        have hcd_pow : |P.coeff d| * z ^ d ≤ K * z ^ m + B * z ^ (d + 1) := by
          have hP := hbound z ⟨hz0, hzδ⟩
          have h1 : P.coeff d * z ^ d =
              P.eval z - ∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), P.coeff j * z ^ j := by
            linarith [heval]
          calc
            |P.coeff d| * z ^ d = |P.coeff d * z ^ d| := by rw [abs_mul, abs_pow, abs_of_pos hz0]
            _ ≤ |P.eval z| + |∑ j ∈ Finset.Ico (d + 1) (P.natDegree + 1), P.coeff j * z ^ j| := by
                rw [h1]; exact abs_sub _ _
            _ ≤ K * z ^ m + B * z ^ (d + 1) := add_le_add hP htail_le
        have hzd_pos : 0 < z ^ d := pow_pos hz0 d
        have hdiv : |P.coeff d| ≤ K * z ^ (m - d) + B * z := by
          have hmul : |P.coeff d| * z ^ d ≤ (K * z ^ (m - d) + B * z) * z ^ d := by
            have hm_eq : z ^ m = z ^ (m - d) * z ^ d := by
              rw [← pow_add]; congr 1; omega
            have hd1_eq : z ^ (d + 1) = z * z ^ d := by rw [pow_succ']
            calc
              |P.coeff d| * z ^ d ≤ K * z ^ m + B * z ^ (d + 1) := hcd_pow
              _ = (K * z ^ (m - d) + B * z) * z ^ d := by rw [hm_eq, hd1_eq]; ring
          exact le_of_mul_le_mul_right hmul hzd_pos
        have hzm : z ^ (m - d) ≤ z := pow_le_of_le_one hz0.le hz1.le (by omega : m - d ≠ 0)
        calc
          |P.coeff d| ≤ K * z ^ (m - d) + B * z := hdiv
          _ ≤ K * z + B * z := add_le_add (mul_le_mul_of_nonneg_left hzm hK.le) le_rfl
          _ = (K + B) * z := by ring
      by_contra hne
      have habs_pos : 0 < |P.coeff d| := abs_pos.mpr hne
      set z₀ : ℝ := min (min (1 / 2) (δ / 2)) (|P.coeff d| / (2 * (K + B + 1)))
      have hz0_pos : 0 < z₀ := by
        dsimp [z₀]
        refine lt_min (lt_min (by norm_num) (by linarith)) (div_pos habs_pos (by linarith))
      have hz0_lt : z₀ < min 1 δ := by
        have hz12 : z₀ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hzd2 : z₀ ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        exact lt_min (by linarith) (by linarith)
      have hcontra := h_coeff_bound z₀ ⟨hz0_pos, hz0_lt⟩
      have hz0_hi : z₀ ≤ |P.coeff d| / (2 * (K + B + 1)) := min_le_right _ _
      have h1 : (K + B) * z₀ < (K + B + 1) * z₀ := by nlinarith
      have h2 : (K + B + 1) * z₀ ≤ |P.coeff d| / 2 := by
        calc
          (K + B + 1) * z₀ ≤ (K + B + 1) * (|P.coeff d| / (2 * (K + B + 1))) :=
            mul_le_mul_of_nonneg_left hz0_hi (by linarith)
          _ = |P.coeff d| / 2 := by field_simp
      linarith

private lemma genBinom_add_one_succ (x : ℝ) (n : ℕ) :
    genBinom (x + 1) (n + 1) = ((x + 1) / ((n + 1 : ℕ) : ℝ)) * genBinom x n := by
  unfold genBinom
  rw [Finset.prod_range_succ', Nat.factorial_succ]
  have hprod :
      (∏ i ∈ Finset.range n, (x + 1 - ((i + 1 : ℕ) : ℝ))) =
        ∏ i ∈ Finset.range n, (x - (i : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [hprod]
  push_cast
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hn1]
  ring

/-- Exact algebraic Wronskian determinant identity for adjacent Padé approximants:
`P_n(ν, w) Q_{n+1}(ν, w) - P_{n+1}(ν, w) Q_n(ν, w) = (2ν / (n+1)) * C(n+ν, n) * C(n-ν, n) * (1 - w)^(2n+1)`. -/
theorem pade_wronskian_identity (n : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (w : ℝ) :
    padeP n ν w * padeQ (n + 1) ν w - padeP (n + 1) ν w * padeQ n ν w =
      (2 * ν / ((n + 1 : ℕ) : ℝ)) * genBinom ((n : ℝ) + ν) n * genBinom ((n : ℝ) - ν) n *
        (1 - w) ^ (2 * n + 1) := by
  set W : Polynomial ℝ :=
    padePPoly n ν * padeQPoly (n + 1) ν - padePPoly (n + 1) ν * padeQPoly n ν
  set Z : Polynomial ℝ := W.comp (Polynomial.C 1 - Polynomial.X)
  have hdegW : W.natDegree ≤ 2 * n + 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le
        (by linarith [natDegree_padePPoly_le n ν, natDegree_padeQPoly_le (n + 1) ν])
    · exact le_trans Polynomial.natDegree_mul_le
        (by linarith [natDegree_padePPoly_le (n + 1) ν, natDegree_padeQPoly_le n ν])
  have hdeg_lin : (Polynomial.C (1 : ℝ) - Polynomial.X).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_X_le
  have hdegZ : Z.natDegree ≤ 2 * n + 1 :=
    le_trans Polynomial.natDegree_comp_le (by nlinarith)
  set K : ℝ := (2 * 4 ^ (n + 1)) * (2 ^ (n + 1) / 4 ^ n) +
    (2 * 4 ^ n) * (2 ^ (n + 2) / 4 ^ (n + 1))
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hbound : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), |Z.eval z| ≤ K * z ^ (2 * n + 1) := by
    intro z hz
    have hz0 : 0 < z := hz.1
    set w' : ℝ := 1 - z
    have hw'_half : 1 / 2 < w' := by dsimp [w']; linarith [hz.2]
    have hw'_pos : 0 < w' := by linarith
    have hw'_lt1 : w' < 1 := by dsimp [w']; linarith
    have hZ_eval : Z.eval z = padeP n ν w' * padeQ (n + 1) ν w' - padeP (n + 1) ν w' * padeQ n ν w' := by
      simp [Z, W, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, w']
    have hR0 := pade_remainder_pos_and_le (n := n) hν0 hν1 hw'_pos hw'_lt1
    have hR1 := pade_remainder_pos_and_le (n := n + 1) hν0 hν1 hw'_pos hw'_lt1
    have hQ0 := padeQ_pos_and_le (n := n) hν0 hν1 hw'_pos hw'_lt1.le
    have hQ1 := padeQ_pos_and_le (n := n + 1) hν0 hν1 hw'_pos hw'_lt1.le
    set R0 := padeP n ν w' - w' ^ ν * padeQ n ν w'
    set R1 := padeP (n + 1) ν w' - w' ^ ν * padeQ (n + 1) ν w'
    have hW_rem : Z.eval z = R0 * padeQ (n + 1) ν w' - R1 * padeQ n ν w' := by
      rw [hZ_eval]
      dsimp [R0, R1]
      ring
    have hw'_inv1 : (w' ^ (n + 1))⁻¹ ≤ 2 ^ (n + 1) := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hw'_pos _)]
      have h1 : (1 : ℝ) ≤ (2 * w') ^ (n + 1) := one_le_pow₀ (by linarith)
      rw [mul_pow] at h1
      exact h1
    have hw'_inv2 : (w' ^ (n + 2))⁻¹ ≤ 2 ^ (n + 2) := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hw'_pos _)]
      have h1 : (1 : ℝ) ≤ (2 * w') ^ (n + 2) := one_le_pow₀ (by linarith)
      rw [mul_pow] at h1
      exact h1
    have h1w' : 1 - w' = z := by dsimp [w']; ring
    have hR0_le : |R0| ≤ (2 ^ (n + 1) / 4 ^ n) * z ^ (2 * n + 1) := by
      rw [abs_of_pos hR0.1]
      have h1 := hR0.2
      rw [h1w', div_eq_mul_inv, mul_inv] at h1
      calc
        R0 ≤ z ^ (2 * n + 1) * ((4 ^ n)⁻¹ * (w' ^ (n + 1))⁻¹) := h1
        _ ≤ z ^ (2 * n + 1) * ((4 ^ n)⁻¹ * 2 ^ (n + 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw'_inv1 (by positivity))
              (pow_nonneg hz0.le _)
        _ = (2 ^ (n + 1) / 4 ^ n) * z ^ (2 * n + 1) := by rw [div_eq_mul_inv]; ring
    have hR1_le : |R1| ≤ (2 ^ (n + 2) / 4 ^ (n + 1)) * z ^ (2 * n + 1) := by
      rw [abs_of_pos hR1.1]
      have h1 := hR1.2
      rw [h1w', div_eq_mul_inv, mul_inv] at h1
      have hz_pow : z ^ (2 * (n + 1) + 1) ≤ z ^ (2 * n + 1) :=
        pow_le_pow_of_le_one hz0.le (by linarith [hz.2]) (by omega)
      calc
        R1 ≤ z ^ (2 * (n + 1) + 1) * ((4 ^ (n + 1))⁻¹ * (w' ^ (n + 2))⁻¹) := h1
        _ ≤ z ^ (2 * n + 1) * ((4 ^ (n + 1))⁻¹ * 2 ^ (n + 2)) := by
            refine mul_le_mul hz_pow (mul_le_mul_of_nonneg_left hw'_inv2 (by positivity))
              (by positivity) (pow_nonneg hz0.le _)
        _ = (2 ^ (n + 2) / 4 ^ (n + 1)) * z ^ (2 * n + 1) := by rw [div_eq_mul_inv]; ring
    calc
      |Z.eval z| = |R0 * padeQ (n + 1) ν w' - R1 * padeQ n ν w'| := by rw [hW_rem]
      _ ≤ |R0 * padeQ (n + 1) ν w'| + |R1 * padeQ n ν w'| := abs_sub _ _
      _ = |R0| * padeQ (n + 1) ν w' + |R1| * padeQ n ν w' := by
          rw [abs_mul, abs_mul, abs_of_pos hQ1.1, abs_of_pos hQ0.1]
      _ ≤ (2 ^ (n + 1) / 4 ^ n) * z ^ (2 * n + 1) * (2 * 4 ^ (n + 1)) +
            (2 ^ (n + 2) / 4 ^ (n + 1)) * z ^ (2 * n + 1) * (2 * 4 ^ n) :=
          add_le_add (mul_le_mul hR0_le hQ1.2 hQ1.1.le (by positivity))
            (mul_le_mul hR1_le hQ0.2 hQ0.1.le (by positivity))
      _ = K * z ^ (2 * n + 1) := by dsimp [K]; ring
  have hzero := poly_coeff_eq_zero_of_abs_eval_le_pow Z K (1 / 2) (2 * n + 1) hK_pos (by norm_num) hbound
  have hZ_mon : Z = Polynomial.C (Z.coeff (2 * n + 1)) * Polynomial.X ^ (2 * n + 1) := by
    ext d
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hd
    · subst hd; rfl
    · rcases lt_or_gt_of_ne hd with hlt | hgt
      · exact hzero d hlt
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegZ hgt)
  have hZ1 : Z.coeff (2 * n + 1) =
      (2 * ν / ((n + 1 : ℕ) : ℝ)) * genBinom ((n : ℝ) + ν) n * genBinom ((n : ℝ) - ν) n := by
    have hev1 : Z.eval 1 = Z.coeff (2 * n + 1) := by
      conv_lhs => rw [hZ_mon]
      simp
    have hevW0 : Z.eval 1 = W.eval 0 := by simp [Z]
    have hW0 : W.eval 0 = padeP n ν 0 * padeQ (n + 1) ν 0 - padeP (n + 1) ν 0 * padeQ n ν 0 := by
      simp [W]
    have hp0 : ∀ m : ℕ, padeP m ν 0 = genBinom ((m : ℝ) - ν) m := by
      intro m
      unfold padeP
      rw [Finset.sum_range_succ']
      simp
    have hq0 : ∀ m : ℕ, padeQ m ν 0 = genBinom ((m : ℝ) + ν) m := by
      intro m
      unfold padeQ
      rw [Finset.sum_range_succ']
      simp
    have hs1 : genBinom (((n + 1 : ℕ) : ℝ) + ν) (n + 1) =
        ((((n + 1 : ℕ) : ℝ) + ν) / ((n + 1 : ℕ) : ℝ)) * genBinom ((n : ℝ) + ν) n := by
      have h := genBinom_add_one_succ ((n : ℝ) + ν) n
      have heq1 : ((n + 1 : ℕ) : ℝ) + ν = (n : ℝ) + ν + 1 := by push_cast; ring
      have heq2 : ((n : ℝ) + ν + 1) = ((n + 1 : ℕ) : ℝ) + ν := by push_cast; ring
      rwa [heq1, ← heq2] at *
    have hs2 : genBinom (((n + 1 : ℕ) : ℝ) - ν) (n + 1) =
        ((((n + 1 : ℕ) : ℝ) - ν) / ((n + 1 : ℕ) : ℝ)) * genBinom ((n : ℝ) - ν) n := by
      have h := genBinom_add_one_succ ((n : ℝ) - ν) n
      have heq1 : ((n + 1 : ℕ) : ℝ) - ν = (n : ℝ) - ν + 1 := by push_cast; ring
      rwa [heq1]
    rw [← hev1, hevW0, hW0, hp0 n, hp0 (n + 1), hq0 n, hq0 (n + 1), hs1, hs2]
    ring
  have hev_w : W.eval w = Z.eval (1 - w) := by
    simp [Z, Polynomial.eval_comp]
  have hW_w : W.eval w = padeP n ν w * padeQ (n + 1) ν w - padeP (n + 1) ν w * padeQ n ν w := by
    simp [W]
  rw [← hW_w, hev_w]
  conv_lhs => rw [hZ_mon]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hZ1]

/-- Adjacent non-vanishing guarantee: for any `w ≠ 1`, `0 < ν < 1`, and `(p, q) ≠ (0, 0)`,
at least one of the two consecutive Padé linear forms `p * Q_n - q * P_n` is nonzero. -/
theorem pade_adjacent_nonvanishing (n : ℕ) {ν w : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hw : w ≠ 1)
    {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    (p : ℝ) * padeQ n ν w - (q : ℝ) * padeP n ν w ≠ 0 ∨
      (p : ℝ) * padeQ (n + 1) ν w - (q : ℝ) * padeP (n + 1) ν w ≠ 0 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h0, h1⟩
  have hW_ne : padeP n ν w * padeQ (n + 1) ν w - padeP (n + 1) ν w * padeQ n ν w ≠ 0 := by
    rw [pade_wronskian_identity n hν0 hν1 w]
    have hA : 0 < genBinom ((n : ℝ) + ν) n := genBinom_add_pos hν0 (le_refl n)
    have hB : 0 < genBinom ((n : ℝ) - ν) n := genBinom_sub_pos hν1 (le_refl n)
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
    positivity
  have hdet0 : (p : ℝ) * (padeP n ν w * padeQ (n + 1) ν w - padeP (n + 1) ν w * padeQ n ν w) = 0 := by
    linear_combination padeP n ν w * h1 - padeP (n + 1) ν w * h0
  have hdet1 : (q : ℝ) * (padeP n ν w * padeQ (n + 1) ν w - padeP (n + 1) ν w * padeQ n ν w) = 0 := by
    linear_combination padeQ n ν w * h1 - padeQ (n + 1) ν w * h0
  rcases hpq with hp | hq
  · have hpR : (p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
    exact hW_ne ((mul_eq_zero.mp hdet0).resolve_left hpR)
  · have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    exact hW_ne ((mul_eq_zero.mp hdet1).resolve_left hqR)

/-! ## Section C: Elementary Integer Denominator Clearing (Zero PNT) -/

/-- Exact integer denominator clearing all `(n, n)`-Padé coefficients for exponent `ν = r / k`. -/
def padeDenom (k n : ℕ) : ℕ :=
  k ^ n * ∏ p ∈ k.primeFactors, p ^ (padicValNat p n.factorial)

lemma padeDenom_pos {k : ℕ} (hk : 0 < k) (n : ℕ) : 0 < padeDenom k n := by
  unfold padeDenom
  refine mul_pos (pow_pos hk n) (Finset.prod_pos fun p hp => ?_)
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private lemma padicValNat_factorial_le (p n : ℕ) (hp : p.Prime) :
    padicValNat p n.factorial ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_factorial (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : (∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i) ≤ ∑ i ∈ Finset.Ico 1 (n + 1), n / 2 ^ i := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.div_le_div_left (Nat.pow_le_pow_left hp2 i) (pow_pos (by norm_num) i)
  have hgeo : ∀ m : ℕ, (∑ i ∈ Finset.Ico 1 (m + 1), n / 2 ^ i) ≤ n - n / 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
        have hstep : n / 2 ^ m = 2 * (n / 2 ^ (m + 1)) + (n / 2 ^ m) % 2 := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
          exact (Nat.div_add_mod (n / 2 ^ m) 2).symm
        have hle1 : n / 2 ^ (m + 1) ≤ n / 2 ^ m :=
          Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (pow_pos (by norm_num) _)
        have hle_n : n / 2 ^ m ≤ n := Nat.div_le_self n _
        omega
  exact le_trans (le_trans hsum (hgeo n)) (Nat.sub_le n _)

/-- Universal prime-factorization-free upper bound `padeDenom k n ≤ k ^ (2 * n)`. -/
theorem padeDenom_le_pow_two {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : padeDenom k n ≤ k ^ (2 * n) := by
  unfold padeDenom
  have hprod : (∏ p ∈ k.primeFactors, p ^ (padicValNat p n.factorial)) ≤ (∏ p ∈ k.primeFactors, p) ^ n := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.pow_le_pow_right hp_prime.pos (padicValNat_factorial_le p n hp_prime)
  have hrad : (∏ p ∈ k.primeFactors, p) ≤ k := by
    have hdvd : (∏ p ∈ k.primeFactors, p) ∣ k := Nat.prod_primeFactors_dvd k
    exact Nat.le_of_dvd hk hdvd
  have hrad_pow : (∏ p ∈ k.primeFactors, p) ^ n ≤ k ^ n := Nat.pow_le_pow_left hrad n
  calc
    k ^ n * ∏ p ∈ k.primeFactors, p ^ (padicValNat p n.factorial)
        ≤ k ^ n * k ^ n := Nat.mul_le_mul_left _ (le_trans hprod hrad_pow)
    _ = k ^ (2 * n) := by rw [← pow_add, two_mul]

/-- Sharp `k = 3` denominator bound `padeDenom 3 n ≤ (3 * √3)^n`. -/
theorem padeDenom_three_le (n : ℕ) : (padeDenom 3 n : ℝ) ≤ (3 * Real.sqrt 3) ^ n := by
  unfold padeDenom
  have hp3 : (3 : ℕ).primeFactors = {3} := (by norm_num : Nat.Prime 3).primeFactors
  rw [hp3, Finset.prod_singleton]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h2v : 2 * padicValNat 3 n.factorial ≤ n := by
    rw [padicValNat_factorial (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self 3 n))]
    have hsum : (∑ i ∈ Finset.Ico 1 (n + 1), (2 * (n / 3 ^ i))) ≤ n := by
      have hgeo : ∀ m : ℕ, (∑ i ∈ Finset.Ico 1 (m + 1), 2 * (n / 3 ^ i)) ≤ n - n / 3 ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
            have hstep : n / 3 ^ m = 3 * (n / 3 ^ (m + 1)) + (n / 3 ^ m) % 3 := by
              rw [pow_succ, ← Nat.div_div_eq_div_mul]
              exact (Nat.div_add_mod (n / 3 ^ m) 3).symm
            have hle1 : n / 3 ^ (m + 1) ≤ n / 3 ^ m :=
              Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (pow_pos (by norm_num) _)
            have hle_n : n / 3 ^ m ≤ n := Nat.div_le_self n _
            omega
      exact le_trans (hgeo n) (Nat.sub_le n _)
    simpa [Finset.mul_sum] using hsum
  have h3pow : (3 : ℝ) ^ (padicValNat 3 n.factorial) ≤ (Real.sqrt 3) ^ n := by
    have hsq : ((3 : ℝ) ^ (padicValNat 3 n.factorial)) ^ 2 ≤ ((Real.sqrt 3) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm (padicValNat 3 n.factorial) 2, ← pow_mul, mul_comm n 2,
        pow_mul (Real.sqrt 3) 2 n, Real.sq_sqrt (by norm_num)]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2v
    nlinarith [sq_nonneg ((3 : ℝ) ^ padicValNat 3 n.factorial),
      sq_nonneg ((Real.sqrt 3) ^ n),
      pow_nonneg (by positivity : (0 : ℝ) ≤ 3) (padicValNat 3 n.factorial),
      pow_nonneg (Real.sqrt_nonneg 3) n]
  calc
    ((3 ^ n * 3 ^ padicValNat 3 n.factorial : ℕ) : ℝ)
        = (3 : ℝ) ^ n * (3 : ℝ) ^ (padicValNat 3 n.factorial) := by push_cast; rfl
    _ ≤ (3 : ℝ) ^ n * (Real.sqrt 3) ^ n :=
        mul_le_mul_of_nonneg_left h3pow (by positivity)
    _ = (3 * Real.sqrt 3) ^ n := (mul_pow _ _ _).symm

/-- Sharp `k = 5` denominator bound `padeDenom 5 n ≤ (15 / 2)^n`. -/
theorem padeDenom_five_le (n : ℕ) : (padeDenom 5 n : ℝ) ≤ ((15 : ℝ) / 2) ^ n := by
  unfold padeDenom
  have hp5 : (5 : ℕ).primeFactors = {5} := (by norm_num : Nat.Prime 5).primeFactors
  rw [hp5, Finset.prod_singleton]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h4v : 4 * padicValNat 5 n.factorial ≤ n := by
    rw [padicValNat_factorial (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self 5 n))]
    have hsum : (∑ i ∈ Finset.Ico 1 (n + 1), (4 * (n / 5 ^ i))) ≤ n := by
      have hgeo : ∀ m : ℕ, (∑ i ∈ Finset.Ico 1 (m + 1), 4 * (n / 5 ^ i)) ≤ n - n / 5 ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
            have hstep : n / 5 ^ m = 5 * (n / 5 ^ (m + 1)) + (n / 5 ^ m) % 5 := by
              rw [pow_succ, ← Nat.div_div_eq_div_mul]
              exact (Nat.div_add_mod (n / 5 ^ m) 5).symm
            have hle1 : n / 5 ^ (m + 1) ≤ n / 5 ^ m :=
              Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (pow_pos (by norm_num) _)
            have hle_n : n / 5 ^ m ≤ n := Nat.div_le_self n _
            omega
      exact le_trans (hgeo n) (Nat.sub_le n _)
    simpa [Finset.mul_sum] using hsum
  have h5pow : (5 : ℝ) ^ (padicValNat 5 n.factorial) ≤ ((3 : ℝ) / 2) ^ n := by
    have hpow4 : ((5 : ℝ) ^ (padicValNat 5 n.factorial)) ^ 4 ≤ (((3 : ℝ) / 2) ^ n) ^ 4 := by
      rw [← pow_mul, mul_comm (padicValNat 5 n.factorial) 4, ← pow_mul, mul_comm n 4,
        pow_mul ((3 : ℝ) / 2) 4 n]
      have h5n : (5 : ℝ) ^ (4 * padicValNat 5 n.factorial) ≤ (5 : ℝ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) h4v
      have hbase : (5 : ℝ) ≤ ((3 : ℝ) / 2) ^ 4 := by norm_num
      exact le_trans h5n (pow_le_pow_left₀ (by positivity) hbase n)
    have hb : 0 ≤ ((3 : ℝ) / 2) ^ n := by positivity
    exact le_of_pow_le_pow_left₀ (by norm_num) hb hpow4
  calc
    ((5 ^ n * 5 ^ padicValNat 5 n.factorial : ℕ) : ℝ)
        = (5 : ℝ) ^ n * (5 : ℝ) ^ (padicValNat 5 n.factorial) := by push_cast; rfl
    _ ≤ (5 : ℝ) ^ n * ((3 : ℝ) / 2) ^ n :=
        mul_le_mul_of_nonneg_left h5pow (by positivity)
    _ = (5 * ((3 : ℝ) / 2)) ^ n := (mul_pow _ _ _).symm
    _ = ((15 : ℝ) / 2) ^ n := by ring_nf

private lemma count_dvd_ap_block {q k : ℕ} (hq : 0 < q) (hcop : Nat.Coprime k q)
    (a : ℤ) (start : ℕ) :
    ∃ i ∈ Finset.Ico start (start + q), (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a := by
  have : NeZero q := ⟨hq.ne'⟩
  have hunit : IsUnit ((k : ℤ) : ZMod q) := by
    have hkZ : ((k : ℤ) : ZMod q) = (k : ZMod q) := by push_cast; rfl
    rw [hkZ]
    exact (ZMod.isUnit_iff_coprime k q).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  set target : ZMod q := -((u⁻¹ : (ZMod q)ˣ) * (a : ZMod q))
  set i0 : ℕ := start + ((target.val + q - start % q) % q)
  have hi0_mem : i0 ∈ Finset.Ico start (start + q) := by
    rw [Finset.mem_Ico]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hq) start⟩
  refine ⟨i0, hi0_mem, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hi0_mod : (i0 : ZMod q) = target := by
    have hnat : i0 ≡ target.val [MOD q] := by
      dsimp [i0]
      rw [Nat.ModEq]
      have hs : start % q < q := Nat.mod_lt _ hq
      have htv : target.val < q := ZMod.val_lt target
      have heq : start % q + (target.val + q - start % q) = target.val + q := by omega
      calc
        (start + (target.val + q - start % q) % q) % q
            = (start % q + ((target.val + q - start % q) % q) % q) % q := Nat.add_mod _ _ q
        _ = ((start % q) % q + (target.val + q - start % q) % q) % q := by
            rw [Nat.mod_mod (target.val + q - start % q) q, Nat.mod_mod start q]
        _ = (start % q + (target.val + q - start % q)) % q :=
            (Nat.add_mod (start % q) (target.val + q - start % q) q).symm
        _ = (target.val + q) % q := by rw [heq]
        _ = target.val % q := Nat.add_mod_right _ q
    have hz := (ZMod.natCast_eq_natCast_iff i0 target.val q).mpr hnat
    simpa [ZMod.natCast_zmod_val] using hz
  push_cast
  rw [hi0_mod]
  dsimp [target]
  have hku : (k : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    have : (u : ZMod q) = (k : ZMod q) := by simpa using hu
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    (k : ZMod q) * -(((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (a : ZMod q)) + (a : ZMod q)
        = -(((k : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) * (a : ZMod q)) + (a : ZMod q) := by ring
    _ = -(1 * (a : ZMod q)) + (a : ZMod q) := by rw [hku]
    _ = 0 := by ring

private lemma card_dvd_ap_range {q k j : ℕ} (hq : 0 < q) (hcop : Nat.Coprime k q) (a : ℤ) :
    j / q ≤ ((Finset.range j).filter (fun i : ℕ => (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a)).card := by
  have hsub : ∀ m : ℕ,
      m ≤ ((Finset.range (m * q)).filter (fun i : ℕ => (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a)).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hdisj :
            Disjoint
              ((Finset.range (m * q)).filter (fun i : ℕ => (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a))
              ((Finset.Ico (m * q) (m * q + q)).filter (fun i : ℕ => (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
          have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi2).1).1
          omega
        have hunion :
            (Finset.range ((m + 1) * q)).filter (fun i : ℕ => (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a) =
              ((Finset.range (m * q)).filter (fun i : ℕ => (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a)) ∪
                ((Finset.Ico (m * q) (m * q + q)).filter (fun i : ℕ => (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          have hmul : (m + 1) * q = m * q + q := by ring
          omega
        obtain ⟨i0, hi0_mem, hi0_dvd⟩ := count_dvd_ap_block hq hcop a (m * q)
        have hblock_pos :
            1 ≤ ((Finset.Ico (m * q) (m * q + q)).filter (fun i : ℕ => (q : ℤ) ∣ (k : ℤ) * (i : ℤ) + a)).card :=
          Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨hi0_mem, hi0_dvd⟩⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        omega
  refine le_trans (hsub (j / q)) ?_
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  intro i hi
  rw [Finset.mem_range] at hi ⊢
  exact lt_of_lt_of_le hi (Nat.div_mul_le_self j q)

private lemma padicValNat_prod_range {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) :
    ∀ j : ℕ, (∀ i < j, 0 < f i) →
      padicValNat p (∏ i ∈ Finset.range j, f i) = ∑ i ∈ Finset.range j, padicValNat p (f i)
  | 0, _ => by simp
  | j + 1, hf => by
      have : Fact p.Prime := ⟨hp⟩
      rw [Finset.prod_range_succ, Finset.sum_range_succ, padicValNat.mul,
        padicValNat_prod_range hp f j (fun i hi => hf i (Nat.lt_succ_of_lt hi))]
      · exact (Finset.prod_pos fun i hi => hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).ne'
      · exact (hf j (Nat.lt_succ_self j)).ne'

private lemma padicValNat_factorial_le_ap_prod {p k j : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k)
    (a : ℤ) (f : ℕ → ℕ) (hf_pos : ∀ i < j, 0 < f i)
    (hf_eq : ∀ i < j, (f i : ℤ) = (k : ℤ) * (i : ℤ) + a ∨ (f i : ℤ) = -((k : ℤ) * (i : ℤ) + a)) :
    padicValNat p j.factorial ≤ padicValNat p (∏ i ∈ Finset.range j, f i) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_factorial (b := j + 1) (Nat.lt_succ_of_le (Nat.log_le_self p j)),
    padicValNat_prod_range hp f j hf_pos]
  have hstep : ∀ s ∈ Finset.Ico 1 (j + 1),
      j / p ^ s ≤ ∑ i ∈ Finset.range j, if p ^ s ∣ f i then 1 else 0 := by
    intro s _
    have hps_pos : 0 < p ^ s := pow_pos hp.pos s
    have hcop : Nat.Coprime k (p ^ s) := (hp.coprime_iff_not_dvd.mpr hpk).symm.pow_right s
    have hcard := card_dvd_ap_range (j := j) hps_pos hcop a
    have hsub_f :
        (Finset.range j).filter (fun i : ℕ => ((p ^ s : ℕ) : ℤ) ∣ (k : ℤ) * (i : ℤ) + a) ⊆
          (Finset.range j).filter (fun i : ℕ => p ^ s ∣ f i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rcases hf_eq i hi.1 with heq | heq
      · exact Int.natCast_dvd.mp (show ((p ^ s : ℕ) : ℤ) ∣ (f i : ℤ) by rw [heq]; exact hi.2)
      · exact Int.natCast_dvd.mp (show ((p ^ s : ℕ) : ℤ) ∣ (f i : ℤ) by rw [heq]; exact dvd_neg.mpr hi.2)
    have hcard' :
        j / p ^ s ≤ ∑ i ∈ Finset.range j, if p ^ s ∣ f i then 1 else 0 := by
      rw [← Finset.card_filter]
      exact le_trans hcard (Finset.card_le_card hsub_f)
    exact hcard'
  calc
    ∑ s ∈ Finset.Ico 1 (j + 1), j / p ^ s
        ≤ ∑ s ∈ Finset.Ico 1 (j + 1), ∑ i ∈ Finset.range j, if p ^ s ∣ f i then 1 else 0 :=
          Finset.sum_le_sum hstep
    _ = ∑ i ∈ Finset.range j, ∑ s ∈ Finset.Ico 1 (j + 1), if p ^ s ∣ f i then 1 else 0 :=
          Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range j, padicValNat p (f i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hij : i < j := Finset.mem_range.mp hi
          rw [← Finset.card_filter]
          have hsub :
              (Finset.Ico 1 (j + 1)).filter (fun s => p ^ s ∣ f i) ⊆
                Finset.Icc 1 (padicValNat p (f i)) := by
            intro s hs
            rw [Finset.mem_filter, Finset.mem_Ico] at hs
            rw [Finset.mem_Icc]
            refine ⟨hs.1.1, ?_⟩
            have hdvd := (padicValNat_dvd_iff (p := p) s (f i)).mp hs.2
            exact hdvd.resolve_left (hf_pos i hij).ne'
          exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Exact integrality theorem: `padeDenom k n` clears every product `C(n + r/k, j) * C(n - r/k, n - j)`. -/
theorem padeDenom_mul_coeff_int {k r n j : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) (hj : j ≤ n) :
    ∃ c : ℕ, (padeDenom k n : ℝ) * genBinom ((n : ℝ) + (r : ℝ) / k) j *
        genBinom ((n : ℝ) - (r : ℝ) / k) (n - j) = (c : ℝ) := by
  set fA : ℕ → ℕ := fun i => k * (n - i) + r
  set fB : ℕ → ℕ := fun i => k * (n - i) - r
  set Aprod : ℕ := ∏ i ∈ Finset.range j, fA i
  set Bprod : ℕ := ∏ i ∈ Finset.range (n - j), fB i
  set Ppart : ℕ := ∏ p ∈ k.primeFactors, p ^ (padicValNat p n.factorial)
  have hfA_pos : ∀ i < j, 0 < fA i := fun i _ => by dsimp [fA]; omega
  have hfB_pos : ∀ i < n - j, 0 < fB i := fun i hi => by
    have hin : i < n := by omega
    dsimp [fB]
    have h1 : k ≤ k * (n - i) := Nat.le_mul_of_pos_right k (by omega)
    omega
  have hk_pos : 0 < k := by omega
  have hPpart_pos : 0 < Ppart :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hAprod_pos : 0 < Aprod := Finset.prod_pos fun i hi => hfA_pos i (Finset.mem_range.mp hi)
  have hBprod_pos : 0 < Bprod := Finset.prod_pos fun i hi => hfB_pos i (Finset.mem_range.mp hi)
  have hdvd : j.factorial * (n - j).factorial ∣ Ppart * Aprod * Bprod := by
    have hden_pos : 0 < j.factorial * (n - j).factorial :=
      mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n - j))
    have hnum_pos : 0 < Ppart * Aprod * Bprod := mul_pos (mul_pos hPpart_pos hAprod_pos) hBprod_pos
    rw [← Nat.factorization_le_iff_dvd hden_pos.ne' hnum_pos.ne']
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      simp only [Nat.factorization_def _ hp]
      by_cases hpk : p ∣ k
      · have hpf : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk_pos.ne'⟩
        have hch_dvd : j.factorial * (n - j).factorial ∣ n.factorial :=
          ⟨n.choose j, by linarith [Nat.choose_mul_factorial_mul_factorial hj]⟩
        have h1 : padicValNat p (j.factorial * (n - j).factorial) ≤ padicValNat p n.factorial := by
          have := Nat.factorization_le_iff_dvd hden_pos.ne' (Nat.factorial_pos n).ne' |>.mpr hch_dvd p
          simpa [Nat.factorization_def _ hp] using this
        have hP_dvd : p ^ padicValNat p n.factorial ∣ Ppart :=
          Finset.dvd_prod_of_mem (fun q => q ^ padicValNat q n.factorial) hpf
        have h2 : padicValNat p n.factorial ≤ padicValNat p Ppart := by
          have := (padicValNat_dvd_iff (p := p) (padicValNat p n.factorial) Ppart).mp hP_dvd
          exact this.resolve_left hPpart_pos.ne'
        have h3 : padicValNat p Ppart ≤ padicValNat p (Ppart * Aprod * Bprod) := by
          rw [padicValNat.mul (mul_pos hPpart_pos hAprod_pos).ne' hBprod_pos.ne',
            padicValNat.mul hPpart_pos.ne' hAprod_pos.ne']
          omega
        exact le_trans h1 (le_trans h2 h3)
      · have hA_eq : ∀ i < j, (fA i : ℤ) = -((k : ℤ) * (i : ℤ) + (-((k : ℤ) * (n : ℤ) + (r : ℤ)))) := by
          intro i hi
          have hin : i ≤ n := le_trans (le_of_lt hi) hj
          dsimp [fA]
          zify [hin]
          ring
        have hB_eq : ∀ i < n - j, (fB i : ℤ) = -((k : ℤ) * (i : ℤ) + (-((k : ℤ) * (n : ℤ) - (r : ℤ)))) := by
          intro i hi
          have hin : i ≤ n := by omega
          have hle : r ≤ k * (n - i) := by
            have h1 : k ≤ k * (n - i) := Nat.le_mul_of_pos_right k (by omega)
            omega
          dsimp [fB]
          zify [hin, hle]
          ring
        have hvalA := padicValNat_factorial_le_ap_prod hp hpk (-((k : ℤ) * (n : ℤ) + (r : ℤ))) fA hfA_pos
          (fun i hi => Or.inr (hA_eq i hi))
        have hvalB := padicValNat_factorial_le_ap_prod hp hpk (-((k : ℤ) * (n : ℤ) - (r : ℤ))) fB hfB_pos
          (fun i hi => Or.inr (hB_eq i hi))
        dsimp only [Aprod, Bprod]
        rw [padicValNat.mul (Nat.factorial_pos j).ne' (Nat.factorial_pos (n - j)).ne',
          padicValNat.mul (mul_pos hPpart_pos hAprod_pos).ne' hBprod_pos.ne',
          padicValNat.mul hPpart_pos.ne' hAprod_pos.ne']
        dsimp only [Aprod, Bprod] at hvalA hvalB ⊢
        omega
    · have h0 : (j.factorial * (n - j).factorial).factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact fun hm => hp (Nat.prime_of_mem_primeFactors hm)
      rw [h0]
      exact Nat.zero_le _
  rcases hdvd with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hcR : (Ppart : ℝ) * (Aprod : ℝ) * (Bprod : ℝ) =
      (j.factorial : ℝ) * ((n - j).factorial : ℝ) * (c : ℝ) := by
    exact_mod_cast hc
  have hA_cast : (Aprod : ℝ) = (k : ℝ) ^ j * ∏ i ∈ Finset.range j, (((n : ℝ) + (r : ℝ) / k) - (i : ℝ)) := by
    dsimp [Aprod, fA]
    have hk_prod : (k : ℝ) ^ j = ∏ _i ∈ Finset.range j, (k : ℝ) := by simp
    rw [hk_prod, ← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl fun i hi => ?_
    have hin : i ≤ n := le_trans (le_of_lt (Finset.mem_range.mp hi)) hj
    rw [Nat.cast_sub hin]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    field_simp [hkR]
    ring
  have hB_cast : (Bprod : ℝ) = (k : ℝ) ^ (n - j) * ∏ i ∈ Finset.range (n - j), (((n : ℝ) - (r : ℝ) / k) - (i : ℝ)) := by
    dsimp [Bprod, fB]
    have hk_prod : (k : ℝ) ^ (n - j) = ∏ _i ∈ Finset.range (n - j), (k : ℝ) := by simp
    rw [hk_prod, ← Finset.prod_mul_distrib]
    push_cast
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_lt : i < n - j := Finset.mem_range.mp hi
    have hin : i ≤ n := by omega
    have hle : r ≤ k * (n - i) := by
      have h1 : k ≤ k * (n - i) := Nat.le_mul_of_pos_right k (by omega)
      omega
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hin]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    field_simp [hkR]
    ring
  have hk_pow : (k : ℝ) ^ n = (k : ℝ) ^ j * (k : ℝ) ^ (n - j) := by
    rw [← pow_add]
    congr 1
    omega
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  unfold padeDenom genBinom
  change ((k ^ n * Ppart : ℕ) : ℝ) * _ * _ = (c : ℝ)
  push_cast
  rw [hk_pow]
  have h1 :
      ((k : ℝ) ^ j * (k : ℝ) ^ (n - j) * (Ppart : ℝ)) *
          ((∏ i ∈ Finset.range j, ((n : ℝ) + (r : ℝ) / k - (i : ℝ))) / (j.factorial : ℝ)) *
          ((∏ i ∈ Finset.range (n - j), ((n : ℝ) - (r : ℝ) / k - (i : ℝ))) / ((n - j).factorial : ℝ)) =
        ((Ppart : ℝ) * (Aprod : ℝ) * (Bprod : ℝ)) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
    rw [hA_cast, hB_cast]
    field_simp [hjf, hnjf]
  rw [h1, hcR]
  field_simp [hjf, hnjf]

/-- Existence of exact cleared integers `(p, q)` matching `padeDenom k n * M^n * (P_n, Q_n)` at `w = m / M`. -/
theorem exists_int_pade_pair {k r m M n : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) (hM : 0 < M) :
    ∃ p q : ℕ,
      (p : ℝ) = (padeDenom k n : ℝ) * (M : ℝ) ^ n * padeP n ((r : ℝ) / k) ((m : ℝ) / M) ∧
        (q : ℝ) = (padeDenom k n : ℝ) * (M : ℝ) ^ n * padeQ n ((r : ℝ) / k) ((m : ℝ) / M) := by
  let c : ℕ → ℕ := fun j =>
    if hj : j ≤ n then Classical.choose (padeDenom_mul_coeff_int hk hr1 hrk hj) else 0
  have hc : ∀ j ≤ n,
      (padeDenom k n : ℝ) * genBinom ((n : ℝ) + (r : ℝ) / k) j *
        genBinom ((n : ℝ) - (r : ℝ) / k) (n - j) = (c j : ℝ) := by
    intro j hj
    dsimp [c]
    rw [dif_pos hj]
    exact Classical.choose_spec (padeDenom_mul_coeff_int hk hr1 hrk hj)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine ⟨∑ j ∈ Finset.range (n + 1), c j * m ^ j * M ^ (n - j),
    ∑ j ∈ Finset.range (n + 1), c (n - j) * m ^ j * M ^ (n - j), ?_, ?_⟩
  · unfold padeP
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hMn : (M : ℝ) ^ n = (M : ℝ) ^ j * (M : ℝ) ^ (n - j) := by
      rw [← pow_add]; congr 1; omega
    rw [← hc j hjn, div_pow, hMn]
    have hMj_ne : (M : ℝ) ^ j ≠ 0 := pow_ne_zero j hM_ne
    field_simp [hMj_ne]
  · unfold padeQ
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnj : n - j ≤ n := Nat.sub_le n j
    have hMn : (M : ℝ) ^ n = (M : ℝ) ^ j * (M : ℝ) ^ (n - j) := by
      rw [← pow_add]; congr 1; omega
    have hsub : n - (n - j) = j := Nat.sub_sub_self hjn
    have hcj := hc (n - j) hnj
    rw [hsub] at hcj
    rw [← hcj, div_pow, hMn]
    have hMj_ne : (M : ℝ) ^ j ≠ 0 := pow_ne_zero j hM_ne
    field_simp [hMj_ne]

/-! ## Section D: Effective Irrationality Engine and 2-Variable Thue–Baker Lower Bounds -/

/-- Generic Padé-sequence effective irrationality measure:
given `|q_n| ≤ C₁ E^n`, `|p_n - θ q_n| ≤ C₂ F^n` (`E > 1`, `0 < F < 1`), and
non-vanishing Wronskian `p_n q_{n+1} - p_{n+1} q_n ≠ 0`, every rational `p / q` (`q ≥ 1`) satisfies
`|θ - p / q| ≥ 1 / (2 C₁ E * max 1 ((2 C₂ / F)^(μ - 1)) * q^μ)` where `μ = 1 + log E / (-log F)`. -/
theorem effective_irrationality_of_pade_seq (θ C₁ E C₂ F : ℝ)
    (hC1 : 0 < C₁) (hE : 1 < E) (hC2 : 0 < C₂) (hF0 : 0 < F) (hF1 : F < 1)
    (pSeq qSeq : ℕ → ℤ)
    (hq_bound : ∀ n : ℕ, |(qSeq n : ℝ)| ≤ C₁ * E ^ n)
    (hrem_bound : ∀ n : ℕ, |(pSeq n : ℝ) - θ * (qSeq n : ℝ)| ≤ C₂ * F ^ n)
    (hwronskian : ∀ n : ℕ, pSeq n * qSeq (n + 1) - pSeq (n + 1) * qSeq n ≠ 0)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    let μ : ℝ := 1 + Real.log E / (-Real.log F)
    1 / (2 * C₁ * E * max 1 ((2 * C₂ / F) ^ (μ - 1)) * (q : ℝ) ^ μ) ≤ |θ - (p : ℝ) / (q : ℝ)| := by
  intro μ
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogE : 0 < Real.log E := Real.log_pos hE
  have hneglogF : 0 < -Real.log F := neg_pos.mpr (Real.log_neg hF0 hF1)
  have hμ_gt1 : 1 < μ := by
    dsimp [μ]
    linarith [div_pos hlogE hneglogF]
  have h_exists : ∃ n : ℕ, C₂ * F ^ n < 1 / (2 * (q : ℝ)) := by
    have hpos : 0 < 1 / (2 * C₂ * (q : ℝ)) := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hF1
    refine ⟨n, ?_⟩
    calc
      C₂ * F ^ n < C₂ * (1 / (2 * C₂ * (q : ℝ))) := mul_lt_mul_of_pos_left hn hC2
      _ = 1 / (2 * (q : ℝ)) := by field_simp [hC2.ne', hq_pos.ne']
  classical
  set n : ℕ := Nat.find h_exists
  have hn_lt : C₂ * F ^ n < 1 / (2 * (q : ℝ)) := Nat.find_spec h_exists
  have hchoose_m : ∃ m : ℕ, (m = n ∨ m = n + 1) ∧ p * qSeq m - (q : ℤ) * pSeq m ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hm0 : p * qSeq n - (q : ℤ) * pSeq n = 0 := hnone n (Or.inl rfl)
    have hm1 : p * qSeq (n + 1) - (q : ℤ) * pSeq (n + 1) = 0 := hnone (n + 1) (Or.inr rfl)
    have hq_ne : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hdet : (q : ℤ) * (pSeq n * qSeq (n + 1) - pSeq (n + 1) * qSeq n) = 0 := by
      have hA : (q : ℤ) * pSeq n = p * qSeq n := by linarith
      have hB : (q : ℤ) * pSeq (n + 1) = p * qSeq (n + 1) := by linarith
      calc
        (q : ℤ) * (pSeq n * qSeq (n + 1) - pSeq (n + 1) * qSeq n)
            = ((q : ℤ) * pSeq n) * qSeq (n + 1) - ((q : ℤ) * pSeq (n + 1)) * qSeq n := by ring
        _ = (p * qSeq n) * qSeq (n + 1) - (p * qSeq (n + 1)) * qSeq n := by rw [hA, hB]
        _ = 0 := by ring
    exact hwronskian n ((mul_eq_zero.mp hdet).resolve_left hq_ne)
  obtain ⟨m, hm_cases, hm_ne⟩ := hchoose_m
  have hint_ge1 : (1 : ℝ) ≤ |(p : ℝ) * (qSeq m : ℝ) - (q : ℝ) * (pSeq m : ℝ)| := by
    have hz : (1 : ℤ) ≤ |p * qSeq m - (q : ℤ) * pSeq m| := Int.one_le_abs hm_ne
    exact_mod_cast hz
  have hFm_le_Fn : F ^ m ≤ F ^ n := by
    rcases hm_cases with rfl | rfl
    · exact le_refl _
    · exact pow_le_pow_of_le_one hF0.le hF1.le (Nat.le_succ n)
  have hEm_le_En1 : E ^ m ≤ E ^ (n + 1) := by
    rcases hm_cases with rfl | rfl
    · exact pow_le_pow_right₀ hE.le (Nat.le_succ n)
    · exact le_refl _
  have hrem_m : |(pSeq m : ℝ) - θ * (qSeq m : ℝ)| < 1 / (2 * (q : ℝ)) := by
    calc
      |(pSeq m : ℝ) - θ * (qSeq m : ℝ)| ≤ C₂ * F ^ m := hrem_bound m
      _ ≤ C₂ * F ^ n := mul_le_mul_of_nonneg_left hFm_le_Fn hC2.le
      _ < 1 / (2 * (q : ℝ)) := hn_lt
  have hq_rem_lt : (q : ℝ) * |(pSeq m : ℝ) - θ * (qSeq m : ℝ)| < 1 / 2 := by
    calc
      (q : ℝ) * |(pSeq m : ℝ) - θ * (qSeq m : ℝ)| < (q : ℝ) * (1 / (2 * (q : ℝ))) :=
          mul_lt_mul_of_pos_left hrem_m hq_pos
      _ = 1 / 2 := by field_simp [hq_pos.ne']
  have hdecomp :
      (p : ℝ) * (qSeq m : ℝ) - (q : ℝ) * (pSeq m : ℝ) =
        (qSeq m : ℝ) * ((p : ℝ) - θ * (q : ℝ)) - (q : ℝ) * ((pSeq m : ℝ) - θ * (qSeq m : ℝ)) := by
    ring
  have htri :
      |(p : ℝ) * (qSeq m : ℝ) - (q : ℝ) * (pSeq m : ℝ)| ≤
        |(qSeq m : ℝ)| * |(p : ℝ) - θ * (q : ℝ)| + (q : ℝ) * |(pSeq m : ℝ) - θ * (qSeq m : ℝ)| := by
    rw [hdecomp]
    calc
      |(qSeq m : ℝ) * ((p : ℝ) - θ * (q : ℝ)) - (q : ℝ) * ((pSeq m : ℝ) - θ * (qSeq m : ℝ))|
          ≤ |(qSeq m : ℝ) * ((p : ℝ) - θ * (q : ℝ))| + |(q : ℝ) * ((pSeq m : ℝ) - θ * (qSeq m : ℝ))| :=
            abs_sub _ _
      _ = |(qSeq m : ℝ)| * |(p : ℝ) - θ * (q : ℝ)| + (q : ℝ) * |(pSeq m : ℝ) - θ * (qSeq m : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hq_pos]
  have hqm_prod_gt : 1 / 2 < |(qSeq m : ℝ)| * |(p : ℝ) - θ * (q : ℝ)| := by linarith
  have hqm_le : |(qSeq m : ℝ)| ≤ C₁ * E ^ (n + 1) :=
    le_trans (hq_bound m) (mul_le_mul_of_nonneg_left hEm_le_En1 hC1.le)
  have hprod_eq : |(p : ℝ) - θ * (q : ℝ)| = (q : ℝ) * |θ - (p : ℝ) / (q : ℝ)| := by
    have h_alg : (p : ℝ) - θ * (q : ℝ) = -((q : ℝ) * (θ - (p : ℝ) / (q : ℝ))) := by
      field_simp [hq_pos.ne']
      ring
    rw [h_alg, abs_neg, abs_mul, abs_of_pos hq_pos]
  rw [hprod_eq] at hqm_prod_gt
  have h_lower_En : 1 / 2 < C₁ * E ^ (n + 1) * (q : ℝ) * |θ - (p : ℝ) / (q : ℝ)| := by
    have h1 : |(qSeq m : ℝ)| * ((q : ℝ) * |θ - (p : ℝ) / (q : ℝ)|) ≤
        C₁ * E ^ (n + 1) * ((q : ℝ) * |θ - (p : ℝ) / (q : ℝ)|) :=
      mul_le_mul_of_nonneg_right hqm_le (mul_nonneg hq_pos.le (abs_nonneg _))
    linarith
  have hEn_bound : E ^ n ≤ max 1 ((2 * C₂ / F) ^ (μ - 1)) * (q : ℝ) ^ (μ - 1) := by
    by_cases hn0 : n = 0
    · rw [hn0, pow_zero]
      have h1 : (1 : ℝ) ≤ max 1 ((2 * C₂ / F) ^ (μ - 1)) := le_max_left _ _
      have h2 : (1 : ℝ) ≤ (q : ℝ) ^ (μ - 1) := Real.one_le_rpow hq_ge1 (by linarith)
      nlinarith
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hprev : ¬ C₂ * F ^ (n - 1) < 1 / (2 * (q : ℝ)) := Nat.find_min h_exists (by omega)
      have hprev_ge : 1 / (2 * (q : ℝ)) ≤ C₂ * F ^ (n - 1) := not_lt.mp hprev
      have hFinv_bound : (1 / F) ^ n ≤ (2 * C₂ / F) * (q : ℝ) := by
        have hF_pow_pos : 0 < F ^ n := pow_pos hF0 n
        have hFn_eq : F ^ n = F * F ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        have h1 : 1 ≤ 2 * (q : ℝ) * C₂ * F ^ (n - 1) := by
          have := mul_le_mul_of_nonneg_left hprev_ge (by positivity : 0 ≤ 2 * (q : ℝ))
          have hq2 : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp [hq_pos.ne']
          linarith
        have h2 : (1 / F) ^ n = (F ^ n)⁻¹ := by rw [one_div, inv_pow]
        rw [h2, inv_le_iff_one_le_mul₀ hF_pow_pos, hFn_eq]
        calc
          1 ≤ 2 * (q : ℝ) * C₂ * F ^ (n - 1) := h1
          _ = (2 * C₂ / F * (q : ℝ)) * (F * F ^ (n - 1)) := by field_simp [hF0.ne']
      have hEn_rpow : E ^ n = ((1 / F) ^ n) ^ (μ - 1) := by
        have hFinv_pos : 0 < 1 / F := by positivity
        have h_base : (1 / F) ^ (μ - 1) = E := by
          rw [← Real.exp_log hFinv_pos, ← Real.exp_mul]
          have hlog_inv : Real.log (1 / F) = -Real.log F := by rw [one_div, Real.log_inv]
          have hlogF_ne : Real.log F ≠ 0 := by linarith
          have hexp_eq : Real.log (1 / F) * (μ - 1) = Real.log E := by
            rw [hlog_inv]
            dsimp [μ]
            field_simp [hlogF_ne]
            ring
          rw [hexp_eq, Real.exp_log (by linarith : 0 < E)]
        rw [← h_base, ← Real.rpow_natCast ((1 / F) ^ (μ - 1)) n, ← Real.rpow_mul hFinv_pos.le,
          mul_comm (μ - 1) (n : ℝ), Real.rpow_mul hFinv_pos.le, Real.rpow_natCast]
      have hpow_le : ((1 / F) ^ n) ^ (μ - 1) ≤ ((2 * C₂ / F) * (q : ℝ)) ^ (μ - 1) :=
        Real.rpow_le_rpow (by positivity) hFinv_bound (by linarith)
      rw [hEn_rpow]
      calc
        ((1 / F) ^ n) ^ (μ - 1) ≤ ((2 * C₂ / F) * (q : ℝ)) ^ (μ - 1) := hpow_le
        _ = (2 * C₂ / F) ^ (μ - 1) * (q : ℝ) ^ (μ - 1) := Real.mul_rpow (by positivity) hq_pos.le
        _ ≤ max 1 ((2 * C₂ / F) ^ (μ - 1)) * (q : ℝ) ^ (μ - 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hq_pos.le _)
  set M₀ : ℝ := max 1 ((2 * C₂ / F) ^ (μ - 1))
  have hM0_pos : 0 < M₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq_pow_eq : (q : ℝ) ^ (μ - 1) * (q : ℝ) = (q : ℝ) ^ μ := by
    calc
      (q : ℝ) ^ (μ - 1) * (q : ℝ) = (q : ℝ) ^ (μ - 1) * (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (q : ℝ) ^ ((μ - 1) + 1) := (Real.rpow_add hq_pos (μ - 1) 1).symm
      _ = (q : ℝ) ^ μ := by ring_nf
  have h_upper :
      C₁ * E ^ (n + 1) * (q : ℝ) ≤ C₁ * E * M₀ * (q : ℝ) ^ μ := by
    rw [pow_succ']
    calc
      C₁ * (E * E ^ n) * (q : ℝ)
          = C₁ * E * (E ^ n * (q : ℝ)) := by ring
      _ ≤ C₁ * E * (M₀ * (q : ℝ) ^ (μ - 1) * (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEn_bound hq_pos.le) (by positivity)
      _ = C₁ * E * M₀ * ((q : ℝ) ^ (μ - 1) * (q : ℝ)) := by ring
      _ = C₁ * E * M₀ * (q : ℝ) ^ μ := by rw [hq_pow_eq]
  have h_final : 1 / 2 < (C₁ * E * M₀ * (q : ℝ) ^ μ) * |θ - (p : ℝ) / (q : ℝ)| := by
    have hmul := mul_le_mul_of_nonneg_right h_upper (abs_nonneg (θ - (p : ℝ) / (q : ℝ)))
    linarith
  have hden_pos : 0 < 2 * C₁ * E * M₀ * (q : ℝ) ^ μ := by positivity
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Explicit effective irrationality bound for `(m / M)^(r / k)` using any valid Padé denominator
growth base `γ` (`∀ n, (padeDenom k n : ℝ) ≤ γ^n`). -/
theorem effective_irrationality_rpow {k r m M : ℕ} {γ : ℝ}
    (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) (hm : 0 < m) (hmM : m < M)
    (hγ_pos : 0 < γ) (hγ_denom : ∀ n : ℕ, (padeDenom k n : ℝ) ≤ γ ^ n)
    (hF_lt1 : γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ)) < 1)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    let ν : ℝ := (r : ℝ) / k
    let θ : ℝ := ((m : ℝ) / (M : ℝ)) ^ ν
    let δ : ℝ := ((M - m : ℕ) : ℝ)
    let E : ℝ := 4 * γ * (M : ℝ)
    let F : ℝ := γ * δ ^ 2 / (4 * (m : ℝ))
    let μ : ℝ := 1 + Real.log E / (-Real.log F)
    1 / (4 * E * max 1 ((8 / (γ * δ)) ^ (μ - 1)) * (q : ℝ) ^ μ) ≤
      |θ - (p : ℝ) / (q : ℝ)| := by
  intro ν θ δ E F μ
  have hk2 : 2 ≤ k := by omega
  have hM_pos : 0 < M := lt_trans hm hmM
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact_mod_cast (by omega : 0 < M - m)
  have hν0 : 0 < ν := div_pos (by exact_mod_cast hr1) hkR
  have hν1 : ν < 1 := (div_lt_one hkR).mpr (by exact_mod_cast hrk)
  have hw0 : 0 < (m : ℝ) / (M : ℝ) := div_pos hmR hMR
  have hw1 : (m : ℝ) / (M : ℝ) < 1 := (div_lt_one hMR).mpr (by exact_mod_cast hmM)
  have hw_ne1 : (m : ℝ) / (M : ℝ) ≠ 1 := hw1.ne
  have hE_gt1 : 1 < E := by
    have hγ_ge1 : 1 ≤ γ := by
      have := hγ_denom 1
      have hpd1 : 1 ≤ padeDenom k 1 := padeDenom_pos (by omega) 1
      have hpdR : (1 : ℝ) ≤ padeDenom k 1 := by exact_mod_cast hpd1
      simpa using le_trans hpdR this
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
    dsimp [E]
    nlinarith
  have hF0 : 0 < F := by dsimp [F]; positivity
  have h_pairs : ∀ n : ℕ, ∃ pq : ℤ × ℤ,
      (pq.1 : ℝ) = (padeDenom k n : ℝ) * (M : ℝ) ^ n * padeP n ν ((m : ℝ) / M) ∧
        (pq.2 : ℝ) = (padeDenom k n : ℝ) * (M : ℝ) ^ n * padeQ n ν ((m : ℝ) / M) := by
    intro n
    obtain ⟨pn, qn, hp, hq'⟩ := exists_int_pade_pair hk2 hr1 hrk hM_pos (m := m) (n := n)
    exact ⟨(pn, qn), by simpa [ν] using hp, by simpa [ν] using hq'⟩
  choose pqSeq hpqSeq using h_pairs
  set pSeq : ℕ → ℤ := fun n => (pqSeq n).1
  set qSeq : ℕ → ℤ := fun n => (pqSeq n).2
  have hq_bound : ∀ n : ℕ, |(qSeq n : ℝ)| ≤ 2 * E ^ n := by
    intro n
    have hq_eq : (qSeq n : ℝ) = (padeDenom k n : ℝ) * (M : ℝ) ^ n * padeQ n ν ((m : ℝ) / M) :=
      (hpqSeq n).2
    have hQ := padeQ_pos_and_le (n := n) hν0 hν1 hw0 hw1.le
    have hq_pos : 0 < (qSeq n : ℝ) := by
      rw [hq_eq]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (padeDenom_pos (by omega) n)) (pow_pos hMR n)) hQ.1
    rw [abs_of_pos hq_pos, hq_eq]
    calc
      (padeDenom k n : ℝ) * (M : ℝ) ^ n * padeQ n ν ((m : ℝ) / M)
          ≤ γ ^ n * (M : ℝ) ^ n * (2 * 4 ^ n) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hγ_denom n) (pow_nonneg hMR.le n))
              hQ.2 hQ.1.le (mul_nonneg (pow_nonneg hγ_pos.le n) (pow_nonneg hMR.le n))
      _ = 2 * E ^ n := by dsimp [E]; rw [mul_pow, mul_pow]; ring
  have hrem_bound : ∀ n : ℕ, |(pSeq n : ℝ) - θ * (qSeq n : ℝ)| ≤ (δ / (m : ℝ)) * F ^ n := by
    intro n
    have hp_eq : (pSeq n : ℝ) = (padeDenom k n : ℝ) * (M : ℝ) ^ n * padeP n ν ((m : ℝ) / M) :=
      (hpqSeq n).1
    have hq_eq : (qSeq n : ℝ) = (padeDenom k n : ℝ) * (M : ℝ) ^ n * padeQ n ν ((m : ℝ) / M) :=
      (hpqSeq n).2
    have hR := pade_remainder_pos_and_le (n := n) hν0 hν1 hw0 hw1
    have hdiff_eq : (pSeq n : ℝ) - θ * (qSeq n : ℝ) =
        (padeDenom k n : ℝ) * (M : ℝ) ^ n * (padeP n ν ((m : ℝ) / M) - θ * padeQ n ν ((m : ℝ) / M)) := by
      rw [hp_eq, hq_eq]
      ring
    have hpd_pos : 0 < (padeDenom k n : ℝ) := Nat.cast_pos.mpr (padeDenom_pos (by omega) n)
    have hdiff_pos : 0 < (pSeq n : ℝ) - θ * (qSeq n : ℝ) := by
      rw [hdiff_eq]
      exact mul_pos (mul_pos hpd_pos (pow_pos hMR n)) hR.1
    rw [abs_of_pos hdiff_pos, hdiff_eq]
    have h1w : 1 - (m : ℝ) / (M : ℝ) = δ / (M : ℝ) := by
      dsimp [δ]
      rw [Nat.cast_sub hmM.le]
      field_simp [hMR.ne']
    have hR_eval :
        (M : ℝ) ^ n * ((1 - (m : ℝ) / (M : ℝ)) ^ (2 * n + 1) / (4 ^ n * ((m : ℝ) / (M : ℝ)) ^ (n + 1))) =
          (δ / (m : ℝ)) * (δ ^ 2 / (4 * (m : ℝ))) ^ n := by
      rw [h1w, div_pow, div_pow, div_pow, mul_pow, ← pow_mul]
      have hM_ne : (M : ℝ) ≠ 0 := hMR.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hmR.ne'
      have hM_pow : (M : ℝ) ^ (2 * n + 1) = (M : ℝ) ^ n * (M : ℝ) ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      have hm_pow : (m : ℝ) ^ (n + 1) = (m : ℝ) * (m : ℝ) ^ n := by rw [pow_succ']
      have hδ_pow : δ ^ (2 * n + 1) = δ * δ ^ (2 * n) := by rw [pow_succ']
      rw [hM_pow, hm_pow, hδ_pow]
      field_simp [hM_ne, hm_ne]
    have hR_le :
        (M : ℝ) ^ n * (padeP n ν ((m : ℝ) / M) - θ * padeQ n ν ((m : ℝ) / M)) ≤
          (δ / (m : ℝ)) * (δ ^ 2 / (4 * (m : ℝ))) ^ n := by
      have h1 := mul_le_mul_of_nonneg_left hR.2 (pow_nonneg hMR.le n)
      exact le_trans h1 hR_eval.le
    calc
      (padeDenom k n : ℝ) * (M : ℝ) ^ n * (padeP n ν ((m : ℝ) / M) - θ * padeQ n ν ((m : ℝ) / M))
          = (padeDenom k n : ℝ) * ((M : ℝ) ^ n * (padeP n ν ((m : ℝ) / M) - θ * padeQ n ν ((m : ℝ) / M))) := by ring
      _ ≤ γ ^ n * ((δ / (m : ℝ)) * (δ ^ 2 / (4 * (m : ℝ))) ^ n) :=
          mul_le_mul (hγ_denom n) hR_le
            (mul_nonneg (pow_nonneg hMR.le n) hR.1.le) (pow_nonneg hγ_pos.le n)
      _ = (δ / (m : ℝ)) * F ^ n := by dsimp [F]; rw [div_pow, div_pow, mul_pow]; ring
  have hwronskian : ∀ n : ℕ, pSeq n * qSeq (n + 1) - pSeq (n + 1) * qSeq n ≠ 0 := by
    intro n hzero
    have hpd0 : (padeDenom k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (padeDenom_pos (by omega) n)).ne'
    have hpd1 : (padeDenom k (n + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (padeDenom_pos (by omega) (n + 1))).ne'
    have hM0 : (M : ℝ) ^ n ≠ 0 := pow_ne_zero n hMR.ne'
    have hM1 : (M : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hMR.ne'
    have hR_zero :
        ((pSeq n : ℝ) * (qSeq (n + 1) : ℝ) - (pSeq (n + 1) : ℝ) * (qSeq n : ℝ)) = 0 := by
      exact_mod_cast hzero
    rw [(hpqSeq n).1, (hpqSeq n).2, (hpqSeq (n + 1)).1, (hpqSeq (n + 1)).2] at hR_zero
    have hfac :
        ((padeDenom k n : ℝ) * (M : ℝ) ^ n) * ((padeDenom k (n + 1) : ℝ) * (M : ℝ) ^ (n + 1)) *
            (padeP n ν ((m : ℝ) / M) * padeQ (n + 1) ν ((m : ℝ) / M) -
              padeP (n + 1) ν ((m : ℝ) / M) * padeQ n ν ((m : ℝ) / M)) = 0 := by
      linarith [hR_zero]
    have hW_zero :
        padeP n ν ((m : ℝ) / M) * padeQ (n + 1) ν ((m : ℝ) / M) -
          padeP (n + 1) ν ((m : ℝ) / M) * padeQ n ν ((m : ℝ) / M) = 0 := by
      refine (mul_eq_zero.mp hfac).resolve_left ?_
      exact mul_ne_zero (mul_ne_zero hpd0 hM0) (mul_ne_zero hpd1 hM1)
    rw [pade_wronskian_identity n hν0 hν1 ((m : ℝ) / M)] at hW_zero
    have hA : 0 < genBinom ((n : ℝ) + ν) n := genBinom_add_pos hν0 (le_refl n)
    have hB : 0 < genBinom ((n : ℝ) - ν) n := genBinom_sub_pos hν1 (le_refl n)
    have h1w : 0 < 1 - (m : ℝ) / (M : ℝ) := sub_pos.mpr hw1
    have hW_pos :
        0 < (2 * ν / ((n + 1 : ℕ) : ℝ)) * genBinom ((n : ℝ) + ν) n * genBinom ((n : ℝ) - ν) n *
          (1 - (m : ℝ) / (M : ℝ)) ^ (2 * n + 1) := by
      positivity
    linarith
  have hmain := effective_irrationality_of_pade_seq θ 2 E (δ / (m : ℝ)) F
    (by norm_num) hE_gt1 (div_pos hδ_pos hmR) hF0 hF_lt1 pSeq qSeq hq_bound hrem_bound hwronskian p q hq
  have h2C2F : 2 * (δ / (m : ℝ)) / F = 8 / (γ * δ) := by
    dsimp [F]
    field_simp [hmR.ne', hγ_pos.ne', hδ_pos.ne']
    ring
  have hden_eq :
      2 * (2 : ℝ) * E * max 1 ((2 * (δ / (m : ℝ)) / F) ^ (μ - 1)) * (q : ℝ) ^ μ =
        4 * E * max 1 ((8 / (γ * δ)) ^ (μ - 1)) * (q : ℝ) ^ μ := by
    rw [h2C2F]
    ring
  dsimp only at hmain ⊢
  rwa [hden_eq] at hmain

private lemma sub_pow_eq_mul_geom_sum_real (a b : ℝ) :
    ∀ k : ℕ, a ^ k - b ^ k = (a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)
  | 0 => by simp
  | k + 1 => by
      have ih := sub_pow_eq_mul_geom_sum_real a b k
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift :
          (∑ i ∈ Finset.range k, a ^ i * b ^ (k - i)) =
            b * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hpow : b ^ (k - i) = b * b ^ (k - 1 - i) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]
        ring
      rw [hshift, mul_add, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← ih]
      ring

/-- General effective 2-variable Thue–Baker power-difference lower bound:
for any `k ≥ 3`, `1 ≤ r < k`, `0 < m < M` (`δ = M - m`) with `F = γ δ^2 / (4 m) < 1`,
every pair of positive integers `X, Y ≥ 1` satisfies
`|(M : ℝ)^r * X^k - (m : ℝ)^r * Y^k| ≥ C_eff * Y^(k - μ)`
with completely explicit computable `(μ, C_eff)`. -/
theorem effective_thue_power_lower_bound {k r m M : ℕ} {γ : ℝ}
    (hk : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r < k) (hm : 0 < m) (hmM : m < M)
    (hγ_pos : 0 < γ) (hγ_denom : ∀ n : ℕ, (padeDenom k n : ℝ) ≤ γ ^ n)
    (hF_lt1 : γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ)) < 1)
    (X Y : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    let δ : ℝ := ((M - m : ℕ) : ℝ)
    let E : ℝ := 4 * γ * (M : ℝ)
    let F : ℝ := γ * δ ^ 2 / (4 * (m : ℝ))
    let μ : ℝ := 1 + Real.log E / (-Real.log F)
    let C_irr : ℝ := 1 / (4 * E * max 1 ((8 / (γ * δ)) ^ (μ - 1)))
    ((m : ℝ) / (M : ℝ)) ^ (((k : ℝ) - 1) * (r : ℝ) / (k : ℝ)) *
        (M : ℝ) ^ r * C_irr * (Y : ℝ) ^ ((k : ℝ) - μ)
      ≤ |(M : ℝ) ^ r * (X : ℝ) ^ k - (m : ℝ) ^ r * (Y : ℝ) ^ k| := by
  intro δ E F μ C_irr
  have hM_pos : 0 < M := lt_trans hm hmM
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hXR : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hYR : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set ν : ℝ := (r : ℝ) / k
  set θ : ℝ := ((m : ℝ) / (M : ℝ)) ^ ν
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθk : θ ^ k = (m : ℝ) ^ r / (M : ℝ) ^ r := by
    dsimp [θ, ν]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hmR hMR).le]
    have hexp : ((r : ℝ) / (k : ℝ)) * (k : ℝ) = (r : ℝ) := by field_simp [hkR.ne']
    rw [hexp, Real.rpow_natCast, div_pow]
  have h_irr := effective_irrationality_rpow hk hr1 hrk hm hmM hγ_pos hγ_denom hF_lt1 (X : ℤ) Y hY
  have h_diff_k :
      |(M : ℝ) ^ r * (X : ℝ) ^ k - (m : ℝ) ^ r * (Y : ℝ) ^ k| =
        (M : ℝ) ^ r * (Y : ℝ) ^ k * |((X : ℝ) / (Y : ℝ)) ^ k - θ ^ k| := by
    rw [hθk, div_pow]
    have h1 :
        (M : ℝ) ^ r * (X : ℝ) ^ k - (m : ℝ) ^ r * (Y : ℝ) ^ k =
          (M : ℝ) ^ r * (Y : ℝ) ^ k * ((X : ℝ) ^ k / (Y : ℝ) ^ k - (m : ℝ) ^ r / (M : ℝ) ^ r) := by
      field_simp [hMR.ne', hYR.ne']
    rw [h1, abs_mul, abs_of_pos (mul_pos (pow_pos hMR r) (pow_pos hYR k))]
  set t : ℝ := (X : ℝ) / (Y : ℝ)
  have ht_pos : 0 < t := div_pos hXR hYR
  have h_geom : t ^ k - θ ^ k = (t - θ) * ∑ i ∈ Finset.range k, t ^ i * θ ^ (k - 1 - i) :=
    sub_pow_eq_mul_geom_sum_real t θ k
  have hsum_ge : θ ^ (k - 1) ≤ ∑ i ∈ Finset.range k, t ^ i * θ ^ (k - 1 - i) := by
    have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => t ^ i * θ ^ (k - 1 - i))
      (fun i _ => mul_nonneg (pow_nonneg ht_pos.le i) (pow_nonneg hθ_pos.le _)) h0_mem
    simpa using hle
  have hθkm1 : θ ^ (k - 1) = ((m : ℝ) / (M : ℝ)) ^ (((k : ℝ) - 1) * (r : ℝ) / (k : ℝ)) := by
    dsimp [θ, ν]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hmR hMR).le, hk1]
    congr 1
    ring
  have h_pow_abs : θ ^ (k - 1) * |θ - t| ≤ |t ^ k - θ ^ k| := by
    rw [h_geom, abs_mul, abs_sub_comm t θ]
    have hsum_pos : 0 < ∑ i ∈ Finset.range k, t ^ i * θ ^ (k - 1 - i) := lt_of_lt_of_le (pow_pos hθ_pos _) hsum_ge
    rw [abs_of_pos hsum_pos]
    calc
      θ ^ (k - 1) * |θ - t| = |θ - t| * θ ^ (k - 1) := mul_comm _ _
      _ ≤ |θ - t| * ∑ i ∈ Finset.range k, t ^ i * θ ^ (k - 1 - i) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
  have hY_pow_sub : (Y : ℝ) ^ k / (Y : ℝ) ^ μ = (Y : ℝ) ^ ((k : ℝ) - μ) := by
    rw [← Real.rpow_natCast (Y : ℝ) k, ← Real.rpow_sub hYR]
  have hC_irr_eq : C_irr ≤ |θ - t| * (Y : ℝ) ^ μ := by
    have hden_pos : 0 < (Y : ℝ) ^ μ := Real.rpow_pos_of_pos hYR μ
    have h_irr' : C_irr / (Y : ℝ) ^ μ ≤ |θ - t| := by
      dsimp only at h_irr
      have hlhs :
          C_irr / (Y : ℝ) ^ μ =
            1 / (4 * (4 * γ * (M : ℝ)) *
              max 1 ((8 / (γ * ((M - m : ℕ) : ℝ))) ^ (1 + Real.log (4 * γ * (M : ℝ)) / (-Real.log (γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ)))) - 1)) *
              (Y : ℝ) ^ (1 + Real.log (4 * γ * (M : ℝ)) / (-Real.log (γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ)))))) := by
        dsimp [C_irr, E, F, μ, δ]
        ring
      rw [hlhs]
      simpa [θ, ν, t] using h_irr
    exact (div_le_iff₀ hden_pos).mp h_irr'
  have h_final :
      θ ^ (k - 1) * (M : ℝ) ^ r * C_irr * (Y : ℝ) ^ ((k : ℝ) - μ) ≤
        |(M : ℝ) ^ r * (X : ℝ) ^ k - (m : ℝ) ^ r * (Y : ℝ) ^ k| := by
    rw [h_diff_k]
    have h1 : θ ^ (k - 1) * (C_irr / (Y : ℝ) ^ μ) ≤ |t ^ k - θ ^ k| := by
      have hdiv : C_irr / (Y : ℝ) ^ μ ≤ |θ - t| := (div_le_iff₀ (Real.rpow_pos_of_pos hYR μ)).mpr hC_irr_eq
      exact le_trans (mul_le_mul_of_nonneg_left hdiv (pow_nonneg hθ_pos.le _)) h_pow_abs
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg hMR.le r) (pow_nonneg hYR.le k))
    have h_lhs_eq :
        (M : ℝ) ^ r * (Y : ℝ) ^ k * (θ ^ (k - 1) * (C_irr / (Y : ℝ) ^ μ)) =
          θ ^ (k - 1) * (M : ℝ) ^ r * C_irr * (Y : ℝ) ^ ((k : ℝ) - μ) := by
      rw [← hY_pow_sub]
      ring
    exact h_lhs_eq ▸ h2
  rwa [hθkm1] at h_final

/-- Tier 1 Benchmark 1: Explicit effective irrationality measure `μ_eff < 3` for `(729 / 730)^(1/3)`
(hence for `730^(1/3)`), proved purely via `effective_irrationality_rpow` and `padeDenom_three_le`. -/
theorem cbrt_730_729_effective_irrationality (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    let E : ℝ := 4 * (3 * Real.sqrt 3) * 730
    let F : ℝ := (3 * Real.sqrt 3) / (4 * 729)
    let μ : ℝ := 1 + Real.log E / (-Real.log F)
    μ < 2.6 ∧
      1 / (4 * E * max 1 ((8 / (3 * Real.sqrt 3)) ^ (μ - 1)) * (q : ℝ) ^ μ) ≤
        |((729 : ℝ) / 730) ^ ((1 : ℝ) / 3) - (p : ℝ) / (q : ℝ)| := by
  intro E F μ
  have hγ_pos : 0 < 3 * Real.sqrt 3 := by positivity
  have hF_lt1 : (3 * Real.sqrt 3) * ((730 - 729 : ℕ) : ℝ) ^ 2 / (4 * (729 : ℝ)) < 1 := by
    have hsq3 : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    norm_num
    linarith
  have hirr := effective_irrationality_rpow (k := 3) (r := 1) (m := 729) (M := 730)
    (γ := 3 * Real.sqrt 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hγ_pos padeDenom_three_le hF_lt1 p q hq
  have hμ_lt : μ < 2.6 := by
    have hF_pos : 0 < F := by dsimp [F]; positivity
    have h3sq : 3 * Real.sqrt 3 < 5.2 := by
      have hsq3 : (3 * Real.sqrt 3) ^ 2 = 27 := by
        calc
          (3 * Real.sqrt 3) ^ 2 = 9 * (Real.sqrt 3) ^ 2 := by ring
          _ = 9 * 3 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 27 := by norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hF_lt_1_560 : F < 1 / 560 := by
      dsimp [F]
      linarith
    have hE_lt : E < 16000 := by
      dsimp [E]
      linarith
    -- Check `E^5 < (1/F)^8` <=> `E^5 * F^8 < 1` <=> `μ < 1 + 8/5 = 2.6`:
    have hE_pos : 0 < E := by dsimp [E]; positivity
    have hpow : E ^ 5 * F ^ 8 < 1 := by
      have h1 : E ^ 5 < (16000 : ℝ) ^ 5 := pow_lt_pow_left₀ hE_lt hE_pos.le (by norm_num)
      have h2 : F ^ 8 < (1 / 560 : ℝ) ^ 8 := pow_lt_pow_left₀ hF_lt_1_560 hF_pos.le (by norm_num)
      have hnum : (16000 : ℝ) ^ 5 * (1 / 560 : ℝ) ^ 8 < 1 := by norm_num
      have hmul := mul_lt_mul'' h1 h2 (pow_pos hE_pos 5).le (pow_pos hF_pos 8).le
      linarith
    have hlog : 5 * Real.log E + 8 * Real.log F < 0 := by
      have h1 := Real.log_lt_log (by positivity) hpow
      rw [Real.log_one, Real.log_mul (pow_pos hE_pos 5).ne' (pow_pos hF_pos 8).ne',
        Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hneglogF : 0 < -Real.log F := neg_pos.mpr (Real.log_neg hF_pos (lt_trans hF_lt_1_560 (by norm_num)))
    dsimp [μ]
    have hdiv : Real.log E / (-Real.log F) < 1.6 := by
      rw [div_lt_iff₀ hneglogF]
      linarith
    linarith
  refine ⟨hμ_lt, ?_⟩
  simpa [E, F, μ] using hirr

/-- Tier 1 Benchmark 2: Explicit effective irrationality measure `μ_eff < 3.5 < 5` for `(32 / 33)^(1/5)`,
using `padeDenom_five_le` (`γ = 15 / 2`). -/
theorem fifth_root_33_32_effective_irrationality (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    let E : ℝ := 4 * ((15 : ℝ) / 2) * 33
    let F : ℝ := ((15 : ℝ) / 2) / (4 * 32)
    let μ : ℝ := 1 + Real.log E / (-Real.log F)
    μ < 3.5 ∧
      1 / (8 * E * (q : ℝ) ^ μ) ≤ |((32 : ℝ) / 33) ^ ((1 : ℝ) / 5) - (p : ℝ) / (q : ℝ)| := by
  intro E F μ
  have hirr := effective_irrationality_rpow (k := 5) (r := 1) (m := 32) (M := 33) (γ := (15 : ℝ) / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    padeDenom_five_le (by norm_num) p q hq
  have hE_pos : 0 < E := by dsimp [E]; norm_num
  have hF_pos : 0 < F := by dsimp [F]; norm_num
  have hF_lt1 : F < 1 := by dsimp [F]; norm_num
  have hneglogF : 0 < -Real.log F := neg_pos.mpr (Real.log_neg hF_pos hF_lt1)
  have hμ_gt1 : 1 < μ := by
    have hlogE : 0 < Real.log E := Real.log_pos (by dsimp [E]; norm_num)
    dsimp [μ]; linarith [div_pos hlogE hneglogF]
  have hμ_lt : μ < 3.5 := by
    -- `E = 990`, `F = 15 / 256`; check `E^2 * F^5 < 1` => `log E / (-log F) < 5/2 = 2.5` => `μ < 3.5`.
    have hpow : E ^ 2 * F ^ 5 < 1 := by
      dsimp [E, F]
      norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_one, Real.log_mul (pow_pos hE_pos 2).ne' (pow_pos hF_pos 5).ne',
      Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    dsimp [μ]
    have hdiv : Real.log E / (-Real.log F) < (5 : ℝ) / 2 :=
      (div_lt_div_iff₀ hneglogF (by norm_num)).mpr (by linarith)
    linarith
  have hmax_le : max 1 ((8 / (((15 : ℝ) / 2) * ((33 - 32 : ℕ) : ℝ))) ^ (μ - 1)) ≤ 2 := by
    refine max_le (by norm_num) ?_
    have hbase : (8 / (((15 : ℝ) / 2) * ((33 - 32 : ℕ) : ℝ))) = (16 : ℝ) / 15 := by norm_num
    rw [hbase]
    have h1 : ((16 : ℝ) / 15) ^ (μ - 1) ≤ ((16 : ℝ) / 15) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : ((16 : ℝ) / 15) ^ ((5 : ℝ) / 2) ≤ 2 := by
      have hsq : (((16 : ℝ) / 15) ^ ((5 : ℝ) / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (16 : ℝ) / 15) ((5 : ℝ) / 2)]
    exact le_trans h1 h2
  refine ⟨hμ_lt, ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ μ := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) μ
  have hirr' :
      1 / (4 * E * max 1 ((8 / (((15 : ℝ) / 2) * ((33 - 32 : ℕ) : ℝ))) ^ (μ - 1)) * (q : ℝ) ^ μ) ≤
        |((32 : ℝ) / 33) ^ ((1 : ℝ) / 5) - (p : ℝ) / (q : ℝ)| := by
    dsimp only at hirr
    simpa [E, F, μ] using hirr
  have hden_pos : 0 < 4 * E * max 1 ((8 / (((15 : ℝ) / 2) * ((33 - 32 : ℕ) : ℝ))) ^ (μ - 1)) * (q : ℝ) ^ μ := by
    have : (1 : ℝ) ≤ max 1 ((8 / (((15 : ℝ) / 2) * ((33 - 32 : ℕ) : ℝ))) ^ (μ - 1)) := le_max_left _ _
    positivity
  have hden_le :
      4 * E * max 1 ((8 / (((15 : ℝ) / 2) * ((33 - 32 : ℕ) : ℝ))) ^ (μ - 1)) * (q : ℝ) ^ μ ≤
        8 * E * (q : ℝ) ^ μ := by
    calc
      4 * E * max 1 ((8 / (((15 : ℝ) / 2) * ((33 - 32 : ℕ) : ℝ))) ^ (μ - 1)) * (q : ℝ) ^ μ
          ≤ 4 * E * 2 * (q : ℝ) ^ μ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity)) hq_pos.le
      _ = 8 * E * (q : ℝ) ^ μ := by ring
  exact le_trans (one_div_le_one_div_of_le hden_pos hden_le) hirr'

/-! ## Section E: Fixed-Base 2-Term Exponential Reduction and Modular Cascade Sieve Bridge -/

/-- Exact residue-class reduction `a * p^u = b * q^v + c` modulo `k` to a Thue equation
`(a * p^(u % k)) * X^k = (b * q^(v % k)) * Y^k + c`. -/
theorem exp_diff_mod_k_reduction {a b p q c k u v : ℕ} (hk : 1 ≤ k)
    (heq : a * p ^ u = b * q ^ v + c) :
    (a * p ^ (u % k)) * (p ^ (u / k)) ^ k =
        (b * q ^ (v % k)) * (q ^ (v / k)) ^ k + c ∧
      u % k < k ∧ v % k < k := by
  have hk_pos : 0 < k := by omega
  have hu : u = u % k + k * (u / k) := (Nat.mod_add_div u k).symm
  have hv : v = v % k + k * (v / k) := (Nat.mod_add_div v k).symm
  refine ⟨?_, Nat.mod_lt u hk_pos, Nat.mod_lt v hk_pos⟩
  calc
    (a * p ^ (u % k)) * (p ^ (u / k)) ^ k
        = a * (p ^ (u % k) * p ^ (k * (u / k))) := by rw [← pow_mul, mul_comm (u / k) k, mul_assoc]
    _ = a * p ^ (u % k + k * (u / k)) := by rw [← pow_add]
    _ = a * p ^ u := by rw [← hu]
    _ = b * q ^ v + c := heq
    _ = b * q ^ (v % k + k * (v / k)) + c := by rw [← hv]
    _ = (b * q ^ (v % k)) * (q ^ (v / k)) ^ k + c := by
        rw [pow_add, ← pow_mul, mul_comm k (v / k), mul_assoc]

/-- Binomial congruence `(m + 1)^x ≡ 1 + x * m [MOD m^2]` for all `m, x : ℕ`. -/
theorem one_add_pow_mod_sq (m : ℕ) : ∀ x : ℕ, (m + 1) ^ x ≡ 1 + x * m [MOD m ^ 2]
  | 0 => by simp [Nat.ModEq]
  | x + 1 => by
      have ih := one_add_pow_mod_sq m x
      have hmul := ih.mul_right (m + 1)
      have hid : (1 + x * m) * (m + 1) = 1 + (x + 1) * m + x * m ^ 2 := by ring
      have hadd : 1 + (x + 1) * m + x * m ^ 2 ≡ 1 + (x + 1) * m [MOD m ^ 2] := by
        rw [Nat.modEq_iff_dvd]
        exact ⟨-(x : ℤ), by push_cast; ring⟩
      rw [pow_succ, hid] at hmul
      exact hmul.trans hadd

/-- Modular cascade for consecutive bases `(m + 1)^x = m^y + c` (`y ≥ 2`, `m ≥ 2`):
forces `c ≡ 1 [MOD m]` and `x ≡ (c / m) [MOD m]`. -/
theorem consecutive_base_mod_cascade {m x y c : ℕ} (hm : 2 ≤ m) (hy : 2 ≤ y) (_hc : 1 ≤ c)
    (heq : (m + 1) ^ x = m ^ y + c) :
    c % m = 1 ∧ x % m = (c / m) % m := by
  have hm_dvd_y : m ∣ m ^ y := dvd_pow_self m (by omega)
  have hm2_dvd_y : m ^ 2 ∣ m ^ y := pow_dvd_pow m hy
  have h1 : (m + 1) ^ x ≡ 1 [MOD m] := by
    have hbase : m + 1 ≡ 1 [MOD m] := by
      rw [Nat.modEq_iff_dvd]
      exact ⟨-1, by push_cast; ring⟩
    simpa using hbase.pow x
  have h2 : m ^ y + c ≡ c [MOD m] := by
    have hy0 : m ^ y ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr hm_dvd_y
    simpa using hy0.add_right c
  have hc_mod : c ≡ 1 [MOD m] := h2.symm.trans (heq ▸ h1)
  have hc_rem : c % m = 1 := by
    rw [Nat.ModEq] at hc_mod
    simpa [Nat.mod_eq_of_lt (by omega : 1 < m)] using hc_mod
  have hc_eq : c = (c / m) * m + 1 := by
    have h := Nat.div_add_mod c m
    rw [hc_rem, mul_comm] at h
    exact h.symm
  have hsq1 : (m + 1) ^ x ≡ 1 + x * m [MOD m ^ 2] := one_add_pow_mod_sq m x
  have hsq2 : m ^ y + c ≡ 1 + (c / m) * m [MOD m ^ 2] := by
    have hy0 : m ^ y ≡ 0 [MOD m ^ 2] := Nat.modEq_zero_iff_dvd.mpr hm2_dvd_y
    have h := hy0.add_right c
    rw [zero_add] at h
    calc
      m ^ y + c ≡ c [MOD m ^ 2] := h
      _ = 1 + (c / m) * m := by conv_lhs => rw [hc_eq, add_comm]
  have hlin : 1 + x * m ≡ 1 + (c / m) * m [MOD m ^ 2] := hsq1.symm.trans (heq ▸ hsq2)
  have hmul : x * m ≡ (c / m) * m [MOD m ^ 2] := Nat.ModEq.add_left_cancel' 1 hlin
  have hdiv : x ≡ c / m [MOD m] := by
    rw [Nat.modEq_iff_dvd] at hmul ⊢
    rcases hmul with ⟨t, ht⟩
    have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hdivZ : ((c / m : ℕ) : ℤ) - (x : ℤ) = (m : ℤ) * t := by
      have ht' : ((c / m : ℕ) : ℤ) * (m : ℤ) - (x : ℤ) * (m : ℤ) = (m : ℤ) ^ 2 * t := by
        exact_mod_cast ht
      nlinarith
    exact ⟨t, hdivZ⟩
  exact ⟨hc_rem, hdiv⟩

/-- General multiplicative-order periodic sieve bridge: if `p^d₁ ≡ 1 [MOD N]` and `q^d₂ ≡ 1 [MOD N]`,
then any solution to `a * p^u = b * q^v + c` projects to `(a * p^(u % d₁)) ≡ (b * q^(v % d₂) + c) [MOD N]`. -/
theorem order_mod_periodic_sieve {N a b p q c u v d₁ d₂ : ℕ}
    (_hd1 : 1 ≤ d₁) (_hd2 : 1 ≤ d₂)
    (hp : p ^ d₁ ≡ 1 [MOD N]) (hq : q ^ d₂ ≡ 1 [MOD N])
    (heq : a * p ^ u = b * q ^ v + c) :
    a * p ^ (u % d₁) ≡ b * q ^ (v % d₂) + c [MOD N] := by
  have hu_pow : p ^ u ≡ p ^ (u % d₁) [MOD N] := by
    have hu : u = d₁ * (u / d₁) + u % d₁ := (Nat.div_add_mod u d₁).symm
    rw [hu, pow_add, pow_mul]
    have h1 := (hp.pow (u / d₁)).mul_right (p ^ (u % d₁))
    simpa using h1
  have hv_pow : q ^ v ≡ q ^ (v % d₂) [MOD N] := by
    have hv : v = d₂ * (v / d₂) + v % d₂ := (Nat.div_add_mod v d₂).symm
    rw [hv, pow_add, pow_mul]
    have h1 := (hq.pow (v / d₂)).mul_right (q ^ (v % d₂))
    simpa using h1
  have hL : a * p ^ u ≡ a * p ^ (u % d₁) [MOD N] := (Nat.ModEq.refl a).mul hu_pow
  have hR : b * q ^ v + c ≡ b * q ^ (v % d₂) + c [MOD N] :=
    ((Nat.ModEq.refl b).mul hv_pow).add_right c
  exact hL.symm.trans (heq ▸ hR)

/-- `p`-adic valuation cascade bridge: if `p^s ∣ b * q^v` and `¬ p^s ∣ c` with `s ≥ 1`,
then `v_p(a * p^u) = v_p(c)` (for prime `p`), bounding `u` whenever `p = r` and `v_p(a) = 0`. -/
theorem padic_val_cascade_bound {p a b q c u v s : ℕ} (hp : p.Prime)
    (_ha : 0 < a) (hc : 0 < c) (_hs : 1 ≤ s)
    (heq : a * p ^ u = b * q ^ v + c)
    (hbq : p ^ s ∣ b * q ^ v) (hc_ndvd : ¬ p ^ s ∣ c) :
    padicValNat p (a * p ^ u) = padicValNat p c := by
  have : Fact p.Prime := ⟨hp⟩
  have h_le : padicValNat p c ≤ padicValNat p (b * q ^ v + c) := by
    have hc_lt : padicValNat p c < s := by
      by_contra hge
      apply hc_ndvd
      exact (padicValNat_dvd_iff s c).mpr (Or.inr (not_lt.mp hge))
    have h1 : p ^ padicValNat p c ∣ c := pow_padicValNat_dvd
    have h2 : p ^ padicValNat p c ∣ b * q ^ v := dvd_trans (pow_dvd_pow p hc_lt.le) hbq
    have h3 : p ^ padicValNat p c ∣ b * q ^ v + c := dvd_add h2 h1
    have h4 := (padicValNat_dvd_iff (padicValNat p c) (b * q ^ v + c)).mp h3
    exact h4.resolve_left (by omega)
  have h_ge : padicValNat p (b * q ^ v + c) ≤ padicValNat p c := by
    by_contra hgt
    have hk_ge : padicValNat p c + 1 ≤ padicValNat p (b * q ^ v + c) := Nat.lt_of_not_ge hgt
    have hc_lt : padicValNat p c < s := by
      by_contra hge
      apply hc_ndvd
      exact (padicValNat_dvd_iff s c).mpr (Or.inr (not_lt.mp hge))
    have hd_sum : p ^ (padicValNat p c + 1) ∣ b * q ^ v + c :=
      (padicValNat_dvd_iff (padicValNat p c + 1) (b * q ^ v + c)).mpr (Or.inr hk_ge)
    have hd_bq : p ^ (padicValNat p c + 1) ∣ b * q ^ v :=
      dvd_trans (pow_dvd_pow p hc_lt) hbq
    have hd_c : p ^ (padicValNat p c + 1) ∣ c := (Nat.dvd_add_right hd_bq).mp hd_sum
    have hcontra := (padicValNat_dvd_iff (padicValNat p c + 1) c).mp hd_c
    rcases hcontra with hc0 | hbad
    · exact hc.ne' hc0
    · omega
  rw [heq]
  exact le_antisymm h_ge h_le

end EffectivePadeBaker2Var






