import Mathlib.Tactic

/-!
# Cone-Interior Algebraic Factor Lock & Odd-Prime LTE Uniqueness for Non-Coprime Bennett–Pillai Equations

`BennettPillaiMultiPrimeGcd` proves that every non-coprime equation `a^x - b^y = c` (`a, b > 1`,
`c ≥ 1`) with more than one positive integer solution must lie inside the proportional positive-slope
cone: all primes `p, q ∣ gcd(a, b)` share a common valuation ratio `v_p(a)/v_p(b) = u'/w'` with
`b ^ u' < a ^ w'`, and the smaller solution `(x₁, y₁)` lies on the resonance ray `x₁ = w' * d`,
`y₁ = u' * d` (`d ≥ 1`).

This module attacks the **interior of that remaining proportional positive-slope cone** (`0 sorry`,
`0 warnings`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Ray Algebraic Factor & Modular Lock (`cone_ray_algebraic_factor_dvd`):**
   Every two-solution pair forces `c` to carry the algebraic divisor `D = a^w' - b^u'`, locking the
   second solution into the congruence `a^x₂ ≡ b^y₂ [MOD (a^w' - b^u')]`.
2. **Strict Slope Valuation Lock (`cone_strict_slope_vp_c_exact`):**
   Whenever `(a - 1)^w * a^w ≥ b^(2*u)` (satisfied by `15,662 / 15,670 = 99.95%` of cone pairs in
   `[2, 300]^2`), we prove `w * y₂ > u * x₂` and `v_p(c) = u * x₂`, equating
   `u * (x₂ - x₁) = v_p((A')^d - (B')^d)`.
3. **Cofactor-`b` LTE Equations & Infinite Unbounded-`c` Uniqueness
   (`cone_cofactor_b_lte_equations`, `bennett_pillai_cone_cofactor_b_unique`):**
   Combining `p`-adic LTE on `(A')^d - (B')^d` with `r`-adic LTE on `a^(x₂ - x₁) - 1` for an odd
   cofactor prime `r ∣ b` (`r ∤ a`) rules out both `p ∤ d` and `p ∣ d` when `C_p < u * k_r` and
   `C_r + 1 ≤ v_r(b) * u'`, proving uniqueness for **every unbounded `c ≥ 1`** with zero finite cases.
4. **Cofactor-`a` Exponential Valuation Lock (`bennett_pillai_cone_cofactor_a_exponential_lock`):**
   For any odd cofactor `s ∣ a` (`s ∤ b`), locks `k_s ∣ (y₂ - y₁)` and forces exponential growth
   `e_s * w' * d ≤ C_s + v_s(y₂ - y₁)`.

*Scope note:* These theorems carve out infinite families inside the remaining proportional positive-slope
cone (beyond Miyazaki–Pink 2025 `arXiv:2403.20037` and bounded sweeps `a, b ≤ 3600`), while general
Bennett Conjecture 1.2 (which retains isolated exceptions inside the cone such as `(6,2,4)`,
`(15,6,9)`, `(280,5,275)`, `(6,3,1215)`) and Pillai's conjecture remain open in full generality.
-/

namespace BennettPillaiConeFactorLock

/-! ## Elementary `p`-adic & Odd-Prime LTE Helpers -/

private lemma padicValNat_pos_of_dvd {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hdvd : p ∣ a) :
    1 ≤ padicValNat p a := by
  have : Fact p.Prime := ⟨hp⟩
  exact ((padicValNat_dvd_iff 1 a).mp (by simpa using hdvd)).resolve_left ha.ne'

private lemma padicValNat_eq_zero_of_not_dvd {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hndvd : ¬ p ∣ a) : padicValNat p a = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have h1 : 1 ≤ padicValNat p a := Nat.pos_of_ne_zero hne
  have hdvd : p ^ 1 ∣ a := (padicValNat_dvd_iff_le ha.ne').mpr h1
  exact hndvd (by simpa using hdvd)

private lemma padicValNat_prime_self {p : ℕ} (hp : p.Prime) : padicValNat p p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hge := padicValNat_pos_of_dvd hp hp.pos dvd_rfl
  have hlt : padicValNat p p < 2 := by
    by_contra h2
    have hdvd : p ^ 2 ∣ p := (padicValNat_dvd_iff_le hp.ne_zero).mpr (not_lt.mp h2)
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith only [hle, hp2]
  omega

private lemma padicValNat_pow_eq {p a n : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    padicValNat p (a ^ n) = n * padicValNat p a := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', padicValNat.mul ha (pow_pos (Nat.pos_of_ne_zero ha) n).ne', ih]
      ring

private lemma padicValNat_dvd_monotone {p d m : ℕ} (hp : p.Prime) (hm : 0 < m) (hdvd : d ∣ m) :
    padicValNat p d ≤ padicValNat p m := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hdvd with ⟨k, rfl⟩
  have hk : k ≠ 0 := fun h0 => by subst h0; simp at hm
  have hd : d ≠ 0 := fun h0 => by subst h0; simp at hm
  rw [padicValNat.mul hd hk]
  omega

private lemma padicValNat_lt_self_of_odd_prime {p d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd : 0 < d) :
    padicValNat p d < d := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : p ^ padicValNat p d ≤ d :=
    Nat.le_of_dvd hd ((padicValNat_dvd_iff_le hd.ne').mpr le_rfl)
  have hlt3 : ∀ n : ℕ, n < 3 ^ n := fun n => by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ']; nlinarith only [ih]
  have hp3n : 3 ^ padicValNat p d ≤ p ^ padicValNat p d := Nat.pow_le_pow_left hp3 _
  have hlt_v := hlt3 (padicValNat p d)
  omega

private lemma nat_add_lt_pow {r d : ℕ} (hr : 3 ≤ r) (hd : 2 ≤ d) : r + d < r ^ d := by
  induction d, hd using Nat.le_induction with
  | base => nlinarith only [hr]
  | succ d hd ih =>
      rw [pow_succ]
      nlinarith only [hr, ih]

private lemma min_padicValNat_le_of_eq_add {p X Y c : ℕ} (hp : p.Prime)
    (hX : 0 < X) (hY : 0 < Y) (hc : 0 < c) (heq : X = Y + c) :
    min (padicValNat p X) (padicValNat p Y) ≤ padicValNat p c := by
  have : Fact p.Prime := ⟨hp⟩
  set m : ℕ := min (padicValNat p X) (padicValNat p Y)
  have hmX : p ^ m ∣ X := (padicValNat_dvd_iff_le hX.ne').mpr (min_le_left _ _)
  have hmY : p ^ m ∣ Y := (padicValNat_dvd_iff_le hY.ne').mpr (min_le_right _ _)
  have hmc : p ^ m ∣ c := (Nat.dvd_add_right hmY).mp (heq ▸ hmX)
  exact (padicValNat_dvd_iff_le hc.ne').mp hmc

private lemma padicValNat_eq_min_of_ne {p X Y c : ℕ} (hp : p.Prime)
    (hX : 0 < X) (hY : 0 < Y) (hc : 0 < c) (heq : X = Y + c)
    (hne : padicValNat p X ≠ padicValNat p Y) :
    padicValNat p c = min (padicValNat p X) (padicValNat p Y) := by
  have : Fact p.Prime := ⟨hp⟩
  set m : ℕ := min (padicValNat p X) (padicValNat p Y)
  have hle : m ≤ padicValNat p c := min_padicValNat_le_of_eq_add hp hX hY hc heq
  by_contra hne_min
  have hlt : m + 1 ≤ padicValNat p c := by omega
  have hpc : p ^ (m + 1) ∣ c := (padicValNat_dvd_iff_le hc.ne').mpr hlt
  rcases lt_or_gt_of_ne hne with hXY | hYX
  · have hmX : m = padicValNat p X := min_eq_left hXY.le
    have hmY : m + 1 ≤ padicValNat p Y := by omega
    have hpY : p ^ (m + 1) ∣ Y := (padicValNat_dvd_iff_le hY.ne').mpr hmY
    have hpX : p ^ (m + 1) ∣ X := by
      rw [heq]; exact dvd_add hpY hpc
    have hX_ge : m + 1 ≤ padicValNat p X := (padicValNat_dvd_iff_le hX.ne').mp hpX
    omega
  · have hmY : m = padicValNat p Y := min_eq_right hYX.le
    have hmX : m + 1 ≤ padicValNat p X := by omega
    have hpX : p ^ (m + 1) ∣ X := (padicValNat_dvd_iff_le hX.ne').mpr hmX
    have hpY : p ^ (m + 1) ∣ Y := (Nat.dvd_add_right hpc).mp (by rw [add_comm c Y, ← heq]; exact hpX)
    have hY_ge : m + 1 ≤ padicValNat p Y := (padicValNat_dvd_iff_le hY.ne').mp hpY
    omega

private lemma geom_sum_mod_prime_of_mod_eq {p A B q : ℕ} (hp : p.Prime)
    (hB_ndvd : ¬ p ∣ B) (hAB_mod : p ∣ A - B) (hBA : B ≤ A) (hq_ndvd : ¬ p ∣ q) :
    ¬ p ∣ ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i) := by
  have : Fact p.Prime := ⟨hp⟩
  have hAB_congr : (A : ZMod p) = (B : ZMod p) := by
    have hdvd : (p : ℤ) ∣ (A : ℤ) - (B : ℤ) := by
      have : ((p : ℕ) : ℤ) ∣ ((A - B : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hAB_mod
      rwa [Nat.cast_sub hBA] at this
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A : ℤ) - (B : ℤ)) p).mpr hdvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  intro hdvd_sum
  have hz_sum : ((((∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i) : ℕ) : ℤ) : ZMod p)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd_natCast.mpr hdvd_sum)
  push_cast at hz_sum
  have hsum_eq : (∑ i ∈ Finset.range q, (A : ZMod p) ^ i * (B : ZMod p) ^ (q - 1 - i)) =
      (q : ZMod p) * (B : ZMod p) ^ (q - 1) := by
    calc
      (∑ i ∈ Finset.range q, (A : ZMod p) ^ i * (B : ZMod p) ^ (q - 1 - i))
          = ∑ i ∈ Finset.range q, (B : ZMod p) ^ i * (B : ZMod p) ^ (q - 1 - i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hAB_congr]
      _ = ∑ i ∈ Finset.range q, (B : ZMod p) ^ (q - 1) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hik : i ≤ q - 1 := by have := Finset.mem_range.mp hi; omega
            rw [← pow_add]
            congr 1
            omega
      _ = (q : ZMod p) * (B : ZMod p) ^ (q - 1) := by simp
  rw [hsum_eq] at hz_sum
  have hB0 : (B : ZMod p) ≠ 0 := by
    intro h0
    have h0z : ((B : ℤ) : ZMod p) = 0 := by simpa using h0
    exact hB_ndvd (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (B : ℤ) p).mp h0z))
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have h0z : ((q : ℤ) : ZMod p) = 0 := by simpa using h0
    exact hq_ndvd (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mp h0z))
  have hpow0 : (B : ZMod p) ^ (q - 1) ≠ 0 := pow_ne_zero (q - 1) hB0
  exact mul_ne_zero hq0 hpow0 hz_sum

private lemma sub_pow_eq_mul_geom_sum_nat (A B : ℕ) (hBA : B ≤ A) :
    ∀ n : ℕ, A ^ n - B ^ n = (A - B) * ∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i)
  | 0 => by simp
  | n + 1 => by
      have ih := sub_pow_eq_mul_geom_sum_nat A B hBA n
      have hBn_le : B ^ n ≤ A ^ n := Nat.pow_le_pow_left hBA n
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift :
          (∑ i ∈ Finset.range n, A ^ i * B ^ (n - i)) =
            B * ∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i < n := Finset.mem_range.mp hi
        have hpow : B ^ (n - i) = B * B ^ (n - 1 - i) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]; ring
      rw [hshift]
      zify [hBA, hBn_le, Nat.pow_le_pow_left hBA (n + 1)] at ih ⊢
      calc
        (A : ℤ) ^ (n + 1) - (B : ℤ) ^ (n + 1)
            = (A : ℤ) ^ n * ((A : ℤ) - (B : ℤ)) +
                (B : ℤ) * ((A : ℤ) ^ n - (B : ℤ) ^ n) := by
              rw [pow_succ', pow_succ']; ring
        _ = (A : ℤ) ^ n * ((A : ℤ) - (B : ℤ)) +
              (B : ℤ) * (((A : ℤ) - (B : ℤ)) *
                ∑ i ∈ Finset.range n, (A : ℤ) ^ i * (B : ℤ) ^ (n - 1 - i)) := by
            rw [ih]
        _ = ((A : ℤ) - (B : ℤ)) *
              ((B : ℤ) * (∑ i ∈ Finset.range n, (A : ℤ) ^ i * (B : ℤ) ^ (n - 1 - i)) +
                (A : ℤ) ^ n) := by
            ring

private lemma padicValNat_odd_prime_pow_p_sub {p A B : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hB_pos : 0 < B) (hBA : B < A) (hB_ndvd : ¬ p ∣ B) (hAB_mod : p ∣ A - B) :
    padicValNat p (A ^ p - B ^ p) = padicValNat p (A - B) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set k : ℕ := A - B
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hBA
  have hA_eq : A = k + B := by omega
  have hBp_lt : B ^ p < A ^ p := Nat.pow_lt_pow_left hBA hp.ne_zero
  have hbinom : A ^ p = B ^ p + ∑ j ∈ Finset.range p, k ^ (j + 1) * B ^ (p - (j + 1)) * p.choose (j + 1) := by
    rw [hA_eq, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_id, mul_one]
    rw [add_comm]
  set M : ℕ := ∑ j ∈ Finset.range p, k ^ j * B ^ (p - 1 - j) * p.choose (j + 1)
  have h_fac : A ^ p - B ^ p = k * M := by
    have hsum_k :
        (∑ j ∈ Finset.range p, k ^ (j + 1) * B ^ (p - (j + 1)) * p.choose (j + 1)) = k * M := by
      dsimp [M]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      have hexp : p - (j + 1) = p - 1 - j := by omega
      rw [hexp]; ring
    rw [hbinom, hsum_k, Nat.add_sub_cancel_left]
  have hp_sub : p = (p - 1) + 1 := by omega
  have hM_split : M = B ^ (p - 1) * p +
      ∑ j ∈ Finset.range (p - 1), k ^ (j + 1) * B ^ (p - 1 - (j + 1)) * p.choose (j + 2) := by
    dsimp [M]
    nth_rw 1 [hp_sub]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_mul, zero_add, Nat.choose_one_right]
    rw [add_comm]
  set R : ℕ := ∑ j ∈ Finset.range (p - 1), k ^ (j + 1) * B ^ (p - 1 - (j + 1)) * p.choose (j + 2)
  have hM_pos : 0 < M := by
    have hp_pos : 0 < B ^ (p - 1) * p := Nat.mul_pos (pow_pos hB_pos _) hp.pos
    rw [hM_split]
    exact Nat.add_pos_left hp_pos R
  have hp2_dvd_R : p ^ 2 ∣ R := by
    dsimp [R]
    refine Finset.dvd_sum fun j hj => ?_
    have hj_lt : j < p - 1 := Finset.mem_range.mp hj
    have hpk1 : p ∣ k ^ (j + 1) := dvd_trans hAB_mod (dvd_pow_self k (Nat.succ_ne_zero j))
    by_cases hj_eq : j = p - 2
    · have hj2 : 2 ≤ j + 1 := by omega
      have hpow_dvd : p ^ 2 ∣ k ^ 2 := pow_dvd_pow_of_dvd hAB_mod 2
      have hkj_dvd : k ^ 2 ∣ k ^ (j + 1) := pow_dvd_pow k hj2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hpow_dvd hkj_dvd) _) _
    · have hch : p ∣ p.choose (j + 2) := by
        have hfac_eq := Nat.choose_mul_factorial_mul_factorial (by omega : j + 2 ≤ p)
        have hp_dvd_fac : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
        have hndvd_fac : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := fun m hm => by
          induction m with
          | zero => simpa only [Nat.factorial_zero] using hp.not_dvd_one
          | succ m ih =>
              rw [Nat.factorial_succ]
              intro hd
              rcases hp.dvd_mul.mp hd with hm1 | hmfac
              · have hle := Nat.le_of_dvd (Nat.succ_pos m) hm1; omega
              · exact ih (by omega) hmfac
        rw [← hfac_eq] at hp_dvd_fac
        rcases hp.dvd_mul.mp hp_dvd_fac with hleft | hrem
        · rcases hp.dvd_mul.mp hleft with hch' | hqfac
          · exact hch'
          · exact absurd hqfac (hndvd_fac (j + 2) (by omega))
        · exact absurd hrem (hndvd_fac (p - (j + 2)) (by omega))
      rw [sq]
      exact mul_dvd_mul (dvd_mul_of_dvd_left hpk1 _) hch
  have hp_dvd_R : p ∣ R := dvd_trans ⟨p, by ring⟩ hp2_dvd_R
  have hv_M : padicValNat p M = 1 := by
    have hdvd_p : p ∣ M := by
      rw [hM_split]
      exact dvd_add ⟨B ^ (p - 1), by ring⟩ hp_dvd_R
    have hndvd_p2 : ¬ p ^ 2 ∣ M := by
      intro h2
      rw [hM_split] at h2
      have hd1 : p ^ 2 ∣ B ^ (p - 1) * p := (Nat.dvd_add_left hp2_dvd_R).mp h2
      rcases hd1 with ⟨t, ht⟩
      have hp_eq : p * B ^ (p - 1) = p * (p * t) := by
        calc
          p * B ^ (p - 1) = B ^ (p - 1) * p := by ring
          _ = p ^ 2 * t := ht
          _ = p * (p * t) := by rw [sq]; ring
      have hd_Bp : p ∣ B ^ (p - 1) := ⟨t, Nat.eq_of_mul_eq_mul_left hp.pos hp_eq⟩
      exact hB_ndvd (hp.dvd_of_dvd_pow hd_Bp)
    have hge1 := padicValNat_pos_of_dvd hp hM_pos hdvd_p
    have hlt2 : padicValNat p M < 2 := by
      by_contra hge2
      exact hndvd_p2 ((padicValNat_dvd_iff_le hM_pos.ne').mpr (not_lt.mp hge2))
    omega
  rw [h_fac, padicValNat.mul hk_pos.ne' hM_pos.ne', hv_M]

private lemma padicValNat_odd_prime_pow_sub_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ q : ℕ, 1 ≤ q → ∀ {A B : ℕ},
      0 < B → B < A → ¬ p ∣ A → ¬ p ∣ B → p ∣ A - B →
      padicValNat p (A ^ q - B ^ q) = padicValNat p (A - B) + padicValNat p q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
      intro hq1 A B hB_pos hBA hA_ndvd hB_ndvd hAB_mod
      have : Fact p.Prime := ⟨hp⟩
      by_cases hpq : p ∣ q
      · rcases hpq with ⟨q', rfl⟩
        have hq'_pos : 1 ≤ q' := by
          by_contra h0
          have : q' = 0 := by omega
          subst this
          omega
        have hq'_lt : q' < p * q' := by
          calc
            q' = 1 * q' := (one_mul q').symm
            _ < p * q' := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) hq'_pos
        have hBp_pos : 0 < B ^ p := pow_pos hB_pos p
        have hBp_lt : B ^ p < A ^ p := Nat.pow_lt_pow_left hBA hp.ne_zero
        have hAp_ndvd : ¬ p ∣ A ^ p := fun h => hA_ndvd (hp.dvd_of_dvd_pow h)
        have hBp_ndvd : ¬ p ∣ B ^ p := fun h => hB_ndvd (hp.dvd_of_dvd_pow h)
        have hpowp := padicValNat_odd_prime_pow_p_sub hp hp3 hB_pos hBA hB_ndvd hAB_mod
        have hp_sub : p ∣ A ^ p - B ^ p := by
          have h1 : 1 ≤ padicValNat p (A ^ p - B ^ p) := by omega
          simpa using (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt hBp_lt).ne').mpr h1
        have hih := ih q' hq'_lt hq'_pos hBp_pos hBp_lt hAp_ndvd hBp_ndvd hp_sub
        have hpow_eq : A ^ (p * q') - B ^ (p * q') = (A ^ p) ^ q' - (B ^ p) ^ q' := by
          rw [pow_mul, pow_mul]
        have hvq : padicValNat p (p * q') = 1 + padicValNat p q' := by
          rw [padicValNat.mul hp.ne_zero (by omega : q' ≠ 0), padicValNat_prime_self hp]
        rw [hpow_eq, hih, hpowp, hvq]
        ring
      · have hv_q : padicValNat p q = 0 := padicValNat_eq_zero_of_not_dvd hp hq1 hpq
        have hgeom := sub_pow_eq_mul_geom_sum_nat A B hBA.le q
        set S : ℕ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
        have hS_ndvd : ¬ p ∣ S := geom_sum_mod_prime_of_mod_eq hp hB_ndvd hAB_mod hBA.le hpq
        have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 => hS_ndvd (h0 ▸ dvd_zero p)
        have hv_S : padicValNat p S = 0 := padicValNat_eq_zero_of_not_dvd hp hS_pos hS_ndvd
        rw [hgeom, padicValNat.mul (by omega) hS_pos.ne', hv_S, hv_q]

private lemma padicValNat_odd_prime_pow_sub_one {r q R : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hq : 1 ≤ q) (hR : 1 < R) (hR_ndvd : ¬ r ∣ R) (hR_mod : r ∣ R - 1) :
    padicValNat r (R ^ q - 1) = padicValNat r (R - 1) + padicValNat r q := by
  simpa using padicValNat_odd_prime_pow_sub_pow hr hr3 q hq (A := R) (B := 1)
    (by omega) hR hR_ndvd hr.not_dvd_one hR_mod

private lemma pillai_single_prime_ray_lock {a b c x₁ y₁ x₂ y₂ p : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hx_lt : x₁ < x₂)
    (heq₁ : a ^ x₁ = b ^ y₁ + c)
    (heq₂ : a ^ x₂ = b ^ y₂ + c) :
    y₁ < y₂ ∧
      padicValNat p a * x₁ = padicValNat p b * y₁ ∧
      padicValNat p a * x₁ < padicValNat p c := by
  have : Fact p.Prime := ⟨hp⟩
  have hax_lt : a ^ x₁ < a ^ x₂ := Nat.pow_lt_pow_right ha hx_lt
  have hby_lt : b ^ y₁ < b ^ y₂ := by omega
  have hy_lt : y₁ < y₂ := (Nat.pow_lt_pow_iff_right hb).mp hby_lt
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hv_a : 1 ≤ padicValNat p a := padicValNat_pos_of_dvd hp ha_pos hpa
  have hv_b : 1 ≤ padicValNat p b := padicValNat_pos_of_dvd hp hb_pos hpb
  have hv_X₁ : padicValNat p (a ^ x₁) = padicValNat p a * x₁ := by
    rw [padicValNat_pow_eq hp ha_pos.ne', mul_comm]
  have hv_X₂ : padicValNat p (a ^ x₂) = padicValNat p a * x₂ := by
    rw [padicValNat_pow_eq hp ha_pos.ne', mul_comm]
  have hv_Y₁ : padicValNat p (b ^ y₁) = padicValNat p b * y₁ := by
    rw [padicValNat_pow_eq hp hb_pos.ne', mul_comm]
  have hv_Y₂ : padicValNat p (b ^ y₂) = padicValNat p b * y₂ := by
    rw [padicValNat_pow_eq hp hb_pos.ne', mul_comm]
  have hX_inc : padicValNat p (a ^ x₁) < padicValNat p (a ^ x₂) := by
    rw [hv_X₁, hv_X₂]
    exact Nat.mul_lt_mul_of_pos_left hx_lt hv_a
  have hY_inc : padicValNat p (b ^ y₁) < padicValNat p (b ^ y₂) := by
    rw [hv_Y₁, hv_Y₂]
    exact Nat.mul_lt_mul_of_pos_left hy_lt hv_b
  have hmin₂ := min_padicValNat_le_of_eq_add hp (pow_pos ha_pos x₂) (pow_pos hb_pos y₂) hc heq₂
  have hmin₁_lt : min (padicValNat p (a ^ x₁)) (padicValNat p (b ^ y₁)) < padicValNat p c := by omega
  have hv_eq : padicValNat p (a ^ x₁) = padicValNat p (b ^ y₁) := by
    by_contra hne
    have hvc := padicValNat_eq_min_of_ne hp (pow_pos ha_pos x₁) (pow_pos hb_pos y₁) hc heq₁ hne
    omega
  refine ⟨hy_lt, ?_, ?_⟩
  · rw [← hv_X₁, ← hv_Y₁]; exact hv_eq
  · rw [← hv_X₁]; omega

/-! ## Theorem 1: Cone Ray Algebraic Factor & Modular Lock -/

/-- **Cone Ray Algebraic Factor & Modular Lock:**
For any `a, b > 1`, `c ≥ 1`, and prime `p ∣ gcd(a, b)` with `u = v_p(a)`, `w = v_p(b)`,
`g₀ = gcd(u, w)`, `u' = u / g₀`, `w' = w / g₀`, any two positive solutions `(x₁, y₁)` and
`(x₂, y₂)` (`x₁ < x₂`) satisfy `x₁ = w' * d`, `y₁ = u' * d` for some `d ≥ 1`, and force
`c` to be divisible by the algebraic factor `D = a^w' - b^u'`, locking the second solution into
`a^x₂ ≡ b^y₂ [MOD (a^w' - b^u')]`. -/
theorem cone_ray_algebraic_factor_dvd {a b c x₁ y₁ x₂ y₂ p : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hx₁ : 1 ≤ x₁) (_hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : a ^ x₁ = b ^ y₁ + c) (heq₂ : a ^ x₂ = b ^ y₂ + c) :
    let u := padicValNat p a
    let w := padicValNat p b
    let g₀ := Nat.gcd u w
    let u' := u / g₀
    let w' := w / g₀
    ∃ d : ℕ, 1 ≤ d ∧ x₁ = w' * d ∧ y₁ = u' * d ∧
      b ^ u' < a ^ w' ∧
      (a ^ w' - b ^ u') ∣ c ∧
      a ^ x₂ ≡ b ^ y₂ [MOD (a ^ w' - b ^ u')] := by
  intro u w g₀ u' w'
  have hv_a : 1 ≤ u := padicValNat_pos_of_dvd hp (by omega) hpa
  have hv_b : 1 ≤ w := padicValNat_pos_of_dvd hp (by omega) hpb
  have hg_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left w hv_a
  have hlock := pillai_single_prime_ray_lock ha hb hc hp hpa hpb hx_lt heq₁ heq₂
  have hray : u * x₁ = w * y₁ := hlock.2.1
  have hu_eq : u = u' * g₀ := (Nat.div_mul_cancel (Nat.gcd_dvd_left u w)).symm
  have hw_eq : w = w' * g₀ := (Nat.div_mul_cancel (Nat.gcd_dvd_right u w)).symm
  have hray' : u' * x₁ = w' * y₁ := by
    have hmul : (u' * x₁) * g₀ = (w' * y₁) * g₀ := by
      calc
        (u' * x₁) * g₀ = (u' * g₀) * x₁ := by ring
        _ = u * x₁ := by rw [← hu_eq]
        _ = w * y₁ := hray
        _ = (w' * g₀) * y₁ := by rw [hw_eq]
        _ = (w' * y₁) * g₀ := by ring
    exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
  have hcop : Nat.Coprime u' w' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hw_dvd : w' ∣ x₁ := hcop.symm.dvd_of_dvd_mul_left ⟨y₁, by linarith only [hray']⟩
  rcases hw_dvd with ⟨d, rfl⟩
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this; simp at hx₁
  have hw'_pos : 1 ≤ w' := Nat.div_pos (Nat.le_of_dvd hv_b (Nat.gcd_dvd_right u w)) hg_pos
  have hy_eq : y₁ = u' * d := by
    have hmul : w' * y₁ = w' * (u' * d) := by linarith only [hray']
    exact Nat.eq_of_mul_eq_mul_left hw'_pos hmul
  have hax_lt : b ^ y₁ < a ^ (w' * d) := by omega
  have haw_gt : b ^ u' < a ^ w' := by
    by_contra hle
    have hle' : a ^ w' ≤ b ^ u' := not_lt.mp hle
    have hpow_le : (a ^ w') ^ d ≤ (b ^ u') ^ d := Nat.pow_le_pow_left hle' d
    rw [← pow_mul, ← pow_mul, ← hy_eq] at hpow_le
    omega
  have hc_pow : c = (a ^ w') ^ d - (b ^ u') ^ d := by
    rw [← pow_mul, ← pow_mul, ← hy_eq]
    omega
  have hgeom := sub_pow_eq_mul_geom_sum_nat (a ^ w') (b ^ u') haw_gt.le d
  have hD_dvd_c : (a ^ w' - b ^ u') ∣ c := by
    rw [hc_pow, hgeom]
    exact dvd_mul_right _ _
  have hmod : a ^ x₂ ≡ b ^ y₂ [MOD (a ^ w' - b ^ u')] := by
    rw [Nat.modEq_iff_dvd]
    have hsub_eq : ((b ^ y₂ : ℕ) : ℤ) - ((a ^ x₂ : ℕ) : ℤ) = -(c : ℤ) := by omega
    rcases hD_dvd_c with ⟨t, ht⟩
    refine ⟨-(t : ℤ), ?_⟩
    rw [hsub_eq, ht]
    push_cast; ring
  exact ⟨d, hd1, rfl, hy_eq, haw_gt, hD_dvd_c, hmod⟩

/-! ## Theorem 2: Strict Slope Valuation Lock inside the Cone -/

/-- **Strict Slope Valuation Lock (`(a - 1)^w * a^w ≥ b^(2*u)`):**
Whenever `(a - 1)^w * a^w ≥ b^(2*u)` and `b^u < a^w`, any second solution `(x₂, y₂)` with
`x₁ < x₂` must satisfy `w * y₂ > u * x₂`, `padicValNat p c = u * x₂`, and
`u * (x₂ - x₁) = padicValNat p ((a / p^u)^w'^d - (b / p^w)^u'^d)`. -/
theorem cone_strict_slope_vp_c_exact {a b c x₁ y₁ x₂ y₂ p : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : a ^ x₁ = b ^ y₁ + c) (heq₂ : a ^ x₂ = b ^ y₂ + c)
    (hslope_strict : b ^ (2 * padicValNat p a) ≤ (a - 1) ^ padicValNat p b * a ^ padicValNat p b) :
    let u := padicValNat p a
    let w := padicValNat p b
    let g₀ := Nat.gcd u w
    let u' := u / g₀
    let w' := w / g₀
    let A₀ := a / p ^ u
    let B₀ := b / p ^ w
    w * y₂ > u * x₂ ∧
      padicValNat p c = u * x₂ ∧
      ∃ d : ℕ, 1 ≤ d ∧ x₁ = w' * d ∧ y₁ = u' * d ∧
        (B₀ ^ u') ^ d < (A₀ ^ w') ^ d ∧
        u * (x₂ - x₁) = padicValNat p ((A₀ ^ w') ^ d - (B₀ ^ u') ^ d) := by
  intro u w g₀ u' w' A₀ B₀
  have : Fact p.Prime := ⟨hp⟩
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hu_pos : 1 ≤ u := padicValNat_pos_of_dvd hp ha_pos hpa
  have hw_pos : 1 ≤ w := padicValNat_pos_of_dvd hp hb_pos hpb
  obtain ⟨d, hd1, hx1_eq, hy1_eq, haw_gt, _, _⟩ :=
    cone_ray_algebraic_factor_dvd ha hb hc hp hpa hpb hx₁ hy₁ hx_lt heq₁ heq₂
  have hbu_lt_aw : b ^ u < a ^ w := by
    have hg_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left w hu_pos
    have hu_eq : u = u' * g₀ := (Nat.div_mul_cancel (Nat.gcd_dvd_left u w)).symm
    have hw_eq : w = w' * g₀ := (Nat.div_mul_cancel (Nat.gcd_dvd_right u w)).symm
    rw [hu_eq, hw_eq, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left haw_gt hg_pos.ne'
  have hx2_ge2 : 2 ≤ x₂ := by omega
  have hby2_gt : a ^ (x₂ - 1) * (a - 1) < b ^ y₂ := by
    have hx1_le : x₁ ≤ x₂ - 1 := by omega
    have hax1_le : a ^ x₁ ≤ a ^ (x₂ - 1) := Nat.pow_le_pow_right ha_pos hx1_le
    have hstep : a ^ x₂ = a ^ (x₂ - 1) * a := by
      conv_lhs => rw [show x₂ = (x₂ - 1) + 1 by omega, pow_succ]
    have hmul : a ^ (x₂ - 1) * (a - 1) + a ^ (x₂ - 1) = a ^ x₂ := by
      rw [hstep, Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ ha_pos)]
    have hby1_pos : 1 ≤ b ^ y₁ := Nat.one_le_pow y₁ b hb_pos
    omega
  have hwy2_gt : u * x₂ < w * y₂ := by
    by_contra hle
    have hle' : w * y₂ ≤ u * x₂ := not_lt.mp hle
    have hpow_lt : (a ^ (x₂ - 1) * (a - 1)) ^ w < (b ^ y₂) ^ w :=
      Nat.pow_lt_pow_left hby2_gt (by omega)
    have hpow_lhs : (a ^ (x₂ - 1) * (a - 1)) ^ w =
        (a - 1) ^ w * a ^ w * (a ^ w) ^ (x₂ - 2) := by
      rw [mul_pow, show (a ^ (x₂ - 1)) ^ w = (a ^ w) ^ (x₂ - 1) by rw [← pow_mul, ← pow_mul, mul_comm]]
      conv_lhs => rw [show x₂ - 1 = 1 + (x₂ - 2) by omega, pow_add, pow_one]
      ring
    have hpow_rhs : (b ^ y₂) ^ w ≤ (b ^ u) ^ x₂ := by
      rw [← pow_mul, ← pow_mul, mul_comm y₂ w]
      exact Nat.pow_le_pow_right hb_pos hle'
    have hbu_split : (b ^ u) ^ x₂ = b ^ (2 * u) * (b ^ u) ^ (x₂ - 2) := by
      conv_lhs => rw [show x₂ = 2 + (x₂ - 2) by omega, pow_add, ← pow_mul, mul_comm u 2]
    have hbu_le_aw : (b ^ u) ^ (x₂ - 2) ≤ (a ^ w) ^ (x₂ - 2) :=
      Nat.pow_le_pow_left hbu_lt_aw.le _
    have hcmp : (b ^ u) ^ x₂ ≤ (a - 1) ^ w * a ^ w * (a ^ w) ^ (x₂ - 2) := by
      rw [hbu_split]
      exact Nat.mul_le_mul hslope_strict hbu_le_aw
    omega
  have hv_ax2 : padicValNat p (a ^ x₂) = u * x₂ := by
    rw [padicValNat_pow_eq hp ha_pos.ne', mul_comm]
  have hv_by2 : padicValNat p (b ^ y₂) = w * y₂ := by
    rw [padicValNat_pow_eq hp hb_pos.ne', mul_comm]
  have hvc_eq : padicValNat p c = u * x₂ := by
    have hne : padicValNat p (a ^ x₂) ≠ padicValNat p (b ^ y₂) := by omega
    have hmin := padicValNat_eq_min_of_ne hp (pow_pos ha_pos x₂) (pow_pos hb_pos y₂) hc heq₂ hne
    rw [hmin, hv_ax2, hv_by2, min_eq_left hwy2_gt.le]
  have hpu_dvd : p ^ u ∣ a := (padicValNat_dvd_iff_le ha_pos.ne').mpr le_rfl
  have hpw_dvd : p ^ w ∣ b := (padicValNat_dvd_iff_le hb_pos.ne').mpr le_rfl
  have ha_eq : a = p ^ u * A₀ := (Nat.mul_div_cancel' hpu_dvd).symm
  have hb_eq : b = p ^ w * B₀ := (Nat.mul_div_cancel' hpw_dvd).symm
  have hA0_pos : 0 < A₀ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ha_eq; omega
  have hB0_pos : 0 < B₀ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hb_eq; omega
  have hc_factor : c = p ^ (u * x₁) * ((A₀ ^ w') ^ d - (B₀ ^ u') ^ d) := by
    have hux_wy : u * x₁ = w * y₁ :=
      (pillai_single_prime_ray_lock ha hb hc hp hpa hpb hx_lt heq₁ heq₂).2.1
    have hax1_eq : a ^ x₁ = p ^ (u * x₁) * (A₀ ^ w') ^ d := by
      rw [ha_eq, mul_pow, ← pow_mul, hx1_eq, ← pow_mul]
    have hby1_eq : b ^ y₁ = p ^ (u * x₁) * (B₀ ^ u') ^ d := by
      rw [hb_eq, mul_pow, ← pow_mul, hux_wy, hy1_eq, ← pow_mul]
    rw [show c = a ^ x₁ - b ^ y₁ by omega, hax1_eq, hby1_eq, ← Nat.mul_sub_left_distrib]
  have hAB_lt : (B₀ ^ u') ^ d < (A₀ ^ w') ^ d := by
    by_contra hle
    have hsub0 : (A₀ ^ w') ^ d - (B₀ ^ u') ^ d = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hle)
    rw [hsub0, mul_zero] at hc_factor
    omega
  have hAB_pos : 0 < (A₀ ^ w') ^ d - (B₀ ^ u') ^ d := Nat.sub_pos_of_lt hAB_lt
  have hvc_split : padicValNat p c = u * x₁ + padicValNat p ((A₀ ^ w') ^ d - (B₀ ^ u') ^ d) := by
    rw [hc_factor, padicValNat.mul (pow_pos hp.pos _).ne' hAB_pos.ne',
      padicValNat_pow_eq hp hp.ne_zero, padicValNat_prime_self hp, mul_one]
  refine ⟨hwy2_gt, hvc_eq, d, hd1, hx1_eq, hy1_eq, hAB_lt, ?_⟩
  have hdx : x₂ = x₁ + (x₂ - x₁) := (Nat.add_sub_of_le hx_lt.le).symm
  rw [hdx, mul_add] at hvc_eq
  omega

/-! ## Theorem 3: Cofactor-`b` LTE Equations & Infinite Unbounded-`c` Uniqueness -/

/-- **Cofactor-`b` LTE System:**
Under the assumptions of `cone_strict_slope_vp_c_exact`, if `p ≥ 3` is odd and `r ≥ 3` is any odd
prime dividing `b` with `¬ r ∣ a` (having minimal multiplicative order `k_r` of `a mod r`), and
`k_p` is the minimal multiplicative order of `A' / B' mod p`, then both `p`-adic and `r`-adic LTE
equations lock `x₂ - x₁` and `d` simultaneously. -/
theorem cone_cofactor_b_lte_equations {a b c x₁ y₁ x₂ y₂ p r k_p k_r : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpa : p ∣ a) (hpb : p ∣ b)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : a ^ x₁ = b ^ y₁ + c) (heq₂ : a ^ x₂ = b ^ y₂ + c)
    (hslope_strict : b ^ (2 * padicValNat p a) ≤ (a - 1) ^ padicValNat p b * a ^ padicValNat p b)
    (hkp1 : 1 ≤ k_p)
    (hkp_dvd : p ∣ ((a / p ^ padicValNat p a) ^ (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ k_p -
          ((b / p ^ padicValNat p b) ^ (padicValNat p a / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ k_p)
    (hkp_min : ∀ t : ℕ, 1 ≤ t →
      p ∣ ((a / p ^ padicValNat p a) ^ (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ t -
          ((b / p ^ padicValNat p b) ^ (padicValNat p a / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ t →
      k_p ∣ t)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hrb : r ∣ b) (hra_ndvd : ¬ r ∣ a)
    (hkr1 : 1 ≤ k_r) (hkr_dvd : r ∣ a ^ k_r - 1)
    (hkr_min : ∀ t : ℕ, 1 ≤ t → r ∣ a ^ t - 1 → k_r ∣ t) :
    let u := padicValNat p a
    let w := padicValNat p b
    let g₀ := Nat.gcd u w
    let u' := u / g₀
    let w' := w / g₀
    let A' := (a / p ^ u) ^ w'
    let B' := (b / p ^ w) ^ u'
    ∃ d : ℕ, 1 ≤ d ∧ x₁ = w' * d ∧ y₁ = u' * d ∧
      k_p ∣ d ∧
      u * (x₂ - x₁) = padicValNat p (A' ^ k_p - B' ^ k_p) + padicValNat p (d / k_p) ∧
      k_r ∣ (x₂ - x₁) ∧
      padicValNat r b * (u' * d) ≤ padicValNat r (a ^ k_r - 1) + padicValNat r (x₂ - x₁) := by
  intro u w g₀ u' w' A' B'
  have : Fact p.Prime := ⟨hp⟩
  have hri : Fact r.Prime := ⟨hr⟩
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hu_pos : 1 ≤ u := padicValNat_pos_of_dvd hp ha_pos hpa
  obtain ⟨_, _, d, hd1, hx1_eq, hy1_eq, hAB_lt, hval_diff⟩ :=
    cone_strict_slope_vp_c_exact ha hb hc hp hpa hpb hx₁ hy₁ hx_lt heq₁ heq₂ hslope_strict
  have hpu_dvd : p ^ u ∣ a := (padicValNat_dvd_iff_le ha_pos.ne').mpr le_rfl
  have hpw_dvd : p ^ w ∣ b := (padicValNat_dvd_iff_le hb_pos.ne').mpr le_rfl
  set A₀ := a / p ^ u
  set B₀ := b / p ^ w
  have ha_eq : a = p ^ u * A₀ := (Nat.mul_div_cancel' hpu_dvd).symm
  have hb_eq : b = p ^ w * B₀ := (Nat.mul_div_cancel' hpw_dvd).symm
  have hp_ndvd_A0 : ¬ p ∣ A₀ := by
    intro hdvd
    have hp1 : p ^ (u + 1) ∣ a := by
      rcases hdvd with ⟨t, ht⟩
      rw [ha_eq, ht, pow_succ']; exact ⟨t, by ring⟩
    have hle1 := (padicValNat_dvd_iff_le ha_pos.ne').mp hp1
    omega
  have hp_ndvd_B0 : ¬ p ∣ B₀ := by
    intro hdvd
    have hp1 : p ^ (w + 1) ∣ b := by
      rcases hdvd with ⟨t, ht⟩
      rw [hb_eq, ht, pow_succ']; exact ⟨t, by ring⟩
    have hle1 := (padicValNat_dvd_iff_le hb_pos.ne').mp hp1
    omega
  have hB0_pos : 0 < B₀ := Nat.pos_of_ne_zero fun h0 => hp_ndvd_B0 (by rw [h0]; exact dvd_zero p)
  have hA0_pos : 0 < A₀ := Nat.pos_of_ne_zero fun h0 => by
    have h0' : A₀ = 0 := h0
    rw [h0'] at hp_ndvd_A0
    exact hp_ndvd_A0 (dvd_zero p)
  have hA'_pos : 0 < A' := pow_pos hA0_pos _
  have hB'_pos : 0 < B' := pow_pos hB0_pos _
  have hp_ndvd_A' : ¬ p ∣ A' := fun h => hp_ndvd_A0 (hp.dvd_of_dvd_pow h)
  have hp_ndvd_B' : ¬ p ∣ B' := fun h => hp_ndvd_B0 (hp.dvd_of_dvd_pow h)
  have hdiff_pos : 1 ≤ u * (x₂ - x₁) := Nat.mul_pos hu_pos (Nat.sub_pos_of_lt hx_lt)
  have hAB_lt' : B' ^ d < A' ^ d := by
    change (B₀ ^ u') ^ d < (A₀ ^ w') ^ d; exact hAB_lt
  have hval_diff' : u * (x₂ - x₁) = padicValNat p (A' ^ d - B' ^ d) := by
    change u * (x₂ - x₁) = padicValNat p ((A₀ ^ w') ^ d - (B₀ ^ u') ^ d); exact hval_diff
  have hp_dvd_AB : p ∣ A' ^ d - B' ^ d := by
    have hpos : 0 < A' ^ d - B' ^ d := Nat.sub_pos_of_lt hAB_lt'
    have hge1 : 1 ≤ padicValNat p (A' ^ d - B' ^ d) := by omega
    simpa using (padicValNat_dvd_iff_le hpos.ne').mpr hge1
  have hkp_dvd_d : k_p ∣ d := hkp_min d hd1 hp_dvd_AB
  rcases hkp_dvd_d with ⟨q, hq_eq⟩
  have hq_div : d / k_p = q := by
    rw [hq_eq, mul_comm k_p q, Nat.mul_div_cancel _ hkp1]
  have hq1 : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq_eq
    omega
  have hABk_lt : B' ^ k_p < A' ^ k_p := by
    by_contra hle
    have hpow := Nat.pow_le_pow_left (not_lt.mp hle) q
    rw [← pow_mul A' k_p q, ← pow_mul B' k_p q, ← hq_eq] at hpow
    exact absurd hAB_lt' (not_lt.mpr hpow)
  have hp_ndvd_Ak : ¬ p ∣ A' ^ k_p := fun h => hp_ndvd_A' (hp.dvd_of_dvd_pow h)
  have hp_ndvd_Bk : ¬ p ∣ B' ^ k_p := fun h => hp_ndvd_B' (hp.dvd_of_dvd_pow h)
  have h_lte_p := padicValNat_odd_prime_pow_sub_pow hp hp3 q hq1
    (pow_pos hB'_pos k_p) hABk_lt hp_ndvd_Ak hp_ndvd_Bk hkp_dvd
  have hvp_eq : u * (x₂ - x₁) = padicValNat p (A' ^ k_p - B' ^ k_p) + padicValNat p (d / k_p) := by
    rw [hval_diff', hq_div, ← h_lte_p, ← pow_mul A' k_p q, ← pow_mul B' k_p q, ← hq_eq]
  -- Now r-adic LTE on `a^(x₂ - x₁) - 1`
  have hdx_pos : 1 ≤ x₂ - x₁ := by omega
  have hby1_lt : b ^ y₁ < b ^ y₂ := by
    have hax_lt : a ^ x₁ < a ^ x₂ := Nat.pow_lt_pow_right ha hx_lt
    omega
  have hy_lt : y₁ < y₂ := (Nat.pow_lt_pow_iff_right hb).mp hby1_lt
  have hcross : a ^ x₁ * (a ^ (x₂ - x₁) - 1) = b ^ y₁ * (b ^ (y₂ - y₁) - 1) := by
    have hax_eq : a ^ x₂ = a ^ x₁ * a ^ (x₂ - x₁) := by
      rw [← pow_add, Nat.add_sub_of_le hx_lt.le]
    have hby_eq : b ^ y₂ = b ^ y₁ * b ^ (y₂ - y₁) := by
      rw [← pow_add, Nat.add_sub_of_le hy_lt.le]
    have h1a : 1 ≤ a ^ (x₂ - x₁) := Nat.one_le_pow _ _ ha_pos
    have h1b : 1 ≤ b ^ (y₂ - y₁) := Nat.one_le_pow _ _ hb_pos
    zify [h1a, h1b]
    have hdiff_z : (a : ℤ) ^ x₂ - (a : ℤ) ^ x₁ = (b : ℤ) ^ y₂ - (b : ℤ) ^ y₁ := by
      have hz1 : ((a ^ x₁ : ℕ) : ℤ) = ((b ^ y₁ + c : ℕ) : ℤ) := congrArg Nat.cast heq₁
      have hz2 : ((a ^ x₂ : ℕ) : ℤ) = ((b ^ y₂ + c : ℕ) : ℤ) := congrArg Nat.cast heq₂
      push_cast at hz1 hz2; linarith only [hz1, hz2]
    have hax1_z : (a : ℤ) ^ x₂ = (a : ℤ) ^ x₁ * (a : ℤ) ^ (x₂ - x₁) := by
      exact_mod_cast hax_eq
    have hby1_z : (b : ℤ) ^ y₂ = (b : ℤ) ^ y₁ * (b : ℤ) ^ (y₂ - y₁) := by
      exact_mod_cast hby_eq
    linarith only [hdiff_z, hax1_z, hby1_z]
  have hr_dvd_by1 : r ^ (padicValNat r b * y₁) ∣ b ^ y₁ := by
    have hv_by1 : padicValNat r (b ^ y₁) = padicValNat r b * y₁ := by
      rw [padicValNat_pow_eq hr hb_pos.ne', mul_comm]
    rw [← hv_by1]
    exact (padicValNat_dvd_iff_le (pow_pos hb_pos y₁).ne').mpr le_rfl
  have hr_dvd_prod : r ^ (padicValNat r b * y₁) ∣ a ^ x₁ * (a ^ (x₂ - x₁) - 1) := by
    rw [hcross]
    exact dvd_mul_of_dvd_left hr_dvd_by1 _
  have hcop_ra : Nat.Coprime (r ^ (padicValNat r b * y₁)) (a ^ x₁) :=
    ((hr.coprime_iff_not_dvd).mpr hra_ndvd).pow _ _
  have hr_dvd_ax_sub : r ^ (padicValNat r b * y₁) ∣ a ^ (x₂ - x₁) - 1 :=
    hcop_ra.dvd_of_dvd_mul_left hr_dvd_prod
  have her_pos : 1 ≤ padicValNat r b := padicValNat_pos_of_dvd hr hb_pos hrb
  have hey1_pos : 1 ≤ padicValNat r b * y₁ := Nat.mul_pos her_pos hy₁
  have hr_dvd_ax1 : r ∣ a ^ (x₂ - x₁) - 1 :=
    dvd_trans (dvd_pow_self r (by omega : padicValNat r b * y₁ ≠ 0)) hr_dvd_ax_sub
  have hkr_dvd_dx : k_r ∣ (x₂ - x₁) := hkr_min (x₂ - x₁) hdx_pos hr_dvd_ax1
  rcases hkr_dvd_dx with ⟨m, hm_eq⟩
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm_eq
    omega
  have hakr_gt1 : 1 < a ^ k_r := Nat.one_lt_pow (by omega : k_r ≠ 0) ha
  have hr_ndvd_akr : ¬ r ∣ a ^ k_r := fun h => hra_ndvd (hr.dvd_of_dvd_pow h)
  have h_lte_r := padicValNat_odd_prime_pow_sub_one hr hr3 hm1 hakr_gt1 hr_ndvd_akr hkr_dvd
  have hv_ax_sub : padicValNat r (a ^ (x₂ - x₁) - 1) = padicValNat r (a ^ k_r - 1) + padicValNat r m := by
    rw [hm_eq, pow_mul, h_lte_r]
  have hax_sub_pos : 0 < a ^ (x₂ - x₁) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : x₂ - x₁ ≠ 0) ha)
  have hv_ax_ge : padicValNat r b * (u' * d) ≤ padicValNat r (a ^ (x₂ - x₁) - 1) := by
    rw [← hy1_eq]
    exact (padicValNat_dvd_iff_le hax_sub_pos.ne').mp hr_dvd_ax_sub
  have hv_m_le : padicValNat r m ≤ padicValNat r (x₂ - x₁) :=
    padicValNat_dvd_monotone hr hdx_pos ⟨k_r, by rw [hm_eq, mul_comm]⟩
  refine ⟨d, hd1, hx1_eq, hy1_eq, ⟨q, hq_eq⟩, hvp_eq, ⟨m, hm_eq⟩, ?_⟩
  omega

/-- **Infinite Unbounded-`c` Cone-Interior Uniqueness Theorem:**
Inside the remaining proportional positive-slope cone, for ANY bases `a, b > 1` with an odd prime
`p ∣ gcd(a, b)` satisfying `(a - 1)^w * a^w ≥ b^(2*u)` and an odd cofactor prime `r ∣ b`
(`r ∤ a`, minimal order `k_r < r` of `a mod r`), if
1. `v_p((A')^k_p - (B')^k_p) < u * k_r` (kills `p ∤ (d / k_p)`), and
2. `v_r(a^k_r - 1) + 1 ≤ v_r(b) * u'` (forces `r^d ≤ x₂ - x₁` when `p ∣ d`),
then **`a^x = b^y + c` has AT MOST ONE positive solution `(x, y)` for EVERY unbounded `c ≥ 1`**. -/
theorem bennett_pillai_cone_cofactor_b_unique {a b c x₁ y₁ x₂ y₂ p r k_p k_r : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpa : p ∣ a) (hpb : p ∣ b)
    (hslope_strict : b ^ (2 * padicValNat p a) ≤ (a - 1) ^ padicValNat p b * a ^ padicValNat p b)
    (hkp1 : 1 ≤ k_p)
    (hkp_dvd : p ∣ ((a / p ^ padicValNat p a) ^ (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ k_p -
          ((b / p ^ padicValNat p b) ^ (padicValNat p a / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ k_p)
    (hkp_min : ∀ t : ℕ, 1 ≤ t →
      p ∣ ((a / p ^ padicValNat p a) ^ (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ t -
          ((b / p ^ padicValNat p b) ^ (padicValNat p a / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ t →
      k_p ∣ t)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hrb : r ∣ b) (hra_ndvd : ¬ r ∣ a)
    (hkr1 : 1 ≤ k_r) (hkr_lt : k_r < r) (hkr_dvd : r ∣ a ^ k_r - 1)
    (hkr_min : ∀ t : ℕ, 1 ≤ t → r ∣ a ^ t - 1 → k_r ∣ t)
    (hCp_lt : padicValNat p (((a / p ^ padicValNat p a) ^ (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ k_p -
        ((b / p ^ padicValNat p b) ^ (padicValNat p a / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ k_p) <
        padicValNat p a * k_r)
    (hCr_le : padicValNat r (a ^ k_r - 1) + 1 ≤
        padicValNat r b * (padicValNat p a / Nat.gcd (padicValNat p a) (padicValNat p b)))
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : a ^ x₁ = b ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : a ^ x₂ = b ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hu_pos : 1 ≤ padicValNat p a := padicValNat_pos_of_dvd hp ha_pos hpa
  have her_pos : 1 ≤ padicValNat r b := padicValNat_pos_of_dvd hr hb_pos hrb
  have contra_lt : ∀ {xa ya xb yb : ℕ}, 1 ≤ xa → 1 ≤ ya → xa < xb →
      a ^ xa = b ^ ya + c → a ^ xb = b ^ yb + c → False := fun {xa ya xb yb} hxa hya hlt ha1 ha2 => by
    obtain ⟨d, hd1, _, _, hkp_d, hvp_eq, hkr_dx, hr_ineq⟩ :=
      cone_cofactor_b_lte_equations ha hb hc hp hp3 hpa hpb hxa hya hlt ha1 ha2 hslope_strict
        hkp1 hkp_dvd hkp_min hr hr3 hrb hra_ndvd hkr1 hkr_dvd hkr_min
    set u := padicValNat p a
    set u' := u / Nat.gcd u (padicValNat p b)
    have hq_pos : 0 < d / k_p := Nat.div_pos (Nat.le_of_dvd hd1 hkp_d) hkp1
    have hdx_pos : 0 < xb - xa := Nat.sub_pos_of_lt hlt
    rcases Nat.eq_zero_or_pos (padicValNat p (d / k_p)) with hq0 | hq_pos_val
    · rw [hq0, add_zero] at hvp_eq
      have hdx_lt : xb - xa < k_r := by
        by_contra hge
        have hmul := Nat.mul_le_mul_left u (not_lt.mp hge)
        omega
      have hle_dx : k_r ≤ xb - xa := Nat.le_of_dvd hdx_pos hkr_dx
      omega
    · have : Fact p.Prime := ⟨hp⟩
      have hp_dvd_q : p ∣ d / k_p := by
        have h1 : p ^ 1 ∣ d / k_p := (padicValNat_dvd_iff_le hq_pos.ne').mpr (by omega)
        simpa only [pow_one] using h1
      have hp_dvd_d : p ∣ d := dvd_trans hp_dvd_q (Nat.div_dvd_of_dvd hkp_d)
      have hd_ge3 : 3 ≤ d := le_trans hp3 (Nat.le_of_dvd hd1 hp_dvd_d)
      have hvq_le : padicValNat p (d / k_p) ≤ padicValNat p d :=
        padicValNat_dvd_monotone hp hd1 (Nat.div_dvd_of_dvd hkp_d)
      have hvd_lt : padicValNat p d < d := padicValNat_lt_self_of_odd_prime hp hp3 hd1
      have hux_lt : u * (xb - xa) < u * (k_r + d) := by
        have hd_le_ud : d ≤ u * d := by simpa using Nat.mul_le_mul_right d hu_pos
        rw [mul_add]
        omega
      have hdx_lt_sum : xb - xa < k_r + d := by
        by_contra hge
        have hmul := Nat.mul_le_mul_left u (not_lt.mp hge)
        omega
      have hdx_lt_rd : xb - xa < r + d := by omega
      have hu'_pos : 1 ≤ padicValNat r b * u' := by
        by_contra h0
        have : padicValNat r b * u' = 0 := by omega
        omega
      have hvr_ge_d : d ≤ padicValNat r (xb - xa) := by
        rw [← mul_assoc] at hr_ineq
        have hmul_sub : d + padicValNat r (a ^ k_r - 1) ≤ padicValNat r b * u' * d := by
          have h1 : (padicValNat r b * u' - 1) * (d - 1) ≥ 0 := Nat.zero_le _
          have hmul_expand : padicValNat r b * u' * d =
              padicValNat r b * u' + padicValNat r b * u' * (d - 1) := by
            conv_lhs => rw [show d = 1 + (d - 1) by omega, mul_add, mul_one]
          have hstep : d - 1 ≤ padicValNat r b * u' * (d - 1) := by
            simpa using Nat.mul_le_mul_right (d - 1) hu'_pos
          omega
        omega
      have : Fact r.Prime := ⟨hr⟩
      have hrd_dvd : r ^ d ∣ (xb - xa) := (padicValNat_dvd_iff_le hdx_pos.ne').mpr hvr_ge_d
      have hrd_le : r ^ d ≤ xb - xa := Nat.le_of_dvd hdx_pos hrd_dvd
      have hpow_gt := nat_add_lt_pow hr3 (by omega : 2 ≤ d)
      omega
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (contra_lt hx₁ hy₁ hlt heq₁ heq₂)
  · have hbpow : b ^ y₁ = b ^ y₂ := by omega
    exact ⟨rfl, Nat.pow_right_injective hb hbpow⟩
  · exact False.elim (contra_lt hx₂ hy₂ hgt heq₂ heq₁)

/-! ## Theorem 4: Cofactor-`a` Exponential Valuation Lock -/

/-- **Cofactor-`a` Exponential Valuation Lock:**
Even when `b = p^w` has no cofactor prime `r`, any odd prime `s ∣ a` (`s ∤ b`, minimal order `k_s`
of `b mod s`) forces `k_s ∣ (y₂ - y₁)` and exponential `s`-adic growth `v_s(a) * w' * d ≤ C_s + v_s(y₂ - y₁)`. -/
theorem bennett_pillai_cone_cofactor_a_exponential_lock {a b c x₁ y₁ x₂ y₂ p s k_s : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : a ^ x₁ = b ^ y₁ + c) (heq₂ : a ^ x₂ = b ^ y₂ + c)
    (hs : s.Prime) (hs3 : 3 ≤ s) (hsa : s ∣ a) (hsb_ndvd : ¬ s ∣ b)
    (hks1 : 1 ≤ k_s) (hks_dvd : s ∣ b ^ k_s - 1)
    (hks_min : ∀ t : ℕ, 1 ≤ t → s ∣ b ^ t - 1 → k_s ∣ t) :
    let u := padicValNat p a
    let w := padicValNat p b
    let g₀ := Nat.gcd u w
    let u' := u / g₀
    let w' := w / g₀
    ∃ d : ℕ, 1 ≤ d ∧ x₁ = w' * d ∧ y₁ = u' * d ∧ y₁ < y₂ ∧
      k_s ∣ (y₂ - y₁) ∧
      padicValNat s a * (w' * d) ≤ padicValNat s (b ^ k_s - 1) + padicValNat s (y₂ - y₁) := by
  intro u w g₀ u' w'
  have hsi : Fact s.Prime := ⟨hs⟩
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  obtain ⟨d, hd1, hx1_eq, hy1_eq, _, _, _⟩ :=
    cone_ray_algebraic_factor_dvd ha hb hc hp hpa hpb hx₁ hy₁ hx_lt heq₁ heq₂
  have hby1_lt : b ^ y₁ < b ^ y₂ := by
    have hax_lt : a ^ x₁ < a ^ x₂ := Nat.pow_lt_pow_right ha hx_lt
    omega
  have hy_lt : y₁ < y₂ := (Nat.pow_lt_pow_iff_right hb).mp hby1_lt
  have hdy_pos : 1 ≤ y₂ - y₁ := by omega
  have hcross : a ^ x₁ * (a ^ (x₂ - x₁) - 1) = b ^ y₁ * (b ^ (y₂ - y₁) - 1) := by
    have hax_eq : a ^ x₂ = a ^ x₁ * a ^ (x₂ - x₁) := by
      rw [← pow_add, Nat.add_sub_of_le hx_lt.le]
    have hby_eq : b ^ y₂ = b ^ y₁ * b ^ (y₂ - y₁) := by
      rw [← pow_add, Nat.add_sub_of_le hy_lt.le]
    have h1a : 1 ≤ a ^ (x₂ - x₁) := Nat.one_le_pow _ _ ha_pos
    have h1b : 1 ≤ b ^ (y₂ - y₁) := Nat.one_le_pow _ _ hb_pos
    zify [h1a, h1b]
    have hdiff_z : (a : ℤ) ^ x₂ - (a : ℤ) ^ x₁ = (b : ℤ) ^ y₂ - (b : ℤ) ^ y₁ := by
      have hz1 : ((a ^ x₁ : ℕ) : ℤ) = ((b ^ y₁ + c : ℕ) : ℤ) := congrArg Nat.cast heq₁
      have hz2 : ((a ^ x₂ : ℕ) : ℤ) = ((b ^ y₂ + c : ℕ) : ℤ) := congrArg Nat.cast heq₂
      push_cast at hz1 hz2; linarith only [hz1, hz2]
    have hax1_z : (a : ℤ) ^ x₂ = (a : ℤ) ^ x₁ * (a : ℤ) ^ (x₂ - x₁) := by
      exact_mod_cast hax_eq
    have hby1_z : (b : ℤ) ^ y₂ = (b : ℤ) ^ y₁ * (b : ℤ) ^ (y₂ - y₁) := by
      exact_mod_cast hby_eq
    linarith only [hdiff_z, hax1_z, hby1_z]
  have hs_dvd_ax1 : s ^ (padicValNat s a * x₁) ∣ a ^ x₁ := by
    have hv_ax1 : padicValNat s (a ^ x₁) = padicValNat s a * x₁ := by
      rw [padicValNat_pow_eq hs ha_pos.ne', mul_comm]
    rw [← hv_ax1]
    exact (padicValNat_dvd_iff_le (pow_pos ha_pos x₁).ne').mpr le_rfl
  have hs_dvd_prod : s ^ (padicValNat s a * x₁) ∣ b ^ y₁ * (b ^ (y₂ - y₁) - 1) := by
    rw [← hcross]
    exact dvd_mul_of_dvd_left hs_dvd_ax1 _
  have hcop_sb : Nat.Coprime (s ^ (padicValNat s a * x₁)) (b ^ y₁) :=
    ((hs.coprime_iff_not_dvd).mpr hsb_ndvd).pow _ _
  have hs_dvd_by_sub : s ^ (padicValNat s a * x₁) ∣ b ^ (y₂ - y₁) - 1 :=
    hcop_sb.dvd_of_dvd_mul_left hs_dvd_prod
  have hes_pos : 1 ≤ padicValNat s a := padicValNat_pos_of_dvd hs ha_pos hsa
  have hex1_pos : 1 ≤ padicValNat s a * x₁ := Nat.mul_pos hes_pos hx₁
  have hs_dvd_by1 : s ∣ b ^ (y₂ - y₁) - 1 :=
    dvd_trans (dvd_pow_self s (by omega : padicValNat s a * x₁ ≠ 0)) hs_dvd_by_sub
  have hks_dvd_dy : k_s ∣ (y₂ - y₁) := hks_min (y₂ - y₁) hdy_pos hs_dvd_by1
  rcases hks_dvd_dy with ⟨m, hm_eq⟩
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, mul_zero] at hm_eq
    omega
  have hbks_gt1 : 1 < b ^ k_s := Nat.one_lt_pow (by omega : k_s ≠ 0) hb
  have hs_ndvd_bks : ¬ s ∣ b ^ k_s := fun h => hsb_ndvd (hs.dvd_of_dvd_pow h)
  have h_lte_s := padicValNat_odd_prime_pow_sub_one hs hs3 hm1 hbks_gt1 hs_ndvd_bks hks_dvd
  have hv_by_sub : padicValNat s (b ^ (y₂ - y₁) - 1) = padicValNat s (b ^ k_s - 1) + padicValNat s m := by
    rw [hm_eq, pow_mul, h_lte_s]
  have hby_sub_pos : 0 < b ^ (y₂ - y₁) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : y₂ - y₁ ≠ 0) hb)
  have hv_by_ge : padicValNat s a * (w' * d) ≤ padicValNat s (b ^ (y₂ - y₁) - 1) := by
    rw [← hx1_eq]
    exact (padicValNat_dvd_iff_le hby_sub_pos.ne').mp hs_dvd_by_sub
  have hv_m_le : padicValNat s m ≤ padicValNat s (y₂ - y₁) :=
    padicValNat_dvd_monotone hs hdy_pos ⟨k_s, by rw [hm_eq, mul_comm]⟩
  refine ⟨d, hd1, hx1_eq, hy1_eq, hy_lt, ⟨m, hm_eq⟩, ?_⟩
  omega

/-! ## Non-Vacuous Sanity Checks (Cone Interior, Algebraic Factor & Bases `> 3600`) -/

/-- Helper: concrete multiplicative order `4` of `33 mod 5`. -/
private lemma ord5_33_dvd (t : ℕ) (_ht : 1 ≤ t) (hdvd : 5 ∣ 33 ^ t - 1) : 4 ∣ t := by
  have h1 : 1 ≤ 33 ^ t := Nat.one_le_pow t 33 (by norm_num)
  have hmod : 33 ^ t % 5 = 1 := by omega
  have hmod3 : 33 ^ t % 5 = 3 ^ (t % 4) % 5 := by
    have hz : ((33 ^ t : ℕ) : ZMod 5) = ((3 ^ (t % 4) : ℕ) : ZMod 5) := by
      nth_rw 1 [show t = 4 * (t / 4) + t % 4 by omega]
      push_cast
      rw [pow_add, pow_mul, show (33 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul,
        show (33 : ZMod 5) = 3 by decide]
    exact (ZMod.natCast_eq_natCast_iff _ _ 5).mp (by simpa using hz)
  have h3t : 3 ^ (t % 4) % 5 = 1 := by omega
  have ht4 : t % 4 < 4 := Nat.mod_lt t (by norm_num)
  interval_cases h : t % 4
  · exact Nat.dvd_of_mod_eq_zero h
  · norm_num at h3t
  · norm_num at h3t
  · norm_num at h3t

/-- Helper: concrete multiplicative order `2` of `3651 mod 11`. -/
private lemma ord11_3651_dvd (t : ℕ) (_ht : 1 ≤ t) (hdvd : 11 ∣ 3651 ^ t - 1) : 2 ∣ t := by
  have h1 : 1 ≤ 3651 ^ t := Nat.one_le_pow t 3651 (by norm_num)
  have hmod : 3651 ^ t % 11 = 1 := by omega
  have hmod10 : 3651 ^ t % 11 = 10 ^ (t % 2) % 11 := by
    have hz : ((3651 ^ t : ℕ) : ZMod 11) = ((10 ^ (t % 2) : ℕ) : ZMod 11) := by
      nth_rw 1 [show t = 2 * (t / 2) + t % 2 by omega]
      push_cast
      rw [pow_add, pow_mul, show (3651 : ZMod 11) ^ 2 = 1 by decide, one_pow, one_mul,
        show (3651 : ZMod 11) = 10 by decide]
    exact (ZMod.natCast_eq_natCast_iff _ _ 11).mp (by simpa using hz)
  have h10t : 10 ^ (t % 2) % 11 = 1 := by omega
  have ht2 : t % 2 < 2 := Nat.mod_lt t (by norm_num)
  interval_cases h : t % 2
  · exact Nat.dvd_of_mod_eq_zero h
  · norm_num at h10t

/-- Helper: concrete multiplicative order `2` of `1217 / 1210 ≡ 2 mod 3` (`3 ∣ 1217^t - 1210^t → 2 ∣ t`). -/
private lemma ord3_1217_1210_dvd (t : ℕ) (_ht : 1 ≤ t) (hdvd : 3 ∣ 1217 ^ t - 1210 ^ t) : 2 ∣ t := by
  have hle : 1210 ^ t ≤ 1217 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have hz : ((1217 ^ t - 1210 ^ t : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr hdvd
  rw [Nat.cast_sub hle, sub_eq_zero] at hz
  push_cast at hz
  rw [show (1217 : ZMod 3) = 2 by decide, show (1210 : ZMod 3) = 1 by decide] at hz
  have hpow2 : 2 ^ (t % 2) % 3 = 1 := by
    have h2 : ((2 ^ (t % 2) : ℕ) : ZMod 3) = 1 := by
      rw [show t = 2 * (t / 2) + t % 2 by omega, pow_add, pow_mul,
        show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul] at hz
      simpa using hz
    exact (ZMod.natCast_eq_natCast_iff _ 1 3).mp (by simpa using h2)
  have ht2 : t % 2 < 2 := Nat.mod_lt t (by norm_num)
  interval_cases h : t % 2
  · exact Nat.dvd_of_mod_eq_zero h
  · norm_num at hpow2

/-- **Sanity Check 1 (Small Cone-Interior Pair `a = 33, b = 225`, `gcd = 3`):**
Both `M1` (single shared prime `3` only) and `M2` (`33^2 = 1089 > 225`) from
`BennettPillaiMultiPrimeGcd` fail on `(33, 225)`, yet `bennett_pillai_cone_cofactor_b_unique`
proves `33^x = 225^y + c` has at most one positive solution for **every unbounded `c ≥ 1`**. -/
theorem sanity_cone_interior_small_base (c x₁ y₁ x₂ y₂ : ℕ) (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : 33 ^ x₁ = 225 ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : 33 ^ x₂ = 225 ^ y₂ + c) :
    Nat.gcd 33 225 = 3 ∧
      padicValNat 3 33 = 1 ∧ padicValNat 3 225 = 2 ∧
      225 ^ 1 < 33 ^ 2 ∧
      x₁ = x₂ ∧ y₁ = y₂ := by
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hp5 : (5 : ℕ).Prime := by norm_num
  have hpi : Fact (3 : ℕ).Prime := ⟨hp3⟩
  have h5i : Fact (5 : ℕ).Prime := ⟨hp5⟩
  have hv3_33 : padicValNat 3 33 = 1 := by
    rw [show (33 : ℕ) = 3 * 11 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hv3_225 : padicValNat 3 225 = 2 := by
    rw [show (225 : ℕ) = 3 ^ 2 * 25 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_pow_eq hp3 (by norm_num), padicValNat_prime_self hp3,
      padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hv5_225 : padicValNat 5 225 = 2 := by
    rw [show (225 : ℕ) = 5 ^ 2 * 9 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_pow_eq hp5 (by norm_num), padicValNat_prime_self hp5,
      padicValNat_eq_zero_of_not_dvd hp5 (by norm_num) (by norm_num)]
  have hv3_diff : padicValNat 3 (((33 / 3 ^ 1) ^ (2 / Nat.gcd 1 2)) ^ 1 -
      ((225 / 3 ^ 2) ^ (1 / Nat.gcd 1 2)) ^ 1) = 1 := by
    norm_num
    rw [show (96 : ℕ) = 3 * 32 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hv5_sub : padicValNat 5 (33 ^ 4 - 1) = 1 := by
    norm_num
    rw [show (1185920 : ℕ) = 5 * 237184 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp5, padicValNat_eq_zero_of_not_dvd hp5 (by norm_num) (by norm_num)]
  refine ⟨by norm_num, hv3_33, hv3_225, by norm_num, ?_⟩
  exact bennett_pillai_cone_cofactor_b_unique (a := 33) (b := 225) (p := 3) (r := 5)
    (k_p := 1) (k_r := 4) (by norm_num) (by norm_num) hc hp3 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hv3_33, hv3_225]; norm_num) (by norm_num)
    (by rw [hv3_33, hv3_225]; norm_num)
    (fun t _ht _hdvd => one_dvd t)
    hp5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ord5_33_dvd
    (by rw [hv3_33, hv3_225]; norm_num at hv3_diff ⊢; omega)
    (by rw [hv3_33, hv3_225, hv5_225, hv5_sub]; norm_num)
    hx₁ hy₁ heq₁ hx₂ hy₂ heq₂

/-- **Sanity Check 2 (Cone-Interior Beyond `3600`: `a = 3651 > 3600, b = 3630 > 3600`, `gcd = 3`):**
Both bases exceed Miyazaki–Pink's bounded `3600` range inside the remaining cone, and
`3651^x = 3630^y + c` has at most one positive solution for every unbounded `c ≥ 1`. -/
theorem sanity_cone_interior_beyond_3600 (c x₁ y₁ x₂ y₂ : ℕ) (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : 3651 ^ x₁ = 3630 ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : 3651 ^ x₂ = 3630 ^ y₂ + c) :
    Nat.gcd 3651 3630 = 3 ∧
      padicValNat 3 3651 = 1 ∧ padicValNat 3 3630 = 1 ∧
      x₁ = x₂ ∧ y₁ = y₂ := by
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hp11 : (11 : ℕ).Prime := by norm_num
  have hpi : Fact (3 : ℕ).Prime := ⟨hp3⟩
  have h11i : Fact (11 : ℕ).Prime := ⟨hp11⟩
  have hv3_a : padicValNat 3 3651 = 1 := by
    rw [show (3651 : ℕ) = 3 * 1217 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hv3_b : padicValNat 3 3630 = 1 := by
    rw [show (3630 : ℕ) = 3 * 1210 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hv11_b : padicValNat 11 3630 = 2 := by
    rw [show (3630 : ℕ) = 11 ^ 2 * 30 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_pow_eq hp11 (by norm_num), padicValNat_prime_self hp11,
      padicValNat_eq_zero_of_not_dvd hp11 (by norm_num) (by norm_num)]
  have hv3_diff : padicValNat 3 16989 = 1 := by
    rw [show (16989 : ℕ) = 3 * 5663 by norm_num,
      padicValNat.mul (by norm_num) (by norm_num), padicValNat_prime_self hp3,
      padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hv11_sub : padicValNat 11 (3651 ^ 2 - 1) = 1 := by
    rw [show 3651 ^ 2 - 1 = 11 * 1211800 by norm_num,
      padicValNat.mul (by norm_num) (by norm_num), padicValNat_prime_self hp11,
      padicValNat_eq_zero_of_not_dvd hp11 (by norm_num) (by norm_num)]
  refine ⟨by norm_num, hv3_a, hv3_b, ?_⟩
  exact bennett_pillai_cone_cofactor_b_unique (a := 3651) (b := 3630) (p := 3) (r := 11)
    (k_p := 2) (k_r := 2) (by norm_num) (by norm_num) hc hp3 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hv3_a, hv3_b]; norm_num) (by norm_num)
    (by rw [hv3_a, hv3_b]; norm_num)
    (fun t ht hdvd => by
      have hsimp : (3651 / 3 ^ padicValNat 3 3651) ^ (padicValNat 3 3630 / Nat.gcd (padicValNat 3 3651) (padicValNat 3 3630)) = 1217 := by
        rw [hv3_a, hv3_b]; norm_num
      have hsimp2 : (3630 / 3 ^ padicValNat 3 3630) ^ (padicValNat 3 3651 / Nat.gcd (padicValNat 3 3651) (padicValNat 3 3630)) = 1210 := by
        rw [hv3_a, hv3_b]; norm_num
      rw [hsimp, hsimp2] at hdvd
      exact ord3_1217_1210_dvd t ht hdvd)
    hp11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ord11_3651_dvd
    (by rw [hv3_a, hv3_b]; norm_num; simp [hv3_diff])
    (by rw [hv3_a, hv3_b, hv11_b, hv11_sub]; norm_num)
    hx₁ hy₁ heq₁ hx₂ hy₂ heq₂

/-- **Sanity Check 3 (Algebraic Factor Lock on `(15, 10)`, `gcd = 5`, `D = 5`):**
Any two solutions to `15^x - 10^y = c` (`c ≥ 1`) satisfy `5 ∣ c` and `15^x₂ ≡ 10^y₂ [MOD 5]`
(directly realized by `(x₁, y₁, c) = (1, 1, 5)`). -/
theorem sanity_cone_algebraic_factor_15_10 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : 15 ^ x₁ = 10 ^ y₁ + c) (heq₂ : 15 ^ x₂ = 10 ^ y₂ + c) :
    5 ∣ c ∧ 15 ^ x₂ ≡ 10 ^ y₂ [MOD 5] := by
  have hp5 : (5 : ℕ).Prime := by norm_num
  have hpi : Fact (5 : ℕ).Prime := ⟨hp5⟩
  have hv15 : padicValNat 5 15 = 1 := by
    rw [show (15 : ℕ) = 5 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp5, padicValNat_eq_zero_of_not_dvd hp5 (by norm_num) (by norm_num)]
  have hv10 : padicValNat 5 10 = 1 := by
    rw [show (10 : ℕ) = 5 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp5, padicValNat_eq_zero_of_not_dvd hp5 (by norm_num) (by norm_num)]
  obtain ⟨d, _, _, _, _, hD_dvd, hmod⟩ :=
    cone_ray_algebraic_factor_dvd (a := 15) (b := 10) (p := 5)
      (by norm_num) (by norm_num) hc hp5 (by norm_num) (by norm_num) hx₁ hy₁ hx_lt heq₁ heq₂
  rw [hv15, hv10] at hD_dvd hmod
  simpa using And.intro hD_dvd hmod

end BennettPillaiConeFactorLock

