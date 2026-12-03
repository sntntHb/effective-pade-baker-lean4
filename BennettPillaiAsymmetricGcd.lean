import EffectivePadeBaker2Var

/-!
# Unconditional Resolution of Bennett–Pillai Infinite Families with Asymmetric `p`-adic Valuations

Previous fixed-exponent families with `gcd(a, b) > 1` required symmetric `p`-adic valuations
`v_p(a) = v_p(b)`, which immediately breaks any exponent pair `(x, y)` with `x ≠ y`.
The genuine obstruction in the non-coprime Pillai problem (`gcd(a, b) > 1`, e.g., in the
unsolved non-coprime regime of Bennett Conjecture 1.2 beyond bounded sweeps `a, b ≤ 3600`)
occurs when **`v_p(a) ≠ v_p(b)`**: an entire **resonance ray** `v_p(a) * x = v_p(b) * y`
preserves exact `p`-adic balance `v_p(a^x) = v_p(b^y)` infinitely often.

This module unconditionally resolves (`0 sorry`, `0 warnings`, standard 3 axioms only)
**two infinite multi-parameter families with strictly asymmetric `p`-adic valuations**:

1. **Part I — Arbitrary Odd Prime `p ≥ 3`, Unbounded `c ≥ 1` (`bennett_pillai_asymmetric_odd_prime_unbounded_c`):**
   For **every** odd prime $p \ge 3$, every $w \ge 1$, $r \ge 2$, $m \ge 2$ with $p \mid (2 m^r + 1)$,
   and **arbitrary unbounded** $c \ge 1$, letting
   $$a = p^{rw}(m^r + 1), \qquad b = p^w m$$
   we have $\gcd(a, b) = p^w > 1$ and strictly asymmetric valuations
   $v_p(a) = r w \neq w = v_p(b)$ (`asymmetric_gcd_and_val_A1`), yet
   $$a^x - b^y = c$$
   has **at most one** solution in positive integers $(x, y)$.
   The proof combines general odd-prime Lifting-the-Exponent (`padicValNat_odd_prime_pow_sub_pow`),
   resonance-ray strict monotonicity, `padic_val_cascade_bound` locking, and exponential growth
   crushing `2 * 9^dx > 12 * dx^2` across the resonance ray.

2. **Part II — Padé-Driven Arbitrary Composite `s ≥ 2`, Asymmetric `v_q(a) ≠ v_q(b)` (`bennett_pillai_asymmetric_pade_exact` & `_unique`):**
   For **every** $k \ge 3$, $t \ge 7$, $r \ge 2$, arbitrary $s \ge 2$, and
   $1 \le c \le 3 s^{2rk} t^{rk}$, letting
   $$a = s^{rk}(t^{rk} + 1), \qquad b = s^k t^k$$
   we have $s^k \mid \gcd(a, b)$ and $v_q(b) < v_q(a)$ for every prime $q \mid s$ with $q \nmid t$
   (`asymmetric_gcd_and_val_A2`), and the Padé irrationality measure `effective_irrationality_rpow`
   from `EffectivePadeBaker2Var` completely classifies every positive solution into
   $(x = 1, 1 \le y \le r)$ and $(x = 2, y = 2r)$, yielding uniqueness for every $c$ in range.
-/

namespace BennettPillaiAsymmetricGcd

open EffectivePadeBaker2Var

/-! ## Part I: General Odd-Prime LTE and Unbounded-`c` Asymmetric Family `A1` -/

private lemma padicValNat_prime_pow_self {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, padicValNat p (p ^ k) = k := by
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hself : padicValNat p p = 1 := by
        have hge : 1 ≤ padicValNat p p :=
          ((padicValNat_dvd_iff 1 p).mp (by simp)).resolve_left hp.ne_zero
        have hlt : padicValNat p p < 2 := by
          by_contra h2
          have hdvd : p ^ 2 ∣ p := (padicValNat_dvd_iff 2 p).mpr (Or.inr (not_lt.mp h2))
          have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith only [hle, hp2]
        omega
      rw [pow_succ', padicValNat.mul hp.ne_zero (pow_pos hp.pos k).ne', hself, ih]
      omega

private lemma geom_sum_mod_prime_of_mod_eq {p A B q : ℕ} (hp : p.Prime)
    (hB_ndvd : ¬ p ∣ B) (hAB_mod : p ∣ A - B) (hBA : B ≤ A) (hq_ndvd : ¬ p ∣ q) :
    ¬ p ∣ ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i) := by
  have : Fact p.Prime := ⟨hp⟩
  have hAB_congr : (A : ZMod p) = (B : ZMod p) := by
    rw [← sub_eq_zero]
    have hdvd : (p : ℤ) ∣ (A : ℤ) - (B : ℤ) := by
      have : ((p : ℕ) : ℤ) ∣ ((A - B : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hAB_mod
      rwa [Nat.cast_sub hBA] at this
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A : ℤ) - (B : ℤ)) p).mpr hdvd
    push_cast at hz
    exact hz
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
    ∀ q : ℕ, A ^ q - B ^ q = (A - B) * ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  | 0 => by simp
  | q + 1 => by
      have ih := sub_pow_eq_mul_geom_sum_nat A B hBA q
      have hBq_le : B ^ q ≤ A ^ q := Nat.pow_le_pow_left hBA q
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift :
          (∑ i ∈ Finset.range q, A ^ i * B ^ (q - i)) =
            B * ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i < q := Finset.mem_range.mp hi
        have hpow : B ^ (q - i) = B * B ^ (q - 1 - i) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]
        ring
      rw [hshift]
      zify [hBA, hBq_le, Nat.pow_le_pow_left hBA (q + 1)] at ih ⊢
      calc
        (A : ℤ) ^ (q + 1) - (B : ℤ) ^ (q + 1)
            = (A : ℤ) ^ q * ((A : ℤ) - (B : ℤ)) + (B : ℤ) * ((A : ℤ) ^ q - (B : ℤ) ^ q) := by
              rw [pow_succ', pow_succ']; ring
        _ = (A : ℤ) ^ q * ((A : ℤ) - (B : ℤ)) +
              (B : ℤ) * (((A : ℤ) - (B : ℤ)) * ∑ i ∈ Finset.range q, (A : ℤ) ^ i * (B : ℤ) ^ (q - 1 - i)) := by
            rw [ih]
        _ = ((A : ℤ) - (B : ℤ)) *
              ((B : ℤ) * (∑ i ∈ Finset.range q, (A : ℤ) ^ i * (B : ℤ) ^ (q - 1 - i)) + (A : ℤ) ^ q) := by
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
      rw [hexp]
      ring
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
    · -- `j = p - 2`: `k ^ (p - 1)` is divisible by `k ^ 2`, hence by `p ^ 2` since `3 ≤ p`
      have hj2 : 2 ≤ j + 1 := by omega
      have hpow_dvd : p ^ 2 ∣ k ^ 2 := pow_dvd_pow_of_dvd hAB_mod 2
      have hkj_dvd : k ^ 2 ∣ k ^ (j + 1) := pow_dvd_pow k hj2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hpow_dvd hkj_dvd) _) _
    · -- `j + 2 < p`, so `p ∣ p.choose (j + 2)` and `p ∣ k ^ (j + 1)`
      have hch : p ∣ p.choose (j + 2) := by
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
      have hpp : p ^ 2 ∣ (k ^ (j + 1) * B ^ (p - 1 - (j + 1))) * p.choose (j + 2) := by
        rw [sq]
        exact mul_dvd_mul (dvd_mul_of_dvd_left hpk1 _) hch
      exact hpp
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
    have hge1 : 1 ≤ padicValNat p M :=
      ((padicValNat_dvd_iff 1 M).mp (by simpa using hdvd_p)).resolve_left hM_pos.ne'
    have hlt2 : padicValNat p M < 2 := by
      by_contra h2
      exact hndvd_p2 ((padicValNat_dvd_iff 2 M).mpr (Or.inr (not_lt.mp h2)))
    omega
  rw [h_fac, padicValNat.mul hk_pos.ne' hM_pos.ne', hv_M]

/-- General Odd-Prime Lifting-the-Exponent Lemma (LTE):
for any odd prime `p ≥ 3`, `0 < B < A`, `¬ p ∣ A`, `¬ p ∣ B`, `p ∣ A - B`, and `q ≥ 1`,
`padicValNat p (A ^ q - B ^ q) = padicValNat p (A - B) + padicValNat p q`. -/
lemma padicValNat_odd_prime_pow_sub_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ q : ℕ, 1 ≤ q → ∀ {A B : ℕ},
      0 < B → B < A → ¬ p ∣ A → ¬ p ∣ B → p ∣ (A - B) →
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
          simpa using (padicValNat_dvd_iff 1 (A ^ p - B ^ p)).mpr (Or.inr h1)
        have hih := ih q' hq'_lt hq'_pos hBp_pos hBp_lt hAp_ndvd hBp_ndvd hp_sub
        have hpow_eq : A ^ (p * q') - B ^ (p * q') = (A ^ p) ^ q' - (B ^ p) ^ q' := by
          rw [pow_mul, pow_mul]
        have hpself : padicValNat p p = 1 := by
          simpa only [pow_one] using padicValNat_prime_pow_self hp 1
        have hvq : padicValNat p (p * q') = 1 + padicValNat p q' := by
          rw [padicValNat.mul hp.ne_zero (by omega : q' ≠ 0), hpself]
        rw [hpow_eq, hih, hpowp, hvq]
        ring
      · have hv_q : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd hpq
        have hgeom := sub_pow_eq_mul_geom_sum_nat A B hBA.le q
        set S : ℕ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
        have hS_ndvd : ¬ p ∣ S := geom_sum_mod_prime_of_mod_eq hp hB_ndvd hAB_mod hBA.le hpq
        have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 => hS_ndvd (h0 ▸ dvd_zero p)
        have hv_S : padicValNat p S = 0 := padicValNat.eq_zero_of_not_dvd hS_ndvd
        rw [hgeom, padicValNat.mul (by omega) hS_pos.ne', hv_S, hv_q]

private lemma two_mul_four_pow_ge_three_mul_local :
    ∀ d n : ℕ, 1 ≤ d → 2 * d + 2 ≤ n → 3 * n * 5 ^ d ≤ 2 * 4 ^ (n - 1) := by
  intro d n hd hn
  have hbase : ∀ k : ℕ, 1 ≤ k → 3 * (2 * k + 2) * 5 ^ k ≤ 2 * 4 ^ (2 * k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have hlin : 2 * (k + 1) + 2 ≤ 2 * (2 * k + 2) := by omega
        have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [hexp, pow_add 4 (2 * k + 1) 2, pow_succ' 5 k]
        calc
          3 * (2 * (k + 1) + 2) * (5 * 5 ^ k)
              ≤ 3 * (2 * (2 * k + 2)) * (5 * 5 ^ k) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlin)
          _ = 10 * (3 * (2 * k + 2) * 5 ^ k) := by ring
          _ ≤ 10 * (2 * 4 ^ (2 * k + 1)) := Nat.mul_le_mul_left 10 ih
          _ ≤ 16 * (2 * 4 ^ (2 * k + 1)) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 * (4 ^ (2 * k + 1) * 4 ^ 2) := by ring
  induction n, hn using Nat.le_induction with
  | base =>
      rw [show 2 * d + 2 - 1 = 2 * d + 1 by omega]
      exact hbase d hd
  | succ n hn ih =>
      have hlin : n + 1 ≤ 2 * n := by omega
      have hexp : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hexp, pow_succ' 4 (n - 1)]
      calc
        3 * (n + 1) * 5 ^ d ≤ 3 * (2 * n) * 5 ^ d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hlin)
        _ = 2 * (3 * n * 5 ^ d) := by ring
        _ ≤ 2 * (2 * 4 ^ (n - 1)) := Nat.mul_le_mul_left 2 ih
        _ ≤ 4 * (2 * 4 ^ (n - 1)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 * (4 * 4 ^ (n - 1)) := by ring

private lemma one_add_pow_lt_three_mul_local (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ m < 3 * m ^ m := by
  have h2pow : ∀ i : ℕ, 2 ^ (i - 1) ≤ i.factorial := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
        cases i with
        | zero => simp
        | succ k =>
            have hk : 2 ≤ k + 2 := by omega
            have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
            calc
              2 ^ (k + 1 + 1 - 1) = 2 * 2 ^ k := by simp [hstep]
              _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul hk (by simpa using ih)
              _ = (k + 2).factorial := Nat.factorial_succ (k + 1) |>.symm
  have hterm : ∀ i ∈ Finset.range (m + 1), m.choose i * m ^ (m - i) * 2 ^ (i - 1) ≤ m ^ m := by
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : m.choose i * i.factorial ≤ m ^ i := by
      rw [mul_comm (m.choose i), ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m i
    have h2 : m.choose i * 2 ^ (i - 1) ≤ m ^ i :=
      le_trans (Nat.mul_le_mul_left _ (h2pow i)) h1
    calc
      m.choose i * m ^ (m - i) * 2 ^ (i - 1)
          = (m.choose i * 2 ^ (i - 1)) * m ^ (m - i) := by ring
      _ ≤ m ^ i * m ^ (m - i) := Nat.mul_le_mul_right _ h2
      _ = m ^ (i + (m - i)) := (pow_add m i (m - i)).symm
      _ = m ^ m := by congr 1; omega
  have hbinom : (m + 1) ^ m = ∑ i ∈ Finset.range (m + 1), m.choose i * m ^ (m - i) := by
    nth_rw 1 [add_comm m 1]
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow, one_mul, Nat.cast_id]
    ring
  rw [hbinom, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, add_comm]
  set R : ℕ := ∑ x ∈ Finset.range m, m.choose (x + 1) * m ^ (m - (x + 1))
  have hR_lt : R < 2 * m ^ m := by
    have h2R : R ≤ ∑ x ∈ Finset.range m, m.choose (x + 1) * m ^ (m - (x + 1)) * 2 ^ x := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) x)
    have hR_pow : ∀ j : ℕ, j ≤ m →
        2 ^ j * (∑ x ∈ Finset.range j, m.choose (x + 1) * m ^ (m - (x + 1))) ≤
          (2 ^ j - 1) * (2 * m ^ m) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
          have hj_le : j ≤ m := by omega
          have hitem : m.choose (j + 1) * m ^ (m - (j + 1)) * 2 ^ j ≤ m ^ m := by
            have := hterm (j + 1) (Finset.mem_range.mpr (by omega))
            simpa only [Nat.add_sub_cancel] using this
          rw [Finset.sum_range_succ, mul_add, pow_succ']
          have ih' := ih hj_le
          have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
          have hsplit1 : 2 * 2 ^ j * m.choose (j + 1) * m ^ (m - (j + 1)) ≤ 2 * m ^ m := by
            calc
              2 * 2 ^ j * m.choose (j + 1) * m ^ (m - (j + 1))
                  = 2 * (m.choose (j + 1) * m ^ (m - (j + 1)) * 2 ^ j) := by ring
              _ ≤ 2 * m ^ m := Nat.mul_le_mul_left 2 hitem
          calc
            2 * 2 ^ j * (∑ x ∈ Finset.range j, m.choose (x + 1) * m ^ (m - (x + 1))) +
                2 * 2 ^ j * (m.choose (j + 1) * m ^ (m - (j + 1)))
                ≤ 2 * ((2 ^ j - 1) * (2 * m ^ m)) + 2 * m ^ m := by
                  have hlin1 : 2 * (2 ^ j * (∑ x ∈ Finset.range j, m.choose (x + 1) * m ^ (m - (x + 1)))) ≤
                      2 * ((2 ^ j - 1) * (2 * m ^ m)) := Nat.mul_le_mul_left 2 ih'
                  nlinarith only [hlin1, hsplit1]
            _ ≤ (2 * 2 ^ j - 1) * (2 * m ^ m) := by
                  zify [h2j_pos, show 1 ≤ 2 * 2 ^ j by omega]
                  nlinarith only [pow_pos (by omega : 0 < m) m]
    have hm_bound := hR_pow m le_rfl
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have hm_pos : 0 < m ^ m := pow_pos hm m
    by_contra hle
    have hR_ge : 2 * m ^ m ≤ R := not_lt.mp hle
    have hm1_le : 2 ^ m * (2 * m ^ m) ≤ 2 ^ m * R := Nat.mul_le_mul_left _ hR_ge
    have hm_bound' : 2 ^ m * R ≤ (2 ^ m - 1) * (2 * m ^ m) := hm_bound
    have hm_lt : (2 ^ m - 1) * (2 * m ^ m) < 2 ^ m * (2 * m ^ m) := by
      have h1 : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel h2m_pos
      calc
        (2 ^ m - 1) * (2 * m ^ m) < (2 ^ m - 1) * (2 * m ^ m) + 2 * m ^ m := by
            nlinarith only [hm_pos]
        _ = ((2 ^ m - 1) + 1) * (2 * m ^ m) := by ring
        _ = 2 ^ m * (2 * m ^ m) := by rw [h1]
    have hcontra : 2 ^ m * (2 * m ^ m) < 2 ^ m * (2 * m ^ m) :=
      lt_of_le_of_lt (le_trans hm1_le hm_bound') hm_lt
    exact (lt_irrefl _ hcontra)
  omega

private lemma twelve_mul_sq_lt_two_mul_nine_pow : ∀ dx : ℕ, 1 ≤ dx → 12 * dx ^ 2 < 2 * 9 ^ dx := by
  intro dx hdx
  induction dx, hdx using Nat.le_induction with
  | base => norm_num
  | succ dx hdx ih =>
      have hsq : (dx + 1) ^ 2 ≤ 4 * dx ^ 2 := by nlinarith only [hdx]
      rw [pow_succ' 9 dx]
      calc
        12 * (dx + 1) ^ 2 ≤ 12 * (4 * dx ^ 2) := Nat.mul_le_mul_left 12 hsq
        _ = 4 * (12 * dx ^ 2) := by ring
        _ < 4 * (2 * 9 ^ dx) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ ≤ 9 * (2 * 9 ^ dx) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 * (9 * 9 ^ dx) := by ring

/-- **Explicit GCD and Asymmetric Valuation Verification for Family `A1`**:
`gcd(p^(rw)(m^r + 1), p^w m) = p^w > 1`, `v_p(a) = r * w`, `v_p(b) = w`, and `v_p(a) ≠ v_p(b)`. -/
theorem asymmetric_gcd_and_val_A1 {p w r m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hw : 1 ≤ w) (hr : 2 ≤ r) (hm : 2 ≤ m) (hp_dvd : p ∣ 2 * m ^ r + 1) :
    let a := p ^ (r * w) * (m ^ r + 1)
    let b := p ^ w * m
    Nat.gcd a b = p ^ w ∧ 1 < Nat.gcd a b ∧
      padicValNat p a = r * w ∧ padicValNat p b = w ∧ padicValNat p a ≠ padicValNat p b := by
  intro a b
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    have h1 : p ∣ 2 * m ^ r := dvd_mul_of_dvd_right (dvd_pow hpm (by omega)) 2
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hp_dvd
    exact hp.not_dvd_one h2
  have hp_ndvd_M : ¬ p ∣ m ^ r + 1 := by
    intro hpM
    have h1 : p ∣ 2 * (m ^ r + 1) := dvd_mul_of_dvd_right hpM 2
    have heq : 2 * (m ^ r + 1) = (2 * m ^ r + 1) + 1 := by ring
    rw [heq] at h1
    have h2 : p ∣ 1 := (Nat.dvd_add_right hp_dvd).mp h1
    exact hp.not_dvd_one h2
  have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hp_ndvd_m
  have hcop_Mm : Nat.Coprime (m ^ r + 1) m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd (m ^ r + 1) m ∣ m ^ r + 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (m ^ r + 1) m ∣ m ^ r := dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self m (by omega))
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h2).mp h1)
  have hsplit : p ^ (r * w) = p ^ w * p ^ ((r - 1) * w) := by
    rw [← pow_add]
    congr 1
    have h1w : w + (r - 1) * w = r * w := by
      have : r = (r - 1) + 1 := by omega
      nth_rw 2 [this]
      ring
    exact h1w.symm
  have : Fact p.Prime := ⟨hp⟩
  have hgcd : Nat.gcd a b = p ^ w := by
    have hcop_left : Nat.Coprime (p ^ ((r - 1) * w) * (m ^ r + 1)) m :=
      (hcop_pm.pow_left _).mul_left hcop_Mm
    calc
      Nat.gcd a b = Nat.gcd (p ^ w * (p ^ ((r - 1) * w) * (m ^ r + 1))) (p ^ w * m) := by
        dsimp [a, b]; rw [hsplit, mul_assoc]
      _ = p ^ w * Nat.gcd (p ^ ((r - 1) * w) * (m ^ r + 1)) m := Nat.gcd_mul_left _ _ _
      _ = p ^ w * 1 := by rw [hcop_left.gcd_eq_one]
      _ = p ^ w := mul_one _
  have hgcd_gt1 : 1 < Nat.gcd a b := by
    rw [hgcd]
    exact Nat.one_lt_pow (by omega) (by omega)
  have hva : padicValNat p a = r * w := by
    dsimp [a]
    have hpos1 : (p ^ (r * w)) ≠ 0 := (pow_pos hp.pos _).ne'
    have hpos2 : m ^ r + 1 ≠ 0 := by omega
    rw [padicValNat.mul hpos1 hpos2, padicValNat_prime_pow_self hp,
      padicValNat.eq_zero_of_not_dvd hp_ndvd_M, add_zero]
  have hvb : padicValNat p b = w := by
    dsimp [b]
    have hpos1 : (p ^ w) ≠ 0 := (pow_pos hp.pos _).ne'
    have hpos2 : m ≠ 0 := by omega
    rw [padicValNat.mul hpos1 hpos2, padicValNat_prime_pow_self hp,
      padicValNat.eq_zero_of_not_dvd hp_ndvd_m, add_zero]
  have hne : padicValNat p a ≠ padicValNat p b := by
    rw [hva, hvb]
    nlinarith only [hw, hr]
  exact ⟨hgcd, hgcd_gt1, hva, hvb, hne⟩

/-- **Track 1 Main Theorem I (Asymmetric Valuations `v_p(a) ≠ v_p(b)`, Unbounded `c ≥ 1`)**:
For every odd prime `p ≥ 3`, `w ≥ 1`, `r ≥ 2`, `m ≥ 2` with `p ∣ 2 * m ^ r + 1`, and **any**
unbounded `c ≥ 1`, `(p^(r*w)*(m^r + 1))^x - (p^w*m)^y = c` has **at most one** positive solution. -/
theorem bennett_pillai_asymmetric_odd_prime_unbounded_c {p w r m c x₁ y₁ x₂ y₂ : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hw : 1 ≤ w) (hr : 2 ≤ r) (hm : 2 ≤ m)
    (hp_dvd : p ∣ 2 * m ^ r + 1) (hc1 : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (p ^ (r * w) * (m ^ r + 1)) ^ x₁ = (p ^ w * m) ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (p ^ (r * w) * (m ^ r + 1)) ^ x₂ = (p ^ w * m) ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have : Fact p.Prime := ⟨hp⟩
  set M₀ : ℕ := m ^ r
  set a : ℕ := p ^ (r * w) * (M₀ + 1)
  set b : ℕ := p ^ w * m
  have hm0_ge4 : 4 ≤ M₀ := by
    dsimp [M₀]
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      _ ≤ m ^ r := Nat.pow_le_pow_left hm r
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    have h1 : p ∣ 2 * M₀ := dvd_mul_of_dvd_right (dvd_pow hpm (by omega)) 2
    exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp hp_dvd)
  have hp_ndvd_M0 : ¬ p ∣ M₀ := fun h => hp_ndvd_m (hp.dvd_of_dvd_pow h)
  have hp_ndvd_M1 : ¬ p ∣ M₀ + 1 := by
    intro hM1
    have h1 : p ∣ 2 * (M₀ + 1) := dvd_mul_of_dvd_right hM1 2
    have heq : 2 * (M₀ + 1) = (2 * M₀ + 1) + 1 := by ring
    rw [heq] at h1
    exact hp.not_dvd_one ((Nat.dvd_add_right hp_dvd).mp h1)
  have hbr_eq : b ^ r = p ^ (r * w) * M₀ := by
    dsimp [b, M₀]
    rw [mul_pow, ← pow_mul, mul_comm w r]
  have hbr_lt_a : b ^ r < a := by
    dsimp [a]
    rw [hbr_eq]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self M₀) (pow_pos hp.pos _)
  have hb_lt_a : b < a := by
    have h1 : b ≤ b ^ r := Nat.le_self_pow (by omega) b
    omega
  have ha_gt1 : 1 < a := by
    dsimp [a]
    have h1 : 1 ≤ p ^ (r * w) := Nat.one_le_pow _ _ hp.pos
    nlinarith only [h1, hm0_ge4]
  have hb_gt1 : 1 < b := by
    dsimp [b]
    have h1 : 1 ≤ p ^ w := Nat.one_le_pow _ _ hp.pos
    nlinarith only [h1, hm]
  have h_wlog : ∀ {u₁ v₁ u₂ v₂ : ℕ}, 1 ≤ u₁ → 1 ≤ v₁ → 1 ≤ u₂ → 1 ≤ v₂ →
      u₁ < u₂ → a ^ u₁ = b ^ v₁ + c → a ^ u₂ = b ^ v₂ + c → False := by
    intro u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 hu_lt hE1 hE2
    have hv_lt : v₁ < v₂ := by
      have ha_lt : a ^ u₁ < a ^ u₂ := Nat.pow_lt_pow_right ha_gt1 hu_lt
      have hb_pow_lt : b ^ v₁ < b ^ v₂ := by omega
      exact (Nat.pow_lt_pow_iff_right hb_gt1).mp hb_pow_lt
    -- Step 1: Resonance-ray locking `r * u₁ = v₁` via asymmetric `v_p` mismatch
    have hv1_eq : r * u₁ = v₁ := by
      rcases lt_trichotomy v₁ (r * u₁) with hlt | heq_rv | hgt
      · exfalso
        have hrw1 : 1 ≤ r * w := Nat.mul_pos (by omega) hw
        have hw_v1 : w * v₁ + 1 ≤ r * w * u₁ := by nlinarith only [hw, hlt]
        have hw_u2 : w * v₁ + 1 ≤ r * w * u₂ := by
          have hstep : r * w * u₁ < r * w * u₂ := by nlinarith only [hrw1, hu_lt]
          omega
        have hw_v2 : w * v₁ + 1 ≤ w * v₂ := by nlinarith only [hw, hv_lt]
        have hdvd_u1 : p ^ (w * v₁ + 1) ∣ a ^ u₁ := by
          dsimp [a]; rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p hw_v1) _
        have hdvd_u2 : p ^ (w * v₁ + 1) ∣ a ^ u₂ := by
          dsimp [a]; rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p hw_u2) _
        have hdvd_v2 : p ^ (w * v₁ + 1) ∣ b ^ v₂ := by
          dsimp [b]; rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p hw_v2) _
        have hc_dvd : p ^ (w * v₁ + 1) ∣ c := by
          have : c = a ^ u₂ - b ^ v₂ := by omega
          rw [this]
          exact Nat.dvd_sub hdvd_u2 hdvd_v2
        have hb_dvd : p ^ (w * v₁ + 1) ∣ b ^ v₁ := by
          have : b ^ v₁ = a ^ u₁ - c := by omega
          rw [this]
          exact Nat.dvd_sub hdvd_u1 hc_dvd
        have hval_b : padicValNat p (b ^ v₁) = w * v₁ := by
          dsimp [b]
          rw [mul_pow, ← pow_mul,
            padicValNat.mul (pow_pos hp.pos _).ne' (pow_pos (by omega : 0 < m) _).ne',
            padicValNat_prime_pow_self hp]
          have h0 : padicValNat p (m ^ v₁) = 0 :=
            padicValNat.eq_zero_of_not_dvd (fun h => hp_ndvd_m (hp.dvd_of_dvd_pow h))
          omega
        have hv_le := ((padicValNat_dvd_iff (w * v₁ + 1) (b ^ v₁)).mp hb_dvd).resolve_left
          (pow_pos hb_pos v₁).ne'
        omega
      · exact heq_rv.symm
      · exfalso
        have hrw1 : 1 ≤ r * w := Nat.mul_pos (by omega) hw
        have hrw_v1 : r * w * u₁ + 1 ≤ w * v₁ := by nlinarith only [hw, hgt]
        have hrw_u2 : r * w * u₁ + 1 ≤ r * w * u₂ := by nlinarith only [hrw1, hu_lt]
        have hrw_v2 : r * w * u₁ + 1 ≤ w * v₂ := by nlinarith only [hw, hgt, hv_lt]
        have hdvd_v1 : p ^ (r * w * u₁ + 1) ∣ b ^ v₁ := by
          dsimp [b]; rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p hrw_v1) _
        have hdvd_u2 : p ^ (r * w * u₁ + 1) ∣ a ^ u₂ := by
          dsimp [a]; rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p hrw_u2) _
        have hdvd_v2 : p ^ (r * w * u₁ + 1) ∣ b ^ v₂ := by
          dsimp [b]; rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p hrw_v2) _
        have hc_dvd : p ^ (r * w * u₁ + 1) ∣ c := by
          have : c = a ^ u₂ - b ^ v₂ := by omega
          rw [this]
          exact Nat.dvd_sub hdvd_u2 hdvd_v2
        have ha_dvd : p ^ (r * w * u₁ + 1) ∣ a ^ u₁ := by
          rw [hE1]
          exact dvd_add hdvd_v1 hc_dvd
        have hval_a : padicValNat p (a ^ u₁) = r * w * u₁ := by
          dsimp [a]
          rw [mul_pow, ← pow_mul,
            padicValNat.mul (pow_pos hp.pos _).ne' (pow_pos (by omega : 0 < M₀ + 1) _).ne',
            padicValNat_prime_pow_self hp]
          have h0 : padicValNat p ((M₀ + 1) ^ u₁) = 0 :=
            padicValNat.eq_zero_of_not_dvd (fun h => hp_ndvd_M1 (hp.dvd_of_dvd_pow h))
          omega
        have hv_le := ((padicValNat_dvd_iff (r * w * u₁ + 1) (a ^ u₁)).mp ha_dvd).resolve_left
          (pow_pos ha_pos u₁).ne'
        omega
    subst hv1_eq
    set n : ℕ := u₁
    set dx : ℕ := u₂ - n
    have hdx1 : 1 ≤ dx := by omega
    have hu2_eq : u₂ = n + dx := by omega
    have hbr_n_eq : b ^ (r * n) = (b ^ r) ^ n := by rw [pow_mul]
    have hbr_u2_eq : b ^ (r * u₂) = (b ^ r) ^ u₂ := by rw [pow_mul]
    -- Step 2: Strict monotonicity along the resonance ray forces `r * u₂ < v₂`
    have hru2_lt_v2 : r * u₂ < v₂ := by
      by_contra hle
      have hvu : v₂ ≤ r * u₂ := not_lt.mp hle
      have hb_le : b ^ v₂ ≤ (b ^ r) ^ u₂ := by
        rw [← hbr_u2_eq]
        exact Nat.pow_le_pow_right hb_pos hvu
      have hmono : ∀ t : ℕ, 1 ≤ t → a ^ t - (b ^ r) ^ t < a ^ (t + 1) - (b ^ r) ^ (t + 1) := by
        intro t _ht
        have hba : (b ^ r) ^ t < a ^ t := Nat.pow_lt_pow_left hbr_lt_a (by omega)
        have hba1 : (b ^ r) ^ (t + 1) ≤ a ^ (t + 1) := Nat.pow_le_pow_left hbr_lt_a.le (t + 1)
        zify [hba.le, hba1]
        rw [pow_succ', pow_succ']
        have hbr1 : (1 : ℤ) ≤ (b : ℤ) ^ r := one_le_pow₀ (by exact_mod_cast hb_pos)
        have ha_gt_br : (b : ℤ) ^ r + 1 ≤ (a : ℤ) := by exact_mod_cast hbr_lt_a
        have hpow_lt : ((b : ℤ) ^ r) ^ t < (a : ℤ) ^ t := by exact_mod_cast hba
        have hpow_pos : (0 : ℤ) < (a : ℤ) ^ t := by positivity
        nlinarith only [hbr1, ha_gt_br, hpow_lt, hpow_pos]
      have hgrow : a ^ n - (b ^ r) ^ n < a ^ u₂ - (b ^ r) ^ u₂ := by
        have hchain : ∀ k : ℕ, 1 ≤ k → a ^ n - (b ^ r) ^ n < a ^ (n + k) - (b ^ r) ^ (n + k) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact hmono n hu1
          | succ k hk ihk =>
              have hstep := hmono (n + k) (by omega)
              rw [show n + (k + 1) = (n + k) + 1 by omega]
              omega
        calc
          a ^ n - (b ^ r) ^ n < a ^ (n + dx) - (b ^ r) ^ (n + dx) := hchain dx hdx1
          _ = a ^ u₂ - (b ^ r) ^ u₂ := by rw [← hu2_eq]
      omega
    have heq_sub : a ^ n - (b ^ r) ^ n = a ^ u₂ - b ^ v₂ := by
      rw [← hbr_n_eq]
      omega
    -- Step 3: Exact p-adic cascade locking on `(M₀ + 1)^n - M₀^n`
    have hv_left : padicValNat p (a ^ n - (b ^ r) ^ n) =
        r * w * n + padicValNat p ((M₀ + 1) ^ n - M₀ ^ n) := by
      have hfac : a ^ n - (b ^ r) ^ n = p ^ (r * w * n) * ((M₀ + 1) ^ n - M₀ ^ n) := by
        dsimp [a]
        rw [hbr_eq, mul_pow, mul_pow, ← pow_mul]
        exact (Nat.mul_sub_left_distrib _ _ _).symm
      have hdiff_pos : 0 < (M₀ + 1) ^ n - M₀ ^ n :=
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self M₀) (by omega : n ≠ 0))
      rw [hfac, padicValNat.mul (pow_pos hp.pos _).ne' hdiff_pos.ne',
        padicValNat_prime_pow_self hp]
    have hv_right : padicValNat p (a ^ u₂ - b ^ v₂) = r * w * n + r * w * dx := by
      have ha_eq : a ^ u₂ = (M₀ + 1) ^ u₂ * p ^ (r * w * u₂) := by
        dsimp [a]; rw [mul_pow, ← pow_mul, mul_comm]
      have hb_eq : b ^ v₂ = p ^ (w * v₂) * m ^ v₂ := by
        dsimp [b]; rw [mul_pow, ← pow_mul]
      have hs : 1 ≤ r * w * u₂ + 1 := by omega
      have hru2_w : r * w * u₂ + 1 ≤ w * v₂ := by nlinarith only [hw, hru2_lt_v2]
      have hb_dvd : p ^ (r * w * u₂ + 1) ∣ b ^ v₂ := by
        rw [hb_eq]
        exact dvd_mul_of_dvd_left (pow_dvd_pow p hru2_w) _
      have ha_ndvd : ¬ p ^ (r * w * u₂ + 1) ∣ a ^ u₂ := by
        intro hd
        have hv_le := ((padicValNat_dvd_iff (r * w * u₂ + 1) (a ^ u₂)).mp hd).resolve_left
          (pow_pos ha_pos u₂).ne'
        have hval : padicValNat p (a ^ u₂) = r * w * u₂ := by
          rw [ha_eq, padicValNat.mul (pow_pos (by omega : 0 < M₀ + 1) u₂).ne' (pow_pos hp.pos _).ne',
            padicValNat_prime_pow_self hp]
          have h0 : padicValNat p ((M₀ + 1) ^ u₂) = 0 :=
            padicValNat.eq_zero_of_not_dvd (fun h => hp_ndvd_M1 (hp.dvd_of_dvd_pow h))
          omega
        omega
      have hc_pos : 0 < a ^ u₂ - b ^ v₂ := by omega
      have hsub_eq : a ^ u₂ = b ^ v₂ + (a ^ u₂ - b ^ v₂) := by
        have : b ^ v₂ < a ^ u₂ := by omega
        omega
      have hcas := padic_val_cascade_bound (p := p) (a := (M₀ + 1) ^ u₂) (b := 1) (q := b)
        (c := a ^ u₂ - b ^ v₂) (u := r * w * u₂) (v := v₂) (s := r * w * u₂ + 1)
        hp (pow_pos (by omega) _) hc_pos hs
        (by rw [← ha_eq, one_mul]; exact hsub_eq)
        (by simpa only [one_mul] using hb_dvd)
        (fun hd => by apply ha_ndvd; rw [hsub_eq]; exact dvd_add hb_dvd hd)
      have hleft : padicValNat p ((M₀ + 1) ^ u₂ * p ^ (r * w * u₂)) = r * w * u₂ := by
        rw [padicValNat.mul (pow_pos (by omega : 0 < M₀ + 1) _).ne' (pow_pos hp.pos _).ne',
          padicValNat_prime_pow_self hp]
        have h0 : padicValNat p ((M₀ + 1) ^ u₂) = 0 :=
          padicValNat.eq_zero_of_not_dvd (fun h => hp_ndvd_M1 (hp.dvd_of_dvd_pow h))
        omega
      rw [← hcas, hleft, hu2_eq, mul_add]
    have hv_match : padicValNat p ((M₀ + 1) ^ n - M₀ ^ n) = r * w * dx := by
      rw [heq_sub] at hv_left
      omega
    -- Step 4: Force `2 ∣ n` via `ZMod p` arithmetic (`M₀ + 1 ≡ -M₀ (mod p)`)
    have hn_even : 2 ∣ n := by
      by_contra hodd
      have hn_odd : n % 2 = 1 := by omega
      have hn_eq : n = 2 * (n / 2) + 1 := (Nat.div_add_mod n 2).symm.trans (by rw [hn_odd])
      have hM1_neg : ((M₀ + 1 : ℕ) : ZMod p) = -(M₀ : ZMod p) := by
        rw [← add_eq_zero_iff_eq_neg]
        have hdvd_z : (p : ℤ) ∣ (((M₀ + 1 : ℕ) + M₀ : ℕ) : ℤ) := by
          have heq2 : (M₀ + 1) + M₀ = 2 * M₀ + 1 := by ring
          rw [heq2]
          exact Int.natCast_dvd_natCast.mpr hp_dvd
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_z
        push_cast at hz
        simpa only [Nat.cast_add, Nat.cast_one] using hz
      have hsub_z : (((M₀ + 1) ^ n - M₀ ^ n : ℕ) : ZMod p) = -(2 : ZMod p) * (M₀ : ZMod p) ^ n := by
        have hle : M₀ ^ n ≤ (M₀ + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ M₀) n
        rw [Nat.cast_sub hle]
        push_cast
        have hM1_add : (M₀ : ZMod p) + 1 = ((M₀ + 1 : ℕ) : ZMod p) := by push_cast; rfl
        rw [hM1_add, hM1_neg]
        have hneg_pow : (-(M₀ : ZMod p)) ^ n = -((M₀ : ZMod p) ^ n) := by
          rw [hn_eq, pow_add, pow_mul, neg_sq, pow_one, ← pow_mul, mul_neg, ← pow_succ]
        rw [hneg_pow]
        ring
      have h2_ndvd : ¬ p ∣ 2 := by
        intro h2
        have := Nat.le_of_dvd (by norm_num) h2
        omega
      have h2_ne0 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hz0 : ((2 : ℤ) : ZMod p) = 0 := by simpa using h0
        exact h2_ndvd (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp hz0))
      have hM0_ne0 : (M₀ : ZMod p) ≠ 0 := by
        intro h0
        have hz0 : ((M₀ : ℤ) : ZMod p) = 0 := by simpa using h0
        exact hp_ndvd_M0 (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (M₀ : ℤ) p).mp hz0))
      have hpow_ne0 : (M₀ : ZMod p) ^ n ≠ 0 := pow_ne_zero n hM0_ne0
      have hneg2_ne0 : -(2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2_ne0
      have hsub_ne0 : (((M₀ + 1) ^ n - M₀ ^ n : ℕ) : ZMod p) ≠ 0 := by
        rw [hsub_z]
        exact mul_ne_zero hneg2_ne0 hpow_ne0
      have hndvd : ¬ p ∣ (M₀ + 1) ^ n - M₀ ^ n := by
        intro hd
        have hz0 : ((((M₀ + 1) ^ n - M₀ ^ n : ℕ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd_natCast.mpr hd)
        have hz0' : (((M₀ + 1) ^ n - M₀ ^ n : ℕ) : ZMod p) = 0 := by simpa using hz0
        exact hsub_ne0 hz0'
      have hval0 : padicValNat p ((M₀ + 1) ^ n - M₀ ^ n) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      have hrwdx : 1 ≤ r * w * dx := by
        have h1 : 1 ≤ r * w := Nat.mul_pos (by omega) hw
        exact Nat.mul_pos h1 hdx1
      omega
    -- Step 5: Odd-prime LTE gives `2 * 9^dx <= 2 * p^(r*w*dx) <= (2*M₀ + 1) * n`
    rcases hn_even with ⟨q, hq_eq⟩
    have hq_pos : 1 ≤ q := by omega
    have h_lte : r * w * dx = padicValNat p (2 * M₀ + 1) + padicValNat p q := by
      have hA : (M₀ + 1) ^ 2 = M₀ ^ 2 + (2 * M₀ + 1) := by ring
      have hsub : (M₀ + 1) ^ 2 - M₀ ^ 2 = 2 * M₀ + 1 := by omega
      have hpow_eq : (M₀ + 1) ^ n - M₀ ^ n = ((M₀ + 1) ^ 2) ^ q - (M₀ ^ 2) ^ q := by
        rw [hq_eq, pow_mul, pow_mul]
      have hsq_lt : M₀ ^ 2 < (M₀ + 1) ^ 2 := by nlinarith only [hm0_ge4]
      have hlte := padicValNat_odd_prime_pow_sub_pow hp hp3 q hq_pos (A := (M₀ + 1) ^ 2) (B := M₀ ^ 2)
        (pow_pos (by omega) 2) hsq_lt
        (fun h => hp_ndvd_M1 (hp.dvd_of_dvd_pow h))
        (fun h => hp_ndvd_M0 (hp.dvd_of_dvd_pow h))
        (by rw [hsub]; exact hp_dvd)
      rw [← hpow_eq, hsub] at hlte
      omega
    have hineq1 : 2 * p ^ (r * w * dx) ≤ (2 * M₀ + 1) * n := by
      have h1 : p ^ padicValNat p (2 * M₀ + 1) ≤ 2 * M₀ + 1 :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : p ^ padicValNat p q ≤ q :=
        Nat.le_of_dvd hq_pos pow_padicValNat_dvd
      rw [h_lte, pow_add]
      calc
        2 * (p ^ padicValNat p (2 * M₀ + 1) * p ^ padicValNat p q)
            ≤ 2 * ((2 * M₀ + 1) * q) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
        _ = (2 * M₀ + 1) * (2 * q) := by ring
        _ = (2 * M₀ + 1) * n := by rw [hq_eq]
    have hineq1_9 : 2 * 9 ^ dx ≤ (2 * M₀ + 1) * n := by
      have h9_le_prw : 9 ≤ p ^ (r * w) := by
        calc
          9 = 3 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ p ^ (r * w) := Nat.pow_le_pow_right hp.pos (by nlinarith only [hr, hw])
      have h9pow : 9 ^ dx ≤ p ^ (r * w * dx) := by
        rw [mul_comm (r * w) dx, pow_mul']
        exact Nat.pow_le_pow_left h9_le_prw dx
      exact le_trans (Nat.mul_le_mul_left 2 h9pow) hineq1
    -- Step 6: Coprime cancellation `M₀^n ∣ a^dx - 1` -> `2 * M₀^n < (2*M₀ + 1) * n * (M₀ + 1)^dx`
    have hdvd_M0n : M₀ ^ n ∣ a ^ dx - 1 := by
      have hmul_eq : a ^ n * (a ^ dx - 1) = (b ^ r) ^ n * (b ^ (v₂ - r * n) - 1) := by
        have ha1 : 1 ≤ a ^ dx := pow_pos ha_pos _
        have hdy : r * n < v₂ := by nlinarith only [hu_lt, hru2_lt_v2]
        have hb1 : 1 ≤ b ^ (v₂ - r * n) := pow_pos hb_pos _
        have h1 : a ^ u₂ = a ^ n * a ^ dx := by rw [hu2_eq, pow_add]
        have h2 : b ^ v₂ = (b ^ r) ^ n * b ^ (v₂ - r * n) := by
          rw [← hbr_n_eq, ← pow_add]
          congr 1
          omega
        zify [ha1, hb1, show (b ^ r) ^ n ≤ a ^ n by exact Nat.pow_le_pow_left hbr_lt_a.le n] at heq_sub ⊢
        rw [h1, h2] at heq_sub
        linarith
      have hred : (M₀ + 1) ^ n * (a ^ dx - 1) = M₀ ^ n * (b ^ (v₂ - r * n) - 1) := by
        have hpos : 0 < p ^ (r * w * n) := pow_pos hp.pos _
        refine Nat.eq_of_mul_eq_mul_left hpos ?_
        calc
          p ^ (r * w * n) * ((M₀ + 1) ^ n * (a ^ dx - 1))
              = ((p ^ (r * w)) ^ n * (M₀ + 1) ^ n) * (a ^ dx - 1) := by rw [pow_mul]; ring
          _ = a ^ n * (a ^ dx - 1) := by congr 1; dsimp [a]; rw [mul_pow]
          _ = (b ^ r) ^ n * (b ^ (v₂ - r * n) - 1) := hmul_eq
          _ = ((p ^ (r * w)) ^ n * M₀ ^ n) * (b ^ (v₂ - r * n) - 1) := by
              congr 1; rw [hbr_eq, mul_pow]
          _ = p ^ (r * w * n) * (M₀ ^ n * (b ^ (v₂ - r * n) - 1)) := by rw [pow_mul]; ring
      have hcop_base : Nat.Coprime M₀ (M₀ + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : Nat.gcd M₀ (M₀ + 1) ∣ M₀ := Nat.gcd_dvd_left M₀ (M₀ + 1)
        have h2 : Nat.gcd M₀ (M₀ + 1) ∣ M₀ + 1 := Nat.gcd_dvd_right M₀ (M₀ + 1)
        exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).mp h2)
      have hcop : Nat.Coprime (M₀ ^ n) ((M₀ + 1) ^ n) := hcop_base.pow n n
      exact hcop.dvd_of_dvd_mul_left ⟨b ^ (v₂ - r * n) - 1, hred⟩
    have hineq2 : 2 * M₀ ^ n < (2 * M₀ + 1) * n * (M₀ + 1) ^ dx := by
      have ha_pos' : 0 < a ^ dx - 1 :=
        Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : dx ≠ 0) ha_gt1)
      have hM0n_lt : M₀ ^ n < p ^ (r * w * dx) * (M₀ + 1) ^ dx := by
        have hle := Nat.le_of_dvd ha_pos' hdvd_M0n
        have ha_eq : a ^ dx = p ^ (r * w * dx) * (M₀ + 1) ^ dx := by
          dsimp [a]; rw [mul_pow, ← pow_mul]
        omega
      calc
        2 * M₀ ^ n < 2 * (p ^ (r * w * dx) * (M₀ + 1) ^ dx) := Nat.mul_lt_mul_of_pos_left hM0n_lt (by norm_num)
        _ = (2 * p ^ (r * w * dx)) * (M₀ + 1) ^ dx := by ring
        _ ≤ ((2 * M₀ + 1) * n) * (M₀ + 1) ^ dx := Nat.mul_le_mul_right _ hineq1
    -- Step 7: Off-ray bound `(M₀ + 1) ≤ n + dx`, `n ≤ 2 * dx`, and final contradiction `12 * dx^2 < 2 * 9^dx`
    have hineq3 : 3 * M₀ ^ (n + dx) < (M₀ + 1) ^ (n + dx) := by
      have hle_b : b ^ (r * (n + dx) + 1) ≤ b ^ v₂ := by
        apply Nat.pow_le_pow_right hb_pos
        rw [← hu2_eq]
        exact hru2_lt_v2
      have hlt_ab : b ^ (r * (n + dx) + 1) < a ^ (n + dx) := by
        calc
          b ^ (r * (n + dx) + 1) ≤ b ^ v₂ := hle_b
          _ < a ^ u₂ := by omega
          _ = a ^ (n + dx) := by rw [hu2_eq]
      have h_mul : p ^ (r * w * (n + dx)) * (p ^ w * m * M₀ ^ (n + dx)) <
          p ^ (r * w * (n + dx)) * (M₀ + 1) ^ (n + dx) := by
        calc
          p ^ (r * w * (n + dx)) * (p ^ w * m * M₀ ^ (n + dx))
              = (b ^ r) ^ (n + dx) * b := by rw [hbr_eq, mul_pow, ← pow_mul]; dsimp [b]; ring
          _ = b ^ (r * (n + dx) + 1) := by rw [← pow_mul, ← pow_succ]
          _ < a ^ (n + dx) := hlt_ab
          _ = p ^ (r * w * (n + dx)) * (M₀ + 1) ^ (n + dx) := by dsimp [a]; rw [mul_pow, ← pow_mul]
      have hcancel := Nat.lt_of_mul_lt_mul_left h_mul
      have h3_le_b : 3 ≤ p ^ w * m := by
        have hpw3 : 3 ≤ p ^ w := le_trans hp3 (Nat.le_self_pow (by omega) p)
        nlinarith only [hpw3, hm]
      calc
        3 * M₀ ^ (n + dx) ≤ p ^ w * m * M₀ ^ (n + dx) := Nat.mul_le_mul_right _ h3_le_b
        _ < (M₀ + 1) ^ (n + dx) := hcancel
    have hm_le_ndx : M₀ + 1 ≤ n + dx := by
      by_contra hgt
      have hle : n + dx ≤ M₀ := not_lt.mp hgt
      have hm1_lt := one_add_pow_lt_three_mul_local M₀ (by omega)
      have hpow_le : (M₀ + 1) ^ (n + dx) * M₀ ^ (M₀ - (n + dx)) ≤ (M₀ + 1) ^ M₀ := by
        calc
          (M₀ + 1) ^ (n + dx) * M₀ ^ (M₀ - (n + dx))
              ≤ (M₀ + 1) ^ (n + dx) * (M₀ + 1) ^ (M₀ - (n + dx)) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ M₀) _)
          _ = (M₀ + 1) ^ (n + dx + (M₀ - (n + dx))) := (pow_add _ _ _).symm
          _ = (M₀ + 1) ^ M₀ := by congr 1; omega
      have hbad : (3 * M₀ ^ (n + dx)) * M₀ ^ (M₀ - (n + dx)) < (M₀ + 1) ^ (n + dx) * M₀ ^ (M₀ - (n + dx)) :=
        Nat.mul_lt_mul_of_pos_right hineq3 (pow_pos (by omega) _)
      have hsimp : (3 * M₀ ^ (n + dx)) * M₀ ^ (M₀ - (n + dx)) = 3 * M₀ ^ M₀ := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      rw [hsimp] at hbad
      omega
    have hn_le_2dx : n ≤ 2 * dx := by
      by_contra hbig
      have hn_ge : 2 * dx + 2 ≤ n := by omega
      have h4m1 : 4 * (M₀ + 1) ≤ 5 * M₀ := by omega
      have h2m1 : 2 * M₀ + 1 ≤ 3 * M₀ := by omega
      have hpow45 : 4 ^ dx * (M₀ + 1) ^ dx ≤ 5 ^ dx * M₀ ^ dx := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left h4m1 dx
      have hm_pow_ge : 4 ^ (n - dx - 1) ≤ M₀ ^ (n - dx - 1) := Nat.pow_le_pow_left hm0_ge4 _
      have hbase := two_mul_four_pow_ge_three_mul_local dx n hdx1 hn_ge
      have hsplit_m : M₀ ^ n = M₀ ^ (dx + 1) * M₀ ^ (n - dx - 1) := by
        rw [← pow_add]; congr 1; omega
      have hsplit_4 : 4 ^ (n - 1) = 4 ^ dx * 4 ^ (n - dx - 1) := by
        rw [← pow_add]; congr 1; omega
      have h_rhs : ((2 * M₀ + 1) * n * (M₀ + 1) ^ dx) * 4 ^ dx ≤ (3 * n * 5 ^ dx) * M₀ ^ (dx + 1) := by
        calc
          ((2 * M₀ + 1) * n * (M₀ + 1) ^ dx) * 4 ^ dx
              = (2 * M₀ + 1) * n * (4 ^ dx * (M₀ + 1) ^ dx) := by ring
          _ ≤ (3 * M₀) * n * (5 ^ dx * M₀ ^ dx) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h2m1) hpow45
          _ = (3 * n * 5 ^ dx) * (M₀ * M₀ ^ dx) := by ring
          _ = (3 * n * 5 ^ dx) * M₀ ^ (dx + 1) := by rw [pow_succ']
      have h_lhs : (3 * n * 5 ^ dx) * M₀ ^ (dx + 1) ≤ (2 * M₀ ^ n) * 4 ^ dx := by
        calc
          (3 * n * 5 ^ dx) * M₀ ^ (dx + 1) ≤ (2 * 4 ^ (n - 1)) * M₀ ^ (dx + 1) :=
              Nat.mul_le_mul_right _ hbase
          _ = 2 * M₀ ^ (dx + 1) * 4 ^ (n - dx - 1) * 4 ^ dx := by rw [hsplit_4]; ring
          _ ≤ 2 * M₀ ^ (dx + 1) * M₀ ^ (n - dx - 1) * 4 ^ dx := by
              refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_pow_ge)
          _ = (2 * M₀ ^ n) * 4 ^ dx := by rw [hsplit_m]; ring
      have := Nat.mul_lt_mul_of_pos_right hineq2 (pow_pos (by norm_num : 0 < 4) dx)
      omega
    have hm_lt : 2 * M₀ + 1 < 6 * dx := by omega
    have hlt_12dx2 : (2 * M₀ + 1) * n < 12 * dx ^ 2 := by
      calc
        (2 * M₀ + 1) * n ≤ (2 * M₀ + 1) * (2 * dx) := Nat.mul_le_mul_left _ hn_le_2dx
        _ < (6 * dx) * (2 * dx) := Nat.mul_lt_mul_of_pos_right hm_lt (by omega)
        _ = 12 * dx ^ 2 := by ring
    have hnine := twelve_mul_sq_lt_two_mul_nine_pow dx hdx1
    omega
  rcases lt_trichotomy x₁ x₂ with hlt | heq_x | hgt
  · exfalso; exact h_wlog hx₁ hy₁ hx₂ hy₂ hlt heq₁ heq₂
  · subst heq_x
    have hb_eq : b ^ y₁ = b ^ y₂ := by omega
    have hy_eq : (p ^ w * m) ^ y₁ = (p ^ w * m) ^ y₂ := hb_eq
    exact ⟨rfl, (Nat.pow_right_injective hb_gt1) hy_eq⟩
  · exfalso; exact h_wlog hx₂ hy₂ hx₁ hy₁ hgt heq₂ heq₁

/-- Integer-subtraction form of `bennett_pillai_asymmetric_odd_prime_unbounded_c`. -/
theorem bennett_pillai_asymmetric_odd_prime_unbounded_c_int {p w r m c x₁ y₁ x₂ y₂ : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hw : 1 ≤ w) (hr : 2 ≤ r) (hm : 2 ≤ m)
    (hp_dvd : p ∣ 2 * m ^ r + 1) (hc1 : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁)
    (heq₁ : ((p ^ (r * w) * (m ^ r + 1) : ℕ) : ℤ) ^ x₁ - ((p ^ w * m : ℕ) : ℤ) ^ y₁ = (c : ℤ))
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₂ : ((p ^ (r * w) * (m ^ r + 1) : ℕ) : ℤ) ^ x₂ - ((p ^ w * m : ℕ) : ℤ) ^ y₂ = (c : ℤ)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have to_nat : ∀ {x y : ℕ}, (((p ^ (r * w) * (m ^ r + 1) : ℕ) : ℤ) ^ x - ((p ^ w * m : ℕ) : ℤ) ^ y = (c : ℤ)) →
      (p ^ (r * w) * (m ^ r + 1)) ^ x = (p ^ w * m) ^ y + c := by
    intro x y h
    have hZ : (((p ^ (r * w) * (m ^ r + 1)) ^ x : ℕ) : ℤ) = (((p ^ w * m) ^ y + c : ℕ) : ℤ) := by
      push_cast at h ⊢
      linarith only [h]
    exact_mod_cast hZ
  exact bennett_pillai_asymmetric_odd_prime_unbounded_c hp hp3 hw hr hm hp_dvd hc1
    hx₁ hy₁ (to_nat heq₁) hx₂ hy₂ (to_nat heq₂)

/-! ## Part II: Padé-Driven Arbitrary Composite Asymmetric Family `A2` -/

/-- **Explicit GCD and Asymmetric Valuation Verification for Family `A2`**:
for `a = s^(r*k) * (t^(r*k) + 1)` and `b = s^k * t^k`, `s^k ∣ gcd a b`, `1 < gcd a b`,
and for every prime `q ∣ s` with `¬ q ∣ t`, `padicValNat q b < padicValNat q a`. -/
theorem asymmetric_gcd_and_val_A2 {k t s r : ℕ} (hk : 3 ≤ k) (ht : 7 ≤ t) (hs : 2 ≤ s) (hr : 2 ≤ r) :
    let a := s ^ (r * k) * (t ^ (r * k) + 1)
    let b := s ^ k * t ^ k
    s ^ k ∣ Nat.gcd a b ∧ 1 < Nat.gcd a b ∧
      ∀ q : ℕ, q.Prime → q ∣ s → ¬ q ∣ t → padicValNat q b < padicValNat q a := by
  intro a b
  have hsk_dvd_srk : s ^ k ∣ s ^ (r * k) := by
    have heq : r * k = k + (r - 1) * k := by
      have : r = (r - 1) + 1 := by omega
      nth_rw 1 [this]
      ring
    rw [heq, pow_add]
    exact dvd_mul_right _ _
  have hsk_dvd_a : s ^ k ∣ a := dvd_mul_of_dvd_left hsk_dvd_srk _
  have hsk_dvd_b : s ^ k ∣ b := dvd_mul_right _ _
  have hgcd_dvd : s ^ k ∣ Nat.gcd a b := Nat.dvd_gcd hsk_dvd_a hsk_dvd_b
  have hsk_gt1 : 1 < s ^ k := Nat.one_lt_pow (by omega) (by omega)
  have hgcd_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by dsimp [a]; positivity)
  have hgcd_gt1 : 1 < Nat.gcd a b := lt_of_lt_of_le hsk_gt1 (Nat.le_of_dvd hgcd_pos hgcd_dvd)
  refine ⟨hgcd_dvd, hgcd_gt1, fun q hq hqs hqt => ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  have ha_pos : 0 < s ^ (r * k) := pow_pos (by omega) _
  have hM_pos : 0 < t ^ (r * k) + 1 := by omega
  have hb_pos1 : 0 < s ^ k := pow_pos (by omega) _
  have hb_pos2 : 0 < t ^ k := pow_pos (by omega) _
  have hv_spow : ∀ n : ℕ, padicValNat q (s ^ n) = n * padicValNat q s := fun n => by
    induction n with
    | zero => simp
    | succ n ihn =>
        rw [pow_succ', padicValNat.mul (by omega) (pow_pos (by omega) n).ne', ihn]
        ring
  have hv_qs : 1 ≤ padicValNat q s :=
    ((padicValNat_dvd_iff 1 s).mp (by simpa using hqs)).resolve_left (by omega)
  have hv_a : padicValNat q a = r * k * padicValNat q s + padicValNat q (t ^ (r * k) + 1) := by
    dsimp [a]
    rw [padicValNat.mul ha_pos.ne' hM_pos.ne', hv_spow (r * k)]
  have hv_b : padicValNat q b = k * padicValNat q s := by
    dsimp [b]
    rw [padicValNat.mul hb_pos1.ne' hb_pos2.ne', hv_spow k,
      padicValNat.eq_zero_of_not_dvd (fun h => hqt (hq.dvd_of_dvd_pow h)), add_zero]
  have hlt_rk : k * padicValNat q s < r * k * padicValNat q s := by
    calc
      k * padicValNat q s < 2 * (k * padicValNat q s) := by nlinarith only [hk, hv_qs]
      _ ≤ r * (k * padicValNat q s) := Nat.mul_le_mul_right _ hr
      _ = r * k * padicValNat q s := by ring
  omega

private lemma uniform_mu_le_k_sub_eighth_A2 {k T : ℕ} (hk : 3 ≤ k) (hT : 7 ≤ T) :
    let m : ℕ := T ^ k
    let M : ℕ := m + 1
    let γ : ℝ := (k : ℝ) ^ 2
    let E : ℝ := 4 * γ * (M : ℝ)
    let F : ℝ := γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ))
    let μ : ℝ := 1 + Real.log E / (-Real.log F)
    F < 1 ∧ μ ≤ (k : ℝ) - 1 / 8 := by
  intro m M γ E F μ
  have hm_ge_7k : 7 ^ k ≤ m := Nat.pow_le_pow_left hT k
  have hm_ge_343 : 343 ≤ m :=
    le_trans (by norm_num : 343 ≤ 7 ^ 3) (le_trans (Nat.pow_le_pow_right (by norm_num) hk) hm_ge_7k)
  have hm_pos : 0 < m := by omega
  have h2pow : ∀ j : ℕ, 2 ≤ j → j + 1 ≤ 2 ^ j := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => rw [pow_succ']; omega
  have hpoly : ∀ j : ℕ, 4 ≤ j →
      (8 * j ^ 2) ^ 8 * j ^ (16 * j - 18) ≤ 4 ^ (8 * j - 9) * 7 ^ (j * (8 * j - 17)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
        have h1 : (8 * (j + 1) ^ 2) ^ 8 ≤ 4 ^ 8 * (8 * j ^ 2) ^ 8 := by
          have hbase : 8 * (j + 1) ^ 2 ≤ 4 * (8 * j ^ 2) := by nlinarith only [hj]
          calc
            (8 * (j + 1) ^ 2) ^ 8 ≤ (4 * (8 * j ^ 2)) ^ 8 := Nat.pow_le_pow_left hbase 8
            _ = 4 ^ 8 * (8 * j ^ 2) ^ 8 := mul_pow _ _ _
        have h2 : (j + 1) ^ (16 * (j + 1) - 18) ≤ 7 ^ (16 * j - 9) * j ^ (16 * j - 18) := by
          have hexp : 16 * (j + 1) - 18 = (16 * j - 18) + 16 := by omega
          have hstep1 : (j + 1) ^ (16 * j - 18) ≤ (2 * j) ^ (16 * j - 18) :=
            Nat.pow_le_pow_left (by omega) _
          have hstep2 : (j + 1) ^ 16 ≤ (2 ^ j) ^ 16 := Nat.pow_le_pow_left (h2pow j (by omega)) 16
          have h2eq : 2 ^ (16 * j - 18) * (2 ^ j) ^ 16 = 4 ^ (16 * j - 9) := by
            rw [← pow_mul, ← pow_add]
            have he : 16 * j - 18 + j * 16 = 2 * (16 * j - 9) := by omega
            rw [he, pow_mul 2 2 (16 * j - 9)]
            norm_num
          calc
            (j + 1) ^ (16 * (j + 1) - 18) = (j + 1) ^ (16 * j - 18) * (j + 1) ^ 16 := by rw [hexp, pow_add]
            _ ≤ (2 * j) ^ (16 * j - 18) * (2 ^ j) ^ 16 := Nat.mul_le_mul hstep1 hstep2
            _ = (2 ^ (16 * j - 18) * (2 ^ j) ^ 16) * j ^ (16 * j - 18) := by rw [mul_pow]; ring
            _ = 4 ^ (16 * j - 9) * j ^ (16 * j - 18) := by rw [h2eq]
            _ ≤ 7 ^ (16 * j - 9) * j ^ (16 * j - 18) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
        have hexp4 : 8 * (j + 1) - 9 = 8 + (8 * j - 9) := by omega
        have hexp7 : (j + 1) * (8 * (j + 1) - 17) = (16 * j - 9) + j * (8 * j - 17) := by
          zify [show 17 ≤ 8 * j by omega, show 17 ≤ 8 * (j + 1) by omega, show 9 ≤ 16 * j by omega]
          ring
        calc
          (8 * (j + 1) ^ 2) ^ 8 * (j + 1) ^ (16 * (j + 1) - 18)
              ≤ (4 ^ 8 * (8 * j ^ 2) ^ 8) * (7 ^ (16 * j - 9) * j ^ (16 * j - 18)) := Nat.mul_le_mul h1 h2
          _ = (4 ^ 8 * 7 ^ (16 * j - 9)) * ((8 * j ^ 2) ^ 8 * j ^ (16 * j - 18)) := by ring
          _ ≤ (4 ^ 8 * 7 ^ (16 * j - 9)) * (4 ^ (8 * j - 9) * 7 ^ (j * (8 * j - 17))) :=
              Nat.mul_le_mul_left _ ih
          _ = (4 ^ 8 * 4 ^ (8 * j - 9)) * (7 ^ (16 * j - 9) * 7 ^ (j * (8 * j - 17))) := by ring
          _ = 4 ^ (8 * (j + 1) - 9) * 7 ^ ((j + 1) * (8 * (j + 1) - 17)) := by
              rw [← pow_add, ← pow_add, hexp4, hexp7]
  have hF_nat : k ^ 2 < 4 * m := by
    have hk2 : ∀ j : ℕ, 3 ≤ j → j ^ 2 < 7 ^ j := fun j hj => by
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j hj ihj =>
          calc
            (j + 1) ^ 2 ≤ 2 * j ^ 2 := by nlinarith only [hj]
            _ < 7 * j ^ 2 := by nlinarith only [hj]
            _ < 7 * 7 ^ j := Nat.mul_lt_mul_of_pos_left ihj (by norm_num)
            _ = 7 ^ (j + 1) := (pow_succ' 7 j).symm
    have := lt_of_lt_of_le (hk2 k hk) hm_ge_7k
    omega
  have hmarg_nat : (4 * k ^ 2 * (m + 1)) ^ 8 * k ^ (2 * (8 * k - 9)) ≤ (4 * m) ^ (8 * k - 9) := by
    by_cases hk3 : k = 3
    · subst hk3
      rw [show 2 * (8 * 3 - 9) = 30 by norm_num, show 8 * 3 - 9 = 15 by norm_num]
      have hbase : 343 * (m + 1) ≤ 344 * m := by omega
      have hm7 : 343 ^ 7 ≤ m ^ 7 := Nat.pow_le_pow_left hm_ge_343 7
      have hconst : (36 * 344) ^ 8 * 3 ^ 30 ≤ (4 * 343) ^ 15 := by norm_num
      refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 343 ^ 15)
      calc
        343 ^ 15 * ((4 * 3 ^ 2 * (m + 1)) ^ 8 * 3 ^ 30)
            = 343 ^ 7 * (36 * (343 * (m + 1))) ^ 8 * 3 ^ 30 := by ring
        _ ≤ m ^ 7 * (36 * (344 * m)) ^ 8 * 3 ^ 30 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hm7 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hbase) 8))
        _ = m ^ 15 * ((36 * 344) ^ 8 * 3 ^ 30) := by ring
        _ ≤ m ^ 15 * (4 * 343) ^ 15 := Nat.mul_le_mul_left _ hconst
        _ = 343 ^ 15 * (4 * m) ^ 15 := by ring
    · have hk4 : 4 ≤ k := by omega
      have hpo := hpoly k hk4
      have hm_pow : 7 ^ (k * (8 * k - 17)) ≤ m ^ (8 * k - 17) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left hm_ge_7k _
      have hcomb1 : 4 * k ^ 2 * (m + 1) ≤ 8 * k ^ 2 * m := by nlinarith only [hm_pos]
      rw [show 2 * (8 * k - 9) = 16 * k - 18 by omega]
      calc
        (4 * k ^ 2 * (m + 1)) ^ 8 * k ^ (16 * k - 18)
            ≤ (8 * k ^ 2 * m) ^ 8 * k ^ (16 * k - 18) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcomb1 8)
        _ = m ^ 8 * ((8 * k ^ 2) ^ 8 * k ^ (16 * k - 18)) := by rw [mul_pow]; ring
        _ ≤ m ^ 8 * (4 ^ (8 * k - 9) * 7 ^ (k * (8 * k - 17))) := Nat.mul_le_mul_left _ hpo
        _ ≤ m ^ 8 * (4 ^ (8 * k - 9) * m ^ (8 * k - 17)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm_pow)
        _ = 4 ^ (8 * k - 9) * (m ^ 8 * m ^ (8 * k - 17)) := by ring
        _ = 4 ^ (8 * k - 9) * m ^ (8 * k - 9) := by rw [← pow_add, show 8 + (8 * k - 17) = 8 * k - 9 by omega]
        _ = (4 * m) ^ (8 * k - 9) := (mul_pow 4 m _).symm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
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
    linarith only [hlog]
  refine ⟨hF_lt1, ?_⟩
  dsimp [μ]
  linarith only [hdiv]

private lemma one_add_pow_ge_linear_A2 (m x : ℕ) (hx : 1 ≤ x) :
    m ^ x + x * m ^ (x - 1) ≤ (m + 1) ^ x := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
      have hx1 : x - 1 + 1 = x := Nat.sub_add_cancel hx
      have hmul : (m ^ x + x * m ^ (x - 1)) * (m + 1) ≤ (m + 1) ^ x * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) ih
      have hexp : (m ^ x + x * m ^ (x - 1)) * (m + 1) =
          m ^ (x + 1) + (x + 1) * m ^ x + x * m ^ (x - 1) := by
        calc
          (m ^ x + x * m ^ (x - 1)) * (m + 1)
              = m * m ^ x + x * (m * m ^ (x - 1)) + m ^ x + x * m ^ (x - 1) := by ring
          _ = m ^ (x + 1) + x * m ^ x + m ^ x + x * m ^ (x - 1) := by
              rw [← pow_succ', ← pow_succ', hx1]
          _ = m ^ (x + 1) + (x + 1) * m ^ x + x * m ^ (x - 1) := by ring
      rw [pow_succ _ x]
      calc
        m ^ (x + 1) + (x + 1) * m ^ x ≤ m ^ (x + 1) + (x + 1) * m ^ x + x * m ^ (x - 1) := by omega
        _ = (m ^ x + x * m ^ (x - 1)) * (m + 1) := hexp.symm
        _ ≤ (m + 1) ^ x * (m + 1) := hmul

private lemma one_add_pow_lt_three_mul_A2 (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ m < 3 * m ^ m :=
  one_add_pow_lt_three_mul_local m hm

private lemma forty_mul_lt_seven_pow_A2 (k : ℕ) (hk : 3 ≤ k) :
    40 * k + 1 ≤ 7 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ']
      omega

private lemma ninety_six_sq_le_seven_pow_two_A2 (k : ℕ) (hk : 3 ≤ k) :
    96 * k ^ 2 ≤ 7 ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hsq : 96 * (k + 1) ^ 2 ≤ 49 * (96 * k ^ 2) := by
        have h : (k + 1) ^ 2 ≤ 49 * k ^ 2 := by nlinarith only [hk]
        calc
          96 * (k + 1) ^ 2 ≤ 96 * (49 * k ^ 2) := Nat.mul_le_mul_left 96 h
          _ = 49 * (96 * k ^ 2) := by ring
      have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hexp, pow_add]
      calc
        96 * (k + 1) ^ 2 ≤ 49 * (96 * k ^ 2) := hsq
        _ ≤ 49 * 7 ^ (2 * k) := Nat.mul_le_mul_left 49 ih
        _ = 7 ^ (2 * k) * 7 ^ 2 := by ring

/-- **Track 1 Main Theorem II (Padé-Driven Arbitrary Composite Asymmetric Classification)**:
for every `k ≥ 3`, `t ≥ 7`, `s ≥ 2`, `r ≥ 2`, `x, y ≥ 1`, and
`1 ≤ c ≤ 3 * s^(2*r*k) * t^(r*k)`, the asymmetric Pillai equation
`(s^(r*k)*(t^(r*k) + 1))^x = (s^k * t^k)^y + c` holds iff either
`x = 1 ∧ 1 ≤ y ∧ y ≤ r ∧ c = s^(r*k)*(t^(r*k) + 1) - (s^k * t^k)^y` or
`x = 2 ∧ y = 2 * r ∧ c = s^(2*r*k) * (2 * t^(r*k) + 1)`. -/
theorem bennett_pillai_asymmetric_pade_exact {k t s r x y c : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hs : 2 ≤ s) (hr : 2 ≤ r)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hc1 : 1 ≤ c) (hc_hi : c ≤ 3 * s ^ (2 * r * k) * t ^ (r * k)) :
    (s ^ (r * k) * (t ^ (r * k) + 1)) ^ x = (s ^ k * t ^ k) ^ y + c ↔
      (x = 1 ∧ 1 ≤ y ∧ y ≤ r ∧ c = s ^ (r * k) * (t ^ (r * k) + 1) - (s ^ k * t ^ k) ^ y) ∨
        (x = 2 ∧ y = 2 * r ∧ c = s ^ (2 * r * k) * (2 * t ^ (r * k) + 1)) := by
  set T : ℕ := t ^ r
  set m : ℕ := T ^ k
  set M : ℕ := m + 1
  set g : ℕ := s ^ (r * k)
  set a : ℕ := g * M
  set b : ℕ := s ^ k * t ^ k
  have hm_eq : m = t ^ (r * k) := by dsimp [m, T]; rw [← pow_mul]
  have hT_ge49 : 49 ≤ T := by
    dsimp [T]
    calc
      49 = 7 ^ 2 := by norm_num
      _ ≤ 7 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      _ ≤ t ^ r := Nat.pow_le_pow_left ht r
  have hm_ge_7rk : 7 ^ (r * k) ≤ m := by
    rw [hm_eq]; exact Nat.pow_le_pow_left ht _
  have hm_ge_72k : 7 ^ (2 * k) ≤ m :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hk, hr])) hm_ge_7rk
  have hm_ge_76 : 7 ^ 6 ≤ m :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hk])) hm_ge_72k
  have hm_pos : 0 < m := by omega
  have hM_pos : 0 < M := by omega
  have hg_pos : 0 < g := pow_pos (by omega) _
  have hb_pos : 0 < b := mul_pos (pow_pos (by omega) k) (pow_pos (by omega) k)
  have hg8 : 64 ≤ g := by
    dsimp [g]
    calc
      64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (r * k) := Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hk, hr])
      _ ≤ s ^ (r * k) := Nat.pow_le_pow_left hs _
  have hb_ge_2744 : 2744 ≤ b := by
    have hsk : 8 ≤ s ^ k := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        _ ≤ s ^ k := Nat.pow_le_pow_left hs k
    have htk : 343 ≤ t ^ k := by
      calc
        343 = 7 ^ 3 := by norm_num
        _ ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        _ ≤ t ^ k := Nat.pow_le_pow_left ht k
    dsimp [b]
    nlinarith only [hsk, htk]
  have hbr_eq : b ^ r = g * m := by
    dsimp [b, g]; rw [hm_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm k r]
  have hb2r_eq : b ^ (2 * r) = g ^ 2 * m ^ 2 := by
    rw [mul_comm 2 r, pow_mul, hbr_eq, mul_pow]
  have hgm_gt1 : 1 < g * m := by nlinarith only [hg8, hm_ge_76]
  have hc_le_3g2m : c ≤ 3 * g ^ 2 * m := by
    have hg2 : s ^ (2 * r * k) = g ^ 2 := by
      dsimp [g]; rw [show 2 * r * k = (r * k) * 2 by ring, pow_mul]
    rw [← hm_eq] at hc_hi
    calc
      c ≤ 3 * s ^ (2 * r * k) * m := hc_hi
      _ = 3 * g ^ 2 * m := by rw [hg2]
  constructor
  · intro heq
    rw [← hm_eq] at heq
    change a ^ x = b ^ y + c at heq
    by_cases hx_le : x ≤ m
    · rcases (by omega : x = 1 ∨ x = 2 ∨ 3 ≤ x) with rfl | rfl | hx3
      · rw [pow_one] at heq
        rcases le_or_gt y r with hy_le | hy_gt
        · refine Or.inl ⟨rfl, hy1, hy_le, ?_⟩
          have hc_eq : c = a - b ^ y := by omega
          simpa [a, g, M, b, hm_eq] using hc_eq
        · exfalso
          have hr1 : r + 1 ≤ y := hy_gt
          have hby_ge : g * m * b ≤ b ^ y := by
            calc
              g * m * b = b ^ r * b := by rw [hbr_eq]
              _ = b ^ (r + 1) := by rw [← pow_succ]
              _ ≤ b ^ y := Nat.pow_le_pow_right hb_pos hr1
          have hlt_a : g * (m + 1) < g * m * b := by
            calc
              g * (m + 1) ≤ g * (2 * m) := Nat.mul_le_mul_left g (by omega)
              _ = g * m * 2 := by ring
              _ < g * m * b := Nat.mul_lt_mul_of_pos_left (by omega : 2 < b) (mul_pos hg_pos hm_pos)
          dsimp [a, M] at heq
          omega
      · have ha2 : a ^ 2 = g ^ 2 * m ^ 2 + 2 * g ^ 2 * m + g ^ 2 := by
          dsimp [a, M]; ring
        rw [ha2] at heq
        rcases lt_trichotomy y (2 * r) with hy_lt | rfl | hy_gt
        · exfalso
          have hy_le : y ≤ 2 * r - 1 := by omega
          have h2y_le : 2 * b ^ y ≤ g ^ 2 * m ^ 2 := by
            have h1 : b ^ y ≤ b ^ (2 * r - 1) := Nat.pow_le_pow_right hb_pos hy_le
            have h2 : 2 * b ^ (2 * r - 1) ≤ b ^ (2 * r) := by
              have hsplit : b ^ (2 * r) = b ^ (2 * r - 1) * b := by
                have : 2 * r = (2 * r - 1) + 1 := by omega
                nth_rw 1 [this]
                rw [pow_succ]
              rw [hsplit, mul_comm 2]
              exact Nat.mul_le_mul_left _ (by omega : 2 ≤ b)
            rw [← hb2r_eq]
            omega
          have h6m_lt : 6 * g ^ 2 * m < g ^ 2 * m ^ 2 := by
            have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
            calc
              6 * g ^ 2 * m = g ^ 2 * (6 * m) := by ring
              _ < g ^ 2 * (m * m) := Nat.mul_lt_mul_of_pos_left (by nlinarith only [hm_ge_76]) hg2_pos
              _ = g ^ 2 * m ^ 2 := by ring
          have hsum_lt : 2 * (b ^ y + c) < 2 * (g ^ 2 * m ^ 2 + 2 * g ^ 2 * m + g ^ 2) := by
            have h2c : 2 * c ≤ 6 * g ^ 2 * m := by linarith only [hc_le_3g2m]
            have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
            nlinarith only [h2y_le, h2c, h6m_lt, hg2_pos, hm_pos]
          omega
        · refine Or.inr ⟨rfl, rfl, ?_⟩
          rw [hb2r_eq] at heq
          have hg2_eq : s ^ (2 * r * k) = g ^ 2 := by
            dsimp [g]; rw [show 2 * r * k = (r * k) * 2 by ring, pow_mul]
          rw [hg2_eq, ← hm_eq]
          have hc_eq : c = g ^ 2 * (2 * m + 1) := by linarith only [heq]
          exact hc_eq
        · exfalso
          have hby_ge : g ^ 2 * m ^ 2 * b ≤ b ^ y := by
            calc
              g ^ 2 * m ^ 2 * b = b ^ (2 * r) * b := by rw [hb2r_eq]
              _ = b ^ (2 * r + 1) := by rw [← pow_succ]
              _ ≤ b ^ y := Nat.pow_le_pow_right hb_pos hy_gt
          have h_lt_rhs : g ^ 2 * m ^ 2 + 2 * g ^ 2 * m + g ^ 2 < g ^ 2 * m ^ 2 * b := by
            have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
            have hm_step : 2 * m + 1 ≤ 2 * m ^ 2 := by nlinarith only [hm_ge_76]
            calc
              g ^ 2 * m ^ 2 + 2 * g ^ 2 * m + g ^ 2 = g ^ 2 * m ^ 2 + g ^ 2 * (2 * m + 1) := by ring
              _ ≤ g ^ 2 * m ^ 2 + g ^ 2 * (2 * m ^ 2) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hm_step) _
              _ = g ^ 2 * m ^ 2 * 3 := by ring
              _ < g ^ 2 * m ^ 2 * b :=
                  Nat.mul_lt_mul_of_pos_left (by omega : 3 < b) (mul_pos hg2_pos (pow_pos hm_pos 2))
          omega
      · exfalso
        have hlin : m ^ x + x * m ^ (x - 1) ≤ M ^ x := one_add_pow_ge_linear_A2 m x (by omega)
        have h1 : x * m ^ (x - 1) ≤ M ^ x - m ^ x := by omega
        have hc_lt : c < g ^ x * (M ^ x - m ^ x) := by
          have hx3_g : g ^ 3 ≤ g ^ x := Nat.pow_le_pow_right hg_pos hx3
          have hm1_le : m ≤ m ^ (x - 1) := Nat.le_self_pow (by omega) m
          have hg23 : 3 * g ^ 2 < 3 * g ^ 3 := by
            calc
              3 * g ^ 2 < 3 * 64 * g ^ 2 := by nlinarith only [pow_pos hg_pos 2]
              _ ≤ 3 * g * g ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hg8)
              _ = 3 * g ^ 3 := by ring
          calc
            c ≤ 3 * g ^ 2 * m := hc_le_3g2m
            _ < 3 * g ^ 3 * m := Nat.mul_lt_mul_of_pos_right hg23 hm_pos
            _ ≤ 3 * g ^ x * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hx3_g)
            _ = g ^ x * (3 * m) := by ring
            _ ≤ g ^ x * (x * m ^ (x - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx3 hm1_le)
            _ ≤ g ^ x * (M ^ x - m ^ x) := Nat.mul_le_mul_left _ h1
        have hby_gt : b ^ (r * x) < b ^ y := by
          rw [pow_mul, hbr_eq, mul_pow]
          have hax : a ^ x = g ^ x * M ^ x := by dsimp [a]; rw [mul_pow]
          rw [hax] at heq
          rw [Nat.mul_sub_left_distrib] at hc_lt
          omega
        have hrx_lt_y : r * x < y :=
          (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hby_gt
        have hM_lt_3m : M ^ x < 3 * m ^ x := by
          have hm1_m := one_add_pow_lt_three_mul_A2 m hm_pos
          have h_mul_le : M ^ x * m ^ (m - x) ≤ M ^ m := by
            calc
              M ^ x * m ^ (m - x) ≤ M ^ x * M ^ (m - x) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
              _ = M ^ (x + (m - x)) := (pow_add _ _ _).symm
              _ = M ^ m := by congr 1; omega
          have hlt_mul : M ^ x * m ^ (m - x) < (3 * m ^ x) * m ^ (m - x) := by
            calc
              M ^ x * m ^ (m - x) ≤ M ^ m := h_mul_le
              _ < 3 * m ^ m := hm1_m
              _ = (3 * m ^ x) * m ^ (m - x) := by rw [mul_assoc, ← pow_add]; congr 2; omega
          exact Nat.lt_of_mul_lt_mul_right hlt_mul
        have hax_lt_brx1 : a ^ x < b ^ (r * x + 1) := by
          calc
            a ^ x = g ^ x * M ^ x := by dsimp [a]; rw [mul_pow]
            _ < g ^ x * (3 * m ^ x) := Nat.mul_lt_mul_of_pos_left hM_lt_3m (pow_pos hg_pos x)
            _ = (g * m) ^ x * 3 := by rw [mul_pow]; ring
            _ < (g * m) ^ x * b :=
                Nat.mul_lt_mul_of_pos_left (by omega : 3 < b) (pow_pos (mul_pos hg_pos hm_pos) x)
            _ = b ^ (r * x + 1) := by rw [← hbr_eq, ← pow_mul, ← pow_succ]
        have hby_lt : b ^ y < b ^ (r * x + 1) := by omega
        have hy_lt : y < r * x + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hby_lt
        omega
    · -- Large `x > m` case: Padé elimination via `EffectivePadeBaker2Var`
      exfalso
      have hx_gt : m < x := not_le.mp hx_le
      have hx3 : 3 ≤ x := by omega
      have hrx_lt_y : r * x < y := by
        have hlin : m ^ x + x * m ^ (x - 1) ≤ M ^ x := one_add_pow_ge_linear_A2 m x (by omega)
        have h1 : x * m ^ (x - 1) ≤ M ^ x - m ^ x := by omega
        have hc_lt : c < g ^ x * (M ^ x - m ^ x) := by
          have hx3_g : g ^ 3 ≤ g ^ x := Nat.pow_le_pow_right hg_pos hx3
          have hm1_le : m ≤ m ^ (x - 1) := Nat.le_self_pow (by omega) m
          have hg23 : 3 * g ^ 2 < 3 * g ^ 3 := by
            calc
              3 * g ^ 2 < 3 * 64 * g ^ 2 := by nlinarith only [pow_pos hg_pos 2]
              _ ≤ 3 * g * g ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hg8)
              _ = 3 * g ^ 3 := by ring
          calc
            c ≤ 3 * g ^ 2 * m := hc_le_3g2m
            _ < 3 * g ^ 3 * m := Nat.mul_lt_mul_of_pos_right hg23 hm_pos
            _ ≤ 3 * g ^ x * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hx3_g)
            _ = g ^ x * (3 * m) := by ring
            _ ≤ g ^ x * (x * m ^ (x - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx3 hm1_le)
            _ ≤ g ^ x * (M ^ x - m ^ x) := Nat.mul_le_mul_left _ h1
        have hby_gt : b ^ (r * x) < b ^ y := by
          rw [pow_mul, hbr_eq, mul_pow]
          have hax : a ^ x = g ^ x * M ^ x := by dsimp [a]; rw [mul_pow]
          rw [hax] at heq
          rw [Nat.mul_sub_left_distrib] at hc_lt
          omega
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hby_gt
      have hy_gt_rm : r * (m + 1) ≤ y := by nlinarith only [hrx_lt_y, hx_gt]
      have heq_M : M ^ x * (s ^ (r * x)) ^ k = (s * t) ^ (k * y) + c := by
        calc
          M ^ x * (s ^ (r * x)) ^ k
              = (s ^ (r * k)) ^ x * M ^ x := by rw [← pow_mul, ← pow_mul]; ring_nf
          _ = a ^ x := by dsimp [a, g]; rw [← mul_pow]
          _ = b ^ y + c := heq
          _ = (s * t) ^ (k * y) + c := by dsimp [b]; rw [← mul_pow, pow_mul]
      set q : ℕ := x % k
      set X : ℕ := s ^ (r * x) * M ^ (x / k)
      set Y : ℕ := (s * t) ^ y
      have hx_div : x = q + k * (x / k) := (Nat.mod_add_div x k).symm
      have hred_eq : M ^ q * X ^ k = Y ^ k + c := by
        calc
          M ^ q * X ^ k = M ^ q * ((s ^ (r * x)) ^ k * (M ^ (x / k)) ^ k) := by
              dsimp [X]; rw [mul_pow]
          _ = (s ^ (r * x)) ^ k * (M ^ q * M ^ (k * (x / k))) := by
              rw [← pow_mul M (x / k) k, mul_comm (x / k) k]; ring
          _ = (s ^ (r * x)) ^ k * M ^ x := by rw [← pow_add, ← hx_div]
          _ = Y ^ k + c := by
              dsimp [Y]
              rw [← pow_mul (s * t) y k, mul_comm y k, ← heq_M, mul_comm]
      have hqk : q < k := Nat.mod_lt x (by omega)
      by_cases hq0 : q = 0
      · rw [hq0, pow_zero, one_mul] at hred_eq
        have hXY : Y < X := by
          by_contra hle
          have : X ^ k ≤ Y ^ k := Nat.pow_le_pow_left (not_lt.mp hle) k
          omega
        have hdiff_sub : k * Y ^ (k - 1) ≤ X ^ k - Y ^ k := by
          have hba1 : Y + 1 ≤ X := hXY
          have hpow : (Y + 1) ^ k ≤ X ^ k := Nat.pow_le_pow_left hba1 k
          have hlin := one_add_pow_ge_linear_A2 Y k (by omega)
          omega
        have hc_ge : k * Y ^ (k - 1) ≤ c := by omega
        have hy_2rk : 2 * r * k ≤ y := by
          have hk_pow : 40 * k + 1 ≤ 7 ^ k := forty_mul_lt_seven_pow_A2 k hk
          have h7km : 7 ^ k ≤ m :=
            le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hk, hr])) hm_ge_7rk
          have h2k_le_m1 : 2 * k ≤ m + 1 := by omega
          calc
            2 * r * k = r * (2 * k) := by ring
            _ ≤ r * (m + 1) := Nat.mul_le_mul_left r h2k_le_m1
            _ ≤ y := hy_gt_rm
        have hgm2_le_Y : g ^ 2 * m ^ 2 ≤ Y := by
          have : (s * t) ^ (2 * r * k) ≤ (s * t) ^ y := Nat.pow_le_pow_right (by positivity) hy_2rk
          have hst2 : (s * t) ^ (2 * r * k) = g ^ 2 * m ^ 2 := by
            dsimp [g]; rw [hm_eq, show 2 * r * k = r * k * 2 by ring, pow_mul, mul_pow, pow_mul, pow_mul]; ring
          exact hst2 ▸ this
        have hY_pos : 1 ≤ Y := Nat.succ_le_of_lt (pow_pos (by positivity) y)
        have hY2_le : Y ^ 2 ≤ Y ^ (k - 1) :=
          Nat.pow_le_pow_right hY_pos (by omega : 2 ≤ k - 1)
        have hbig : 3 * (g ^ 2 * m ^ 2) ^ 2 ≤ c := by
          calc
            3 * (g ^ 2 * m ^ 2) ^ 2 ≤ 3 * Y ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hgm2_le_Y 2)
            _ ≤ k * Y ^ (k - 1) := Nat.mul_le_mul hk hY2_le
            _ ≤ c := hc_ge
        have h2Q : 2 ≤ g ^ 2 * m ^ 2 := by
          calc
            2 ≤ 64 ^ 2 * 1 ^ 2 := by norm_num
            _ ≤ g ^ 2 * m ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hg8 2) (Nat.pow_le_pow_left (by omega : 1 ≤ m) 2)
        have h3m_le_3m2 : 3 * g ^ 2 * m ≤ 3 * g ^ 2 * m ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) m)
        nlinarith only [hbig, hc_le_3g2m, h3m_le_3m2, h2Q]
      · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have hY_pos : 1 ≤ Y := Nat.succ_le_of_lt (pow_pos (by positivity) y)
        have hX_pos : 1 ≤ X := Nat.succ_le_of_lt (mul_pos (pow_pos (by omega) _) (pow_pos hM_pos _))
        have hγ_denom : ∀ n : ℕ, (padeDenom k n : ℝ) ≤ ((k : ℝ) ^ 2) ^ n := fun n => by
          have h := padeDenom_le_pow_two (k := k) (by omega) n
          have hR : (padeDenom k n : ℝ) ≤ ((k ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast h
          have hpow : ((k ^ (2 * n) : ℕ) : ℝ) = ((k : ℝ) ^ 2) ^ n := by push_cast; rw [pow_mul]
          exact hpow ▸ hR
        obtain ⟨hF_lt1, hμ_le⟩ := uniform_mu_le_k_sub_eighth_A2 (k := k) (T := T) hk (by omega : 7 ≤ T)
        set γ : ℝ := (k : ℝ) ^ 2
        set p_int : ℤ := ((T ^ q * X : ℕ) : ℤ)
        have hirr := effective_irrationality_rpow (k := k) (r := q) (m := m) (M := M) (γ := γ)
          hk hq1 hqk hm_pos (by dsimp [M]; omega) (by dsimp [γ]; positivity) hγ_denom
          hF_lt1 p_int Y hY_pos
        dsimp only at hirr
        set ν : ℝ := (q : ℝ) / k
        set θ : ℝ := ((m : ℝ) / (M : ℝ)) ^ ν
        set E : ℝ := 4 * γ * (M : ℝ)
        set F : ℝ := γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ))
        set μ : ℝ := 1 + Real.log E / (-Real.log F)
        have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
        have hYR : (0 : ℝ) < Y := Nat.cast_pos.mpr hY_pos
        have hkR : (0 : ℝ) < k := by positivity
        have hθ_pos : 0 < θ := by dsimp [θ]; positivity
        have hθk : θ ^ k = (m : ℝ) ^ q / (M : ℝ) ^ q := by
          dsimp [θ, ν]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hmR hMR).le]
          have hexp : ((q : ℝ) / (k : ℝ)) * (k : ℝ) = (q : ℝ) := by field_simp [hkR.ne']
          rw [hexp, Real.rpow_natCast, div_pow]
        set qrat : ℝ := (p_int : ℝ) / (Y : ℝ)
        have hqrat_pos : 0 < qrat := by dsimp [qrat, p_int]; positivity
        have hmq_eq : (m : ℝ) ^ q = (T : ℝ) ^ (q * k) := by
          dsimp [m]; push_cast; rw [← pow_mul, mul_comm k q]
        have hdiff_k : qrat ^ k - θ ^ k = θ ^ k * (c : ℝ) / (Y : ℝ) ^ k := by
          have heqR : (M : ℝ) ^ q * (X : ℝ) ^ k = (Y : ℝ) ^ k + (c : ℝ) := by exact_mod_cast hred_eq
          dsimp [qrat, p_int]
          push_cast
          rw [div_pow, mul_pow, ← pow_mul, hθk, ← hmq_eq]
          have hsub : (X : ℝ) ^ k / (Y : ℝ) ^ k - 1 / (M : ℝ) ^ q = (c : ℝ) / ((M : ℝ) ^ q * (Y : ℝ) ^ k) := by
            have h1 : (M : ℝ) ^ q * (X : ℝ) ^ k - (Y : ℝ) ^ k = (c : ℝ) := by linarith only [heqR]
            field_simp [hMR.ne', hYR.ne']
            linarith only [h1]
          calc
            (m : ℝ) ^ q * (X : ℝ) ^ k / (Y : ℝ) ^ k - (m : ℝ) ^ q / (M : ℝ) ^ q
                = (m : ℝ) ^ q * ((X : ℝ) ^ k / (Y : ℝ) ^ k - 1 / (M : ℝ) ^ q) := by ring
            _ = (m : ℝ) ^ q * ((c : ℝ) / ((M : ℝ) ^ q * (Y : ℝ) ^ k)) := by rw [hsub]
            _ = ((m : ℝ) ^ q / (M : ℝ) ^ q) * (c : ℝ) / (Y : ℝ) ^ k := by ring
        have hqrat_gt_θ : θ < qrat := by
          by_contra hle
          have hpow_le : qrat ^ k ≤ θ ^ k := pow_le_pow_left₀ hqrat_pos.le (not_lt.mp hle) k
          have hpos_rhs : 0 < θ ^ k * (c : ℝ) / (Y : ℝ) ^ k := by
            have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
            positivity
          linarith only [hdiff_k, hpow_le, hpos_rhs]
        have hgeom : qrat ^ k - θ ^ k = (qrat - θ) * ∑ i ∈ Finset.range k, qrat ^ i * θ ^ (k - 1 - i) := by
          have hgen : ∀ (A B : ℝ) (n : ℕ),
              A ^ n - B ^ n = (A - B) * ∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i) := by
            intro A B n
            induction n with
            | zero => simp
            | succ n ihn =>
                rw [Finset.sum_range_succ]
                simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
                have hshift :
                    (∑ i ∈ Finset.range n, A ^ i * B ^ (n - i)) =
                      B * ∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hik : i < n := Finset.mem_range.mp hi
                  have hpow : B ^ (n - i) = B * B ^ (n - 1 - i) := by rw [← pow_succ']; congr 1; omega
                  rw [hpow]; ring
                rw [hshift, mul_add, ← mul_assoc, mul_comm (A - B) B, mul_assoc, ← ihn]
                ring
          exact hgen qrat θ k
        have hsum_ge : (k : ℝ) * θ ^ (k - 1) ≤ ∑ i ∈ Finset.range k, qrat ^ i * θ ^ (k - 1 - i) := by
          have hterm : ∀ i ∈ Finset.range k, θ ^ (k - 1) ≤ qrat ^ i * θ ^ (k - 1 - i) := by
            intro i hi
            have hik : i ≤ k - 1 := by have := Finset.mem_range.mp hi; omega
            have h1 : θ ^ (k - 1) = θ ^ i * θ ^ (k - 1 - i) := by rw [← pow_add]; congr 1; omega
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
          have hdiv := (le_div_iff₀ hden_pos).mpr hmul_le
          have hθk_eq : θ ^ k = θ * θ ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
          have hsimp : (θ ^ k * (c : ℝ) / (Y : ℝ) ^ k) / ((k : ℝ) * θ ^ (k - 1)) =
              (θ / (k : ℝ)) * ((c : ℝ) / (Y : ℝ) ^ k) := by
            rw [hθk_eq]; field_simp [hkR.ne', (pow_pos hθ_pos (k - 1)).ne', (pow_pos hYR k).ne']
          rw [hsimp] at hdiv
          have hθ_lt1 : θ < 1 := by
            dsimp [θ]
            exact Real.rpow_lt_one (div_pos hmR hMR).le ((div_lt_one hMR).mpr (by exact_mod_cast (by omega : m < M)))
              (div_pos (by positivity) hkR)
          have hθ_k_le1 : θ / (k : ℝ) ≤ 1 := by
            rw [div_le_one hkR]
            linarith only [hθ_lt1, show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
          calc
            qrat - θ ≤ (θ / (k : ℝ)) * ((c : ℝ) / (Y : ℝ) ^ k) := hdiv
            _ ≤ 1 * ((c : ℝ) / (Y : ℝ) ^ k) := mul_le_mul_of_nonneg_right hθ_k_le1 (by positivity)
            _ = (c : ℝ) / (Y : ℝ) ^ k := one_mul _
        have hmax1 : max 1 ((8 / (γ * ((M - m : ℕ) : ℝ))) ^ (μ - 1)) = 1 := by
          have hδ1 : ((M - m : ℕ) : ℝ) = 1 := by
            have : M - m = 1 := by dsimp [M]; omega
            rw [this, Nat.cast_one]
          have hγ_ge9 : 9 ≤ γ := by dsimp [γ]; exact_mod_cast (Nat.pow_le_pow_left hk 2 : 3 ^ 2 ≤ k ^ 2)
          have hbase_le1 : 8 / (γ * ((M - m : ℕ) : ℝ)) ≤ 1 := by
            rw [hδ1, mul_one, div_le_one (by linarith only [hγ_ge9])]; linarith only [hγ_ge9]
          have hE_gt1 : 1 < E := by
            have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
            calc
              (1 : ℝ) < 4 * 9 * 1 := by norm_num
              _ ≤ 4 * γ * (M : ℝ) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hγ_ge9 (by norm_num)) hM1 (by norm_num) (by positivity)
          have hF_pos : 0 < F := by dsimp [F, γ]; rw [hδ1]; positivity
          have hμ_gt1 : 1 < μ := by
            have hlogE : 0 < Real.log E := Real.log_pos hE_gt1
            have hneglogF : 0 < -Real.log F := neg_pos.mpr (Real.log_neg hF_pos hF_lt1)
            dsimp [μ]; linarith only [div_pos hlogE hneglogF]
          exact max_eq_left (Real.rpow_le_one (by rw [hδ1]; positivity) hbase_le1 (by linarith only [hμ_gt1]))
        have h_low : 1 / (4 * E * (Y : ℝ) ^ μ) ≤ (c : ℝ) / (Y : ℝ) ^ k := by
          have hirr' : 1 / (4 * E * (Y : ℝ) ^ μ) ≤ |θ - qrat| := by
            dsimp only [qrat]; rwa [hmax1, mul_one] at hirr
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
        have hY_eighth : (Y : ℝ) ^ ((1 : ℝ) / 8) ≤ (Y : ℝ) ^ ((k : ℝ) - μ) :=
          Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith only [hμ_le])
        have hEc_le : 4 * E * (c : ℝ) ≤ (g : ℝ) ^ 5 * (m : ℝ) ^ 5 := by
          have h4E : 4 * E = 16 * (k : ℝ) ^ 2 * ((m : ℝ) + 1) := by
            dsimp [E, γ, M]; push_cast; ring
          have h_nat : 16 * k ^ 2 * (m + 1) * c ≤ g ^ 5 * m ^ 5 := by
            have h96 := ninety_six_sq_le_seven_pow_two_A2 k hk
            have hm_ge_96 : 96 * k ^ 2 ≤ m := le_trans h96 hm_ge_72k
            have hm1_le : m + 1 ≤ 2 * m := by omega
            have hg2_le5 : g ^ 2 ≤ g ^ 5 := Nat.pow_le_pow_right hg_pos (by norm_num)
            have hm3_le5 : m ^ 3 ≤ m ^ 5 := Nat.pow_le_pow_right hm_pos (by norm_num)
            calc
              16 * k ^ 2 * (m + 1) * c
                  ≤ 16 * k ^ 2 * (2 * m) * (3 * g ^ 2 * m) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ hm1_le) hc_le_3g2m
              _ = g ^ 2 * (96 * k ^ 2) * m ^ 2 := by ring
              _ ≤ g ^ 2 * m * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_ge_96)
              _ = g ^ 2 * m ^ 3 := by ring
              _ ≤ g ^ 5 * m ^ 5 := Nat.mul_le_mul hg2_le5 hm3_le5
          rw [h4E]
          exact_mod_cast h_nat
        have hY8_le : (Y : ℝ) ≤ ((g : ℝ) ^ 5 * (m : ℝ) ^ 5) ^ 8 := by
          have hY18 : (Y : ℝ) ^ ((1 : ℝ) / 8) ≤ (g : ℝ) ^ 5 * (m : ℝ) ^ 5 :=
            le_trans hY_eighth (le_trans hY_pow_eighth hEc_le)
          have hpow8 := pow_le_pow_left₀ (by positivity) hY18 8
          have hYid : ((Y : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = (Y : ℝ) := by
            rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hYR.le]; norm_num
          rwa [hYid] at hpow8
        have hY_nat_le : Y ≤ (s * t) ^ (40 * r * k) := by
          have hst_nat : (g ^ 5 * m ^ 5) ^ 8 = (s * t) ^ (40 * r * k) := by
            dsimp [g]
            rw [hm_eq]
            calc
              ((s ^ (r * k)) ^ 5 * (t ^ (r * k)) ^ 5) ^ 8
                  = ((s ^ (r * k) * t ^ (r * k)) ^ 5) ^ 8 := by rw [← mul_pow]
              _ = (((s * t) ^ (r * k)) ^ 5) ^ 8 := by rw [← mul_pow s t (r * k)]
              _ = (s * t) ^ (40 * r * k) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          have hst58 : ((g : ℝ) ^ 5 * (m : ℝ) ^ 5) ^ 8 = (((s * t) ^ (40 * r * k) : ℕ) : ℝ) :=
            by exact_mod_cast hst_nat
          rw [hst58] at hY8_le
          exact_mod_cast hY8_le
        have h1st : 1 < s * t := by nlinarith only [hs, ht]
        have hy_le_40rk : y ≤ 40 * r * k := (Nat.pow_le_pow_iff_right h1st).mp hY_nat_le
        have h40 := forty_mul_lt_seven_pow_A2 (r * k) (by nlinarith only [hk, hr])
        have hm_ge_40rk : 40 * k + 1 ≤ m + 1 := by
          have : 40 * k ≤ 40 * (r * k) := by nlinarith only [hk, hr]
          omega
        nlinarith only [hy_gt_rm, hy_le_40rk, hm_ge_40rk, hr]
  · rintro (⟨rfl, hy1', hyr', rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rw [pow_one]
      have hby_le : (s ^ k * t ^ k) ^ y ≤ (s ^ k * t ^ k) ^ r := Nat.pow_le_pow_right hb_pos hyr'
      have hbr_le_a : (s ^ k * t ^ k) ^ r ≤ s ^ (r * k) * (t ^ (r * k) + 1) := by
        dsimp [b] at hbr_eq
        rw [hbr_eq]
        dsimp [g]
        rw [← hm_eq]
        exact Nat.mul_le_mul_left _ (Nat.le_succ m)
      omega
    · dsimp [b, g] at hb2r_eq
      rw [hm_eq] at hb2r_eq
      rw [hb2r_eq]
      ring

/-- **Track 1 Main Corollary II (Uniqueness for Asymmetric Padé Family `A2`)**:
Every `1 ≤ c ≤ 3 * s^(2*r*k) * t^(r*k)` admits at most one positive solution `(x, y)` to
`(s^(r*k)*(t^(r*k) + 1))^x - (s^k * t^k)^y = c`. -/
theorem bennett_pillai_asymmetric_pade_unique {k t s r c x₁ y₁ x₂ y₂ : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hs : 2 ≤ s) (hr : 2 ≤ r)
    (hc1 : 1 ≤ c) (hc_hi : c ≤ 3 * s ^ (2 * r * k) * t ^ (r * k))
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (s ^ (r * k) * (t ^ (r * k) + 1)) ^ x₁ = (s ^ k * t ^ k) ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (s ^ (r * k) * (t ^ (r * k) + 1)) ^ x₂ = (s ^ k * t ^ k) ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := (bennett_pillai_asymmetric_pade_exact hk ht hs hr hx₁ hy₁ hc1 hc_hi).mp heq₁
  have h2 := (bennett_pillai_asymmetric_pade_exact hk ht hs hr hx₂ hy₂ hc1 hc_hi).mp heq₂
  set a : ℕ := s ^ (r * k) * (t ^ (r * k) + 1)
  set b : ℕ := s ^ k * t ^ k
  have hb_gt1 : 1 < b := by
    have hs1 : 2 ≤ s ^ k := le_trans hs (Nat.le_self_pow (by omega) s)
    have ht1 : 7 ≤ t ^ k := le_trans ht (Nat.le_self_pow (by omega) t)
    dsimp [b]; nlinarith only [hs1, ht1]
  have ha_lt_c2 : a < s ^ (2 * r * k) * (2 * t ^ (r * k) + 1) := by
    have hsrk8 : 8 ≤ s ^ (r * k) := by
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (r * k) := Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hk, hr])
        _ ≤ s ^ (r * k) := Nat.pow_le_pow_left hs _
    have hsq : s ^ (2 * r * k) = (s ^ (r * k)) ^ 2 := by
      rw [show 2 * r * k = (r * k) * 2 by ring, pow_mul]
    have hm1_pos : 0 < t ^ (r * k) + 1 := by omega
    have hm_le2 : t ^ (r * k) + 1 ≤ 2 * t ^ (r * k) + 1 := by omega
    have h8_le : 8 * (s ^ (r * k) * (t ^ (r * k) + 1)) ≤ s ^ (2 * r * k) * (2 * t ^ (r * k) + 1) := by
      rw [hsq]
      calc
        8 * (s ^ (r * k) * (t ^ (r * k) + 1))
            ≤ s ^ (r * k) * (s ^ (r * k) * (t ^ (r * k) + 1)) := Nat.mul_le_mul_right _ hsrk8
        _ = (s ^ (r * k)) ^ 2 * (t ^ (r * k) + 1) := by ring
        _ ≤ (s ^ (r * k)) ^ 2 * (2 * t ^ (r * k) + 1) := Nat.mul_le_mul_left _ hm_le2
    have ha_pos : 0 < a := by dsimp [a]; positivity
    dsimp [a] at h8_le ha_pos
    omega
  have hbr_lt_a : b ^ r < a := by
    dsimp [a, b]
    rw [mul_pow, ← pow_mul s k r, ← pow_mul t k r, mul_comm k r]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (t ^ (r * k))) (pow_pos (by omega) _)
  rcases h1 with ⟨rfl, _hy1_1, _hy1_r, hc_eq1⟩ | ⟨rfl, rfl, hc_eq1⟩ <;>
    rcases h2 with ⟨rfl, _hy2_1, _hy2_r, hc_eq2⟩ | ⟨rfl, rfl, hc_eq2⟩
  · refine ⟨rfl, ?_⟩
    rcases lt_trichotomy y₁ y₂ with hlt | heq_y | hgt
    · have hpow_lt : b ^ y₁ < b ^ y₂ := Nat.pow_lt_pow_right hb_gt1 hlt
      have hby2_le : b ^ y₂ ≤ b ^ r := Nat.pow_le_pow_right (by omega) _hy2_r
      have hby1_le : b ^ y₁ ≤ b ^ r := Nat.pow_le_pow_right (by omega) _hy1_r
      change c = a - b ^ y₁ at hc_eq1
      change c = a - b ^ y₂ at hc_eq2
      omega
    · exact heq_y
    · have hpow_lt : b ^ y₂ < b ^ y₁ := Nat.pow_lt_pow_right hb_gt1 hgt
      have hby2_le : b ^ y₂ ≤ b ^ r := Nat.pow_le_pow_right (by omega) _hy2_r
      have hby1_le : b ^ y₁ ≤ b ^ r := Nat.pow_le_pow_right (by omega) _hy1_r
      change c = a - b ^ y₁ at hc_eq1
      change c = a - b ^ y₂ at hc_eq2
      omega
  · exfalso
    dsimp [a] at ha_lt_c2
    omega
  · exfalso
    dsimp [a] at ha_lt_c2
    omega
  · exact ⟨rfl, rfl⟩

/-! ## Non-Vacuous Sanity Checks (Asymmetric Valuations & Bases `> 3600`) -/

/-- Sanity Check 1 (`A1`, `p = 3`, `w = 4`, `r = 2`, `m = 46`, unbounded `c ≥ 1`):
`a = 3^8 * 2117 = 13889637 > 3600`, `b = 3^4 * 46 = 3726 > 3600`,
`gcd(a, b) = 81 > 1`, `padicValNat 3 a = 8 ≠ 4 = padicValNat 3 b`,
and `a^x - b^y = c` has at most one positive solution for every `c ≥ 1`. -/
theorem sanity_asymmetric_A1_p3_beyond_3600 (c x₁ y₁ x₂ y₂ : ℕ) (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : 13889637 ^ x₁ = 3726 ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : 13889637 ^ x₂ = 3726 ^ y₂ + c) :
    Nat.gcd 13889637 3726 = 81 ∧
      padicValNat 3 13889637 = 8 ∧
      padicValNat 3 3726 = 4 ∧
      x₁ = x₂ ∧ y₁ = y₂ := by
  have hp : (3 : ℕ).Prime := by norm_num
  have hdvd : 3 ∣ 2 * 46 ^ 2 + 1 := by norm_num
  have hval := asymmetric_gcd_and_val_A1 (p := 3) (w := 4) (r := 2) (m := 46)
    hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdvd
  have ha : 3 ^ (2 * 4) * (46 ^ 2 + 1) = 13889637 := by norm_num
  have hb : 3 ^ 4 * 46 = 3726 := by norm_num
  rw [ha, hb] at hval
  refine ⟨hval.1, hval.2.2.1, hval.2.2.2.1, ?_⟩
  exact bennett_pillai_asymmetric_odd_prime_unbounded_c (p := 3) (w := 4) (r := 2) (m := 46)
    hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdvd hc
    hx₁ hy₁ (by simpa [ha, hb] using heq₁) hx₂ hy₂ (by simpa [ha, hb] using heq₂)

/-- Sanity Check 2 (`A1`, `p = 5`, `w = 3`, `r = 3`, `m = 33`, unbounded `c ≥ 1`):
`a = 5^9 * 35938 = 70191406250 > 3600`, `b = 5^3 * 33 = 4125 > 3600`,
`gcd(a, b) = 125 > 1`, `padicValNat 5 a = 9 ≠ 3 = padicValNat 5 b`. -/
theorem sanity_asymmetric_A1_p5_beyond_3600 (c x₁ y₁ x₂ y₂ : ℕ) (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : 70191406250 ^ x₁ = 4125 ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : 70191406250 ^ x₂ = 4125 ^ y₂ + c) :
    Nat.gcd 70191406250 4125 = 125 ∧
      padicValNat 5 70191406250 = 9 ∧
      padicValNat 5 4125 = 3 ∧
      x₁ = x₂ ∧ y₁ = y₂ := by
  have hp : (5 : ℕ).Prime := by norm_num
  have hdvd : 5 ∣ 2 * 33 ^ 3 + 1 := by norm_num
  have hval := asymmetric_gcd_and_val_A1 (p := 5) (w := 3) (r := 3) (m := 33)
    hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdvd
  have ha : 5 ^ (3 * 3) * (33 ^ 3 + 1) = 70191406250 := by norm_num
  have hb : 5 ^ 3 * 33 = 4125 := by norm_num
  rw [ha, hb] at hval
  refine ⟨hval.1, hval.2.2.1, hval.2.2.2.1, ?_⟩
  exact bennett_pillai_asymmetric_odd_prime_unbounded_c (p := 5) (w := 3) (r := 3) (m := 33)
    hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdvd hc
    hx₁ hy₁ (by simpa [ha, hb] using heq₁) hx₂ hy₂ (by simpa [ha, hb] using heq₂)

/-- Sanity Check 3 (`A2`, composite `s = 6, k = 3, t = 7, r = 2`):
`a = 5489078400`, `b = 74088`, `gcd = 216`, strictly asymmetric valuations on both prime factors
`2` and `3` (`v_2(b) < v_2(a)` and `v_3(b) < v_3(a)`), realizing `(x, y) = (1, 1)`, `(1, 2)`,
and `(2, 4)` (`c = 512194706878464`) uniquely. -/
theorem sanity_asymmetric_A2_composite_s6 :
    Nat.gcd 5489078400 74088 = 216 ∧
      padicValNat 2 74088 < padicValNat 2 5489078400 ∧
      padicValNat 3 74088 < padicValNat 3 5489078400 ∧
      5489078400 ^ 1 = 74088 ^ 1 + 5489004312 ∧
      5489078400 ^ 1 = 74088 ^ 2 + 46656 ∧
      5489078400 ^ 2 = 74088 ^ 4 + 512194706878464 ∧
      ∀ x₁ y₁ x₂ y₂ : ℕ,
        1 ≤ x₁ → 1 ≤ y₁ → 5489078400 ^ x₁ = 74088 ^ y₁ + 512194706878464 →
        1 ≤ x₂ → 1 ≤ y₂ → 5489078400 ^ x₂ = 74088 ^ y₂ + 512194706878464 →
        x₁ = x₂ ∧ y₁ = y₂ := by
  have hval := asymmetric_gcd_and_val_A2 (k := 3) (t := 7) (s := 6) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha : 6 ^ (2 * 3) * (7 ^ (2 * 3) + 1) = 5489078400 := by norm_num
  have hb : 6 ^ 3 * 7 ^ 3 = 74088 := by norm_num
  rw [ha, hb] at hval
  refine ⟨by norm_num, hval.2.2 2 (by norm_num) (by norm_num) (by norm_num),
    hval.2.2 3 (by norm_num) (by norm_num) (by norm_num),
    by norm_num, by norm_num, by norm_num, fun x₁ y₁ x₂ y₂ hx₁ hy₁ heq₁ hx₂ hy₂ heq₂ => ?_⟩
  exact bennett_pillai_asymmetric_pade_unique (k := 3) (t := 7) (s := 6) (r := 2)
    (c := 512194706878464) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    hx₁ hy₁ (by simpa [ha, hb] using heq₁) hx₂ hy₂ (by simpa [ha, hb] using heq₂)

end BennettPillaiAsymmetricGcd
