import BennettPillaiConeFactorLock

/-!
# Complete Classification & Universal Slope/2-Adic/Cofactor-`a` Locks in the Non-Coprime Cone

This module removes the residual restrictions of `BennettPillaiConeFactorLock` and establishes the
universal tools that completely classify all `15,670` proportional positive-slope cone pairs in
`[2, 300]^2` (`0 sorry`, `0 warnings`, zero `native_decide`, standard Lean axioms
`[propext, Classical.choice, Quot.sound]` only):

1. **Universal Strict Slope Valuation Lock (`cone_strict_slope_universal`):**
   Eliminates the auxiliary condition `(a - 1)^w * a^w ≥ b^(2*u)` completely! Using only
   `b ≥ p^w ≥ 2^w` and `2*(a - 1) ≥ a`, EVERY cone pair `a, b > 1` with `b^u < a^w` satisfies
   `u * x₂ < w * y₂` and `v_p(c) = u * x₂`.
2. **Universal Cofactor-`a` Prime Existence (`cone_exists_cofactor_prime_a`):**
   Every proportional positive-slope cone pair admits at least one prime `s ∣ a` with `s ∤ b`.
3. **2-Adic Lifting-the-Exponent Upper Bounds (`padicValNat_two_pow_sub_pow_le`, `padicValNat_two_pow_sub_one_le`):**
   Extends LTE locking to `p = 2` and `s = 2`, resolving all 2-adic shared-prime and 2-adic
   cofactor-`a` cone strata.
4. **Universal Finite-`d` Exponential Cutoff (`bennett_pillai_cone_universal_d_bound`):**
   Combines unified odd/2-adic LTE bounds on `A'^d - B'^d` and `b^(y₂ - y₁) - 1` with `b ≥ 2` to
   bound every 2-solution candidate unconditionally to `1 ≤ d < D` (`D ≤ 17` on `[2, 300]^2`).
5. **Exact `[2, 300]^2` 2-Solution Classifications & Residual Stratum Uniqueness Theorems:**
   Completely classifies all 6 cone pairs with 2 solutions (`(6,2), (6,3), (6,9), (6,81), (15,6),
   (280,5)`) for all `c ≥ 1`, and proves unconditional uniqueness (`∀ c ≥ 1`) on representative pairs
   from every residual stratum that bypassed the earlier cofactor-`b` sieve.

*Scope note:* These theorems are unconditional on the stated general mechanisms and concrete base
pairs. Pillai's conjecture and general Bennett Conjecture 1.2 (even after Miyazaki–Pink 2025,
`arXiv:2403.20037`) remain open in full generality.
-/

namespace BennettPillaiConeComplete

open scoped BigOperators

/-! ## Elementary `p`-Adic, Geometric-Sum & Monotonicity Helpers -/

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

private lemma padicValNat_eq_of_dvd_not_dvd {p n v : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ^ v ∣ n) (h2 : ¬ p ^ (v + 1) ∣ n) : padicValNat p n = v := by
  have : Fact p.Prime := ⟨hp⟩
  have hge := (padicValNat_dvd_iff_le hn).mp h1
  have hlt : ¬ v + 1 ≤ padicValNat p n := fun hle => h2 ((padicValNat_dvd_iff_le hn).mpr hle)
  omega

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
    have hpX : p ^ (m + 1) ∣ X := by rw [heq]; exact dvd_add hpY hpc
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
        have hin : i < n := Finset.mem_range.mp hi
        have hsub : n - i = (n - 1 - i) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      rw [hshift, Nat.mul_add, ← mul_assoc, mul_comm (A - B) B, mul_assoc, ← ih]
      have hAn1 : A ^ (n + 1) = A ^ n * A := pow_succ A n
      have hBn1 : B ^ (n + 1) = B ^ n * B := pow_succ B n
      have hABn : B ^ n ≤ A ^ n := Nat.pow_le_pow_left hBA n
      zify [hBA, hABn, Nat.pow_le_pow_left hBA (n + 1)]
      ring

private lemma pow_sub_pow_strictMono_exp {A B d₁ d₂ : ℕ} (hB : 1 ≤ B) (hAB : B < A)
    (hd : d₁ < d₂) : A ^ d₁ - B ^ d₁ < A ^ d₂ - B ^ d₂ := by
  have hstep : ∀ d : ℕ, A ^ d - B ^ d < A ^ (d + 1) - B ^ (d + 1) := fun d => by
    have hAd_pos : 1 ≤ A ^ d := Nat.one_le_pow d A (by omega)
    have hBd_pos : 1 ≤ B ^ d := Nat.one_le_pow d B hB
    have hBd_lt_Ad : B ^ d ≤ A ^ d := Nat.pow_le_pow_left hAB.le d
    have hBd1_lt_Ad1 : B ^ (d + 1) ≤ A ^ (d + 1) := Nat.pow_le_pow_left hAB.le (d + 1)
    have hdiff_ge : B ^ d * (B - 1) + 1 ≤ A ^ d * (A - 1) := by
      have hsub : B - 1 + 1 ≤ A - 1 := by omega
      have h1 : B ^ d * (A - 1) ≤ A ^ d * (A - 1) :=
        Nat.mul_le_mul_right (A - 1) hBd_lt_Ad
      have h2 : B ^ d * (B - 1) + B ^ d ≤ B ^ d * (A - 1) := by
        calc B ^ d * (B - 1) + B ^ d = B ^ d * (B - 1 + 1) := by ring
          _ ≤ B ^ d * (A - 1) := Nat.mul_le_mul_left _ hsub
      omega
    have hA1 : A ^ (d + 1) = A ^ d * A := pow_succ A d
    have hB1 : B ^ (d + 1) = B ^ d * B := pow_succ B d
    have hA_grow : A ^ d ≤ A ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    have hB_grow : B ^ d ≤ B ^ (d + 1) := Nat.pow_le_pow_right hB (Nat.le_succ d)
    zify [hB, (by omega : 1 ≤ A), hBd_lt_Ad, hBd1_lt_Ad1, hA_grow, hB_grow] at hdiff_ge ⊢
    nlinarith only [hdiff_ge, hA1, hB1]
  have hmain : ∀ m : ℕ, d₁ < m → A ^ d₁ - B ^ d₁ < A ^ m - B ^ m := by
    intro m hm
    induction m, Nat.succ_le_of_lt hm using Nat.le_induction with
    | base => exact hstep d₁
    | succ k hk ih => exact lt_trans (ih (Nat.lt_of_succ_le hk)) (hstep k)
  exact hmain d₂ hd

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
    rw [hv_X₁, hv_X₂]; exact Nat.mul_lt_mul_of_pos_left hx_lt hv_a
  have hY_inc : padicValNat p (b ^ y₁) < padicValNat p (b ^ y₂) := by
    rw [hv_Y₁, hv_Y₂]; exact Nat.mul_lt_mul_of_pos_left hy_lt hv_b
  have hmin₂ := min_padicValNat_le_of_eq_add hp (pow_pos ha_pos x₂) (pow_pos hb_pos y₂) hc heq₂
  have hmin₁_lt : min (padicValNat p (a ^ x₁)) (padicValNat p (b ^ y₁)) < padicValNat p c := by omega
  have hv_eq : padicValNat p (a ^ x₁) = padicValNat p (b ^ y₁) := by
    by_contra hne
    have hvc := padicValNat_eq_min_of_ne hp (pow_pos ha_pos x₁) (pow_pos hb_pos y₁) hc heq₁ hne
    omega
  refine ⟨hy_lt, ?_, ?_⟩
  · rw [← hv_X₁, ← hv_Y₁]; exact hv_eq
  · rw [← hv_X₁]; omega

/-! ## Theorem 1: Universal Strict Slope Lock (Zero Extra Hypothesis) -/

/-- **Universal Strict Slope Valuation Lock:**
For ANY `a, b > 1`, `c ≥ 1`, and prime `p ∣ gcd(a, b)` with `b^u < a^w` (`u = v_p(a)`, `w = v_p(b)`),
any two positive solutions `(x₁, y₁)` and `(x₂, y₂)` with `x₁ < x₂` satisfy `u * x₂ < w * y₂` and
`v_p(c) = u * x₂` — without any auxiliary `(a - 1)^w * a^w ≥ b^(2u)` hypothesis. -/
theorem cone_strict_slope_universal {a b c x₁ y₁ x₂ y₂ p : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hslope : b ^ padicValNat p a < a ^ padicValNat p b)
    (hx₁ : 1 ≤ x₁) (_hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : a ^ x₁ = b ^ y₁ + c) (heq₂ : a ^ x₂ = b ^ y₂ + c) :
    padicValNat p a * x₂ < padicValNat p b * y₂ ∧
      padicValNat p c = padicValNat p a * x₂ := by
  have : Fact p.Prime := ⟨hp⟩
  set u := padicValNat p a
  set w := padicValNat p b
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hu_pos : 1 ≤ u := padicValNat_pos_of_dvd hp ha_pos hpa
  have hw_pos : 1 ≤ w := padicValNat_pos_of_dvd hp hb_pos hpb
  obtain ⟨hy_lt, hray₁, hvc_gt⟩ :=
    pillai_single_prime_ray_lock ha hb hc hp hpa hpb hx_lt heq₁ heq₂
  set g₀ := Nat.gcd u w
  set u' := u / g₀
  set w' := w / g₀
  have hg_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left w hu_pos
  have hg_dvd_u : g₀ ∣ u := Nat.gcd_dvd_left u w
  have hg_dvd_w : g₀ ∣ w := Nat.gcd_dvd_right u w
  have hcop : Nat.Coprime u' w' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_eq : u = u' * g₀ := (Nat.div_mul_cancel hg_dvd_u).symm
  have hw_eq : w = w' * g₀ := (Nat.div_mul_cancel hg_dvd_w).symm
  have h1' : u' * x₁ = w' * y₁ := by
    have : (u' * x₁) * g₀ = (w' * y₁) * g₀ := by
      calc (u' * x₁) * g₀ = u' * g₀ * x₁ := by ring
        _ = u * x₁ := by rw [← hu_eq]
        _ = w * y₁ := hray₁
        _ = (w' * y₁) * g₀ := by rw [hw_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right hg_pos this
  have hw'x₁ : w' ∣ x₁ := hcop.symm.dvd_of_dvd_mul_left ⟨y₁, h1'⟩
  rcases hw'x₁ with ⟨d₁, hx₁_eq⟩
  have hw'_pos : 1 ≤ w' := Nat.div_pos (Nat.le_of_dvd hw_pos hg_dvd_w) hg_pos
  have hu'_pos : 1 ≤ u' := Nat.div_pos (Nat.le_of_dvd hu_pos hg_dvd_u) hg_pos
  have hy₁_eq : y₁ = u' * d₁ := by
    have : w' * y₁ = w' * (u' * d₁) := by
      calc w' * y₁ = u' * x₁ := h1'.symm
        _ = u' * (w' * d₁) := by rw [hx₁_eq]
        _ = w' * (u' * d₁) := by ring
    exact Nat.eq_of_mul_eq_mul_left hw'_pos this
  have hd₁_pos : 1 ≤ d₁ := by
    by_contra h0
    have : d₁ = 0 := by omega
    rw [this, mul_zero] at hx₁_eq
    omega
  -- Base inequality along reduced direction: b^u' < a^w'
  have hA_gt_B : b ^ u' < a ^ w' := by
    by_contra hle
    have hpow := Nat.pow_le_pow_left (not_lt.mp hle) g₀
    have hle_slope : a ^ w ≤ b ^ u := by
      calc a ^ w = (a ^ w') ^ g₀ := by rw [hw_eq, pow_mul]
        _ ≤ (b ^ u') ^ g₀ := hpow
        _ = b ^ u := by rw [← pow_mul, ← hu_eq]
    omega
  -- Rule out u * x₂ = w * y₂
  have hne₂ : u * x₂ ≠ w * y₂ := by
    intro heq_ux
    have h2' : u' * x₂ = w' * y₂ := by
      have : (u' * x₂) * g₀ = (w' * y₂) * g₀ := by
        calc (u' * x₂) * g₀ = u' * g₀ * x₂ := by ring
          _ = u * x₂ := by rw [← hu_eq]
          _ = w * y₂ := heq_ux
          _ = (w' * y₂) * g₀ := by rw [hw_eq]; ring
      exact Nat.eq_of_mul_eq_mul_right hg_pos this
    rcases hcop.symm.dvd_of_dvd_mul_left ⟨y₂, h2'⟩ with ⟨d₂, hx₂_eq⟩
    have hy₂_eq : y₂ = u' * d₂ := by
      have : w' * y₂ = w' * (u' * d₂) := by
        calc w' * y₂ = u' * x₂ := h2'.symm
          _ = u' * (w' * d₂) := by rw [hx₂_eq]
          _ = w' * (u' * d₂) := by ring
      exact Nat.eq_of_mul_eq_mul_left hw'_pos this
    have hd_lt : d₁ < d₂ := by
      by_contra hle
      have hmul := Nat.mul_le_mul_left w' (not_lt.mp hle)
      omega
    have hpow_mono := pow_sub_pow_strictMono_exp (Nat.one_le_pow u' b hb_pos) hA_gt_B hd_lt
    have hax1 : (a ^ w') ^ d₁ = a ^ x₁ := by rw [← pow_mul, ← hx₁_eq]
    have hby1 : (b ^ u') ^ d₁ = b ^ y₁ := by rw [← pow_mul, ← hy₁_eq]
    have hax2 : (a ^ w') ^ d₂ = a ^ x₂ := by rw [← pow_mul, ← hx₂_eq]
    have hby2 : (b ^ u') ^ d₂ = b ^ y₂ := by rw [← pow_mul, ← hy₂_eq]
    rw [hax1, hby1, hax2, hby2] at hpow_mono
    omega
  -- Rule out w * y₂ < u * x₂ via b ≥ 2^w and 2 * (a - 1) ≥ a
  have hgt₂ : u * x₂ < w * y₂ := by
    by_contra hle
    have hlt_wy : w * y₂ < u * x₂ := lt_of_le_of_ne (not_lt.mp hle) hne₂.symm
    have hwy_le : w * y₂ + 1 ≤ u * x₂ := hlt_wy
    have hby2_gt : a ^ (x₂ - 1) * (a - 1) < b ^ y₂ := by
      have hx1_le : x₁ ≤ x₂ - 1 := by omega
      have hax1_le : a ^ x₁ ≤ a ^ (x₂ - 1) := Nat.pow_le_pow_right ha_pos hx1_le
      have hstep : a ^ x₂ = a ^ (x₂ - 1) * a := by
        conv_lhs => rw [show x₂ = (x₂ - 1) + 1 by omega, pow_succ]
      have hmul : a ^ (x₂ - 1) * (a - 1) + a ^ (x₂ - 1) = a ^ x₂ := by
        rw [hstep, Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ ha_pos)]
      have hby1_pos : 1 ≤ b ^ y₁ := Nat.one_le_pow y₁ b hb_pos
      omega
    have hpw_dvd_b : p ^ w ∣ b := (padicValNat_dvd_iff_le hb_pos.ne').mpr le_rfl
    have h2w_le_b : 2 ^ w ≤ b := by
      calc 2 ^ w ≤ p ^ w := Nat.pow_le_pow_left hp.two_le w
        _ ≤ b := Nat.le_of_dvd hb_pos hpw_dvd_b
    have h2a_ge : a ≤ 2 * (a - 1) := by omega
    have hbw_ge_aw : a ^ w ≤ b * (a - 1) ^ w := by
      calc a ^ w ≤ (2 * (a - 1)) ^ w := Nat.pow_le_pow_left h2a_ge w
        _ = 2 ^ w * (a - 1) ^ w := by rw [Nat.mul_pow]
        _ ≤ b * (a - 1) ^ w := Nat.mul_le_mul_right _ h2w_le_b
    have hby2_pow : (a ^ (x₂ - 1) * (a - 1)) ^ w < (b ^ y₂) ^ w :=
      Nat.pow_lt_pow_left hby2_gt (by omega : w ≠ 0)
    have hwx2_eq : w * x₂ = w * (x₂ - 1) + w := by
      have : x₂ = (x₂ - 1) + 1 := by omega
      conv_lhs => rw [this, mul_add, mul_one]
    have hchain : a ^ (w * x₂) < b ^ (u * x₂) := by
      calc a ^ (w * x₂) = a ^ (w * (x₂ - 1) + w) := by rw [hwx2_eq]
        _ = a ^ (w * (x₂ - 1)) * a ^ w := by rw [pow_add]
        _ ≤ a ^ (w * (x₂ - 1)) * (b * (a - 1) ^ w) := Nat.mul_le_mul_left _ hbw_ge_aw
        _ = b * (a ^ (x₂ - 1) * (a - 1)) ^ w := by rw [Nat.mul_pow, ← pow_mul]; ring
        _ < b * (b ^ y₂) ^ w := Nat.mul_lt_mul_of_pos_left hby2_pow hb_pos
        _ = b ^ (w * y₂ + 1) := by rw [← pow_mul, mul_comm y₂ w, pow_succ']
        _ ≤ b ^ (u * x₂) := Nat.pow_le_pow_right hb_pos hwy_le
    have hslope_pow : b ^ (u * x₂) < a ^ (w * x₂) := by
      calc b ^ (u * x₂) = (b ^ u) ^ x₂ := by rw [← pow_mul]
        _ < (a ^ w) ^ x₂ := Nat.pow_lt_pow_left hslope (by omega)
        _ = a ^ (w * x₂) := by rw [← pow_mul]
    omega
  -- Hence v_p(c) = min(u * x₂, w * y₂) = u * x₂
  have hX₂ : padicValNat p (a ^ x₂) = u * x₂ := by rw [padicValNat_pow_eq hp ha_pos.ne', mul_comm]
  have hY₂ : padicValNat p (b ^ y₂) = w * y₂ := by rw [padicValNat_pow_eq hp hb_pos.ne', mul_comm]
  have hvc_eq : padicValNat p c = u * x₂ := by
    have hmin := padicValNat_eq_min_of_ne hp (pow_pos ha_pos x₂) (pow_pos hb_pos y₂) hc heq₂
      (by rw [hX₂, hY₂]; exact hgt₂.ne)
    rw [hX₂, hY₂, min_eq_left hgt₂.le] at hmin
    exact hmin
  exact ⟨hgt₂, hvc_eq⟩

/-! ## Theorem 2: Universal Cofactor-`a` Prime Existence -/

/-- **Universal Cofactor-`a` Prime Existence:**
Inside the proportional positive-slope cone (`b^(v_p₀(a)) < a^(v_p₀(b))` with proportional
valuations across all shared primes), `a` always possesses at least one prime divisor `s ∣ a`
that does NOT divide `b`. -/
theorem cone_exists_cofactor_prime_a {a b p₀ : ℕ}
    (ha : 1 < a) (hb : 1 < b)
    (_hp₀ : p₀.Prime) (_hp₀a : p₀ ∣ a) (_hp₀b : p₀ ∣ b)
    (hprop : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b →
      padicValNat p a * padicValNat p₀ b = padicValNat p b * padicValNat p₀ a)
    (hslope : b ^ padicValNat p₀ a < a ^ padicValNat p₀ b) :
    ∃ s : ℕ, s.Prime ∧ s ∣ a ∧ ¬ s ∣ b := by
  by_contra hnone
  push Not at hnone
  set u₀ := padicValNat p₀ a
  set w₀ := padicValNat p₀ b
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hdvd : a ^ w₀ ∣ b ^ u₀ := by
    rw [← Nat.factorization_le_iff_dvd (pow_pos ha_pos w₀).ne' (pow_pos hb_pos u₀).ne']
    intro q
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q.Prime
    · have : Fact q.Prime := ⟨hq⟩
      by_cases hqa : q ∣ a
      · have hqb : q ∣ b := hnone q hq hqa
        have hrel := hprop q hq hqa hqb
        simp only [Nat.factorization_def _ hq]
        exact Nat.le_of_eq (calc w₀ * padicValNat q a = padicValNat q a * w₀ := mul_comm _ _
          _ = padicValNat q b * u₀ := hrel
          _ = u₀ * padicValNat q b := mul_comm _ _)
      · have hvq : padicValNat q a = 0 := padicValNat_eq_zero_of_not_dvd hq ha_pos hqa
        rw [Nat.factorization_def a hq, hvq, mul_zero]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime a hq, mul_zero]
      exact Nat.zero_le _
  have hle : a ^ w₀ ≤ b ^ u₀ := Nat.le_of_dvd (pow_pos hb_pos u₀) hdvd
  omega

/-! ## Theorem 3: 2-Adic Lifting-the-Exponent Upper Bounds -/

/-- When `X > Y ≥ 1` are odd and `4 ∣ X - Y`, exact 2-adic LTE holds:
`v_2(X^m - Y^m) = v_2(X - Y) + v_2(m)` for all `m ≥ 1`. -/
theorem padicValNat_two_pow_sub_pow_of_four_dvd :
    ∀ m : ℕ, 1 ≤ m → ∀ {X Y : ℕ}, 1 ≤ Y → Y < X → ¬ 2 ∣ X → ¬ 2 ∣ Y → 4 ∣ X - Y →
      padicValNat 2 (X ^ m - Y ^ m) = padicValNat 2 (X - Y) + padicValNat 2 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm X Y hY_pos hYX hX_odd hY_odd h4_dvd
      by_cases hm2 : 2 ∣ m
      · rcases hm2 with ⟨k, rfl⟩
        have hk_pos : 1 ≤ k := by omega
        have hk_lt : k < 2 * k := by omega
        have hih := ih k hk_lt hk_pos hY_pos hYX hX_odd hY_odd h4_dvd
        have hYk_le_Xk : Y ^ k ≤ X ^ k := Nat.pow_le_pow_left hYX.le k
        have hYk_lt_Xk : Y ^ k < X ^ k := Nat.pow_lt_pow_left hYX (by omega : k ≠ 0)
        have hmul_eq : X ^ (2 * k) - Y ^ (2 * k) = (X ^ k - Y ^ k) * (X ^ k + Y ^ k) := by
          zify [hYk_le_Xk, Nat.pow_le_pow_left hYX.le (2 * k)]
          ring
        have hmod4 : (X ^ k + Y ^ k) % 4 = 2 := by
          have hmodEq : X ≡ Y [MOD 4] := by
            rw [Nat.modEq_iff_dvd]
            have : ((4 : ℕ) : ℤ) ∣ ((X - Y : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h4_dvd
            rw [Nat.cast_sub hYX.le] at this
            rcases this with ⟨t, ht⟩
            exact ⟨-t, by linarith⟩
          have hpowEq : X ^ k ≡ Y ^ k [MOD 4] := hmodEq.pow k
          have hYk_odd : Y ^ k % 2 = 1 := by
            have : ¬ 2 ∣ Y ^ k := fun h => hY_odd (Nat.prime_two.dvd_of_dvd_pow h)
            omega
          have h13 : Y ^ k % 4 = 1 ∨ Y ^ k % 4 = 3 := by omega
          have hXk_eq : X ^ k % 4 = Y ^ k % 4 := hpowEq
          omega
        have h2_sum : 2 ^ 1 ∣ X ^ k + Y ^ k := by omega
        have h4_sum : ¬ 2 ^ (1 + 1) ∣ X ^ k + Y ^ k := by omega
        have hsum_pos : X ^ k + Y ^ k ≠ 0 := by omega
        have hv_sum : padicValNat 2 (X ^ k + Y ^ k) = 1 :=
          padicValNat_eq_of_dvd_not_dvd Nat.prime_two hsum_pos h2_sum h4_sum
        have hv_k : padicValNat 2 (2 * k) = 1 + padicValNat 2 k := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          rw [padicValNat.mul (by norm_num) (by omega : k ≠ 0), padicValNat_prime_self Nat.prime_two]
        have hdiff_ne : X ^ k - Y ^ k ≠ 0 := (Nat.sub_pos_of_lt hYk_lt_Xk).ne'
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [hmul_eq, padicValNat.mul hdiff_ne hsum_pos, hih, hv_sum, hv_k]
        ring
      · have h2_dvd : 2 ∣ X - Y := dvd_trans (by norm_num : 2 ∣ 4) h4_dvd
        have hgeom := sub_pow_eq_mul_geom_sum_nat X Y hYX.le m
        set S : ℕ := ∑ i ∈ Finset.range m, X ^ i * Y ^ (m - 1 - i)
        have hS_odd : ¬ 2 ∣ S := geom_sum_mod_prime_of_mod_eq Nat.prime_two hY_odd h2_dvd hYX.le hm2
        have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 => hS_odd (h0 ▸ dvd_zero 2)
        have hv_S : padicValNat 2 S = 0 := padicValNat_eq_zero_of_not_dvd Nat.prime_two hS_pos hS_odd
        have hv_m : padicValNat 2 m = 0 := padicValNat_eq_zero_of_not_dvd Nat.prime_two hm hm2
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [hgeom, padicValNat.mul (by omega) hS_pos.ne', hv_S, hv_m, add_zero]

/-- **General 2-Adic LTE Upper Bound (`A^d - B^d`):**
For any odd integers `A > B ≥ 1` and any `d ≥ 1`,
`v_2(A^d - B^d) ≤ v_2(A^2 - B^2) + v_2(d)`. -/
theorem padicValNat_two_pow_sub_pow_le {A B d : ℕ} (hB : 1 ≤ B) (hBA : B < A)
    (hA_odd : ¬ 2 ∣ A) (hB_odd : ¬ 2 ∣ B) (hd : 1 ≤ d) :
    padicValNat 2 (A ^ d - B ^ d) ≤ padicValNat 2 (A ^ 2 - B ^ 2) + padicValNat 2 d := by
  have h2_sq_pos : 0 < A ^ 2 - B ^ 2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hBA (by norm_num))
  by_cases hd2 : 2 ∣ d
  · rcases hd2 with ⟨m, rfl⟩
    have hm_pos : 1 ≤ m := by omega
    have hA2_odd : ¬ 2 ∣ A ^ 2 := fun h => hA_odd (Nat.prime_two.dvd_of_dvd_pow h)
    have hB2_odd : ¬ 2 ∣ B ^ 2 := fun h => hB_odd (Nat.prime_two.dvd_of_dvd_pow h)
    have h4_sq : 4 ∣ A ^ 2 - B ^ 2 := by
      have hA_mod : A % 2 = 1 := by omega
      have hB_mod : B % 2 = 1 := by omega
      have h1 : A ^ 2 % 4 = 1 := by
        have : A % 4 = 1 ∨ A % 4 = 3 := by omega
        rcases this with h | h <;> simp [pow_two, Nat.mul_mod, h]
      have h2 : B ^ 2 % 4 = 1 := by
        have : B % 4 = 1 ∨ B % 4 = 3 := by omega
        rcases this with h | h <;> simp [pow_two, Nat.mul_mod, h]
      omega
    have hB2_lt : B ^ 2 < A ^ 2 := Nat.pow_lt_pow_left hBA (by norm_num)
    have hlte := padicValNat_two_pow_sub_pow_of_four_dvd m hm_pos (Nat.one_le_pow 2 B hB) hB2_lt
      hA2_odd hB2_odd h4_sq
    rw [pow_mul, pow_mul]
    rw [hlte]
    have hvm_le : padicValNat 2 m ≤ padicValNat 2 (2 * m) :=
      padicValNat_dvd_monotone Nat.prime_two (by omega) ⟨2, by ring⟩
    omega
  · have h2_dvd : 2 ∣ A - B := by omega
    have hgeom := sub_pow_eq_mul_geom_sum_nat A B hBA.le d
    set S : ℕ := ∑ i ∈ Finset.range d, A ^ i * B ^ (d - 1 - i)
    have hS_odd : ¬ 2 ∣ S := geom_sum_mod_prime_of_mod_eq Nat.prime_two hB_odd h2_dvd hBA.le hd2
    have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 => hS_odd (h0 ▸ dvd_zero 2)
    have hv_S : padicValNat 2 S = 0 := padicValNat_eq_zero_of_not_dvd Nat.prime_two hS_pos hS_odd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv_d : padicValNat 2 (A ^ d - B ^ d) = padicValNat 2 (A - B) := by
      rw [hgeom, padicValNat.mul (by omega) hS_pos.ne', hv_S, add_zero]
    have hdvd_sq : A - B ∣ A ^ 2 - B ^ 2 := ⟨A + B, by zify [hBA.le, (Nat.pow_lt_pow_left hBA (by norm_num : 2 ≠ 0)).le]; ring⟩
    have hmono := padicValNat_dvd_monotone Nat.prime_two h2_sq_pos hdvd_sq
    omega

/-- **2-Adic LTE Upper Bound (`b^t - 1`):**
For any odd `b ≥ 3` and `t ≥ 1`, `v_2(b^t - 1) ≤ v_2(b^2 - 1) + v_2(t)`. -/
theorem padicValNat_two_pow_sub_one_le {b t : ℕ} (hb3 : 3 ≤ b) (hb_odd : ¬ 2 ∣ b) (ht : 1 ≤ t) :
    padicValNat 2 (b ^ t - 1) ≤ padicValNat 2 (b ^ 2 - 1) + padicValNat 2 t := by
  simpa using padicValNat_two_pow_sub_pow_le (A := b) (B := 1) (by omega) (by omega) hb_odd Nat.prime_two.not_dvd_one ht

/-- **Odd-Prime LTE Upper-Bound Wrapper (`A^d - B^d`):**
For any odd prime `p ≥ 3`, `p ∤ A`, `p ∤ B`, `1 ≤ B < A`, and minimal order `k_p ≥ 1` where
`p ∣ A^k_p - B^k_p` and `∀ t ≥ 1, p ∣ A^t - B^t → k_p ∣ t`, any `d ≥ 1` with `p ∣ A^d - B^d`
satisfies `v_p(A^d - B^d) ≤ v_p(A^k_p - B^k_p) + v_p(d)`. -/
theorem padicValNat_odd_prime_pow_sub_pow_le {p A B k_p d : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hB : 1 ≤ B) (hBA : B < A)
    (hA_ndvd : ¬ p ∣ A) (hB_ndvd : ¬ p ∣ B)
    (hkp1 : 1 ≤ k_p) (hkp_dvd : p ∣ A ^ k_p - B ^ k_p)
    (hkp_min : ∀ t : ℕ, 1 ≤ t → p ∣ A ^ t - B ^ t → k_p ∣ t)
    (hd : 1 ≤ d) (hd_dvd : p ∣ A ^ d - B ^ d) :
    padicValNat p (A ^ d - B ^ d) ≤ padicValNat p (A ^ k_p - B ^ k_p) + padicValNat p d := by
  have hk_d : k_p ∣ d := hkp_min d hd hd_dvd
  rcases hk_d with ⟨q, rfl⟩
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hd
  have hAk_ndvd : ¬ p ∣ A ^ k_p := fun h => hA_ndvd (hp.dvd_of_dvd_pow h)
  have hBk_ndvd : ¬ p ∣ B ^ k_p := fun h => hB_ndvd (hp.dvd_of_dvd_pow h)
  have hBk_lt : B ^ k_p < A ^ k_p := Nat.pow_lt_pow_left hBA (by omega : k_p ≠ 0)
  -- Exact LTE on (A^k_p)^q - (B^k_p)^q
  have hlte_q : padicValNat p ((A ^ k_p) ^ q - (B ^ k_p) ^ q) =
      padicValNat p (A ^ k_p - B ^ k_p) + padicValNat p q := by
    have : ∀ m : ℕ, 1 ≤ m → ∀ {X Y : ℕ}, 1 ≤ Y → Y < X → ¬ p ∣ X → ¬ p ∣ Y → p ∣ X - Y →
        padicValNat p (X ^ m - Y ^ m) = padicValNat p (X - Y) + padicValNat p m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
          intro hm X Y hY_pos hYX hX_ndvd hY_ndvd hXY_mod
          by_cases hpm : p ∣ m
          · rcases hpm with ⟨m', rfl⟩
            have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hm
            have hm'_lt : m' < p * m' := by
              calc m' = 1 * m' := (one_mul m').symm
                _ < p * m' := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) hm'_pos
            have hYp_lt : Y ^ p < X ^ p := Nat.pow_lt_pow_left hYX hp.ne_zero
            have hXp_ndvd : ¬ p ∣ X ^ p := fun h => hX_ndvd (hp.dvd_of_dvd_pow h)
            have hYp_ndvd : ¬ p ∣ Y ^ p := fun h => hY_ndvd (hp.dvd_of_dvd_pow h)
            -- v_p(X^p - Y^p) = v_p(X - Y) + 1 for odd prime p
            have hv_Xp : padicValNat p (X ^ p - Y ^ p) = padicValNat p (X - Y) + 1 := by
              have hgeom := sub_pow_eq_mul_geom_sum_nat X Y hYX.le p
              set S : ℕ := ∑ i ∈ Finset.range p, X ^ i * Y ^ (p - 1 - i)
              have hS_pos : 0 < S := by
                have : S ≠ 0 := by
                  intro h0
                  have hp_gt0 : 0 < p := hp.pos
                  have hlt : X ^ (p - 1) * Y ^ 0 ≤ S := by
                    have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (Nat.sub_lt hp_gt0 Nat.one_pos)
                    have := Finset.single_le_sum (f := fun i => X ^ i * Y ^ (p - 1 - i)) (fun _ _ => Nat.zero_le _) hmem
                    simpa [Nat.sub_self] using this
                  have hXpos : 0 < X ^ (p - 1) * Y ^ 0 := Nat.mul_pos (pow_pos (by omega) _) (by simp)
                  omega
                exact Nat.pos_of_ne_zero this
              have hXY_Z : (X : ZMod p) = (Y : ZMod p) := by
                have hdvd : (p : ℤ) ∣ (X : ℤ) - (Y : ℤ) := by
                  have h1 : ((p : ℕ) : ℤ) ∣ ((X - Y : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hXY_mod
                  rwa [Nat.cast_sub hYX.le] at h1
                exact sub_eq_zero.mp (by have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((X : ℤ) - (Y : ℤ)) p).mpr hdvd; push_cast at hz; exact hz)
              have hcongr_p2 : ((S : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ (p - 1) := by
                have hX_split : ∃ k : ℕ, X = Y + p * k := by
                  rcases hXY_mod with ⟨k, hk⟩
                  exact ⟨k, by omega⟩
                rcases hX_split with ⟨k, rfl⟩
                have hi_term : ∀ i ∈ Finset.range p,
                    ((Y + p * k : ℕ) : ZMod (p ^ 2)) ^ i * (Y : ZMod (p ^ 2)) ^ (p - 1 - i) =
                      (Y : ZMod (p ^ 2)) ^ (p - 1) +
                        (i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ (p - 2) := by
                  intro i hi
                  have hip : i ≤ p - 1 := by have := Finset.mem_range.mp hi; omega
                  have hlin : ((Y + p * k : ℕ) : ZMod (p ^ 2)) ^ i =
                      (Y : ZMod (p ^ 2)) ^ i + (i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ (i - 1) := by
                    clear hip hi
                    induction i with
                    | zero => simp
                    | succ i ih_i =>
                        cases i with
                        | zero => simp
                        | succ i' =>
                            conv_lhs => rw [pow_succ, ih_i]
                            have hp2zero : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
                              have hdiv : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
                              simpa [pow_two] using hdiv
                            have hsplit : ((Y + p * k : ℕ) : ZMod (p ^ 2)) =
                                (Y : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
                              push_cast; ring
                            rw [hsplit]
                            push_cast
                            calc ((Y : ZMod (p ^ 2)) ^ (i' + 1) +
                                    ((i' : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ i') *
                                  ((Y : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))
                                = (Y : ZMod (p ^ 2)) ^ (i' + 1 + 1) +
                                    ((i' : ZMod (p ^ 2)) + 1 + 1) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ (i' + 1) +
                                    ((i' : ZMod (p ^ 2)) + 1) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (k : ZMod (p ^ 2)) ^ 2 * (Y : ZMod (p ^ 2)) ^ i' := by
                                  ring
                              _ = _ := by rw [hp2zero]; simp
                  rw [hlin, add_mul]
                  have hpow1 : (Y : ZMod (p ^ 2)) ^ i * (Y : ZMod (p ^ 2)) ^ (p - 1 - i) = (Y : ZMod (p ^ 2)) ^ (p - 1) := by
                    rw [← pow_add, show i + (p - 1 - i) = p - 1 by omega]
                  rw [hpow1]
                  cases i with
                  | zero => simp
                  | succ i' =>
                      have hpow2 : (Y : ZMod (p ^ 2)) ^ i' * (Y : ZMod (p ^ 2)) ^ (p - 1 - (i' + 1)) = (Y : ZMod (p ^ 2)) ^ (p - 2) := by
                        rw [← pow_add, show i' + (p - 1 - (i' + 1)) = p - 2 by omega]
                      congr 1
                      calc (((i' + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ i') *
                            (Y : ZMod (p ^ 2)) ^ (p - 1 - (i' + 1))
                          = ((i' + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) *
                              ((Y : ZMod (p ^ 2)) ^ i' * (Y : ZMod (p ^ 2)) ^ (p - 1 - (i' + 1))) := by ring
                        _ = _ := by rw [hpow2]
                have hS_cast : ((S : ℕ) : ZMod (p ^ 2)) = ∑ i ∈ Finset.range p,
                    ((Y + p * k : ℕ) : ZMod (p ^ 2)) ^ i * (Y : ZMod (p ^ 2)) ^ (p - 1 - i) := by
                  dsimp [S]; push_cast; rfl
                rw [hS_cast, Finset.sum_congr rfl hi_term, Finset.sum_add_distrib]
                have hsum1 : (∑ _i ∈ Finset.range p, (Y : ZMod (p ^ 2)) ^ (p - 1)) =
                    (p : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ (p - 1) := by simp
                have hsum2 : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ (p - 2)) = 0 := by
                  have hfactor :
                      (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ (p - 2)) =
                        ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) * (Y : ZMod (p ^ 2)) ^ (p - 2) := by
                    simp only [← Finset.sum_mul]
                    push_cast; rfl
                  rw [hfactor]
                  have hdvd_tri : p ∣ ∑ i ∈ Finset.range p, i := by
                    have hgauss := Finset.sum_range_id_mul_two p
                    have h2s : 2 * ∑ i ∈ Finset.range p, i = p * (p - 1) := by linarith
                    have hp1_even : 2 ∣ p - 1 := by
                      have hodd := hp.eq_two_or_odd.resolve_left (by omega)
                      omega
                    rcases hp1_even with ⟨t, ht⟩
                    have h2mul : 2 * ∑ i ∈ Finset.range p, i = 2 * (p * t) := by
                      rw [h2s, ht]; ring
                    exact ⟨t, Nat.eq_of_mul_eq_mul_left (by norm_num) h2mul⟩
                  rcases hdvd_tri with ⟨s_tri, hs_tri⟩
                  have hmul_p : (((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
                    rw [hs_tri]
                    push_cast
                    have hp2zero : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
                      have hdiv : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
                      simpa [pow_two] using hdiv
                    calc ((p : ZMod (p ^ 2)) * (s_tri : ZMod (p ^ 2))) * (p : ZMod (p ^ 2))
                        = (s_tri : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
                      _ = 0 := by rw [hp2zero, mul_zero]
                  rw [hmul_p, zero_mul, zero_mul]
                rw [hsum1, hsum2, add_zero]
              have hS_p : p ∣ S := by
                have hz : ((S : ℕ) : ZMod p) = 0 := by
                  have hcast : ((S : ℕ) : ZMod p) =
                      ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) ((S : ℕ) : ZMod (p ^ 2)) := by
                    simp [map_natCast]
                  rw [hcast, hcongr_p2, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
                have hzz : ((S : ℤ) : ZMod p) = 0 := by simpa using hz
                exact Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (S : ℤ) p).mp hzz)
              have hS_p2 : ¬ p ^ 2 ∣ S := by
                intro hd2
                have hz2 : ((S : ℕ) : ZMod (p ^ 2)) = 0 :=
                  (ZMod.natCast_eq_zero_iff S (p ^ 2)).mpr hd2
                rw [hcongr_p2] at hz2
                have hdv : p ^ 2 ∣ p * Y ^ (p - 1) := by
                  have hzz : ((p * Y ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; exact hz2
                  exact (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp hzz
                have h1 : p ∣ Y ^ (p - 1) := by
                  rcases hdv with ⟨t, ht⟩
                  rw [pow_two] at ht
                  have : p * (p * t) = p * Y ^ (p - 1) := by linarith
                  exact ⟨t, Nat.eq_of_mul_eq_mul_left hp.pos this.symm⟩
                exact hY_ndvd (hp.dvd_of_dvd_pow h1)
              have hvS : padicValNat p S = 1 :=
                padicValNat_eq_of_dvd_not_dvd hp hS_pos.ne' (by simpa using hS_p) (by simpa using hS_p2)
              have : Fact p.Prime := ⟨hp⟩
              rw [hgeom, padicValNat.mul (by omega) hS_pos.ne', hvS]
            have hih := ih m' hm'_lt hm'_pos (Nat.one_le_pow p Y hY_pos) hYp_lt hXp_ndvd hYp_ndvd (by
              have : Fact p.Prime := ⟨hp⟩
              have hdiv_pow := (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt hYp_lt).ne').mpr (by rw [hv_Xp]; omega : 1 ≤ padicValNat p (X ^ p - Y ^ p))
              simpa using hdiv_pow)
            have : Fact p.Prime := ⟨hp⟩
            rw [show p * m' = p * m' from rfl, pow_mul, pow_mul, hih, hv_Xp,
              padicValNat.mul hp.ne_zero (by omega : m' ≠ 0), padicValNat_prime_self hp]
            ring
          · have hgeom := sub_pow_eq_mul_geom_sum_nat X Y hYX.le m
            set S : ℕ := ∑ i ∈ Finset.range m, X ^ i * Y ^ (m - 1 - i)
            have hS_ndvd : ¬ p ∣ S := geom_sum_mod_prime_of_mod_eq hp hY_ndvd hXY_mod hYX.le hpm
            have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 => hS_ndvd (h0 ▸ dvd_zero p)
            have hv_S : padicValNat p S = 0 := padicValNat_eq_zero_of_not_dvd hp hS_pos hS_ndvd
            have hv_m : padicValNat p m = 0 := padicValNat_eq_zero_of_not_dvd hp hm hpm
            have : Fact p.Prime := ⟨hp⟩
            rw [hgeom, padicValNat.mul (by omega) hS_pos.ne', hv_S, hv_m, add_zero]
    exact this q hq_pos (Nat.one_le_pow k_p B hB) hBk_lt hAk_ndvd hBk_ndvd hkp_dvd
  rw [show k_p * q = k_p * q from rfl, pow_mul, pow_mul, hlte_q]
  have hq_le : padicValNat p q ≤ padicValNat p (k_p * q) :=
    padicValNat_dvd_monotone hp (by omega) ⟨k_p, by ring⟩
  omega

/-- **Odd-Prime LTE Upper-Bound Wrapper (`b^t - 1`):**
For odd prime `s ≥ 3`, `s ∤ b`, `b ≥ 2`, minimal order `k_s ≥ 1` (`s ∣ b^k_s - 1`, minimal),
any `t ≥ 1` with `s ∣ b^t - 1` satisfies `v_s(b^t - 1) ≤ v_s(b^k_s - 1) + v_s(t)`. -/
theorem padicValNat_odd_prime_pow_sub_one_le {s b k_s t : ℕ}
    (hs : s.Prime) (hs3 : 3 ≤ s) (hb : 2 ≤ b) (hb_ndvd : ¬ s ∣ b)
    (hks1 : 1 ≤ k_s) (hks_dvd : s ∣ b ^ k_s - 1)
    (hks_min : ∀ u : ℕ, 1 ≤ u → s ∣ b ^ u - 1 → k_s ∣ u)
    (ht : 1 ≤ t) (ht_dvd : s ∣ b ^ t - 1) :
    padicValNat s (b ^ t - 1) ≤ padicValNat s (b ^ k_s - 1) + padicValNat s t := by
  simpa [one_pow] using padicValNat_odd_prime_pow_sub_pow_le hs hs3 (by norm_num : 1 ≤ 1) (by omega : 1 < b)
    hb_ndvd hs.not_dvd_one hks1 (by simpa [one_pow] using hks_dvd) (by simpa [one_pow] using hks_min) ht (by simpa [one_pow] using ht_dvd)

/-! ## Theorem 4: Universal Finite-`d` Exponential Cutoff -/

private lemma nat_bit_growth_exp {M w' C_p s e_s C_s D : ℕ}
    (_hM : 1 ≤ M) (hs : 2 ≤ s) (hes : 1 ≤ e_s) (hw' : 1 ≤ w')
    (hCs_lt : C_s < e_s * w' * D) (hD1 : 1 ≤ D)
    (hbase : M * ((w' + 1) * D + C_p) ≤ s ^ (e_s * w' * D - C_s)) :
    ∀ d : ℕ, D ≤ d → M * ((w' + 1) * d + C_p) ≤ s ^ (e_s * w' * d - C_s) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
      have h_lin : (w' + 1) * (k + 1) + C_p ≤ 2 * ((w' + 1) * k + C_p) := by
        have hk1 : 1 ≤ k := le_trans hD1 hk
        nlinarith only [hw', hk1]
      have h_lhs : M * ((w' + 1) * (k + 1) + C_p) ≤ 2 * (M * ((w' + 1) * k + C_p)) := by
        calc M * ((w' + 1) * (k + 1) + C_p) ≤ M * (2 * ((w' + 1) * k + C_p)) :=
              Nat.mul_le_mul_left M h_lin
          _ = 2 * (M * ((w' + 1) * k + C_p)) := by ring
      have h_exp : (e_s * w' * k - C_s) + e_s * w' = e_s * w' * (k + 1) - C_s := by
        have hlt : C_s < e_s * w' * k := lt_of_lt_of_le hCs_lt (Nat.mul_le_mul_left _ hk)
        have hring : e_s * w' * (k + 1) = e_s * w' * k + e_s * w' := by ring
        omega
      have h_step : 2 ≤ s ^ (e_s * w') := by
        have h1 : 1 ≤ e_s * w' := Nat.mul_pos hes hw'
        calc 2 ≤ s := hs
          _ = s ^ 1 := (pow_one s).symm
          _ ≤ s ^ (e_s * w') := Nat.pow_le_pow_right (by omega) h1
      calc M * ((w' + 1) * (k + 1) + C_p)
          ≤ 2 * (M * ((w' + 1) * k + C_p)) := h_lhs
        _ ≤ s ^ (e_s * w') * s ^ (e_s * w' * k - C_s) := Nat.mul_le_mul h_step ih
        _ = s ^ (e_s * w' * k - C_s + e_s * w') := by rw [← pow_add]; ring_nf
        _ = s ^ (e_s * w' * (k + 1) - C_s) := by rw [h_exp]

private lemma pow_two_lt_of_bit_bound {a x M : ℕ} (haM : a < 2 ^ M) : a ^ x < (2 ^ M) ^ x ∨ x = 0 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact Or.inr rfl
  · exact Or.inl (Nat.pow_lt_pow_left haM hx.ne')

/-- **Universal Finite-`d` Cutoff for Proportional Positive-Slope Cone Pairs:**
Given ANY cone pair `(a, b)` with `b^u < a^w` at shared prime `p ∣ gcd(a, b)`, cofactor prime `s ∣ a`
(`s ∤ b`), upper-bound LTE constants `C_p, C_s`, bit-bound `a ≤ 2 ^ M`, and cutoff `D ≥ 1` where
`M * ((w' + 1) * D + C_p) ≤ s ^ (v_s(a) * w' * D - C_s)`, ANY two distinct positive solutions
`(x₁, y₁)` and `(x₂, y₂)` (`1 ≤ x₁ < x₂`) MUST arise from a finite index `1 ≤ d < D` with
`x₁ = w' * d`, `y₁ = u' * d`, `u ∣ v_p(A'^d - B'^d)`, `x₂ = x₁ + v_p(A'^d - B'^d) / u`, and
`b ^ y₂ = a ^ x₂ - a ^ x₁ + b ^ y₁`. -/
theorem bennett_pillai_cone_universal_d_bound {a b c x₁ y₁ x₂ y₂ p s M C_p C_s D : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hslope : b ^ padicValNat p a < a ^ padicValNat p b)
    (hs : s.Prime) (hsa : s ∣ a) (hsb_ndvd : ¬ s ∣ b)
    (hM : 1 ≤ M) (haM : a ≤ 2 ^ M)
    (hCp : ∀ d : ℕ, 1 ≤ d →
      p ∣ ((a / p ^ padicValNat p a) ^ (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ d -
          ((b / p ^ padicValNat p b) ^ (padicValNat p a / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ d →
      padicValNat p (((a / p ^ padicValNat p a) ^ (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ d -
          ((b / p ^ padicValNat p b) ^ (padicValNat p a / Nat.gcd (padicValNat p a) (padicValNat p b))) ^ d) ≤
        C_p + padicValNat p d)
    (hCs : ∀ t : ℕ, 1 ≤ t → s ∣ b ^ t - 1 →
      padicValNat s (b ^ t - 1) ≤ C_s + padicValNat s t)
    (hD1 : 1 ≤ D)
    (hCs_lt : C_s < padicValNat s a * (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b)) * D)
    (hD_cut : M * ((padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b) + 1) * D + C_p) ≤
      s ^ (padicValNat s a * (padicValNat p b / Nat.gcd (padicValNat p a) (padicValNat p b)) * D - C_s))
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : a ^ x₁ = b ^ y₁ + c) (heq₂ : a ^ x₂ = b ^ y₂ + c) :
    let u := padicValNat p a
    let w := padicValNat p b
    let g₀ := Nat.gcd u w
    let u' := u / g₀
    let w' := w / g₀
    let A' := (a / p ^ u) ^ w'
    let B' := (b / p ^ w) ^ u'
    ∃ d : ℕ, 1 ≤ d ∧ d < D ∧ x₁ = w' * d ∧ y₁ = u' * d ∧
      0 < padicValNat p (A' ^ d - B' ^ d) ∧
      u ∣ padicValNat p (A' ^ d - B' ^ d) ∧
      x₂ = x₁ + padicValNat p (A' ^ d - B' ^ d) / u ∧
      b ^ y₂ = a ^ x₂ - a ^ x₁ + b ^ y₁ := by
  intro u w g₀ u' w' A' B'
  have : Fact p.Prime := ⟨hp⟩
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hu_pos : 1 ≤ u := padicValNat_pos_of_dvd hp ha_pos hpa
  have hw_pos : 1 ≤ w := padicValNat_pos_of_dvd hp hb_pos hpb
  have hg_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left w hu_pos
  have hg_u : g₀ ∣ u := Nat.gcd_dvd_left u w
  have hg_w : g₀ ∣ w := Nat.gcd_dvd_right u w
  have hcop : Nat.Coprime u' w' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu_eq : u = u' * g₀ := (Nat.div_mul_cancel hg_u).symm
  have hw_eq : w = w' * g₀ := (Nat.div_mul_cancel hg_w).symm
  have hw'_pos : 1 ≤ w' := Nat.div_pos (Nat.le_of_dvd hw_pos hg_w) hg_pos
  have hu'_pos : 1 ≤ u' := Nat.div_pos (Nat.le_of_dvd hu_pos hg_u) hg_pos
  obtain ⟨hy_lt, hray₁, _⟩ :=
    pillai_single_prime_ray_lock ha hb hc hp hpa hpb hx_lt heq₁ heq₂
  have h1' : u' * x₁ = w' * y₁ := by
    have : (u' * x₁) * g₀ = (w' * y₁) * g₀ := by
      calc (u' * x₁) * g₀ = u' * g₀ * x₁ := by ring
        _ = u * x₁ := by rw [← hu_eq]
        _ = w * y₁ := hray₁
        _ = (w' * y₁) * g₀ := by rw [hw_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right hg_pos this
  rcases hcop.symm.dvd_of_dvd_mul_left ⟨y₁, h1'⟩ with ⟨d, hd_x₁⟩
  have hy₁_eq : y₁ = u' * d := by
    have : w' * (u' * d) = w' * y₁ := by
      calc w' * (u' * d) = u' * (w' * d) := by ring
        _ = u' * x₁ := by rw [← hd_x₁]
        _ = w' * y₁ := h1'
    exact Nat.eq_of_mul_eq_mul_left hw'_pos this.symm
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have : d = 0 := by omega
    subst this; rw [mul_zero] at hd_x₁; omega
  -- Universal Strict Slope Lock gives v_p(c) = u * x₂
  obtain ⟨hslope₂, hvc_exact⟩ :=
    cone_strict_slope_universal ha hb hc hp hpa hpb hslope hx₁ hy₁ hx_lt heq₁ heq₂
  -- Decompose a and b by p^u and p^w
  set A₀ := a / p ^ u
  set B₀ := b / p ^ w
  have hpu_dvd : p ^ u ∣ a := (padicValNat_dvd_iff_le ha_pos.ne').mpr le_rfl
  have hpw_dvd : p ^ w ∣ b := (padicValNat_dvd_iff_le hb_pos.ne').mpr le_rfl
  have ha_decomp : a = p ^ u * A₀ := by rw [mul_comm, Nat.div_mul_cancel hpu_dvd]
  have hb_decomp : b = p ^ w * B₀ := by rw [mul_comm, Nat.div_mul_cancel hpw_dvd]
  have hp_ndvd_A0 : ¬ p ∣ A₀ := by
    intro hdiv
    have h1 : p ^ (u + 1) ∣ a := by
      rw [ha_decomp, pow_succ]
      rcases hdiv with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
    have h2 : u + 1 ≤ padicValNat p a := (padicValNat_dvd_iff_le ha_pos.ne').mp h1
    omega
  have hp_ndvd_B0 : ¬ p ∣ B₀ := by
    intro hdiv
    have h1 : p ^ (w + 1) ∣ b := by
      rw [hb_decomp, pow_succ]
      rcases hdiv with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
    have h2 : w + 1 ≤ padicValNat p b := (padicValNat_dvd_iff_le hb_pos.ne').mp h1
    omega
  have hB0_pos : 0 < B₀ := Nat.pos_of_ne_zero fun h0 => by
    have : B₀ = 0 := h0; rw [this] at hp_ndvd_B0; exact hp_ndvd_B0 (dvd_zero p)
  have hA0_pos : 0 < A₀ := Nat.pos_of_ne_zero fun h0 => by
    have : A₀ = 0 := h0; rw [this] at hp_ndvd_A0; exact hp_ndvd_A0 (dvd_zero p)
  have hA'_pos : 0 < A' := pow_pos hA0_pos _
  have hB'_pos : 0 < B' := pow_pos hB0_pos _
  have hB'_lt_A' : B' < A' := by
    have hp_eq_pow : p ^ (u * w') = p ^ (w * u') := by
      congr 1; rw [hu_eq, hw_eq]; ring
    have ha_pow : a ^ w' = p ^ (u * w') * A' := by
      conv_lhs => rw [ha_decomp]
      rw [Nat.mul_pow, ← pow_mul]
    have hb_pow : b ^ u' = p ^ (w * u') * B' := by
      conv_lhs => rw [hb_decomp]
      rw [Nat.mul_pow, ← pow_mul]
    have hpow_gt : b ^ u' < a ^ w' := by
      by_contra hle
      have hpow := Nat.pow_le_pow_left (not_lt.mp hle) g₀
      have hle_slope : a ^ w ≤ b ^ u := by
        calc a ^ w = (a ^ w') ^ g₀ := by rw [hw_eq, pow_mul]
          _ ≤ (b ^ u') ^ g₀ := hpow
          _ = b ^ u := by rw [← pow_mul, ← hu_eq]
      exact absurd hslope (not_lt.mpr hle_slope)
    rw [ha_pow, hb_pow, hp_eq_pow] at hpow_gt
    exact Nat.lt_of_mul_lt_mul_left hpow_gt
  -- Compute u * x₂ = padicValNat p (a^x₁ - b^y₁) = u * x₁ + padicValNat p (A'^d - B'^d)
  have hax1_eq : a ^ x₁ = p ^ (u * x₁) * A' ^ d := by
    have hA_pow : A₀ ^ x₁ = A' ^ d := by dsimp [A', A₀]; rw [hd_x₁, pow_mul]
    calc a ^ x₁ = (p ^ u * A₀) ^ x₁ := by rw [ha_decomp]
      _ = (p ^ u) ^ x₁ * A₀ ^ x₁ := Nat.mul_pow _ _ _
      _ = p ^ (u * x₁) * A' ^ d := by rw [← pow_mul, hA_pow]
  have hby1_eq : b ^ y₁ = p ^ (u * x₁) * B' ^ d := by
    have hB_pow : B₀ ^ y₁ = B' ^ d := by dsimp [B', B₀]; rw [hy₁_eq, pow_mul]
    have hwy : w * y₁ = u * x₁ := hray₁.symm
    calc b ^ y₁ = (p ^ w * B₀) ^ y₁ := by rw [hb_decomp]
      _ = (p ^ w) ^ y₁ * B₀ ^ y₁ := Nat.mul_pow _ _ _
      _ = p ^ (w * y₁) * B' ^ d := by rw [← pow_mul, hB_pow]
      _ = p ^ (u * x₁) * B' ^ d := by rw [hwy]
  have hsub_pos : 0 < A' ^ d - B' ^ d := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hB'_lt_A' (by omega : d ≠ 0))
  have hB'd_le : B' ^ d ≤ A' ^ d := Nat.pow_le_pow_left hB'_lt_A'.le d
  have hdiff_factor : c = p ^ (u * x₁) * (A' ^ d - B' ^ d) := by
    have hc_sub : c = a ^ x₁ - b ^ y₁ := by omega
    rw [hc_sub, hax1_eq, hby1_eq, ← Nat.mul_sub_left_distrib]
  have hvc_factor : padicValNat p c = u * x₁ + padicValNat p (A' ^ d - B' ^ d) := by
    rw [hdiff_factor, padicValNat.mul (pow_pos hp.pos _).ne' hsub_pos.ne',
      padicValNat_pow_eq hp hp.ne_zero, padicValNat_prime_self hp, mul_one]
  have hux_diff : u * (x₂ - x₁) = padicValNat p (A' ^ d - B' ^ d) := by
    have : u * x₂ = u * x₁ + padicValNat p (A' ^ d - B' ^ d) := by
      rw [← hvc_exact, hvc_factor]
    rw [Nat.mul_sub_left_distrib]
    omega
  have hu_dvd_vp : u ∣ padicValNat p (A' ^ d - B' ^ d) := ⟨x₂ - x₁, hux_diff.symm⟩
  have hvp_pos : 0 < padicValNat p (A' ^ d - B' ^ d) := by
    have h1 : 1 ≤ x₂ - x₁ := by omega
    have h2 : 1 ≤ u * (x₂ - x₁) := Nat.mul_pos hu_pos h1
    omega
  have hx₂_eq : x₂ = x₁ + padicValNat p (A' ^ d - B' ^ d) / u := by
    have hdiv : padicValNat p (A' ^ d - B' ^ d) / u = x₂ - x₁ := by
      rw [← hux_diff, Nat.mul_div_right _ hu_pos]
    omega
  have hax_le : a ^ x₁ ≤ a ^ x₂ := Nat.pow_le_pow_right ha_pos hx_lt.le
  have hby₂_eq : b ^ y₂ = a ^ x₂ - a ^ x₁ + b ^ y₁ := by omega
  -- Now prove d < D!
  refine ⟨d, hd_pos, ?_, hd_x₁, hy₁_eq, hvp_pos, hu_dvd_vp, hx₂_eq, hby₂_eq⟩
  by_contra hD_ge
  have hd_ge_D : D ≤ d := not_lt.mp hD_ge
  have hp_dvd_diff : p ∣ A' ^ d - B' ^ d := by
    have h1 : p ^ 1 ∣ A' ^ d - B' ^ d := (padicValNat_dvd_iff_le hsub_pos.ne').mpr hvp_pos
    simpa using h1
  have hCp_d : padicValNat p (A' ^ d - B' ^ d) ≤ C_p + padicValNat p d := hCp d hd_pos hp_dvd_diff
  have hvp_d_le : padicValNat p d ≤ d := by
    by_cases hp_dvd_d : p ∣ d
    · have hp_pow : p ^ padicValNat p d ≤ d :=
        Nat.le_of_dvd hd_pos ((padicValNat_dvd_iff_le (by omega : d ≠ 0)).mpr le_rfl)
      have h2n : ∀ n : ℕ, n < 2 ^ n := fun n => by
        induction n with
        | zero => norm_num
        | succ n ih => rw [pow_succ']; nlinarith only [ih]
      have h1 : padicValNat p d < 2 ^ padicValNat p d := h2n _
      have h2 : 2 ^ padicValNat p d ≤ p ^ padicValNat p d := Nat.pow_le_pow_left hp.two_le _
      omega
    · rw [padicValNat_eq_zero_of_not_dvd hp hd_pos hp_dvd_d]; omega
  have hdx_le : x₂ - x₁ ≤ C_p + d := by
    have h1 : x₂ - x₁ ≤ u * (x₂ - x₁) := by simpa using Nat.mul_le_mul_right (x₂ - x₁) hu_pos
    omega
  -- Upper bound y₂ - y₁ < M * ((w' + 1) * d + C_p)
  have hx₂_le : x₂ ≤ (w' + 1) * d + C_p := by
    have hmul_w : (w' + 1) * d = w' * d + d := by ring
    omega
  have hby₂_sub_lt : b ^ (y₂ - y₁) < a ^ x₂ := by
    have hby1_lt_ax2 : b ^ y₁ * b ^ (y₂ - y₁) = b ^ y₂ := by
      rw [← pow_add, show y₁ + (y₂ - y₁) = y₂ by omega]
    have h1 : b ^ (y₂ - y₁) ≤ b ^ y₂ := by
      rw [← hby1_lt_ax2]
      exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow y₁ b hb_pos)
    omega
  have hy_diff_lt : y₂ - y₁ < M * ((w' + 1) * d + C_p) := by
    have h2y : 2 ^ (y₂ - y₁) ≤ b ^ (y₂ - y₁) := Nat.pow_le_pow_left (by omega : 2 ≤ b) (y₂ - y₁)
    have ha_pow : a ^ x₂ ≤ 2 ^ (M * ((w' + 1) * d + C_p)) := by
      calc a ^ x₂ ≤ (2 ^ M) ^ x₂ := Nat.pow_le_pow_left haM x₂
        _ = 2 ^ (M * x₂) := by rw [← pow_mul]
        _ ≤ 2 ^ (M * ((w' + 1) * d + C_p)) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left M hx₂_le)
    have h2_lt : 2 ^ (y₂ - y₁) < 2 ^ (M * ((w' + 1) * d + C_p)) := by omega
    by_contra hge
    have : 2 ^ (M * ((w' + 1) * d + C_p)) ≤ 2 ^ (y₂ - y₁) :=
      Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    omega
  -- Lower bound from cofactor-a prime s ∣ a (s ∤ b)
  have : Fact s.Prime := ⟨hs⟩
  have hes_pos : 1 ≤ padicValNat s a := padicValNat_pos_of_dvd hs ha_pos hsa
  have hse_dvd_ax1 : s ^ (padicValNat s a * x₁) ∣ a ^ x₁ := by
    have hval_ax : padicValNat s (a ^ x₁) = padicValNat s a * x₁ := by
      rw [padicValNat_pow_eq hs ha_pos.ne', mul_comm]
    exact (padicValNat_dvd_iff_le (pow_pos ha_pos x₁).ne').mpr hval_ax.ge
  have hax1_dvd_ax2 : a ^ x₁ ∣ a ^ x₂ := ⟨a ^ (x₂ - x₁), by rw [← pow_add, show x₁ + (x₂ - x₁) = x₂ by omega]⟩
  have hdiff_eq : b ^ y₂ - b ^ y₁ = a ^ x₂ - a ^ x₁ := by omega
  have hby_factor : b ^ y₂ - b ^ y₁ = b ^ y₁ * (b ^ (y₂ - y₁) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show y₁ + (y₂ - y₁) = y₂ by omega]
  have hs_cop_by1 : Nat.Coprime (s ^ (padicValNat s a * x₁)) (b ^ y₁) :=
    (hs.coprime_iff_not_dvd.mpr hsb_ndvd).pow _ _
  have hs_dvd_bt : s ^ (padicValNat s a * x₁) ∣ b ^ (y₂ - y₁) - 1 := by
    have h_mul : s ^ (padicValNat s a * x₁) ∣ b ^ y₁ * (b ^ (y₂ - y₁) - 1) := by
      rw [← hby_factor, hdiff_eq]
      have h1 : a ^ x₁ ∣ a ^ x₂ - a ^ x₁ := Nat.dvd_sub hax1_dvd_ax2 dvd_rfl
      exact dvd_trans hse_dvd_ax1 h1
    exact hs_cop_by1.dvd_of_dvd_mul_left h_mul
  have hbt_pos : 0 < b ^ (y₂ - y₁) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : y₂ - y₁ ≠ 0) hb)
  have hvs_bt_ge : padicValNat s a * x₁ ≤ padicValNat s (b ^ (y₂ - y₁) - 1) :=
    (padicValNat_dvd_iff_le hbt_pos.ne').mp hs_dvd_bt
  have hs_dvd_bt1 : s ∣ b ^ (y₂ - y₁) - 1 := by
    have h1 : 1 ≤ padicValNat s a * x₁ := Nat.mul_pos hes_pos hx₁
    have h2 : s ^ 1 ∣ b ^ (y₂ - y₁) - 1 := dvd_trans (pow_dvd_pow s h1) hs_dvd_bt
    simpa using h2
  have hCs_bnd := hCs (y₂ - y₁) (by omega) hs_dvd_bt1
  have hvs_dy_ge : padicValNat s a * w' * d - C_s ≤ padicValNat s (y₂ - y₁) := by
    have hassoc : padicValNat s a * x₁ = padicValNat s a * w' * d := by rw [hd_x₁]; ring
    omega
  have hs_pow_dvd_dy : s ^ (padicValNat s a * w' * d - C_s) ∣ y₂ - y₁ :=
    (padicValNat_dvd_iff_le (by omega : y₂ - y₁ ≠ 0)).mpr hvs_dy_ge
  have hs_pow_le_dy : s ^ (padicValNat s a * w' * d - C_s) ≤ y₂ - y₁ :=
    Nat.le_of_dvd (by omega) hs_pow_dvd_dy
  have hcut_d := nat_bit_growth_exp hM hs.two_le hes_pos hw'_pos hCs_lt hD1 hD_cut d hd_ge_D
  omega

/-! ## Exact Computable Finite-`d` Checker & Soundness (`decide`, Zero `native_decide`) -/

private def natValFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, n =>
      if 1 < p ∧ 0 < n ∧ n % p == 0 then 1 + natValFuel fuel p (n / p) else 0

private def natVal (p n : ℕ) : ℕ := natValFuel n p n

private lemma natValFuel_eq_padicValNat {p : ℕ} (hp : p.Prime) :
    ∀ fuel n : ℕ, 0 < n → n ≤ fuel → natValFuel fuel p n = padicValNat p n
  | 0, _, hn, hle => by omega
  | fuel + 1, n, hn, hle => by
      have : Fact p.Prime := ⟨hp⟩
      have hp2 : 1 < p := hp.one_lt
      unfold natValFuel
      by_cases hdiv : n % p = 0
      · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hdiv
        have hcond : 1 < p ∧ 0 < n ∧ (n % p == 0) = true := ⟨hp2, hn, by simp [hdiv]⟩
        rw [if_pos hcond]
        have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
        have hnp_lt : n / p < n := Nat.div_lt_self hn hp2
        have hih := natValFuel_eq_padicValNat hp fuel (n / p) hnp_pos (by omega)
        have hmul_eq : p * (n / p) = n := Nat.mul_div_cancel' hdvd
        have hval : padicValNat p n = 1 + padicValNat p (n / p) := by
          conv_lhs => rw [← hmul_eq]
          rw [padicValNat.mul hp.ne_zero hnp_pos.ne', padicValNat_prime_self hp]
        rw [hih, hval]
      · have hcond : ¬ (1 < p ∧ 0 < n ∧ (n % p == 0) = true) := by simp [hdiv]
        rw [if_neg hcond]
        exact (padicValNat_eq_zero_of_not_dvd hp hn (fun h => hdiv (Nat.mod_eq_zero_of_dvd h))).symm

private lemma natVal_eq_padicValNat {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    natVal p n = padicValNat p n :=
  natValFuel_eq_padicValNat hp n n hn le_rfl

/-- Entries `(d, mode, y0)` for finite `d` verification:
- `mode = 0`: `v_p(A'^d - B'^d)` is either `0` or not divisible by `u`.
- `mode = 1`: `b^y0 < rhs ∧ rhs < b^(y0 + 1)`, impossible for any `y₂`.
- `mode = 2`: exact match `b^y0 = rhs`, allowed only at exact 2-solution index `(x₁, y₁, x₂, y0)`. -/
private def checkConeEntry (a b p u u' w' A' B' : ℕ) (entry : ℕ × ℕ × ℕ) : Bool :=
  let d := entry.1
  let mode := entry.2.1
  let y0 := entry.2.2
  let diff := A' ^ d - B' ^ d
  let vp := natVal p diff
  if mode == 0 then
    decide (diff > 0) && decide (vp = 0 ∨ ¬ u ∣ vp)
  else
    let dx := vp / u
    let x1 := w' * d
    let y1 := u' * d
    let x2 := x1 + dx
    let rhs := a ^ x2 - a ^ x1 + b ^ y1
    if mode == 1 then
      decide (0 < vp ∧ u ∣ vp ∧ b ^ y0 < rhs ∧ rhs < b ^ (y0 + 1))
    else
      decide (mode = 2 ∧ 0 < vp ∧ u ∣ vp ∧ b ^ y0 = rhs)

private def checkConeList (a b p u u' w' A' B' : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | k, e :: rest => decide (e.1 = k) && checkConeEntry a b p u u' w' A' B' e &&
      checkConeList a b p u u' w' A' B' (k + 1) rest

private lemma pow_ne_bracket {b target y₀ : ℕ} (hb : 1 < b)
    (hlt : b ^ y₀ < target) (hgt : target < b ^ (y₀ + 1)) : ∀ y : ℕ, b ^ y ≠ target := by
  intro y hy
  rcases le_or_gt y y₀ with hle | hgt_y
  · have hpow := Nat.pow_le_pow_right (by omega : 0 < b) hle
    omega
  · have hpow := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : y₀ + 1 ≤ y)
    omega

private lemma checkConeList_sound {a b p u u' w' A' B' : ℕ}
    (hb : 1 < b) (hp : p.Prime) (hBA' : B' < A') :
    ∀ (entries : List (ℕ × ℕ × ℕ)) (k d x₁ y₁ x₂ y₂ : ℕ),
      checkConeList a b p u u' w' A' B' k entries = true →
      k ≤ d → d < k + entries.length →
      1 ≤ d → x₁ = w' * d → y₁ = u' * d →
      0 < padicValNat p (A' ^ d - B' ^ d) →
      u ∣ padicValNat p (A' ^ d - B' ^ d) →
      x₂ = x₁ + padicValNat p (A' ^ d - B' ^ d) / u →
      b ^ y₂ = a ^ x₂ - a ^ x₁ + b ^ y₁ →
      ∃ e ∈ entries, e.1 = d ∧ e.2.1 = 2 ∧ y₂ = e.2.2
  | [], _, _, _, _, _, _, _, _, hlt, _, _, _, _, _, _, _ => by simp at hlt; omega
  | e :: rest, k, d, x₁, y₁, x₂, y₂, hchk, hk_le, hlt, hd1, hx₁, hy₁, hvp_pos, hu_dvd, hx₂, heq => by
      simp only [checkConeList, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases eq_or_lt_of_le hk_le with rfl | hgt
      · have hk_eq : e.1 = k := hchk.1.1
        have hdiff_pos : 0 < A' ^ e.1 - B' ^ e.1 := by
          have hk0 : e.1 ≠ 0 := by rw [hk_eq]; omega
          exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hBA' hk0)
        have hnv : natVal p (A' ^ e.1 - B' ^ e.1) = padicValNat p (A' ^ e.1 - B' ^ e.1) :=
          natVal_eq_padicValNat hp hdiff_pos
        have hentry := hchk.1.2
        unfold checkConeEntry at hentry
        simp only [hk_eq] at hentry hnv
        by_cases hm0 : e.2.1 = 0
        · simp only [hm0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hentry
          rw [hnv] at hentry
          rcases hentry.2 with h0 | hnd
          · omega
          · exact False.elim (hnd hu_dvd)
        · have hm_ne0 : (e.2.1 == 0) = false := beq_false_of_ne hm0
          simp only [hm_ne0, Bool.false_eq_true, ↓reduceIte] at hentry
          by_cases hm1 : e.2.1 = 1
          · simp only [hm1, beq_self_eq_true, ↓reduceIte] at hentry
            rw [hnv, ← hx₁, ← hy₁, ← hx₂] at hentry
            simp only [decide_eq_true_eq] at hentry
            exact False.elim (pow_ne_bracket hb hentry.2.2.1 hentry.2.2.2 y₂ heq)
          · have hm_ne1 : (e.2.1 == 1) = false := beq_false_of_ne hm1
            simp only [hm_ne1, Bool.false_eq_true, ↓reduceIte] at hentry
            rw [hnv, ← hx₁, ← hy₁, ← hx₂, ← heq] at hentry
            simp only [decide_eq_true_eq] at hentry
            have hy_eq : e.2.2 = y₂ := Nat.pow_right_injective hb hentry.2.2.2
            exact ⟨e, by simp, hk_eq, hentry.1, hy_eq.symm⟩
      · simp only [List.length_cons] at hlt
        obtain ⟨e', he'_mem, he'_rest⟩ :=
          checkConeList_sound hb hp hBA' rest (k + 1) d x₁ y₁ x₂ y₂ hchk.2
            (by omega) (by omega) hd1 hx₁ hy₁ hvp_pos hu_dvd hx₂ heq
        exact ⟨e', by simp [he'_mem], he'_rest⟩

/-! ## Concrete Complete 2-Solution Classifications (`[2, 300]^2` Cone Pairs) -/

private lemma zmod_eq_of_dvd_sub {a b m : ℕ} (hba : b ≤ a) (h : m ∣ a - b) :
    (a : ZMod m) = (b : ZMod m) := by
  have h1 : (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    have := Int.natCast_dvd_natCast.mpr h
    rwa [Nat.cast_sub hba] at this
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - (b : ℤ)) m).mpr h1
  push_cast at hz
  exact sub_eq_zero.mp hz

private lemma ord3_two_dvd {t : ℕ} (h : 3 ∣ 2 ^ t - 1) : 2 ∣ t := by
  have hz := zmod_eq_of_dvd_sub (Nat.one_le_pow t 2 (by norm_num)) h
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by ring⟩
  · have h22 : ((2 : ZMod 3) ^ 2) = 1 := by decide
    have hz_eval : ((2 ^ (2 * k + 1) : ℕ) : ZMod 3) = (2 : ZMod 3) := by
      push_cast; rw [pow_add, pow_mul, h22, one_pow, one_mul, pow_one]
    rw [hz_eval] at hz
    exact absurd hz (by decide)

private lemma ord5_two_dvd {t : ℕ} (h : 5 ∣ 2 ^ t - 1) : 4 ∣ t := by
  have hz := zmod_eq_of_dvd_sub (Nat.one_le_pow t 2 (by norm_num)) h
  have h24 : ((2 : ZMod 5) ^ 4) = 1 := by decide
  have hz4 : (2 : ZMod 5) ^ (t % 4) = 1 := by
    nth_rw 1 [show t = 4 * (t / 4) + t % 4 by omega] at hz
    push_cast at hz
    rw [pow_add, pow_mul, h24, one_pow, one_mul] at hz
    simpa using hz
  have hm4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hm4 with h0 | h1 | h2 | h3
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1] at hz4; exact absurd hz4 (by decide)
  · rw [h2] at hz4; exact absurd hz4 (by decide)
  · rw [h3] at hz4; exact absurd hz4 (by decide)

private lemma complete_2sol_6_2_aux {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : 6 ^ x₁ = 2 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 2 ^ y₂ + c) :
    c = 4 ∧ x₁ = 1 ∧ y₁ = 1 ∧ x₂ = 2 ∧ y₂ = 5 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hs3 : Nat.Prime 3 := by norm_num
  have hCp : ∀ d : ℕ, 1 ≤ d → 2 ∣ 3 ^ d - 1 ^ d →
      padicValNat 2 (3 ^ d - 1 ^ d) ≤ 3 + padicValNat 2 d := fun d hd _ => by
    have h1 := padicValNat_two_pow_sub_pow_le (A := 3) (B := 1) (by norm_num) (by norm_num)
      (by norm_num) Nat.prime_two.not_dvd_one hd
    have hv1 : padicValNat 2 (3 ^ 2 - 1 ^ 2) = 3 :=
      padicValNat_eq_of_dvd_not_dvd hp2 (by norm_num) (by norm_num) (by norm_num)
    omega
  have hCs : ∀ t : ℕ, 1 ≤ t → 3 ∣ 2 ^ t - 1 →
      padicValNat 3 (2 ^ t - 1) ≤ 1 + padicValNat 3 t := fun t ht ht_dvd => by
    have h1 := padicValNat_odd_prime_pow_sub_one_le hs3 (by norm_num) (by norm_num) (by norm_num)
      (k_s := 2) (by norm_num) (by norm_num) (fun _ _ hu => ord3_two_dvd hu) ht ht_dvd
    have hv1 : padicValNat 3 (2 ^ 2 - 1) = 1 := by
      rw [show 2 ^ 2 - 1 = 3 by norm_num, padicValNat_prime_self hs3]
    omega
  have hv2_6 : padicValNat 2 6 = 1 := padicValNat_eq_of_dvd_not_dvd hp2 (by norm_num) (by norm_num) (by norm_num)
  have hv2_2 : padicValNat 2 2 = 1 := padicValNat_prime_self hp2
  have hv3_6 : padicValNat 3 6 = 1 := padicValNat_eq_of_dvd_not_dvd hs3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, hd1, hd5, hx1_eq, hy1_eq, hvp_pos, hu_dvd, hx2_eq, heq_rhs⟩ :=
    bennett_pillai_cone_universal_d_bound (M := 3) (C_p := 3) (C_s := 1) (D := 5)
      (by norm_num) (by norm_num) hc hp2 (by norm_num) (by norm_num)
      (by rw [hv2_6, hv2_2]; norm_num) hs3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [hv2_6, hv2_2] at *; simpa using hCp)
      hCs (by norm_num)
      (by rw [hv2_6, hv2_2, hv3_6]; norm_num)
      (by rw [hv2_6, hv2_2, hv3_6]; norm_num)
      hx₁ hy₁ hx_lt heq₁ heq₂
  rw [hv2_6, hv2_2] at *
  simp only [Nat.gcd_self, Nat.div_self (by norm_num : 0 < 1), pow_one] at *
  have hchk : checkConeList 6 2 2 1 1 1 3 1 1
      [(1, 2, 5), (2, 1, 12), (3, 1, 10), (4, 1, 20)] = true := by decide
  obtain ⟨e, he_mem, hed, hm2, hey⟩ :=
    checkConeList_sound (by norm_num) hp2 (by norm_num)
      [(1, 2, 5), (2, 1, 12), (3, 1, 10), (4, 1, 20)]
      1 d x₁ y₁ x₂ y₂ hchk hd1 (by simpa using hd5) hd1 hx1_eq hy1_eq hvp_pos hu_dvd hx2_eq heq_rhs
  rcases (by simp at he_mem; exact he_mem : e = (1, 2, 5) ∨ e = (2, 1, 12) ∨ e = (3, 1, 10) ∨ e = (4, 1, 20))
    with rfl | rfl | rfl | rfl <;> (try (simp at hm2))
  · subst hed; subst hey
    rw [hx2_eq, hx1_eq, hy1_eq]
    have hvp1 : padicValNat 2 (3 ^ 1 - 1 ^ 1) = 1 :=
      padicValNat_eq_of_dvd_not_dvd hp2 (by norm_num) (by norm_num) (by norm_num)
    rw [hvp1]
    refine ⟨?_, by norm_num, by norm_num, by norm_num, rfl⟩
    rw [hx1_eq, hy1_eq] at heq₁; norm_num at heq₁; omega

/-- **Complete Classification of `(6, 2)` for ALL `c ≥ 1`:**
`(6, 2)` has two positive solutions if and only if `c = 4`, in which case `(1, 1)` and `(2, 5)`
are the exact two solutions (`6^1 - 2^1 = 6^2 - 2^5 = 4`). -/
theorem complete_2sol_6_2 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 6 ^ x₁ = 2 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 2 ^ y₂ + c) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨
      (c = 4 ∧ ((x₁ = 1 ∧ y₁ = 1 ∧ x₂ = 2 ∧ y₂ = 5) ∨ (x₁ = 2 ∧ y₁ = 5 ∧ x₂ = 1 ∧ y₂ = 1))) := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_6_2_aux hc hx₁ hy₁ hlt heq₁ heq₂
    exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hpow : 2 ^ y₁ = 2 ^ y₂ := by omega
    exact Or.inl ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_6_2_aux hc hx₂ hy₂ hgt heq₂ heq₁
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma complete_2sol_6_3_aux {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : 6 ^ x₁ = 3 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 3 ^ y₂ + c) :
    c = 1215 ∧ x₁ = 4 ∧ y₁ = 4 ∧ x₂ = 5 ∧ y₂ = 8 := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hs2 : Nat.Prime 2 := Nat.prime_two
  have hCp : ∀ d : ℕ, 1 ≤ d → 3 ∣ 2 ^ d - 1 ^ d →
      padicValNat 3 (2 ^ d - 1 ^ d) ≤ 1 + padicValNat 3 d := fun d hd hd_dvd => by
    have h1 := padicValNat_odd_prime_pow_sub_pow_le hp3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hp3.not_dvd_one (k_p := 2) (by norm_num) (by norm_num)
      (fun t _ ht => ord3_two_dvd (by simpa using ht)) hd hd_dvd
    have hv1 : padicValNat 3 (2 ^ 2 - 1 ^ 2) = 1 :=
      padicValNat_eq_of_dvd_not_dvd hp3 (by norm_num) (by norm_num) (by norm_num)
    omega
  have hCs : ∀ t : ℕ, 1 ≤ t → 2 ∣ 3 ^ t - 1 →
      padicValNat 2 (3 ^ t - 1) ≤ 3 + padicValNat 2 t := fun t ht _ => by
    have h1 := padicValNat_two_pow_sub_one_le (by norm_num : 3 ≤ 3) (by norm_num) ht
    have hv1 : padicValNat 2 (3 ^ 2 - 1) = 3 :=
      padicValNat_eq_of_dvd_not_dvd hs2 (by norm_num) (by norm_num) (by norm_num)
    omega
  have hv3_6 : padicValNat 3 6 = 1 := padicValNat_eq_of_dvd_not_dvd hp3 (by norm_num) (by norm_num) (by norm_num)
  have hv3_3 : padicValNat 3 3 = 1 := padicValNat_prime_self hp3
  have hv2_6 : padicValNat 2 6 = 1 := padicValNat_eq_of_dvd_not_dvd hs2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, hd1, hd9, hx1_eq, hy1_eq, hvp_pos, hu_dvd, hx2_eq, heq_rhs⟩ :=
    bennett_pillai_cone_universal_d_bound (M := 3) (C_p := 1) (C_s := 3) (D := 9)
      (by norm_num) (by norm_num) hc hp3 (by norm_num) (by norm_num)
      (by rw [hv3_6, hv3_3]; norm_num) hs2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [hv3_6, hv3_3] at *; simpa using hCp)
      hCs (by norm_num)
      (by rw [hv3_6, hv3_3, hv2_6]; norm_num)
      (by rw [hv3_6, hv3_3, hv2_6]; norm_num)
      hx₁ hy₁ hx_lt heq₁ heq₂
  rw [hv3_6, hv3_3] at *
  simp only [Nat.gcd_self, Nat.div_self (by norm_num : 0 < 1), pow_one] at *
  let L := [(1, 0, 0), (2, 1, 4), (3, 0, 0), (4, 2, 8), (5, 0, 0), (6, 1, 13), (7, 0, 0), (8, 1, 14)]
  have hchk : checkConeList 6 3 3 1 1 1 2 1 1 L = true := by decide
  obtain ⟨e, he_mem, hed, hm2, hey⟩ :=
    checkConeList_sound (by norm_num) hp3 (by norm_num) L
      1 d x₁ y₁ x₂ y₂ hchk hd1 (by simpa [L] using hd9) hd1 hx1_eq hy1_eq hvp_pos hu_dvd hx2_eq heq_rhs
  rcases (by simp [L] at he_mem; exact he_mem) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try (simp at hm2))
  · subst hed; subst hey
    rw [hx2_eq, hx1_eq, hy1_eq]
    have hvp4 : padicValNat 3 (2 ^ 4 - 1 ^ 4) = 1 :=
      padicValNat_eq_of_dvd_not_dvd hp3 (by norm_num) (by norm_num) (by norm_num)
    rw [hvp4]
    refine ⟨?_, by norm_num, by norm_num, by norm_num, rfl⟩
    rw [hx1_eq, hy1_eq] at heq₁; norm_num at heq₁; omega

/-- **Complete Classification of `(6, 3)` for ALL `c ≥ 1`:**
`(6, 3)` has two positive solutions if and only if `c = 1215`, with exact solutions `(4, 4)` and `(5, 8)`. -/
theorem complete_2sol_6_3 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 6 ^ x₁ = 3 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 3 ^ y₂ + c) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨
      (c = 1215 ∧ ((x₁ = 4 ∧ y₁ = 4 ∧ x₂ = 5 ∧ y₂ = 8) ∨ (x₁ = 5 ∧ y₁ = 8 ∧ x₂ = 4 ∧ y₂ = 4))) := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_6_3_aux hc hx₁ hy₁ hlt heq₁ heq₂
    exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hpow : 3 ^ y₁ = 3 ^ y₂ := by omega
    exact Or.inl ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3) hpow⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_6_3_aux hc hx₂ hy₂ hgt heq₂ heq₁
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma complete_2sol_6_9_aux {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : 6 ^ x₁ = 9 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 9 ^ y₂ + c) :
    c = 1215 ∧ x₁ = 4 ∧ y₁ = 2 ∧ x₂ = 5 ∧ y₂ = 4 := by
  have heq₁' : 6 ^ x₁ = 3 ^ (2 * y₁) + c := by
    rw [pow_mul]; simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using heq₁
  have heq₂' : 6 ^ x₂ = 3 ^ (2 * y₂) + c := by
    rw [pow_mul]; simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using heq₂
  obtain ⟨rfl, rfl, hy1, rfl, hy2⟩ := complete_2sol_6_3_aux hc hx₁ (by omega) hx_lt heq₁' heq₂'
  exact ⟨rfl, rfl, by omega, rfl, by omega⟩

/-- **Complete Classification of `(6, 9)` for ALL `c ≥ 1`:**
`(6, 9)` has two positive solutions if and only if `c = 1215`, with exact solutions `(4, 2)` and `(5, 4)`. -/
theorem complete_2sol_6_9 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 6 ^ x₁ = 9 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 9 ^ y₂ + c) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨
      (c = 1215 ∧ ((x₁ = 4 ∧ y₁ = 2 ∧ x₂ = 5 ∧ y₂ = 4) ∨ (x₁ = 5 ∧ y₁ = 4 ∧ x₂ = 4 ∧ y₂ = 2))) := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_6_9_aux hc hx₁ hy₁ hlt heq₁ heq₂
    exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hpow : 9 ^ y₁ = 9 ^ y₂ := by omega
    exact Or.inl ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 9) hpow⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_6_9_aux hc hx₂ hy₂ hgt heq₂ heq₁
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma complete_2sol_6_81_aux {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : 6 ^ x₁ = 81 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 81 ^ y₂ + c) :
    c = 1215 ∧ x₁ = 4 ∧ y₁ = 1 ∧ x₂ = 5 ∧ y₂ = 2 := by
  have heq₁' : 6 ^ x₁ = 3 ^ (4 * y₁) + c := by
    rw [pow_mul]; simpa [show (3 : ℕ) ^ 4 = 81 by norm_num] using heq₁
  have heq₂' : 6 ^ x₂ = 3 ^ (4 * y₂) + c := by
    rw [pow_mul]; simpa [show (3 : ℕ) ^ 4 = 81 by norm_num] using heq₂
  obtain ⟨rfl, rfl, hy1, rfl, hy2⟩ := complete_2sol_6_3_aux hc hx₁ (by omega) hx_lt heq₁' heq₂'
  exact ⟨rfl, rfl, by omega, rfl, by omega⟩

/-- **Complete Classification of `(6, 81)` for ALL `c ≥ 1` (Bennett's exception):**
`(6, 81)` has two positive solutions if and only if `c = 1215`, with exact solutions `(4, 1)` and `(5, 2)`. -/
theorem complete_2sol_6_81 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 6 ^ x₁ = 81 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 81 ^ y₂ + c) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨
      (c = 1215 ∧ ((x₁ = 4 ∧ y₁ = 1 ∧ x₂ = 5 ∧ y₂ = 2) ∨ (x₁ = 5 ∧ y₁ = 2 ∧ x₂ = 4 ∧ y₂ = 1))) := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_6_81_aux hc hx₁ hy₁ hlt heq₁ heq₂
    exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hpow : 81 ^ y₁ = 81 ^ y₂ := by omega
    exact Or.inl ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 81) hpow⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_6_81_aux hc hx₂ hy₂ hgt heq₂ heq₁
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma complete_2sol_15_6_aux {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : 15 ^ x₁ = 6 ^ y₁ + c) (heq₂ : 15 ^ x₂ = 6 ^ y₂ + c) :
    c = 9 ∧ x₁ = 1 ∧ y₁ = 1 ∧ x₂ = 2 ∧ y₂ = 3 := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hs5 : Nat.Prime 5 := by norm_num
  have hCp : ∀ d : ℕ, 1 ≤ d → 3 ∣ 5 ^ d - 2 ^ d →
      padicValNat 3 (5 ^ d - 2 ^ d) ≤ 1 + padicValNat 3 d := fun d hd hd_dvd => by
    have h1 := padicValNat_odd_prime_pow_sub_pow_le hp3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ => one_dvd _) hd hd_dvd
    have hv1 : padicValNat 3 (5 ^ 1 - 2 ^ 1) = 1 :=
      padicValNat_eq_of_dvd_not_dvd hp3 (by norm_num) (by norm_num) (by norm_num)
    omega
  have hCs : ∀ t : ℕ, 1 ≤ t → 5 ∣ 6 ^ t - 1 →
      padicValNat 5 (6 ^ t - 1) ≤ 1 + padicValNat 5 t := fun t ht ht_dvd => by
    have h1 := padicValNat_odd_prime_pow_sub_one_le hs5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun _ _ _ => one_dvd _) ht ht_dvd
    have hv1 : padicValNat 5 (6 ^ 1 - 1) = 1 :=
      padicValNat_eq_of_dvd_not_dvd hs5 (by norm_num) (by norm_num) (by norm_num)
    omega
  have hv3_15 : padicValNat 3 15 = 1 := padicValNat_eq_of_dvd_not_dvd hp3 (by norm_num) (by norm_num) (by norm_num)
  have hv3_6 : padicValNat 3 6 = 1 := padicValNat_eq_of_dvd_not_dvd hp3 (by norm_num) (by norm_num) (by norm_num)
  have hv5_15 : padicValNat 5 15 = 1 := padicValNat_eq_of_dvd_not_dvd hs5 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, hd1, hd4, hx1_eq, hy1_eq, hvp_pos, hu_dvd, hx2_eq, heq_rhs⟩ :=
    bennett_pillai_cone_universal_d_bound (M := 4) (C_p := 1) (C_s := 1) (D := 4)
      (by norm_num) (by norm_num) hc hp3 (by norm_num) (by norm_num)
      (by rw [hv3_15, hv3_6]; norm_num) hs5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [hv3_15, hv3_6] at *; simpa using hCp)
      hCs (by norm_num)
      (by rw [hv3_15, hv3_6, hv5_15]; norm_num)
      (by rw [hv3_15, hv3_6, hv5_15]; norm_num)
      hx₁ hy₁ hx_lt heq₁ heq₂
  rw [hv3_15, hv3_6] at *
  simp only [Nat.gcd_self, Nat.div_self (by norm_num : 0 < 1), pow_one] at *
  let L := [(1, 2, 3), (2, 1, 4), (3, 1, 7)]
  have hchk : checkConeList 15 6 3 1 1 1 5 2 1 L = true := by decide
  obtain ⟨e, he_mem, hed, hm2, hey⟩ :=
    checkConeList_sound (by norm_num) hp3 (by norm_num) L
      1 d x₁ y₁ x₂ y₂ hchk hd1 (by simpa [L] using hd4) hd1 hx1_eq hy1_eq hvp_pos hu_dvd hx2_eq heq_rhs
  rcases (by simp [L] at he_mem; exact he_mem) with rfl | rfl | rfl <;> (try (simp at hm2))
  · subst hed; subst hey
    rw [hx2_eq, hx1_eq, hy1_eq]
    have hvp1 : padicValNat 3 (5 ^ 1 - 2 ^ 1) = 1 :=
      padicValNat_eq_of_dvd_not_dvd hp3 (by norm_num) (by norm_num) (by norm_num)
    rw [hvp1]
    refine ⟨?_, by norm_num, by norm_num, by norm_num, rfl⟩
    rw [hx1_eq, hy1_eq] at heq₁; norm_num at heq₁; omega

/-- **Complete Classification of `(15, 6)` for ALL `c ≥ 1`:**
`(15, 6)` has two positive solutions if and only if `c = 9`, with exact solutions `(1, 1)` and `(2, 3)`. -/
theorem complete_2sol_15_6 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 15 ^ x₁ = 6 ^ y₁ + c) (heq₂ : 15 ^ x₂ = 6 ^ y₂ + c) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨
      (c = 9 ∧ ((x₁ = 1 ∧ y₁ = 1 ∧ x₂ = 2 ∧ y₂ = 3) ∨ (x₁ = 2 ∧ y₁ = 3 ∧ x₂ = 1 ∧ y₂ = 1))) := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_15_6_aux hc hx₁ hy₁ hlt heq₁ heq₂
    exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hpow : 6 ^ y₁ = 6 ^ y₂ := by omega
    exact Or.inl ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 6) hpow⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_15_6_aux hc hx₂ hy₂ hgt heq₂ heq₁
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

private lemma complete_2sol_280_5_aux {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx_lt : x₁ < x₂)
    (heq₁ : 280 ^ x₁ = 5 ^ y₁ + c) (heq₂ : 280 ^ x₂ = 5 ^ y₂ + c) :
    c = 275 ∧ x₁ = 1 ∧ y₁ = 1 ∧ x₂ = 2 ∧ y₂ = 7 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hs2 : Nat.Prime 2 := Nat.prime_two
  have hCp : ∀ d : ℕ, 1 ≤ d → 5 ∣ 56 ^ d - 1 ^ d →
      padicValNat 5 (56 ^ d - 1 ^ d) ≤ 1 + padicValNat 5 d := fun d hd hd_dvd => by
    have h1 := padicValNat_odd_prime_pow_sub_pow_le hp5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hp5.not_dvd_one (by norm_num) (by norm_num) (fun _ _ _ => one_dvd _) hd hd_dvd
    have hv1 : padicValNat 5 (56 ^ 1 - 1 ^ 1) = 1 :=
      padicValNat_eq_of_dvd_not_dvd hp5 (by norm_num) (by norm_num) (by norm_num)
    omega
  have hCs : ∀ t : ℕ, 1 ≤ t → 2 ∣ 5 ^ t - 1 →
      padicValNat 2 (5 ^ t - 1) ≤ 3 + padicValNat 2 t := fun t ht _ => by
    have h1 := padicValNat_two_pow_sub_one_le (by norm_num : 3 ≤ 5) (by norm_num) ht
    have hv1 : padicValNat 2 (5 ^ 2 - 1) = 3 :=
      padicValNat_eq_of_dvd_not_dvd hs2 (by norm_num) (by norm_num) (by norm_num)
    omega
  have hv5_280 : padicValNat 5 280 = 1 := padicValNat_eq_of_dvd_not_dvd hp5 (by norm_num) (by norm_num) (by norm_num)
  have hv5_5 : padicValNat 5 5 = 1 := padicValNat_prime_self hp5
  have hv2_280 : padicValNat 2 280 = 3 := padicValNat_eq_of_dvd_not_dvd hs2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d, hd1, hd3, hx1_eq, hy1_eq, hvp_pos, hu_dvd, hx2_eq, heq_rhs⟩ :=
    bennett_pillai_cone_universal_d_bound (M := 9) (C_p := 1) (C_s := 3) (D := 3)
      (by norm_num) (by norm_num) hc hp5 (by norm_num) (by norm_num)
      (by rw [hv5_280, hv5_5]; norm_num) hs2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [hv5_280, hv5_5] at *; simpa using hCp)
      hCs (by norm_num)
      (by rw [hv5_280, hv5_5, hv2_280]; norm_num)
      (by rw [hv5_280, hv5_5, hv2_280]; norm_num)
      hx₁ hy₁ hx_lt heq₁ heq₂
  rw [hv5_280, hv5_5] at *
  simp only [Nat.gcd_self, Nat.div_self (by norm_num : 0 < 1), pow_one] at *
  let L := [(1, 2, 7), (2, 1, 10)]
  have hchk : checkConeList 280 5 5 1 1 1 56 1 1 L = true := by decide
  obtain ⟨e, he_mem, hed, hm2, hey⟩ :=
    checkConeList_sound (by norm_num) hp5 (by norm_num) L
      1 d x₁ y₁ x₂ y₂ hchk hd1 (by simpa [L] using hd3) hd1 hx1_eq hy1_eq hvp_pos hu_dvd hx2_eq heq_rhs
  rcases (by simp [L] at he_mem; exact he_mem) with rfl | rfl <;> (try (simp at hm2))
  · subst hed; subst hey
    rw [hx2_eq, hx1_eq, hy1_eq]
    have hvp1 : padicValNat 5 (56 ^ 1 - 1 ^ 1) = 1 :=
      padicValNat_eq_of_dvd_not_dvd hp5 (by norm_num) (by norm_num) (by norm_num)
    rw [hvp1]
    refine ⟨?_, by norm_num, by norm_num, by norm_num, rfl⟩
    rw [hx1_eq, hy1_eq] at heq₁; norm_num at heq₁; omega

/-- **Complete Classification of `(280, 5)` for ALL `c ≥ 1`:**
`(280, 5)` has two positive solutions if and only if `c = 275`, with exact solutions `(1, 1)` and `(2, 7)`. -/
theorem complete_2sol_280_5 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 280 ^ x₁ = 5 ^ y₁ + c) (heq₂ : 280 ^ x₂ = 5 ^ y₂ + c) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨
      (c = 275 ∧ ((x₁ = 1 ∧ y₁ = 1 ∧ x₂ = 2 ∧ y₂ = 7) ∨ (x₁ = 2 ∧ y₁ = 7 ∧ x₂ = 1 ∧ y₂ = 1))) := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_280_5_aux hc hx₁ hy₁ hlt heq₁ heq₂
    exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · have hpow : 5 ^ y₁ = 5 ^ y₂ := by omega
    exact Or.inl ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 5) hpow⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := complete_2sol_280_5_aux hc hx₂ hy₂ hgt heq₂ heq₁
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

/-! ## Representative Residual-Stratum Uniqueness Theorems (`∀ c ≥ 1`) -/

private lemma checkConeList_no2_false {a b p u u' w' A' B' : ℕ}
    (hb : 1 < b) (hp : p.Prime) (hBA' : B' < A')
    (L : List (ℕ × ℕ × ℕ)) (hchk : checkConeList a b p u u' w' A' B' 1 L = true)
    (hno2 : ∀ e ∈ L, e.2.1 ≠ 2)
    {d x₁ y₁ x₂ y₂ : ℕ} (hd1 : 1 ≤ d) (hdL : d < 1 + L.length)
    (hx₁ : x₁ = w' * d) (hy₁ : y₁ = u' * d)
    (hvp_pos : 0 < padicValNat p (A' ^ d - B' ^ d))
    (hu_dvd : u ∣ padicValNat p (A' ^ d - B' ^ d))
    (hx₂ : x₂ = x₁ + padicValNat p (A' ^ d - B' ^ d) / u)
    (heq : b ^ y₂ = a ^ x₂ - a ^ x₁ + b ^ y₁) : False := by
  obtain ⟨e, he_mem, _, hm2, _⟩ :=
    checkConeList_sound hb hp hBA' L 1 d x₁ y₁ x₂ y₂ hchk hd1 hdL hd1 hx₁ hy₁ hvp_pos hu_dvd hx₂ heq
  exact hno2 e he_mem hm2

/-- **Residual Stratum 1 (Formerly `slope_too_close`, `p = 2`):**
`6^x - 184^y = c` has at most one positive solution for ALL `c ≥ 1`. -/
theorem residual_unique_6_184 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 6 ^ x₁ = 184 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 184 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have contra : ∀ {xa ya xb yb : ℕ}, 1 ≤ xa → 1 ≤ ya → xa < xb →
      6 ^ xa = 184 ^ ya + c → 6 ^ xb = 184 ^ yb + c → False := fun {xa ya xb yb} hxa hya hlt ha1 ha2 => by
    have hp2 : Nat.Prime 2 := Nat.prime_two
    have hs3 : Nat.Prime 3 := by norm_num
    have hCp : ∀ d : ℕ, 1 ≤ d → 2 ∣ 27 ^ d - 23 ^ d →
        padicValNat 2 (27 ^ d - 23 ^ d) ≤ 3 + padicValNat 2 d := fun d hd _ => by
      have h1 := padicValNat_two_pow_sub_pow_le (A := 27) (B := 23) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hd
      have hv1 : padicValNat 2 (27 ^ 2 - 23 ^ 2) = 3 := by
        have : Fact (Nat.Prime 2) := ⟨hp2⟩
        rw [show 27 ^ 2 - 23 ^ 2 = 2 ^ 3 * 25 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat_pow_eq hp2 (by norm_num), padicValNat_prime_self hp2,
          padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
      omega
    have hCs : ∀ t : ℕ, 1 ≤ t → 3 ∣ 184 ^ t - 1 →
        padicValNat 3 (184 ^ t - 1) ≤ 1 + padicValNat 3 t := fun t ht ht_dvd => by
      have h1 := padicValNat_odd_prime_pow_sub_one_le hs3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fun _ _ _ => one_dvd _) ht ht_dvd
      have hv1 : padicValNat 3 (184 ^ 1 - 1) = 1 := by
        have : Fact (Nat.Prime 3) := ⟨hs3⟩
        rw [show 184 ^ 1 - 1 = 3 * 61 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat_prime_self hs3, padicValNat_eq_zero_of_not_dvd hs3 (by norm_num) (by norm_num)]
      omega
    have hv2_6 : padicValNat 2 6 = 1 := by
      have : Fact (Nat.Prime 2) := ⟨hp2⟩
      rw [show (6 : ℕ) = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hp2, padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
    have hv2_184 : padicValNat 2 184 = 3 := by
      have : Fact (Nat.Prime 2) := ⟨hp2⟩
      rw [show (184 : ℕ) = 2 ^ 3 * 23 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_pow_eq hp2 (by norm_num), padicValNat_prime_self hp2,
        padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
    have hv3_6 : padicValNat 3 6 = 1 := by
      have : Fact (Nat.Prime 3) := ⟨hs3⟩
      rw [show (6 : ℕ) = 3 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hs3, padicValNat_eq_zero_of_not_dvd hs3 (by norm_num) (by norm_num)]
    obtain ⟨d, hd1, hd2, hxa_eq, hya_eq, hvp_pos, hu_dvd, hxb_eq, heq_rhs⟩ :=
      bennett_pillai_cone_universal_d_bound (M := 3) (C_p := 3) (C_s := 1) (D := 2)
        (by norm_num) (by norm_num) hc hp2 (by norm_num) (by norm_num)
        (by rw [hv2_6, hv2_184]; norm_num) hs3 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (by rw [hv2_6, hv2_184] at *; simpa using hCp)
        hCs (by norm_num)
        (by rw [hv2_6, hv2_184, hv3_6]; norm_num)
        (by rw [hv2_6, hv2_184, hv3_6]; norm_num)
        hxa hya hlt ha1 ha2
    rw [hv2_6, hv2_184] at *
    simp only [show Nat.gcd 1 3 = 1 by norm_num, Nat.div_one, pow_one] at *
    exact checkConeList_no2_false (by norm_num) hp2 (by norm_num) [(1, 1, 1)] (by decide)
      (by simp) hd1 (by simpa using hd2) hxa_eq hya_eq hvp_pos hu_dvd (by simpa [Nat.div_one] using hxb_eq) heq_rhs
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (contra hx₁ hy₁ hlt heq₁ heq₂)
  · have hpow : 184 ^ y₁ = 184 ^ y₂ := by omega
    exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 184) hpow⟩
  · exact False.elim (contra hx₂ hy₂ hgt heq₂ heq₁)

/-- **Residual Stratum 2 (Formerly `slope_too_close`, `p = 3`):**
`6^x - 189^y = c` has at most one positive solution for ALL `c ≥ 1`. -/
theorem residual_unique_6_189 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 6 ^ x₁ = 189 ^ y₁ + c) (heq₂ : 6 ^ x₂ = 189 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have contra : ∀ {xa ya xb yb : ℕ}, 1 ≤ xa → 1 ≤ ya → xa < xb →
      6 ^ xa = 189 ^ ya + c → 6 ^ xb = 189 ^ yb + c → False := fun {xa ya xb yb} hxa hya hlt ha1 ha2 => by
    have hp3 : Nat.Prime 3 := by norm_num
    have hs2 : Nat.Prime 2 := Nat.prime_two
    have hCp : ∀ d : ℕ, 1 ≤ d → 3 ∣ 8 ^ d - 7 ^ d →
        padicValNat 3 (8 ^ d - 7 ^ d) ≤ 1 + padicValNat 3 d := fun d hd hd_dvd => by
      have hmin : ∀ t : ℕ, 1 ≤ t → 3 ∣ 8 ^ t - 7 ^ t → 2 ∣ t := fun t _ht ht_dvd => by
        have hz := zmod_eq_of_dvd_sub (Nat.pow_le_pow_left (by norm_num : 7 ≤ 8) t) ht_dvd
        have h7 : ((7 : ZMod 3) ^ t) = 1 := by
          have : (7 : ZMod 3) = 1 := by decide
          rw [this, one_pow]
        have h8 : ((8 : ZMod 3) ^ t) = (2 : ZMod 3) ^ t := by
          have : (8 : ZMod 3) = 2 := by decide
          rw [this]
        push_cast at hz
        rw [h8, h7] at hz
        have h3_dvd : 3 ∣ 2 ^ t - 1 := by
          have hz1 : ((2 ^ t - 1 : ℕ) : ZMod 3) = 0 := by
            rw [Nat.cast_sub (Nat.one_le_pow t 2 (by norm_num))]
            push_cast; exact sub_eq_zero.mpr hz
          exact (ZMod.natCast_eq_zero_iff _ 3).mp hz1
        exact ord3_two_dvd h3_dvd
      have h1 := padicValNat_odd_prime_pow_sub_pow_le hp3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmin hd hd_dvd
      have hv1 : padicValNat 3 (8 ^ 2 - 7 ^ 2) = 1 := by
        have : Fact (Nat.Prime 3) := ⟨hp3⟩
        rw [show 8 ^ 2 - 7 ^ 2 = 3 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
      omega
    have hCs : ∀ t : ℕ, 1 ≤ t → 2 ∣ 189 ^ t - 1 →
        padicValNat 2 (189 ^ t - 1) ≤ 3 + padicValNat 2 t := fun t ht _ => by
      have h1 := padicValNat_two_pow_sub_one_le (by norm_num : 3 ≤ 189) (by norm_num) ht
      have hv1 : padicValNat 2 (189 ^ 2 - 1) = 3 := by
        have : Fact (Nat.Prime 2) := ⟨hs2⟩
        rw [show 189 ^ 2 - 1 = 2 ^ 3 * 4465 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat_pow_eq hs2 (by norm_num), padicValNat_prime_self hs2,
          padicValNat_eq_zero_of_not_dvd hs2 (by norm_num) (by norm_num)]
      omega
    have hv3_6 : padicValNat 3 6 = 1 := by
      have : Fact (Nat.Prime 3) := ⟨hp3⟩
      rw [show (6 : ℕ) = 3 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
    have hv3_189 : padicValNat 3 189 = 3 := by
      have : Fact (Nat.Prime 3) := ⟨hp3⟩
      rw [show (189 : ℕ) = 3 ^ 3 * 7 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_pow_eq hp3 (by norm_num), padicValNat_prime_self hp3,
        padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
    have hv2_6 : padicValNat 2 6 = 1 := by
      have : Fact (Nat.Prime 2) := ⟨hs2⟩
      rw [show (6 : ℕ) = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hs2, padicValNat_eq_zero_of_not_dvd hs2 (by norm_num) (by norm_num)]
    obtain ⟨d, hd1, hd3, hxa_eq, hya_eq, hvp_pos, hu_dvd, hxb_eq, heq_rhs⟩ :=
      bennett_pillai_cone_universal_d_bound (M := 3) (C_p := 1) (C_s := 3) (D := 3)
        (by norm_num) (by norm_num) hc hp3 (by norm_num) (by norm_num)
        (by rw [hv3_6, hv3_189]; norm_num) hs2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (by rw [hv3_6, hv3_189] at *; simpa using hCp)
        hCs (by norm_num)
        (by rw [hv3_6, hv3_189, hv2_6]; norm_num)
        (by rw [hv3_6, hv3_189, hv2_6]; norm_num)
        hxa hya hlt ha1 ha2
    rw [hv3_6, hv3_189] at *
    simp only [show Nat.gcd 1 3 = 1 by norm_num, Nat.div_one, pow_one] at *
    exact checkConeList_no2_false (by norm_num) hp3 (by norm_num) [(1, 0, 0), (2, 1, 2)] (by decide)
      (by simp) hd1 (by simpa using hd3) hxa_eq hya_eq hvp_pos hu_dvd (by simpa [Nat.div_one] using hxb_eq) heq_rhs
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (contra hx₁ hy₁ hlt heq₁ heq₂)
  · have hpow : 189 ^ y₁ = 189 ^ y₂ := by omega
    exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 189) hpow⟩
  · exact False.elim (contra hx₂ hy₂ hgt heq₂ heq₁)

/-- **Residual Stratum 3 (`2`-Adic Shared + Cofactor `r`):**
`10^x - 6^y = c` has at most one positive solution for ALL `c ≥ 1`. -/
theorem residual_unique_10_6 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 10 ^ x₁ = 6 ^ y₁ + c) (heq₂ : 10 ^ x₂ = 6 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have contra : ∀ {xa ya xb yb : ℕ}, 1 ≤ xa → 1 ≤ ya → xa < xb →
      10 ^ xa = 6 ^ ya + c → 10 ^ xb = 6 ^ yb + c → False := fun {xa ya xb yb} hxa hya hlt ha1 ha2 => by
    have hp2 : Nat.Prime 2 := Nat.prime_two
    have hs5 : Nat.Prime 5 := by norm_num
    have hCp : ∀ d : ℕ, 1 ≤ d → 2 ∣ 5 ^ d - 3 ^ d →
        padicValNat 2 (5 ^ d - 3 ^ d) ≤ 4 + padicValNat 2 d := fun d hd _ => by
      have h1 := padicValNat_two_pow_sub_pow_le (A := 5) (B := 3) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hd
      have hv1 : padicValNat 2 (5 ^ 2 - 3 ^ 2) = 4 := by
        have : Fact (Nat.Prime 2) := ⟨hp2⟩
        rw [show 5 ^ 2 - 3 ^ 2 = 2 ^ 4 by norm_num, padicValNat_pow_eq hp2 (by norm_num),
          padicValNat_prime_self hp2, mul_one]
      omega
    have hCs : ∀ t : ℕ, 1 ≤ t → 5 ∣ 6 ^ t - 1 →
        padicValNat 5 (6 ^ t - 1) ≤ 1 + padicValNat 5 t := fun t ht ht_dvd => by
      have h1 := padicValNat_odd_prime_pow_sub_one_le hs5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fun _ _ _ => one_dvd _) ht ht_dvd
      have hv1 : padicValNat 5 (6 ^ 1 - 1) = 1 := by
        rw [show 6 ^ 1 - 1 = 5 by norm_num, padicValNat_prime_self hs5]
      omega
    have hv2_10 : padicValNat 2 10 = 1 := by
      have : Fact (Nat.Prime 2) := ⟨hp2⟩
      rw [show (10 : ℕ) = 2 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hp2, padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
    have hv2_6 : padicValNat 2 6 = 1 := by
      have : Fact (Nat.Prime 2) := ⟨hp2⟩
      rw [show (6 : ℕ) = 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hp2, padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
    have hv5_10 : padicValNat 5 10 = 1 := by
      have : Fact (Nat.Prime 5) := ⟨hs5⟩
      rw [show (10 : ℕ) = 5 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hs5, padicValNat_eq_zero_of_not_dvd hs5 (by norm_num) (by norm_num)]
    obtain ⟨d, hd1, hd4, hxa_eq, hya_eq, hvp_pos, hu_dvd, hxb_eq, heq_rhs⟩ :=
      bennett_pillai_cone_universal_d_bound (M := 4) (C_p := 4) (C_s := 1) (D := 4)
        (by norm_num) (by norm_num) hc hp2 (by norm_num) (by norm_num)
        (by rw [hv2_10, hv2_6]; norm_num) hs5 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (by rw [hv2_10, hv2_6] at *; simpa using hCp)
        hCs (by norm_num)
        (by rw [hv2_10, hv2_6, hv5_10]; norm_num)
        (by rw [hv2_10, hv2_6, hv5_10]; norm_num)
        hxa hya hlt ha1 ha2
    rw [hv2_10, hv2_6] at *
    simp only [Nat.gcd_self, Nat.div_self (by norm_num : 0 < 1), pow_one] at *
    exact checkConeList_no2_false (by norm_num) hp2 (by norm_num)
      [(1, 1, 2), (2, 1, 7), (3, 1, 5)] (by decide)
      (by simp) hd1 (by simpa using hd4) hxa_eq hya_eq hvp_pos hu_dvd (by simpa [Nat.div_one] using hxb_eq) heq_rhs
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (contra hx₁ hy₁ hlt heq₁ heq₂)
  · have hpow : 6 ^ y₁ = 6 ^ y₂ := by omega
    exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 6) hpow⟩
  · exact False.elim (contra hx₂ hy₂ hgt heq₂ heq₁)

/-- **Residual Stratum 4 (`2`-Adic Shared, No Cofactor `r`):**
`10^x - 2^y = c` has at most one positive solution for ALL `c ≥ 1`. -/
theorem residual_unique_10_2 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 10 ^ x₁ = 2 ^ y₁ + c) (heq₂ : 10 ^ x₂ = 2 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have contra : ∀ {xa ya xb yb : ℕ}, 1 ≤ xa → 1 ≤ ya → xa < xb →
      10 ^ xa = 2 ^ ya + c → 10 ^ xb = 2 ^ yb + c → False := fun {xa ya xb yb} hxa hya hlt ha1 ha2 => by
    have hp2 : Nat.Prime 2 := Nat.prime_two
    have hs5 : Nat.Prime 5 := by norm_num
    have hCp : ∀ d : ℕ, 1 ≤ d → 2 ∣ 5 ^ d - 1 ^ d →
        padicValNat 2 (5 ^ d - 1 ^ d) ≤ 3 + padicValNat 2 d := fun d hd _ => by
      have h1 := padicValNat_two_pow_sub_pow_le (A := 5) (B := 1) (by norm_num) (by norm_num)
        (by norm_num) Nat.prime_two.not_dvd_one hd
      have hv1 : padicValNat 2 (5 ^ 2 - 1 ^ 2) = 3 := by
        have : Fact (Nat.Prime 2) := ⟨hp2⟩
        rw [show 5 ^ 2 - 1 ^ 2 = 2 ^ 3 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat_pow_eq hp2 (by norm_num), padicValNat_prime_self hp2,
          padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
      omega
    have hCs : ∀ t : ℕ, 1 ≤ t → 5 ∣ 2 ^ t - 1 →
        padicValNat 5 (2 ^ t - 1) ≤ 1 + padicValNat 5 t := fun t ht ht_dvd => by
      have h1 := padicValNat_odd_prime_pow_sub_one_le hs5 (by norm_num) (by norm_num) (by norm_num)
        (k_s := 4) (by norm_num) (by norm_num) (fun _ _ hu => ord5_two_dvd hu) ht ht_dvd
      have hv1 : padicValNat 5 (2 ^ 4 - 1) = 1 :=
        padicValNat_eq_of_dvd_not_dvd hs5 (by norm_num) (by norm_num) (by norm_num)
      omega
    have hv2_10 : padicValNat 2 10 = 1 := padicValNat_eq_of_dvd_not_dvd hp2 (by norm_num) (by norm_num) (by norm_num)
    have hv2_2 : padicValNat 2 2 = 1 := padicValNat_prime_self hp2
    have hv5_10 : padicValNat 5 10 = 1 := padicValNat_eq_of_dvd_not_dvd hs5 (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨d, hd1, hd4, hxa_eq, hya_eq, hvp_pos, hu_dvd, hxb_eq, heq_rhs⟩ :=
      bennett_pillai_cone_universal_d_bound (M := 4) (C_p := 3) (C_s := 1) (D := 4)
        (by norm_num) (by norm_num) hc hp2 (by norm_num) (by norm_num)
        (by rw [hv2_10, hv2_2]; norm_num) hs5 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (by rw [hv2_10, hv2_2] at *; simpa using hCp)
        hCs (by norm_num)
        (by rw [hv2_10, hv2_2, hv5_10]; norm_num)
        (by rw [hv2_10, hv2_2, hv5_10]; norm_num)
        hxa hya hlt ha1 ha2
    rw [hv2_10, hv2_2] at *
    simp only [Nat.gcd_self, Nat.div_self (by norm_num : 0 < 1), pow_one] at *
    exact checkConeList_no2_false (by norm_num) hp2 (by norm_num)
      [(1, 1, 9), (2, 1, 16), (3, 1, 16)] (by decide)
      (by simp) hd1 (by simpa using hd4) hxa_eq hya_eq hvp_pos hu_dvd (by simpa [Nat.div_one] using hxb_eq) heq_rhs
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (contra hx₁ hy₁ hlt heq₁ heq₂)
  · have hpow : 2 ^ y₁ = 2 ^ y₂ := by omega
    exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow⟩
  · exact False.elim (contra hx₂ hy₂ hgt heq₂ heq₁)

/-- **Residual Stratum 5 (Odd Shared, No Cofactor `r`):**
`12^x - 3^y = c` has at most one positive solution for ALL `c ≥ 1`. -/
theorem residual_unique_12_3 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 12 ^ x₁ = 3 ^ y₁ + c) (heq₂ : 12 ^ x₂ = 3 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have contra : ∀ {xa ya xb yb : ℕ}, 1 ≤ xa → 1 ≤ ya → xa < xb →
      12 ^ xa = 3 ^ ya + c → 12 ^ xb = 3 ^ yb + c → False := fun {xa ya xb yb} hxa hya hlt ha1 ha2 => by
    have hp3 : Nat.Prime 3 := by norm_num
    have hs2 : Nat.Prime 2 := Nat.prime_two
    have hCp : ∀ d : ℕ, 1 ≤ d → 3 ∣ 4 ^ d - 1 ^ d →
        padicValNat 3 (4 ^ d - 1 ^ d) ≤ 1 + padicValNat 3 d := fun d hd hd_dvd => by
      have h1 := padicValNat_odd_prime_pow_sub_pow_le hp3 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hp3.not_dvd_one (by norm_num) (by norm_num) (fun _ _ _ => one_dvd _) hd hd_dvd
      have hv1 : padicValNat 3 (4 ^ 1 - 1 ^ 1) = 1 := by
        rw [show 4 ^ 1 - 1 ^ 1 = 3 by norm_num, padicValNat_prime_self hp3]
      omega
    have hCs : ∀ t : ℕ, 1 ≤ t → 2 ∣ 3 ^ t - 1 →
        padicValNat 2 (3 ^ t - 1) ≤ 3 + padicValNat 2 t := fun t ht _ => by
      have h1 := padicValNat_two_pow_sub_one_le (by norm_num : 3 ≤ 3) (by norm_num) ht
      have hv1 : padicValNat 2 (3 ^ 2 - 1) = 3 := by
        have : Fact (Nat.Prime 2) := ⟨hs2⟩
        rw [show 3 ^ 2 - 1 = 2 ^ 3 by norm_num, padicValNat_pow_eq hs2 (by norm_num),
          padicValNat_prime_self hs2, mul_one]
      omega
    have hv3_12 : padicValNat 3 12 = 1 := by
      have : Fact (Nat.Prime 3) := ⟨hp3⟩
      rw [show (12 : ℕ) = 3 * 4 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
    have hv3_3 : padicValNat 3 3 = 1 := padicValNat_prime_self hp3
    have hv2_12 : padicValNat 2 12 = 2 := by
      have : Fact (Nat.Prime 2) := ⟨hs2⟩
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_pow_eq hs2 (by norm_num), padicValNat_prime_self hs2,
        padicValNat_eq_zero_of_not_dvd hs2 (by norm_num) (by norm_num)]
    obtain ⟨d, hd1, hd5, hxa_eq, hya_eq, hvp_pos, hu_dvd, hxb_eq, heq_rhs⟩ :=
      bennett_pillai_cone_universal_d_bound (M := 4) (C_p := 1) (C_s := 3) (D := 5)
        (by norm_num) (by norm_num) hc hp3 (by norm_num) (by norm_num)
        (by rw [hv3_12, hv3_3]; norm_num) hs2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (by rw [hv3_12, hv3_3] at *; simpa using hCp)
        hCs (by norm_num)
        (by rw [hv3_12, hv3_3, hv2_12]; norm_num)
        (by rw [hv3_12, hv3_3, hv2_12]; norm_num)
        hxa hya hlt ha1 ha2
    rw [hv3_12, hv3_3] at *
    simp only [Nat.gcd_self, Nat.div_self (by norm_num : 0 < 1), pow_one] at *
    exact checkConeList_no2_false (by norm_num) hp3 (by norm_num)
      [(1, 1, 4), (2, 1, 6), (3, 1, 11), (4, 1, 11)] (by decide)
      (by simp) hd1 (by simpa using hd5) hxa_eq hya_eq hvp_pos hu_dvd (by simpa [Nat.div_one] using hxb_eq) heq_rhs
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (contra hx₁ hy₁ hlt heq₁ heq₂)
  · have hpow : 3 ^ y₁ = 3 ^ y₂ := by omega
    exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3) hpow⟩
  · exact False.elim (contra hx₂ hy₂ hgt heq₂ heq₁)

/-- **Residual Stratum 6 (Odd Shared + Cofactor `r`):**
`65^x - 40^y = c` has at most one positive solution for ALL `c ≥ 1`. -/
theorem residual_unique_65_40 {c x₁ y₁ x₂ y₂ : ℕ} (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₁ : 65 ^ x₁ = 40 ^ y₁ + c) (heq₂ : 65 ^ x₂ = 40 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have contra : ∀ {xa ya xb yb : ℕ}, 1 ≤ xa → 1 ≤ ya → xa < xb →
      65 ^ xa = 40 ^ ya + c → 65 ^ xb = 40 ^ yb + c → False := fun {xa ya xb yb} hxa hya hlt ha1 ha2 => by
    have hp5 : Nat.Prime 5 := by norm_num
    have hs13 : Nat.Prime 13 := by norm_num
    have hCp : ∀ d : ℕ, 1 ≤ d → 5 ∣ 13 ^ d - 8 ^ d →
        padicValNat 5 (13 ^ d - 8 ^ d) ≤ 1 + padicValNat 5 d := fun d hd hd_dvd => by
      have h1 := padicValNat_odd_prime_pow_sub_pow_le hp5 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ _ => one_dvd _) hd hd_dvd
      have hv1 : padicValNat 5 (13 ^ 1 - 8 ^ 1) = 1 := by
        rw [show 13 ^ 1 - 8 ^ 1 = 5 by norm_num, padicValNat_prime_self hp5]
      omega
    have hCs : ∀ t : ℕ, 1 ≤ t → 13 ∣ 40 ^ t - 1 →
        padicValNat 13 (40 ^ t - 1) ≤ 1 + padicValNat 13 t := fun t ht ht_dvd => by
      have h1 := padicValNat_odd_prime_pow_sub_one_le hs13 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fun _ _ _ => one_dvd _) ht ht_dvd
      have hv1 : padicValNat 13 (40 ^ 1 - 1) = 1 := by
        have : Fact (Nat.Prime 13) := ⟨hs13⟩
        rw [show 40 ^ 1 - 1 = 13 * 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat_prime_self hs13, padicValNat_eq_zero_of_not_dvd hs13 (by norm_num) (by norm_num)]
      omega
    have hv5_65 : padicValNat 5 65 = 1 := by
      have : Fact (Nat.Prime 5) := ⟨hp5⟩
      rw [show (65 : ℕ) = 5 * 13 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hp5, padicValNat_eq_zero_of_not_dvd hp5 (by norm_num) (by norm_num)]
    have hv5_40 : padicValNat 5 40 = 1 := by
      have : Fact (Nat.Prime 5) := ⟨hp5⟩
      rw [show (40 : ℕ) = 5 * 8 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hp5, padicValNat_eq_zero_of_not_dvd hp5 (by norm_num) (by norm_num)]
    have hv13_65 : padicValNat 13 65 = 1 := by
      have : Fact (Nat.Prime 13) := ⟨hs13⟩
      rw [show (65 : ℕ) = 13 * 5 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat_prime_self hs13, padicValNat_eq_zero_of_not_dvd hs13 (by norm_num) (by norm_num)]
    obtain ⟨d, hd1, hd3, hxa_eq, hya_eq, hvp_pos, hu_dvd, hxb_eq, heq_rhs⟩ :=
      bennett_pillai_cone_universal_d_bound (M := 7) (C_p := 1) (C_s := 1) (D := 3)
        (by norm_num) (by norm_num) hc hp5 (by norm_num) (by norm_num)
        (by rw [hv5_65, hv5_40]; norm_num) hs13 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (by rw [hv5_65, hv5_40] at *; simpa using hCp)
        hCs (by norm_num)
        (by rw [hv5_65, hv5_40, hv13_65]; norm_num)
        (by rw [hv5_65, hv5_40, hv13_65]; norm_num)
        hxa hya hlt ha1 ha2
    rw [hv5_65, hv5_40] at *
    simp only [Nat.gcd_self, Nat.div_self (by norm_num : 0 < 1), pow_one] at *
    rw [show 65 / 5 = 13 by norm_num, show 40 / 5 = 8 by norm_num] at *
    exact checkConeList_no2_false (by norm_num) hp5 (by norm_num) [(1, 1, 2), (2, 1, 3)] (by decide)
      (by simp) hd1 (by simpa using hd3) hxa_eq hya_eq hvp_pos hu_dvd (by simpa [Nat.div_one] using hxb_eq) heq_rhs
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (contra hx₁ hy₁ hlt heq₁ heq₂)
  · have hpow : 40 ^ y₁ = 40 ^ y₂ := by omega
    exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 40) hpow⟩
  · exact False.elim (contra hx₂ hy₂ hgt heq₂ heq₁)

end BennettPillaiConeComplete
