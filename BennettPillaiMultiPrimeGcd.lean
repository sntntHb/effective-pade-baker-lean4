import Mathlib.Tactic

/-!
# Multi-Prime Asymmetric-Valuation & Reverse-Slope Reduction for Non-Coprime Bennett–Pillai Equations

Let $a, b > 1$ with $\gcd(a, b) > 1$ and $r_1, r_2 \ge 1$. Consider the generalized Pillai equation
$$r_1 a^x - r_2 b^y = c \qquad (x, y \ge 1,\; c \ge 1 \text{ or } c \in \mathbb{Z} \setminus \{0\}).$$

Using the elementary $p$-adic ultrametric triangle inequality, we prove **unconditionally** (`0 sorry`,
`0 warnings`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) the exact
$p$-adic valuation-geometry reduction for the entire non-coprime regime:

1. **Single-Prime Resonance-Ray & Valuation Lock (`weighted_pillai_single_prime_ray_lock`):**
   If two solutions $(x_1, y_1)$ and $(x_2, y_2)$ with $x_1 < x_2$ exist for the same $(a, b, r_1, r_2, c)$,
   then for **every** prime $p \mid \gcd(a, b)$,
   $$v_p(r_1) + v_p(a) x_1 = v_p(r_2) + v_p(b) y_1 < v_p(c).$$

2. **Theorem 1 — Multi-Prime Linearly Independent Valuations (`bennett_pillai_weighted_multi_prime_unique`,
   `bennett_pillai_multi_prime_asymmetric_unique`, `_int`):**
   Whenever there exist two distinct primes $p, q \mid \gcd(a, b)$ whose valuation vectors are
   linearly independent ($v_p(a) v_q(b) \neq v_p(b) v_q(a)$), **no resonance ray can exist
   simultaneously for $p$ and $q$**. Consequently, without Padé approximation and without any upper
   bound on $|c|$, $a^x - b^y = c$ has **at most one** positive integer solution $(x, y)$ for **every**
   nonzero $c \in \mathbb{Z} \setminus \{0\}$ (both signs $c > 0$ and $c < 0$).

3. **Theorem 2 — Single-Prime Reverse-Slope Uniqueness (`bennett_pillai_single_prime_reverse_slope_unique`,
   `bennett_pillai_equal_slope_both_signs_unique_int`):**
   Even when $\gcd(a, b)$ has only one prime $p$, if $a^{v_p(b)} \le b^{v_p(a)}$, then $a^x - b^y = c$
   has **at most one** positive integer solution for **every** $c \ge 1$ (and for every $c \in \mathbb{Z}\setminus\{0\}$
   when $a^{v_p(b)} = b^{v_p(a)}$).

4. **Theorem 3 — Explicit Two-Prime Cofactor Infinite Family (`bennett_pillai_explicit_two_prime_family_int`) &
   Exact Non-Coprime Reduction Cone (`bennett_pillai_noncoprime_reduction_cone`):**
   Specializes to arbitrary cofactors $A, B \ge 1$ coprime to $p, q$, and proves that all remaining
   non-coprime multi-solution pairs must lie in the proportional positive-slope cone
   ($v_p(a) v_q(b) = v_p(b) v_q(a)$ and $b^{v_p(a)} < a^{v_p(b)}$ for all $p, q \mid \gcd(a,b)$).

*Scope note:* These theorems establish unconditional uniqueness on broad infinite non-coprime families
reaching arbitrarily beyond bounded sweeps ($a, b \le 3600$), while Pillai's conjecture and general
Bennett Conjecture 1.2 (including proportional positive-slope bases) remain open in full generality.
-/

namespace BennettPillaiMultiPrimeGcd

/-! ## Elementary `p`-adic Ultrametric Helpers -/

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
  have hm_def : m = min (padicValNat p X) (padicValNat p Y) := rfl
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

/-! ## Core Theorem: Single-Prime Resonance-Ray and Valuation Lock -/

/-- **Single-Prime Resonance-Ray Lock:**
For any `a, b > 1`, weights `r₁, r₂ ≥ 1`, `c ≥ 1`, and any prime `p` dividing both `a` and `b`,
two solutions `(x₁, y₁)` and `(x₂, y₂)` with `x₁ < x₂` to `r₁ * a^x = r₂ * b^y + c` force
`y₁ < y₂`, exact valuation balance `v_p(r₁) + v_p(a) * x₁ = v_p(r₂) + v_p(b) * y₁`, and
`v_p(r₁) + v_p(a) * x₁ < v_p(c)`. -/
theorem weighted_pillai_single_prime_ray_lock {a b r₁ r₂ c x₁ y₁ x₂ y₂ p : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hc : 1 ≤ c)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hx_lt : x₁ < x₂)
    (heq₁ : r₁ * a ^ x₁ = r₂ * b ^ y₁ + c)
    (heq₂ : r₁ * a ^ x₂ = r₂ * b ^ y₂ + c) :
    y₁ < y₂ ∧
      padicValNat p r₁ + padicValNat p a * x₁ = padicValNat p r₂ + padicValNat p b * y₁ ∧
      padicValNat p r₁ + padicValNat p a * x₁ < padicValNat p c := by
  have : Fact p.Prime := ⟨hp⟩
  have hax_lt : a ^ x₁ < a ^ x₂ := Nat.pow_lt_pow_right ha hx_lt
  have hX_lt : r₁ * a ^ x₁ < r₁ * a ^ x₂ := Nat.mul_lt_mul_of_pos_left hax_lt hr₁
  have hY_lt : r₂ * b ^ y₁ < r₂ * b ^ y₂ := by omega
  have hby_lt : b ^ y₁ < b ^ y₂ := (Nat.mul_lt_mul_left hr₂).mp hY_lt
  have hy_lt : y₁ < y₂ := (Nat.pow_lt_pow_iff_right hb).mp hby_lt
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hX₁_pos : 0 < r₁ * a ^ x₁ := Nat.mul_pos hr₁ (pow_pos ha_pos x₁)
  have hY₁_pos : 0 < r₂ * b ^ y₁ := Nat.mul_pos hr₂ (pow_pos hb_pos y₁)
  have hX₂_pos : 0 < r₁ * a ^ x₂ := Nat.mul_pos hr₁ (pow_pos ha_pos x₂)
  have hY₂_pos : 0 < r₂ * b ^ y₂ := Nat.mul_pos hr₂ (pow_pos hb_pos y₂)
  have hv_a : 1 ≤ padicValNat p a := padicValNat_pos_of_dvd hp ha_pos hpa
  have hv_b : 1 ≤ padicValNat p b := padicValNat_pos_of_dvd hp hb_pos hpb
  have hv_X₁ : padicValNat p (r₁ * a ^ x₁) = padicValNat p r₁ + padicValNat p a * x₁ := by
    rw [padicValNat.mul (by omega) (pow_pos ha_pos x₁).ne', padicValNat_pow_eq hp ha_pos.ne', mul_comm x₁]
  have hv_X₂ : padicValNat p (r₁ * a ^ x₂) = padicValNat p r₁ + padicValNat p a * x₂ := by
    rw [padicValNat.mul (by omega) (pow_pos ha_pos x₂).ne', padicValNat_pow_eq hp ha_pos.ne', mul_comm x₂]
  have hv_Y₁ : padicValNat p (r₂ * b ^ y₁) = padicValNat p r₂ + padicValNat p b * y₁ := by
    rw [padicValNat.mul (by omega) (pow_pos hb_pos y₁).ne', padicValNat_pow_eq hp hb_pos.ne', mul_comm y₁]
  have hv_Y₂ : padicValNat p (r₂ * b ^ y₂) = padicValNat p r₂ + padicValNat p b * y₂ := by
    rw [padicValNat.mul (by omega) (pow_pos hb_pos y₂).ne', padicValNat_pow_eq hp hb_pos.ne', mul_comm y₂]
  have hX_inc : padicValNat p (r₁ * a ^ x₁) < padicValNat p (r₁ * a ^ x₂) := by
    rw [hv_X₁, hv_X₂]
    have hmul : padicValNat p a * x₁ < padicValNat p a * x₂ := Nat.mul_lt_mul_of_pos_left hx_lt hv_a
    omega
  have hY_inc : padicValNat p (r₂ * b ^ y₁) < padicValNat p (r₂ * b ^ y₂) := by
    rw [hv_Y₁, hv_Y₂]
    have hmul : padicValNat p b * y₁ < padicValNat p b * y₂ := Nat.mul_lt_mul_of_pos_left hy_lt hv_b
    omega
  have hmin₂ := min_padicValNat_le_of_eq_add hp hX₂_pos hY₂_pos hc heq₂
  have hmin₁_lt : min (padicValNat p (r₁ * a ^ x₁)) (padicValNat p (r₂ * b ^ y₁)) < padicValNat p c := by
    omega
  have hv_eq : padicValNat p (r₁ * a ^ x₁) = padicValNat p (r₂ * b ^ y₁) := by
    by_contra hne
    have hvc := padicValNat_eq_min_of_ne hp hX₁_pos hY₁_pos hc heq₁ hne
    omega
  refine ⟨hy_lt, ?_, ?_⟩
  · rw [← hv_X₁, ← hv_Y₁]; exact hv_eq
  · rw [← hv_X₁]; omega

/-! ## Theorem 1: Multi-Prime Linearly Independent Valuations -/

/-- **Weighted Multi-Prime Uniqueness:**
If two primes `p, q` divide both `a` and `b`, `v_p(r₁) = v_p(r₂)`, `v_q(r₁) = v_q(r₂)`, and the
valuation determinant `v_p(a) * v_q(b) ≠ v_p(b) * v_q(a)`, then `r₁ * a^x = r₂ * b^y + c` has at
most one positive solution `(x, y)` for any `c ≥ 1`. -/
theorem bennett_pillai_weighted_multi_prime_unique {a b r₁ r₂ c x₁ y₁ x₂ y₂ p q : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hc : 1 ≤ c)
    (hp : p.Prime) (hq : q.Prime)
    (hpa : p ∣ a) (hpb : p ∣ b) (hqa : q ∣ a) (hqb : q ∣ b)
    (hvp_r : padicValNat p r₁ = padicValNat p r₂)
    (hvq_r : padicValNat q r₁ = padicValNat q r₂)
    (hdet : padicValNat p a * padicValNat q b ≠ padicValNat p b * padicValNat q a)
    (hx₁ : 1 ≤ x₁) (_hy₁ : 1 ≤ y₁) (heq₁ : r₁ * a ^ x₁ = r₂ * b ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (_hy₂ : 1 ≤ y₂) (heq₂ : r₁ * a ^ x₂ = r₂ * b ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exfalso
    have hp_lock := (weighted_pillai_single_prime_ray_lock ha hb hr₁ hr₂ hc hp hpa hpb hlt heq₁ heq₂).2.1
    have hq_lock := (weighted_pillai_single_prime_ray_lock ha hb hr₁ hr₂ hc hq hqa hqb hlt heq₁ heq₂).2.1
    have hp_bal : padicValNat p a * x₁ = padicValNat p b * y₁ := by omega
    have hq_bal : padicValNat q a * x₁ = padicValNat q b * y₁ := by omega
    have hmul : (padicValNat p a * padicValNat q b) * x₁ = (padicValNat p b * padicValNat q a) * x₁ := by
      calc
        (padicValNat p a * padicValNat q b) * x₁
            = (padicValNat p a * x₁) * padicValNat q b := by ring
        _ = (padicValNat p b * y₁) * padicValNat q b := by rw [hp_bal]
        _ = padicValNat p b * (padicValNat q b * y₁) := by ring
        _ = padicValNat p b * (padicValNat q a * x₁) := by rw [← hq_bal]
        _ = (padicValNat p b * padicValNat q a) * x₁ := by ring
    exact hdet (Nat.eq_of_mul_eq_mul_right hx₁ hmul)
  · have hpow : r₂ * b ^ y₁ = r₂ * b ^ y₂ := by omega
    have hbpow : b ^ y₁ = b ^ y₂ := Nat.eq_of_mul_eq_mul_left hr₂ hpow
    exact ⟨rfl, (Nat.pow_right_injective hb) hbpow⟩
  · exfalso
    have hp_lock := (weighted_pillai_single_prime_ray_lock ha hb hr₁ hr₂ hc hp hpa hpb hgt heq₂ heq₁).2.1
    have hq_lock := (weighted_pillai_single_prime_ray_lock ha hb hr₁ hr₂ hc hq hqa hqb hgt heq₂ heq₁).2.1
    have hp_bal : padicValNat p a * x₂ = padicValNat p b * y₂ := by omega
    have hq_bal : padicValNat q a * x₂ = padicValNat q b * y₂ := by omega
    have hmul : (padicValNat p a * padicValNat q b) * x₂ = (padicValNat p b * padicValNat q a) * x₂ := by
      calc
        (padicValNat p a * padicValNat q b) * x₂
            = (padicValNat p a * x₂) * padicValNat q b := by ring
        _ = (padicValNat p b * y₂) * padicValNat q b := by rw [hp_bal]
        _ = padicValNat p b * (padicValNat q b * y₂) := by ring
        _ = padicValNat p b * (padicValNat q a * x₂) := by rw [← hq_bal]
        _ = (padicValNat p b * padicValNat q a) * x₂ := by ring
    exact hdet (Nat.eq_of_mul_eq_mul_right hx₂ hmul)

/-- **Unweighted Multi-Prime Uniqueness (`ℕ`):**
For any `a, b > 1` with primes `p, q ∣ gcd(a, b)` such that `v_p(a) * v_q(b) ≠ v_p(b) * v_q(a)`,
and every unbounded `c ≥ 1`, `a^x = b^y + c` has at most one positive solution `(x, y)`. -/
theorem bennett_pillai_multi_prime_asymmetric_unique {a b c x₁ y₁ x₂ y₂ p q : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hq : q.Prime)
    (hpg : p ∣ Nat.gcd a b) (hqg : q ∣ Nat.gcd a b)
    (hdet : padicValNat p a * padicValNat q b ≠ padicValNat p b * padicValNat q a)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : a ^ x₁ = b ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : a ^ x₂ = b ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  exact bennett_pillai_weighted_multi_prime_unique (r₁ := 1) (r₂ := 1)
    ha hb le_rfl le_rfl hc hp hq
    (dvd_trans hpg (Nat.gcd_dvd_left a b))
    (dvd_trans hpg (Nat.gcd_dvd_right a b))
    (dvd_trans hqg (Nat.gcd_dvd_left a b))
    (dvd_trans hqg (Nat.gcd_dvd_right a b))
    rfl rfl hdet hx₁ hy₁ (by simpa using heq₁) hx₂ hy₂ (by simpa using heq₂)

/-- **Unweighted Multi-Prime Uniqueness (`ℤ`, Both Signs `c ≠ 0`):**
For any `a, b > 1` with `p, q ∣ gcd(a, b)` satisfying `v_p(a) * v_q(b) ≠ v_p(b) * v_q(a)`, and
**every** nonzero integer `c : ℤ`, `(a : ℤ)^x - (b : ℤ)^y = c` has at most one positive solution `(x, y)`. -/
theorem bennett_pillai_multi_prime_asymmetric_unique_int {a b x₁ y₁ x₂ y₂ p q : ℕ} {c : ℤ}
    (ha : 1 < a) (hb : 1 < b) (hc : c ≠ 0)
    (hp : p.Prime) (hq : q.Prime)
    (hpg : p ∣ Nat.gcd a b) (hqg : q ∣ Nat.gcd a b)
    (hdet : padicValNat p a * padicValNat q b ≠ padicValNat p b * padicValNat q a)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (a : ℤ) ^ x₁ - (b : ℤ) ^ y₁ = c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (a : ℤ) ^ x₂ - (b : ℤ) ^ y₂ = c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rcases Int.lt_trichotomy c 0 with hneg | hzero | hpos
  · lift (-c) to ℕ using (by omega) with cnat hc_eq
    have hcnat : 1 ≤ cnat := by omega
    have hnat₁ : b ^ y₁ = a ^ x₁ + cnat := by
      have hz : ((b ^ y₁ : ℕ) : ℤ) = ((a ^ x₁ + cnat : ℕ) : ℤ) := by
        push_cast; linarith only [heq₁, hc_eq]
      exact_mod_cast hz
    have hnat₂ : b ^ y₂ = a ^ x₂ + cnat := by
      have hz : ((b ^ y₂ : ℕ) : ℤ) = ((a ^ x₂ + cnat : ℕ) : ℤ) := by
        push_cast; linarith only [heq₂, hc_eq]
      exact_mod_cast hz
    have hdet_swap : padicValNat p b * padicValNat q a ≠ padicValNat p a * padicValNat q b := by
      intro h; exact hdet h.symm
    have hgcd_symm : Nat.gcd b a = Nat.gcd a b := Nat.gcd_comm b a
    have hres := bennett_pillai_multi_prime_asymmetric_unique hb ha hcnat hp hq
      (hgcd_symm ▸ hpg) (hgcd_symm ▸ hqg) hdet_swap hy₁ hx₁ hnat₁ hy₂ hx₂ hnat₂
    exact ⟨hres.2, hres.1⟩
  · exact absurd hzero hc
  · lift c to ℕ using hpos.le with cnat hc_eq
    have hcnat : 1 ≤ cnat := by omega
    have hnat₁ : a ^ x₁ = b ^ y₁ + cnat := by
      have hz : ((a ^ x₁ : ℕ) : ℤ) = ((b ^ y₁ + cnat : ℕ) : ℤ) := by
        push_cast; linarith only [heq₁, hc_eq]
      exact_mod_cast hz
    have hnat₂ : a ^ x₂ = b ^ y₂ + cnat := by
      have hz : ((a ^ x₂ : ℕ) : ℤ) = ((b ^ y₂ + cnat : ℕ) : ℤ) := by
        push_cast; linarith only [heq₂, hc_eq]
      exact_mod_cast hz
    exact bennett_pillai_multi_prime_asymmetric_unique ha hb hcnat hp hq
      hpg hqg hdet hx₁ hy₁ hnat₁ hx₂ hy₂ hnat₂

/-! ## Theorem 2: Single-Prime Reverse-Slope Uniqueness -/

/-- **Single-Prime Reverse-Slope Uniqueness:**
For any `a, b > 1` with a prime `p ∣ gcd(a, b)` such that `a ^ (v_p(b)) ≤ b ^ (v_p(a))`,
`a^x = b^y + c` has at most one positive solution `(x, y)` for every unbounded `c ≥ 1`. -/
theorem bennett_pillai_single_prime_reverse_slope_unique {a b c x₁ y₁ x₂ y₂ p : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hp : p.Prime) (hpg : p ∣ Nat.gcd a b)
    (hslope : a ^ padicValNat p b ≤ b ^ padicValNat p a)
    (_hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : a ^ x₁ = b ^ y₁ + c)
    (_hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : a ^ x₂ = b ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_right a b)
  have hv_a : 1 ≤ padicValNat p a := padicValNat_pos_of_dvd hp (by omega) hpa
  have reverse_contra :
      ∀ {x y : ℕ}, 1 ≤ y → a ^ x = b ^ y + c →
        padicValNat p a * x = padicValNat p b * y → False := fun {x y} hy heq hray => by
    have hgt_nat : b ^ y < a ^ x := by omega
    have hpow_gt : (b ^ y) ^ padicValNat p a < (a ^ x) ^ padicValNat p a :=
      Nat.pow_lt_pow_left hgt_nat (by omega)
    have hlhs : (a ^ padicValNat p b) ^ y = (a ^ x) ^ padicValNat p a := by
      rw [← pow_mul, ← pow_mul, ← hray, mul_comm x (padicValNat p a)]
    have hrhs : (b ^ padicValNat p a) ^ y = (b ^ y) ^ padicValNat p a := by
      rw [← pow_mul, ← pow_mul, mul_comm y (padicValNat p a)]
    have hpow_le : (a ^ padicValNat p b) ^ y ≤ (b ^ padicValNat p a) ^ y :=
      Nat.pow_le_pow_left hslope y
    omega
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exfalso
    have hray := (weighted_pillai_single_prime_ray_lock (r₁ := 1) (r₂ := 1)
      ha hb le_rfl le_rfl hc hp hpa hpb hlt (by simpa using heq₁) (by simpa using heq₂)).2.1
    exact reverse_contra hy₁ heq₁ (by omega)
  · have hbpow : b ^ y₁ = b ^ y₂ := by omega
    exact ⟨rfl, (Nat.pow_right_injective hb) hbpow⟩
  · exfalso
    have hray := (weighted_pillai_single_prime_ray_lock (r₁ := 1) (r₂ := 1)
      ha hb le_rfl le_rfl hc hp hpa hpb hgt (by simpa using heq₂) (by simpa using heq₁)).2.1
    exact reverse_contra hy₂ heq₂ (by omega)

/-- **Equal-Slope Two-Sided Uniqueness (`ℤ`, Both Signs `c ≠ 0`):**
When `a ^ (v_p(b)) = b ^ (v_p(a))` for some prime `p ∣ gcd(a, b)`, `(a : ℤ)^x - (b : ℤ)^y = c`
has at most one positive solution `(x, y)` for every nonzero `c : ℤ`. -/
theorem bennett_pillai_equal_slope_both_signs_unique_int {a b x₁ y₁ x₂ y₂ p : ℕ} {c : ℤ}
    (ha : 1 < a) (hb : 1 < b) (hc : c ≠ 0)
    (hp : p.Prime) (hpg : p ∣ Nat.gcd a b)
    (hslope : a ^ padicValNat p b = b ^ padicValNat p a)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (a : ℤ) ^ x₁ - (b : ℤ) ^ y₁ = c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (a : ℤ) ^ x₂ - (b : ℤ) ^ y₂ = c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rcases Int.lt_trichotomy c 0 with hneg | hzero | hpos
  · lift (-c) to ℕ using (by omega) with cnat hc_eq
    have hcnat : 1 ≤ cnat := by omega
    have hnat₁ : b ^ y₁ = a ^ x₁ + cnat := by
      have hz : ((b ^ y₁ : ℕ) : ℤ) = ((a ^ x₁ + cnat : ℕ) : ℤ) := by
        push_cast; linarith only [heq₁, hc_eq]
      exact_mod_cast hz
    have hnat₂ : b ^ y₂ = a ^ x₂ + cnat := by
      have hz : ((b ^ y₂ : ℕ) : ℤ) = ((a ^ x₂ + cnat : ℕ) : ℤ) := by
        push_cast; linarith only [heq₂, hc_eq]
      exact_mod_cast hz
    have hres := bennett_pillai_single_prime_reverse_slope_unique hb ha hcnat hp
      (Nat.gcd_comm b a ▸ hpg) hslope.symm.le hy₁ hx₁ hnat₁ hy₂ hx₂ hnat₂
    exact ⟨hres.2, hres.1⟩
  · exact absurd hzero hc
  · lift c to ℕ using hpos.le with cnat hc_eq
    have hcnat : 1 ≤ cnat := by omega
    have hnat₁ : a ^ x₁ = b ^ y₁ + cnat := by
      have hz : ((a ^ x₁ : ℕ) : ℤ) = ((b ^ y₁ + cnat : ℕ) : ℤ) := by
        push_cast; linarith only [heq₁, hc_eq]
      exact_mod_cast hz
    have hnat₂ : a ^ x₂ = b ^ y₂ + cnat := by
      have hz : ((a ^ x₂ : ℕ) : ℤ) = ((b ^ y₂ + cnat : ℕ) : ℤ) := by
        push_cast; linarith only [heq₂, hc_eq]
      exact_mod_cast hz
    exact bennett_pillai_single_prime_reverse_slope_unique ha hb hcnat hp
      hpg hslope.le hx₁ hy₁ hnat₁ hx₂ hy₂ hnat₂

/-! ## Theorem 3: Explicit Two-Prime Infinite Family & Non-Coprime Reduction Cone -/

/-- **Explicit Multi-Parameter Two-Prime Asymmetric Family (`ℤ`, Unbounded `c ≠ 0`):**
For any distinct primes `p ≠ q`, any `u_p, w_p, u_q, w_q ≥ 1` with `u_p * w_q ≠ w_p * u_q`,
any positive cofactors `A, B ≥ 1` not divisible by `p` or `q`, and any nonzero `c : ℤ`,
`(p^u_p * q^u_q * A)^x - (p^w_p * q^w_q * B)^y = c` has at most one positive solution `(x, y)`. -/
theorem bennett_pillai_explicit_two_prime_family_int
    {p q u_p w_p u_q w_q A B x₁ y₁ x₂ y₂ : ℕ} {c : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hup : 1 ≤ u_p) (hwp : 1 ≤ w_p) (huq : 1 ≤ u_q) (hwq : 1 ≤ w_q)
    (hdet : u_p * w_q ≠ w_p * u_q)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hpA : ¬ p ∣ A) (hpB : ¬ p ∣ B) (hqA : ¬ q ∣ A) (hqB : ¬ q ∣ B)
    (hc : c ≠ 0)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁)
    (heq₁ : ((p ^ u_p * q ^ u_q * A : ℕ) : ℤ) ^ x₁ - ((p ^ w_p * q ^ w_q * B : ℕ) : ℤ) ^ y₁ = c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₂ : ((p ^ u_p * q ^ u_q * A : ℕ) : ℤ) ^ x₂ - ((p ^ w_p * q ^ w_q * B : ℕ) : ℤ) ^ y₂ = c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hpi : Fact p.Prime := ⟨hp⟩
  have hqi : Fact q.Prime := ⟨hq⟩
  set a : ℕ := p ^ u_p * q ^ u_q * A
  set b : ℕ := p ^ w_p * q ^ w_q * B
  have hp_ndvd_q : ¬ p ∣ q := fun h => hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
  have hq_ndvd_p : ¬ q ∣ p := fun h => hpq ((hp.dvd_iff_eq hq.ne_one).mp h)
  have val_extract : ∀ r s u v C : ℕ, r.Prime → s.Prime → ¬ r ∣ s → 1 ≤ C → ¬ r ∣ C →
      padicValNat r (r ^ u * s ^ v * C) = u := fun r s u v C hr hs hrs hC hrC => by
    have : Fact r.Prime := ⟨hr⟩
    have hndvd_s : ¬ r ∣ s ^ v := fun h => hrs (hr.dvd_of_dvd_pow h)
    have hndvd_tail : ¬ r ∣ s ^ v * C := fun h => (hr.dvd_mul.mp h).elim hndvd_s hrC
    have htail_pos : 0 < s ^ v * C := Nat.mul_pos (pow_pos hs.pos v) hC
    rw [mul_assoc, padicValNat.mul (pow_pos hr.pos u).ne' htail_pos.ne',
      padicValNat_pow_eq hr hr.ne_zero, padicValNat_prime_self hr,
      padicValNat_eq_zero_of_not_dvd hr htail_pos hndvd_tail]
    ring
  have hva_p : padicValNat p a = u_p := val_extract p q u_p u_q A hp hq hp_ndvd_q hA hpA
  have hvb_p : padicValNat p b = w_p := val_extract p q w_p w_q B hp hq hp_ndvd_q hB hpB
  have hva_q : padicValNat q a = u_q := by
    have hswap : a = q ^ u_q * p ^ u_p * A := by dsimp [a]; ring
    rw [hswap]
    exact val_extract q p u_q u_p A hq hp hq_ndvd_p hA hqA
  have hvb_q : padicValNat q b = w_q := by
    have hswap : b = q ^ w_q * p ^ w_p * B := by dsimp [b]; ring
    rw [hswap]
    exact val_extract q p w_q w_p B hq hp hq_ndvd_p hB hqB
  have ha_gt1 : 1 < a := by
    have hp2 : 2 ≤ p ^ u_p := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hq2 : 2 ≤ q ^ u_q := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
    have hpq4 : 4 ≤ p ^ u_p * q ^ u_q := by nlinarith only [hp2, hq2]
    dsimp [a]; nlinarith only [hpq4, hA]
  have hb_gt1 : 1 < b := by
    have hp2 : 2 ≤ p ^ w_p := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hq2 : 2 ≤ q ^ w_q := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
    have hpq4 : 4 ≤ p ^ w_p * q ^ w_q := by nlinarith only [hp2, hq2]
    dsimp [b]; nlinarith only [hpq4, hB]
  have hpa : p ∣ a := by
    dsimp [a]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _
  have hpb : p ∣ b := by
    dsimp [b]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _
  have hqa : q ∣ a := by
    dsimp [a]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
  have hqb : q ∣ b := by
    dsimp [b]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _) _
  have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  have hqg : q ∣ Nat.gcd a b := Nat.dvd_gcd hqa hqb
  have hdet' : padicValNat p a * padicValNat q b ≠ padicValNat p b * padicValNat q a := by
    rw [hva_p, hvb_q, hvb_p, hva_q]; exact hdet
  exact bennett_pillai_multi_prime_asymmetric_unique_int ha_gt1 hb_gt1 hc hp hq
    hpg hqg hdet' hx₁ hy₁ heq₁ hx₂ hy₂ heq₂

/-- **Exact Non-Coprime Reduction Cone:**
Any non-coprime equation `a^x - b^y = c` (`a, b > 1`, `c ≥ 1`) admitting two distinct positive
solutions `(x₁, y₁)` and `(x₂, y₂)` with `x₁ < x₂` must satisfy for **every** pair of primes
`p, q ∣ gcd(a, b)`:
1. Proportional valuations `v_p(a) * v_q(b) = v_p(b) * v_q(a)`,
2. Strict positive slope `b ^ v_p(a) < a ^ v_p(b)`, and
3. Exact resonance ray + `c`-valuation lock `v_p(a) * x₁ = v_p(b) * y₁ < v_p(c)`. -/
theorem bennett_pillai_noncoprime_reduction_cone {a b c x₁ y₁ x₂ y₂ : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : a ^ x₁ = b ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : a ^ x₂ = b ^ y₂ + c)
    (hx_lt : x₁ < x₂) :
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ Nat.gcd a b → q ∣ Nat.gcd a b →
      padicValNat p a * padicValNat q b = padicValNat p b * padicValNat q a) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.gcd a b →
      b ^ padicValNat p a < a ^ padicValNat p b ∧
      padicValNat p a * x₁ = padicValNat p b * y₁ ∧
      padicValNat p a * x₁ < padicValNat p c) := by
  refine ⟨fun p q hp hq hpg hqg => ?_, fun p hp hpg => ?_⟩
  · by_contra hdet
    have hsame := bennett_pillai_multi_prime_asymmetric_unique ha hb hc hp hq hpg hqg hdet
      hx₁ hy₁ heq₁ hx₂ hy₂ heq₂
    omega
  · have hlock := weighted_pillai_single_prime_ray_lock (r₁ := 1) (r₂ := 1)
      ha hb le_rfl le_rfl hc hp (dvd_trans hpg (Nat.gcd_dvd_left a b))
      (dvd_trans hpg (Nat.gcd_dvd_right a b)) hx_lt (by simpa using heq₁) (by simpa using heq₂)
    have hgt : b ^ padicValNat p a < a ^ padicValNat p b := by
      by_contra hle
      have hsame := bennett_pillai_single_prime_reverse_slope_unique ha hb hc hp hpg (not_lt.mp hle)
        hx₁ hy₁ heq₁ hx₂ hy₂ heq₂
      omega
    refine ⟨hgt, ?_, ?_⟩
    · simpa using hlock.2.1
    · simpa using hlock.2.2

/-! ## Non-Vacuous Sanity Checks (Concrete Bases `> 3600`, Weighted & Two-Sided `ℤ`) -/

/-- Sanity Check 1 (Multi-Prime Asymmetric `ℤ`, `a = 3732 > 3600`, `b = 3798 > 3600`, `gcd = 6`):
For every nonzero `c : ℤ`, `3732^x - 3798^y = c` has at most one positive solution `(x, y)`. -/
theorem sanity_multi_prime_3732_3798_int (c : ℤ) (hc : c ≠ 0) (x₁ y₁ x₂ y₂ : ℕ)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (3732 : ℤ) ^ x₁ - (3798 : ℤ) ^ y₁ = c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (3732 : ℤ) ^ x₂ - (3798 : ℤ) ^ y₂ = c) :
    Nat.gcd 3732 3798 = 6 ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨by norm_num, ?_⟩
  have ha : ((2 ^ 2 * 3 ^ 1 * 311 : ℕ) : ℤ) = 3732 := by norm_num
  have hb : ((2 ^ 1 * 3 ^ 2 * 211 : ℕ) : ℤ) = 3798 := by norm_num
  exact bennett_pillai_explicit_two_prime_family_int
    (p := 2) (q := 3) (u_p := 2) (w_p := 1) (u_q := 1) (w_q := 2) (A := 311) (B := 211)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hc hx₁ hy₁ (by simpa [ha, hb] using heq₁) hx₂ hy₂ (by simpa [ha, hb] using heq₂)

/-- Sanity Check 2 (Single-Prime Reverse Slope, `a = 3, b = 6`, `gcd = 3`, unbounded `c ≥ 1`):
`3^x = 6^y + c` has at most one positive solution `(x, y)` for every `c ≥ 1`. -/
theorem sanity_single_prime_reverse_slope_3_6 (c x₁ y₁ x₂ y₂ : ℕ) (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : 3 ^ x₁ = 6 ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : 3 ^ x₂ = 6 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hv3 : padicValNat 3 3 = 1 := padicValNat_prime_self hp3
  have hv6 : padicValNat 3 6 = 1 := by
    have : Fact (3 : ℕ).Prime := ⟨hp3⟩
    rw [show (6 : ℕ) = 3 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hslope : 3 ^ padicValNat 3 6 ≤ 6 ^ padicValNat 3 3 := by rw [hv3, hv6]; norm_num
  exact bennett_pillai_single_prime_reverse_slope_unique (a := 3) (b := 6) (p := 3)
    (by norm_num) (by norm_num) hc hp3 (by norm_num) hslope hx₁ hy₁ heq₁ hx₂ hy₂ heq₂

/-- Sanity Check 3 (Weighted Multi-Prime `5 * 3732^x - 7 * 3798^y = c`, unbounded `c ≥ 1`):
Even with nontrivial weights `r₁ = 5, r₂ = 7` (`2, 3 ∤ 5, 7`), there is at most one positive solution. -/
theorem sanity_weighted_multi_prime_3732_3798 (c x₁ y₁ x₂ y₂ : ℕ) (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : 5 * 3732 ^ x₁ = 7 * 3798 ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : 5 * 3732 ^ x₂ = 7 * 3798 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hp2 : (2 : ℕ).Prime := by norm_num
  have hp3 : (3 : ℕ).Prime := by norm_num
  have hv2a : padicValNat 2 3732 = 2 := by
    have : Fact (2 : ℕ).Prime := ⟨hp2⟩
    rw [show (3732 : ℕ) = 2 ^ 2 * 933 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_pow_eq hp2 (by norm_num), padicValNat_prime_self hp2,
      padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
  have hv2b : padicValNat 2 3798 = 1 := by
    have : Fact (2 : ℕ).Prime := ⟨hp2⟩
    rw [show (3798 : ℕ) = 2 * 1899 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp2, padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
  have hv3a : padicValNat 3 3732 = 1 := by
    have : Fact (3 : ℕ).Prime := ⟨hp3⟩
    rw [show (3732 : ℕ) = 3 * 1244 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_prime_self hp3, padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hv3b : padicValNat 3 3798 = 2 := by
    have : Fact (3 : ℕ).Prime := ⟨hp3⟩
    rw [show (3798 : ℕ) = 3 ^ 2 * 422 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_pow_eq hp3 (by norm_num), padicValNat_prime_self hp3,
      padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hv2r : padicValNat 2 5 = padicValNat 2 7 := by
    rw [padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num),
      padicValNat_eq_zero_of_not_dvd hp2 (by norm_num) (by norm_num)]
  have hv3r : padicValNat 3 5 = padicValNat 3 7 := by
    rw [padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num),
      padicValNat_eq_zero_of_not_dvd hp3 (by norm_num) (by norm_num)]
  have hdet : padicValNat 2 3732 * padicValNat 3 3798 ≠ padicValNat 2 3798 * padicValNat 3 3732 := by
    rw [hv2a, hv2b, hv3a, hv3b]; norm_num
  exact bennett_pillai_weighted_multi_prime_unique (a := 3732) (b := 3798) (r₁ := 5) (r₂ := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hp2 hp3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hv2r hv3r hdet
    hx₁ hy₁ heq₁ hx₂ hy₂ heq₂

end BennettPillaiMultiPrimeGcd
