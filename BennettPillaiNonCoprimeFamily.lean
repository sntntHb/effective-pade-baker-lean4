import EffectivePadeBaker2Var

/-!
# Unconditional Resolution of Two Genuinely Open $\gcd(a, b) > 1$ Pillai Infinite Families

Using `EffectivePadeBaker2Var` together with elementary $p$-adic Lifting-the-Exponent (`v_3`) and
Archimedean exponential gap analysis, we prove unconditionally (`0 sorry`, standard 3 axioms only)
**two infinite 2/3-parameter families of Bennett's Pillai Conjecture** ($a^x - b^y = c$, at most one
positive integer solution $(x, y)$) with **$\gcd(a, b) > 1$** — the non-coprime regime not covered
by Scott–Styer (2016, $\gcd(a, b) = 1$) and extending to arbitrarily large bases beyond existing
bounded searches (e.g., $a, b \le 3600$):

1. **Part I — Unbounded-$c$ Non-Coprime Family (`bennett_pillai_noncoprime_pow3_unbounded_c`):**
   For **every** $v \ge 1$, **every** $m \ge 4$ with $m \equiv 1 \pmod{3}$, and **every** $c \ge 1$
   (with **zero upper bound on $c$**!), letting $a = 3^v (m + 1)$ and $b = 3^v m$
   ($\gcd(a, b) = 3^v \ge 3 > 1$), the Pillai equation
   $$a^x - b^y = c$$
   has **at most one** solution in positive integers $x, y \ge 1$.
   *(Sharpness witness: at $m = 1, v = 1$, i.e. $(a, b) = (6, 3)$, Bennett's classic exception
   $6^4 - 3^4 = 6^5 - 3^8 = 1215$ gives two solutions, verified in `sanity_bennett_exception_6_3_1215`.)*

2. **Part II — Arbitrary-$\gcd$ Non-Coprime Family via Padé (`bennett_pillai_noncoprime_arbitrary_gcd_exact`):**
   For **every** $k \ge 3$, $t \ge 7$, **arbitrary integer factor $s \ge 2$** ($\gcd(a, b) = s^k \ge 8 > 1$,
   composite or prime), and $1 \le c \le s^{2k}(t^{2k} + t^k)$, the equation
   $$(s^k (t^k + 1))^x - (s^k t^k)^y = c$$
   has positive integer solutions $x, y \ge 1$ iff $(c, x, y) = (s^k, 1, 1)$ or
   $(c, x, y) = (s^{2k}(2 t^k + 1), 2, 2)$, giving uniqueness for every $c$ in the range.
-/

namespace BennettPillaiNonCoprimeFamily

open EffectivePadeBaker2Var

/-! ## Part I: Lifting the Exponent at `p = 3` and Unbounded-`c` Family `gcd(a, b) = 3^v` -/

private lemma geom_sum_mod_three_of_mod_eq {A B q : ℕ}
    (hB_ndvd : ¬ 3 ∣ B) (hAB_mod : 3 ∣ A - B) (hBA : B ≤ A) (hq_ndvd : ¬ 3 ∣ q) :
    ¬ 3 ∣ ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hAB_congr : (A : ZMod 3) = (B : ZMod 3) := by
    rw [← sub_eq_zero]
    have hdvd : (3 : ℤ) ∣ (A : ℤ) - (B : ℤ) := by
      have : ((3 : ℕ) : ℤ) ∣ ((A - B : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hAB_mod
      rwa [Nat.cast_sub hBA] at this
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A : ℤ) - (B : ℤ)) 3).mpr hdvd
    push_cast at hz
    exact hz
  intro hdvd_sum
  have hz_sum : ((((∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i) : ℕ) : ℤ) : ZMod 3)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (Int.natCast_dvd_natCast.mpr hdvd_sum)
  push_cast at hz_sum
  have hsum_eq : (∑ i ∈ Finset.range q, (A : ZMod 3) ^ i * (B : ZMod 3) ^ (q - 1 - i)) =
      (q : ZMod 3) * (B : ZMod 3) ^ (q - 1) := by
    calc
      (∑ i ∈ Finset.range q, (A : ZMod 3) ^ i * (B : ZMod 3) ^ (q - 1 - i))
          = ∑ i ∈ Finset.range q, (B : ZMod 3) ^ i * (B : ZMod 3) ^ (q - 1 - i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hAB_congr]
      _ = ∑ i ∈ Finset.range q, (B : ZMod 3) ^ (q - 1) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hik : i ≤ q - 1 := by have := Finset.mem_range.mp hi; omega
            rw [← pow_add]
            congr 1
            omega
      _ = (q : ZMod 3) * (B : ZMod 3) ^ (q - 1) := by simp
  rw [hsum_eq] at hz_sum
  have hB0 : (B : ZMod 3) ≠ 0 := by
    intro h0
    have h0z : ((B : ℤ) : ZMod 3) = 0 := by simpa using h0
    exact hB_ndvd (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (B : ℤ) 3).mp h0z))
  have hq0 : (q : ZMod 3) ≠ 0 := by
    intro h0
    have h0z : ((q : ℤ) : ZMod 3) = 0 := by simpa using h0
    exact hq_ndvd (Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) 3).mp h0z))
  have hpow0 : (B : ZMod 3) ^ (q - 1) ≠ 0 := pow_ne_zero (q - 1) hB0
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

private lemma padicValNat_three_pow : ∀ k : ℕ, padicValNat 3 (3 ^ k) = k := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have h3self : padicValNat 3 3 = 1 := by
        have hge : 1 ≤ padicValNat 3 3 :=
          ((padicValNat_dvd_iff 1 3).mp (by simp)).resolve_left (by norm_num)
        have hlt : padicValNat 3 3 < 2 := by
          by_contra h2
          have : 3 ^ 2 ∣ 3 := (padicValNat_dvd_iff 2 3).mpr (Or.inr (not_lt.mp h2))
          norm_num at this
        omega
      rw [pow_succ', padicValNat.mul (by norm_num) (pow_pos (by norm_num) k).ne', h3self, ih]
      omega

private lemma padicValNat_three_cube_sub {A B : ℕ}
    (hB_pos : 0 < B) (hBA : B < A) (hA_ndvd : ¬ 3 ∣ A) (hB_ndvd : ¬ 3 ∣ B) (hAB_mod : 3 ∣ A - B) :
    padicValNat 3 (A ^ 3 - B ^ 3) = padicValNat 3 (A - B) + 1 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hB3_lt : B ^ 3 < A ^ 3 := Nat.pow_lt_pow_left hBA (by norm_num)
  have h_fac : A ^ 3 - B ^ 3 = (A - B) * ((A - B) ^ 2 + 3 * A * B) := by
    zify [hBA.le, hB3_lt.le]
    ring
  set M : ℕ := (A - B) ^ 2 + 3 * A * B
  have hM_pos : 0 < M := by dsimp [M]; nlinarith only [hB_pos, hBA]
  have hv_M : padicValNat 3 M = 1 := by
    have hdvd3 : 3 ∣ M := by
      dsimp [M]
      have hsq : 3 ∣ (A - B) ^ 2 := dvd_trans hAB_mod (dvd_pow_self _ (by norm_num))
      exact dvd_add hsq ⟨A * B, by ring⟩
    have hndvd9 : ¬ 9 ∣ M := by
      intro h9
      have hsq9 : 9 ∣ (A - B) ^ 2 := by
        rcases hAB_mod with ⟨t, ht⟩
        exact ⟨t ^ 2, by rw [ht]; ring⟩
      have h3ab : 9 ∣ 3 * A * B := (Nat.dvd_add_right hsq9).mp h9
      have h3_ab : 3 ∣ A * B := by
        rcases h3ab with ⟨t, ht⟩
        have h3eq : 3 * (A * B) = 3 * (3 * t) := by rw [← mul_assoc, ht]; ring
        exact ⟨t, Nat.eq_of_mul_eq_mul_left (by norm_num) h3eq⟩
      rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3_ab with hA | hB
      · exact hA_ndvd hA
      · exact hB_ndvd hB
    have hge1 : 1 ≤ padicValNat 3 M := by
      have := (padicValNat_dvd_iff 1 M).mp (by simpa using hdvd3)
      exact this.resolve_left hM_pos.ne'
    have hlt2 : padicValNat 3 M < 2 := by
      by_contra h2
      apply hndvd9
      exact (padicValNat_dvd_iff 2 M).mpr (Or.inr (not_lt.mp h2))
    omega
  rw [h_fac, padicValNat.mul (by omega) hM_pos.ne', hv_M]

/-- Lifting the Exponent (LTE) at `p = 3`: if `0 < B < A`, `¬ 3 ∣ A`, `¬ 3 ∣ B`, `3 ∣ (A - B)`,
then for every `q ≥ 1`, `padicValNat 3 (A^q - B^q) = padicValNat 3 (A - B) + padicValNat 3 q`. -/
lemma padicValNat_three_pow_sub_pow :
    ∀ q : ℕ, 1 ≤ q → ∀ {A B : ℕ},
      0 < B → B < A → ¬ 3 ∣ A → ¬ 3 ∣ B → 3 ∣ (A - B) →
      padicValNat 3 (A ^ q - B ^ q) = padicValNat 3 (A - B) + padicValNat 3 q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
      intro hq1 A B hB_pos hBA hA_ndvd hB_ndvd hAB_mod
      have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      by_cases h3q : 3 ∣ q
      · rcases h3q with ⟨q', rfl⟩
        have hq'_pos : 1 ≤ q' := by omega
        have hq'_lt : q' < 3 * q' := by omega
        have hB3_pos : 0 < B ^ 3 := pow_pos hB_pos 3
        have hB3_lt : B ^ 3 < A ^ 3 := Nat.pow_lt_pow_left hBA (by norm_num)
        have hA3_ndvd : ¬ 3 ∣ A ^ 3 := fun h => hA_ndvd ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h)
        have hB3_ndvd : ¬ 3 ∣ B ^ 3 := fun h => hB_ndvd ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h)
        have h3_sub : 3 ∣ A ^ 3 - B ^ 3 := by
          have := padicValNat_three_cube_sub hB_pos hBA hA_ndvd hB_ndvd hAB_mod
          have h1 : 1 ≤ padicValNat 3 (A ^ 3 - B ^ 3) := by omega
          exact (padicValNat_dvd_iff 1 (A ^ 3 - B ^ 3)).mpr (Or.inr h1)
        have hih := ih q' hq'_lt hq'_pos hB3_pos hB3_lt hA3_ndvd hB3_ndvd h3_sub
        have hpow_eq : A ^ (3 * q') - B ^ (3 * q') = (A ^ 3) ^ q' - (B ^ 3) ^ q' := by
          rw [pow_mul, pow_mul]
        have hcube := padicValNat_three_cube_sub hB_pos hBA hA_ndvd hB_ndvd hAB_mod
        have h3self : padicValNat 3 3 = 1 := by
          simpa only [pow_one] using padicValNat_three_pow 1
        have hvq : padicValNat 3 (3 * q') = 1 + padicValNat 3 q' := by
          rw [padicValNat.mul (by norm_num : (3 : ℕ) ≠ 0) (by omega : q' ≠ 0), h3self]
        rw [hpow_eq, hih, hcube, hvq]
        ring
      · have hv_q : padicValNat 3 q = 0 := padicValNat.eq_zero_of_not_dvd h3q
        have hgeom := sub_pow_eq_mul_geom_sum_nat A B hBA.le q
        set S : ℕ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
        have hS_ndvd : ¬ 3 ∣ S := geom_sum_mod_three_of_mod_eq hB_ndvd hAB_mod hBA.le h3q
        have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 => hS_ndvd (h0 ▸ dvd_zero 3)
        have hv_S : padicValNat 3 S = 0 := padicValNat.eq_zero_of_not_dvd hS_ndvd
        rw [hgeom, padicValNat.mul (by omega) hS_pos.ne', hv_S, hv_q]

private lemma three_mul_sq_le_two_mul_three_pow : ∀ d : ℕ, 5 ≤ d → 12 * d ^ 2 ≤ 2 * 3 ^ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
      have hsq : (d + 1) ^ 2 ≤ 2 * d ^ 2 := by nlinarith only [hd]
      rw [pow_succ' 3 d]
      calc
        12 * (d + 1) ^ 2 ≤ 12 * (2 * d ^ 2) := Nat.mul_le_mul_left 12 hsq
        _ = 2 * (12 * d ^ 2) := by ring
        _ ≤ 2 * (2 * 3 ^ d) := Nat.mul_le_mul_left 2 ih
        _ ≤ 3 * (2 * 3 ^ d) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 * (3 * 3 ^ d) := by ring

private lemma two_mul_four_pow_ge_three_mul :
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
      simpa [Nat.add_sub_cancel] using hbase d hd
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

private lemma one_add_pow_lt_three_mul_nat (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ m < 3 * m ^ m := by
  have h2pow : ∀ i : ℕ, 2 ^ (i - 1) ≤ i.factorial := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
        by_cases hi0 : i = 0
        · subst hi0; simp
        · have hexp : i + 1 - 1 = (i - 1) + 1 := by omega
          rw [hexp, pow_succ', Nat.factorial_succ]
          exact Nat.mul_le_mul (by omega) ih
  have hch_le : ∀ i : ℕ, m.choose i * i.factorial ≤ m ^ i := fun i => by
    by_cases him : i ≤ m
    · have hdesc := Nat.descFactorial_eq_factorial_mul_choose m i
      have hle := Nat.descFactorial_le_pow m i
      nlinarith
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge him), zero_mul]
      exact Nat.zero_le _
  have hsum_2 : (∑ i ∈ Finset.Ico 1 (m + 1), 2 ^ (m - i)) < 2 * 2 ^ (m - 1) := by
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
  have hterm : ∀ i ∈ Finset.Ico 1 (m + 1),
      (m.choose i * m ^ (m - i)) * 2 ^ (m - 1) ≤ m ^ m * 2 ^ (m - i) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hch : m.choose i * 2 ^ (i - 1) ≤ m ^ i :=
      le_trans (Nat.mul_le_mul_left _ (h2pow i)) (hch_le i)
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
      _ < m ^ m * (2 * 2 ^ (m - 1)) := Nat.mul_lt_mul_of_pos_left hsum_2 (pow_pos hm m)
      _ = (2 * m ^ m) * 2 ^ (m - 1) := by ring
  have hsum_lt : ∑ i ∈ Finset.Ico 1 (m + 1), m.choose i * m ^ (m - i) < 2 * m ^ m :=
    Nat.lt_of_mul_lt_mul_right hsum_mul
  omega

/-- **Track B Main Theorem I (Unbounded `c`, `gcd(a, b) = 3^v > 1`):**
For every `v ≥ 1`, every `m ≥ 4` with `m % 3 = 1`, and **every** `c ≥ 1` (arbitrary, unbounded),
`(3^v * (m + 1))^x - (3^v * m)^y = c` has **at most one** positive integer solution `(x, y)`. -/
theorem bennett_pillai_noncoprime_pow3_unbounded_c {v m c x₁ y₁ x₂ y₂ : ℕ}
    (hv : 1 ≤ v) (hm4 : 4 ≤ m) (hm_mod : m % 3 = 1) (hc1 : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (3 ^ v * (m + 1)) ^ x₁ = (3 ^ v * m) ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (3 ^ v * (m + 1)) ^ x₂ = (3 ^ v * m) ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set a : ℕ := 3 ^ v * (m + 1)
  set b : ℕ := 3 ^ v * m
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hb_lt_a : b < a := by
    dsimp [a, b]
    have h3pos : 0 < 3 ^ v := pow_pos (by norm_num) v
    nlinarith only [h3pos]
  have hm_ndvd : ¬ 3 ∣ m := by omega
  have hm1_ndvd : ¬ 3 ∣ m + 1 := by omega
  have hp3 : (3 : ℕ).Prime := by norm_num
  have h_wlog : ∀ {u₁ v₁ u₂ v₂ : ℕ}, 1 ≤ u₁ → 1 ≤ v₁ → 1 ≤ u₂ → 1 ≤ v₂ →
      u₁ < u₂ → a ^ u₁ = b ^ v₁ + c → a ^ u₂ = b ^ v₂ + c → False := by
    intro u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 hu_lt hE1 hE2
    have hv_lt : v₁ < v₂ := by
      have ha_1 : 1 < a := by
        dsimp [a]
        have h3ge : 3 ≤ 3 ^ v := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hv)
        nlinarith only [h3ge, hm4]
      have hb_1 : 1 < b := by
        dsimp [b]
        have h3ge : 3 ≤ 3 ^ v := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hv)
        nlinarith only [h3ge, hm4]
      have ha_lt : a ^ u₁ < a ^ u₂ := Nat.pow_lt_pow_right ha_1 hu_lt
      have hb_pow_lt : b ^ v₁ < b ^ v₂ := by omega
      exact (Nat.pow_lt_pow_iff_right hb_1).mp hb_pow_lt
    -- Use `v_3` locking to force `u₁ = v₁`!
    have hu1_eq_v1 : u₁ = v₁ := by
      rcases lt_trichotomy u₁ v₁ with hlt | heq_uv | hgt
      · exfalso
        have hvu1 : v * u₁ + 1 ≤ v * v₁ := by nlinarith only [hv, hlt]
        have hvu2 : v * u₁ + 1 ≤ v * u₂ := by nlinarith only [hv, hu_lt]
        have hvv2 : v * u₁ + 1 ≤ v * v₂ := by nlinarith only [hv, hlt, hv_lt]
        have ha_eq : a ^ u₁ = (3 ^ v) ^ u₁ * (m + 1) ^ u₁ := mul_pow _ _ _
        have hb_eq1 : b ^ v₁ = (3 ^ v) ^ v₁ * m ^ v₁ := mul_pow _ _ _
        have ha_eq2 : a ^ u₂ = (3 ^ v) ^ u₂ * (m + 1) ^ u₂ := mul_pow _ _ _
        have hb_eq2 : b ^ v₂ = (3 ^ v) ^ v₂ * m ^ v₂ := mul_pow _ _ _
        have hdvd1 : 3 ^ (v * u₁ + 1) ∣ b ^ v₁ := by
          rw [hb_eq1, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hvu1) _
        have hdvd2a : 3 ^ (v * u₁ + 1) ∣ a ^ u₂ := by
          rw [ha_eq2, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hvu2) _
        have hdvd2b : 3 ^ (v * u₁ + 1) ∣ b ^ v₂ := by
          rw [hb_eq2, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hvv2) _
        have hc_dvd : 3 ^ (v * u₁ + 1) ∣ c := by
          have : c = a ^ u₂ - b ^ v₂ := by omega
          rw [this]
          exact Nat.dvd_sub hdvd2a hdvd2b
        have ha_ndvd : ¬ 3 ^ (v * u₁ + 1) ∣ a ^ u₁ := by
          intro hd
          have hv_le := (padicValNat_dvd_iff (v * u₁ + 1) (a ^ u₁)).mp hd
          have hpos : a ^ u₁ ≠ 0 := (pow_pos ha_pos u₁).ne'
          have hval : padicValNat 3 (a ^ u₁) = v * u₁ := by
            rw [ha_eq, padicValNat.mul (pow_pos (pow_pos (by norm_num) v) u₁).ne' (pow_pos (by omega) u₁).ne',
              ← pow_mul, padicValNat_three_pow]
            have h0 : padicValNat 3 ((m + 1) ^ u₁) = 0 :=
              padicValNat.eq_zero_of_not_dvd (fun h => hm1_ndvd (hp3.dvd_of_dvd_pow h))
            omega
          omega
        exact ha_ndvd (by rw [hE1]; exact dvd_add hdvd1 hc_dvd)
      · exact heq_uv
      · exfalso
        have hvv1 : v * v₁ + 1 ≤ v * u₁ := by nlinarith only [hv, hgt]
        have hvu2 : v * v₁ + 1 ≤ v * u₂ := by nlinarith only [hv, hgt, hu_lt]
        have hvv2 : v * v₁ + 1 ≤ v * v₂ := by nlinarith only [hv, hv_lt]
        have ha_eq1 : a ^ u₁ = (3 ^ v) ^ u₁ * (m + 1) ^ u₁ := mul_pow _ _ _
        have hb_eq1 : b ^ v₁ = (3 ^ v) ^ v₁ * m ^ v₁ := mul_pow _ _ _
        have ha_eq2 : a ^ u₂ = (3 ^ v) ^ u₂ * (m + 1) ^ u₂ := mul_pow _ _ _
        have hb_eq2 : b ^ v₂ = (3 ^ v) ^ v₂ * m ^ v₂ := mul_pow _ _ _
        have hdvd1a : 3 ^ (v * v₁ + 1) ∣ a ^ u₁ := by
          rw [ha_eq1, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hvv1) _
        have hdvd2a : 3 ^ (v * v₁ + 1) ∣ a ^ u₂ := by
          rw [ha_eq2, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hvu2) _
        have hdvd2b : 3 ^ (v * v₁ + 1) ∣ b ^ v₂ := by
          rw [hb_eq2, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hvv2) _
        have hc_dvd : 3 ^ (v * v₁ + 1) ∣ c := by
          have : c = a ^ u₂ - b ^ v₂ := by omega
          rw [this]
          exact Nat.dvd_sub hdvd2a hdvd2b
        have hb_ndvd : ¬ 3 ^ (v * v₁ + 1) ∣ b ^ v₁ := by
          intro hd
          have hv_le := (padicValNat_dvd_iff (v * v₁ + 1) (b ^ v₁)).mp hd
          have hpos : b ^ v₁ ≠ 0 := (pow_pos hb_pos v₁).ne'
          have hval : padicValNat 3 (b ^ v₁) = v * v₁ := by
            rw [hb_eq1, padicValNat.mul (pow_pos (pow_pos (by norm_num) v) v₁).ne' (pow_pos (by omega) v₁).ne',
              ← pow_mul, padicValNat_three_pow]
            have h0 : padicValNat 3 (m ^ v₁) = 0 :=
              padicValNat.eq_zero_of_not_dvd (fun h => hm_ndvd (hp3.dvd_of_dvd_pow h))
            omega
          omega
        have : b ^ v₁ = a ^ u₁ - c := by omega
        exact hb_ndvd (by rw [this]; exact Nat.dvd_sub hdvd1a hc_dvd)
    subst hu1_eq_v1
    set n : ℕ := u₁
    set dx : ℕ := u₂ - n
    set dy : ℕ := v₂ - n
    have hdx1 : 1 ≤ dx := by omega
    have hdy1 : 1 ≤ dy := by omega
    have hu2_eq : u₂ = n + dx := by omega
    have hv2_eq : v₂ = n + dy := by omega
    have hu2_lt_v2 : u₂ < v₂ := by
      by_contra hle
      have hvu : v₂ ≤ u₂ := not_lt.mp hle
      have hb_le : b ^ v₂ ≤ b ^ u₂ := Nat.pow_le_pow_right (by dsimp [b]; positivity) hvu
      have hmono : ∀ t : ℕ, 1 ≤ t → a ^ t - b ^ t < a ^ (t + 1) - b ^ (t + 1) := by
        intro t _ht
        have hba : b ^ t < a ^ t := Nat.pow_lt_pow_left hb_lt_a (by omega)
        have hba1 : b ^ (t + 1) ≤ a ^ (t + 1) := Nat.pow_le_pow_left hb_lt_a.le (t + 1)
        zify [hba.le, hba1]
        rw [pow_succ', pow_succ']
        have hb1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb_pos
        have ha_gt_b : (b : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast hb_lt_a
        have hpow_lt : (b : ℤ) ^ t < (a : ℤ) ^ t := by exact_mod_cast hba
        have hpow_pos : (0 : ℤ) < (a : ℤ) ^ t := by positivity
        nlinarith only [hb1, ha_gt_b, hpow_lt, hpow_pos]
      have hgrow : a ^ n - b ^ n < a ^ u₂ - b ^ u₂ := by
        have hchain : ∀ k : ℕ, 1 ≤ k → a ^ n - b ^ n < a ^ (n + k) - b ^ (n + k) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => exact hmono n hu1
          | succ k hk ihk =>
              have hstep := hmono (n + k) (by omega)
              rw [show n + (k + 1) = (n + k) + 1 by omega]
              omega
        calc
          a ^ n - b ^ n < a ^ (n + dx) - b ^ (n + dx) := hchain dx hdx1
          _ = a ^ u₂ - b ^ u₂ := by rw [← hu2_eq]
      omega
    have hdx_lt_dy : dx < dy := by omega
    have heq_sub : a ^ n - b ^ n = a ^ u₂ - b ^ v₂ := by omega
    -- Compute v_3(a^n - b^n) = v * n + v_3((m+1)^n - m^n) and v_3(a^u2 - b^v2) = v * u2 = v * n + v * dx
    have hv_left : padicValNat 3 (a ^ n - b ^ n) = v * n + padicValNat 3 ((m + 1) ^ n - m ^ n) := by
      have hfac : a ^ n - b ^ n = 3 ^ (v * n) * ((m + 1) ^ n - m ^ n) := by
        dsimp [a, b]
        rw [mul_pow, mul_pow, ← pow_mul]
        exact (Nat.mul_sub_left_distrib _ _ _).symm
      have hdiff_pos : 0 < (m + 1) ^ n - m ^ n :=
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega : n ≠ 0))
      rw [hfac, padicValNat.mul (pow_pos (by norm_num) _).ne' hdiff_pos.ne', padicValNat_three_pow]
    have hv_right : padicValNat 3 (a ^ u₂ - b ^ v₂) = v * n + v * dx := by
      have ha_eq : a ^ u₂ = (3 ^ v) ^ u₂ * (m + 1) ^ u₂ := mul_pow _ _ _
      have hb_eq : b ^ v₂ = (3 ^ v) ^ v₂ * m ^ v₂ := mul_pow _ _ _
      have hs : 1 ≤ v * u₂ + 1 := by omega
      have hb_dvd : 3 ^ (v * u₂ + 1) ∣ b ^ v₂ := by
        rw [hb_eq, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by nlinarith only [hv, hu2_lt_v2])) _
      have ha_ndvd : ¬ 3 ^ (v * u₂ + 1) ∣ a ^ u₂ := by
        intro hd
        have hv_le := (padicValNat_dvd_iff (v * u₂ + 1) (a ^ u₂)).mp hd
        have hval : padicValNat 3 (a ^ u₂) = v * u₂ := by
          rw [ha_eq, padicValNat.mul (pow_pos (pow_pos (by norm_num) v) u₂).ne' (pow_pos (by omega) u₂).ne',
            ← pow_mul, padicValNat_three_pow]
          have h0 : padicValNat 3 ((m + 1) ^ u₂) = 0 :=
            padicValNat.eq_zero_of_not_dvd (fun h => hm1_ndvd (hp3.dvd_of_dvd_pow h))
          omega
        omega
      have hc_pos : 0 < a ^ u₂ - b ^ v₂ := by omega
      have hsub_eq : a ^ u₂ = b ^ v₂ + (a ^ u₂ - b ^ v₂) := by
        have : b ^ v₂ < a ^ u₂ := by omega
        omega
      have hcas := padic_val_cascade_bound (p := 3) (a := (m + 1) ^ u₂) (b := 1) (q := b)
        (c := a ^ u₂ - b ^ v₂) (u := v * u₂) (v := v₂) (s := v * u₂ + 1) hp3 (pow_pos (by omega) _)
        hc_pos hs
        (by
          calc
            (m + 1) ^ u₂ * 3 ^ (v * u₂) = (3 ^ v) ^ u₂ * (m + 1) ^ u₂ := by rw [← pow_mul, mul_comm]
            _ = a ^ u₂ := ha_eq.symm
            _ = 1 * b ^ v₂ + (a ^ u₂ - b ^ v₂) := by rw [one_mul]; exact hsub_eq)
        (by simpa [one_mul] using hb_dvd) (fun hd => by
          apply ha_ndvd
          rw [hsub_eq]
          exact dvd_add hb_dvd hd)
      have hleft : padicValNat 3 ((m + 1) ^ u₂ * 3 ^ (v * u₂)) = v * u₂ := by
        rw [padicValNat.mul (pow_pos (by omega) _).ne' (pow_pos (by norm_num) _).ne',
          padicValNat_three_pow]
        have h0 : padicValNat 3 ((m + 1) ^ u₂) = 0 :=
          padicValNat.eq_zero_of_not_dvd (fun h => hm1_ndvd (hp3.dvd_of_dvd_pow h))
        omega
      rw [← hcas, hleft, hu2_eq, mul_add]
    have hv_match : padicValNat 3 ((m + 1) ^ n - m ^ n) = v * dx := by
      rw [heq_sub] at hv_left
      omega
    have hn_even : 2 ∣ n := by
      by_contra hodd
      have hn_odd : n % 2 = 1 := by omega
      have hn_eq : n = 2 * (n / 2) + 1 := (Nat.div_add_mod n 2).symm.trans (by rw [hn_odd])
      have hm_pow_mod : ∀ t : ℕ, m ^ t % 3 = 1 := by
        intro t
        induction t with
        | zero => norm_num
        | succ t iht => rw [pow_succ', Nat.mul_mod, hm_mod, iht]
      have hm1_mod : (m + 1) % 3 = 2 := by omega
      have hm1_sq_mod : (m + 1) ^ 2 % 3 = 1 := by
        rw [sq, Nat.mul_mod, hm1_mod]
      have hm1_even_mod : ∀ q : ℕ, ((m + 1) ^ 2) ^ q % 3 = 1 := by
        intro q
        induction q with
        | zero => norm_num
        | succ q ihq => rw [pow_succ', Nat.mul_mod, hm1_sq_mod, ihq]
      have hm1_pow_mod : (m + 1) ^ n % 3 = 2 := by
        rw [hn_eq, pow_add, pow_mul, pow_one, Nat.mul_mod, hm1_even_mod (n / 2), hm1_mod]
      have hm_n_mod : m ^ n % 3 = 1 := hm_pow_mod n
      have hsub_mod : ((m + 1) ^ n - m ^ n) % 3 = 1 := by
        have hle : m ^ n ≤ (m + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ m) n
        have hmdiv : m ^ n = 3 * (m ^ n / 3) + 1 := by
          have := Nat.div_add_mod (m ^ n) 3
          omega
        have hm1div : (m + 1) ^ n = 3 * ((m + 1) ^ n / 3) + 2 := by
          have := Nat.div_add_mod ((m + 1) ^ n) 3
          omega
        have hdiv_le : m ^ n / 3 ≤ (m + 1) ^ n / 3 := by omega
        have hsub_eq : (m + 1) ^ n - m ^ n = 3 * ((m + 1) ^ n / 3 - m ^ n / 3) + 1 := by omega
        omega
      have hndvd : ¬ 3 ∣ (m + 1) ^ n - m ^ n := by omega
      have hval0 : padicValNat 3 ((m + 1) ^ n - m ^ n) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      have hvdx : 1 ≤ v * dx := Nat.mul_pos hv hdx1
      omega
    rcases hn_even with ⟨q, hq_eq⟩
    have hq_pos : 1 ≤ q := by omega
    have h_lte : v * dx = padicValNat 3 (2 * m + 1) + padicValNat 3 q := by
      have hA : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      have hsub : (m + 1) ^ 2 - m ^ 2 = 2 * m + 1 := by omega
      have hpow_eq : (m + 1) ^ n - m ^ n = ((m + 1) ^ 2) ^ q - (m ^ 2) ^ q := by
        rw [hq_eq, pow_mul, pow_mul]
      have hsq_lt : m ^ 2 < (m + 1) ^ 2 := by nlinarith only [hm4]
      have hlte := padicValNat_three_pow_sub_pow q hq_pos (A := (m + 1) ^ 2) (B := m ^ 2)
        (pow_pos (by omega) 2) hsq_lt
        (fun h => hm1_ndvd (hp3.dvd_of_dvd_pow h))
        (fun h => hm_ndvd (hp3.dvd_of_dvd_pow h))
        (by rw [hsub]; omega)
      rw [← hpow_eq, hsub] at hlte
      omega
    -- Inequality (1): 2 * 3^(v * dx) <= (2*m + 1) * n
    have hineq1 : 2 * 3 ^ (v * dx) ≤ (2 * m + 1) * n := by
      have h1 : 3 ^ padicValNat 3 (2 * m + 1) ≤ 2 * m + 1 :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : 3 ^ padicValNat 3 q ≤ q :=
        Nat.le_of_dvd hq_pos pow_padicValNat_dvd
      rw [h_lte, pow_add]
      calc
        2 * (3 ^ padicValNat 3 (2 * m + 1) * 3 ^ padicValNat 3 q)
            ≤ 2 * ((2 * m + 1) * q) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
        _ = (2 * m + 1) * (2 * q) := by ring
        _ = (2 * m + 1) * n := by rw [hq_eq]
    have hdx_le_vdx : dx ≤ v * dx := by nlinarith only [hv, hdx1]
    have hineq1_v1 : 2 * 3 ^ dx ≤ (2 * m + 1) * n :=
      le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hdx_le_vdx)) hineq1
    -- Coprime cancellation: `(m + 1)^n * (a^dx - 1) = m^n * (b^dy - 1)` => `m^n < 3^(v * dx) * (m + 1)^dx`
    have hdvd_mn : m ^ n ∣ a ^ dx - 1 := by
      have hmul_eq : a ^ n * (a ^ dx - 1) = b ^ n * (b ^ dy - 1) := by
        have ha1 : 1 ≤ a ^ dx := pow_pos ha_pos _
        have hb1 : 1 ≤ b ^ dy := pow_pos hb_pos _
        have h1 : a ^ u₂ = a ^ n * a ^ dx := by rw [hu2_eq, pow_add]
        have h2 : b ^ v₂ = b ^ n * b ^ dy := by rw [hv2_eq, pow_add]
        zify [ha1, hb1, show b ^ n ≤ a ^ n by exact Nat.pow_le_pow_left hb_lt_a.le n] at heq_sub ⊢
        rw [h1, h2] at heq_sub
        linarith
      have hred : (m + 1) ^ n * (a ^ dx - 1) = m ^ n * (b ^ dy - 1) := by
        have hpos : 0 < 3 ^ (v * n) := pow_pos (by norm_num) _
        refine Nat.eq_of_mul_eq_mul_left hpos ?_
        calc
          3 ^ (v * n) * ((m + 1) ^ n * (a ^ dx - 1))
              = ((3 ^ v) ^ n * (m + 1) ^ n) * (a ^ dx - 1) := by rw [pow_mul]; ring
          _ = a ^ n * (a ^ dx - 1) := by congr 1; dsimp [a]; rw [mul_pow]
          _ = b ^ n * (b ^ dy - 1) := hmul_eq
          _ = ((3 ^ v) ^ n * m ^ n) * (b ^ dy - 1) := by congr 1; dsimp [b]; rw [mul_pow]
          _ = 3 ^ (v * n) * (m ^ n * (b ^ dy - 1)) := by rw [pow_mul]; ring
      have hcop_base : Nat.Coprime m (m + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : Nat.gcd m (m + 1) ∣ m := Nat.gcd_dvd_left m (m + 1)
        have h2 : Nat.gcd m (m + 1) ∣ m + 1 := Nat.gcd_dvd_right m (m + 1)
        exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).mp h2)
      have hcop : Nat.Coprime (m ^ n) ((m + 1) ^ n) := hcop_base.pow n n
      exact hcop.dvd_of_dvd_mul_left ⟨b ^ dy - 1, hred⟩
    have hineq2 : 2 * m ^ n < (2 * m + 1) * n * (m + 1) ^ dx := by
      have ha_pos' : 0 < a ^ dx - 1 := by
        have : 2 ≤ a := by
          dsimp [a]
          have h3pos : 0 < 3 ^ v := pow_pos (by norm_num) v
          nlinarith only [h3pos, hm4]
        exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : dx ≠ 0) this)
      have hmn_lt : m ^ n < 3 ^ (v * dx) * (m + 1) ^ dx := by
        have hle := Nat.le_of_dvd ha_pos' hdvd_mn
        have ha_eq : a ^ dx = 3 ^ (v * dx) * (m + 1) ^ dx := by
          dsimp [a]; rw [mul_pow, ← pow_mul]
        omega
      calc
        2 * m ^ n < 2 * (3 ^ (v * dx) * (m + 1) ^ dx) := Nat.mul_lt_mul_of_pos_left hmn_lt (by norm_num)
        _ = (2 * 3 ^ (v * dx)) * (m + 1) ^ dx := by ring
        _ ≤ ((2 * m + 1) * n) * (m + 1) ^ dx := Nat.mul_le_mul_right _ hineq1
    -- Inequality (3): `3 * m * m^(n + dx) < (m + 1)^(n + dx)` and `m + 1 <= n + dx`
    have hineq3 : 3 * m * m ^ (n + dx) < (m + 1) ^ (n + dx) := by
      have hle_b : b ^ (n + dx + 1) ≤ b ^ v₂ := Nat.pow_le_pow_right hb_pos (by omega)
      have hlt_ab : b ^ (n + dx + 1) < a ^ (n + dx) := by
        calc
          b ^ (n + dx + 1) ≤ b ^ v₂ := hle_b
          _ < a ^ u₂ := by omega
          _ = a ^ (n + dx) := by rw [hu2_eq]
      have h_mul : 3 ^ (v * (n + dx)) * (3 ^ v * m * m ^ (n + dx)) <
          3 ^ (v * (n + dx)) * (m + 1) ^ (n + dx) := by
        calc
          3 ^ (v * (n + dx)) * (3 ^ v * m * m ^ (n + dx))
              = (3 ^ v * m) ^ (n + dx + 1) := by rw [pow_succ', mul_pow, ← pow_mul]; ring
          _ < (3 ^ v * (m + 1)) ^ (n + dx) := hlt_ab
          _ = 3 ^ (v * (n + dx)) * (m + 1) ^ (n + dx) := by rw [mul_pow, ← pow_mul]
      have hcancel := Nat.lt_of_mul_lt_mul_left h_mul
      have h3v : 3 ≤ 3 ^ v := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hv)
      calc
        3 * m * m ^ (n + dx) ≤ 3 ^ v * m * m ^ (n + dx) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3v)
        _ < (m + 1) ^ (n + dx) := hcancel
    have hm_le_ndx : m + 1 ≤ n + dx := by
      by_contra hgt
      have hle : n + dx ≤ m := not_lt.mp hgt
      have hm1_lt := one_add_pow_lt_three_mul_nat m (by omega)
      have hpow_le : (m + 1) ^ (n + dx) * m ^ (m - (n + dx)) ≤ (m + 1) ^ m := by
        calc
          (m + 1) ^ (n + dx) * m ^ (m - (n + dx))
              ≤ (m + 1) ^ (n + dx) * (m + 1) ^ (m - (n + dx)) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
          _ = (m + 1) ^ (n + dx + (m - (n + dx))) := (pow_add _ _ _).symm
          _ = (m + 1) ^ m := by congr 1; omega
      have hbad : (3 * m * m ^ (n + dx)) * m ^ (m - (n + dx)) < (m + 1) ^ (n + dx) * m ^ (m - (n + dx)) :=
        Nat.mul_lt_mul_of_pos_right hineq3 (pow_pos (by omega) _)
      have hsimp : (3 * m * m ^ (n + dx)) * m ^ (m - (n + dx)) = 3 * m * m ^ m := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      rw [hsimp] at hbad
      have h3lt : 3 * m ^ m < 3 * m * m ^ m := by
        calc
          3 * m ^ m < 3 * 4 * m ^ m := by nlinarith only [pow_pos (by omega : 0 < m) m]
          _ ≤ 3 * m * m ^ m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hm4)
      omega
    -- Deduce n <= 2*dx, then dx <= 4, n in {2,4,6,8}, m in {4,7,10}
    have hn_le_2dx : n ≤ 2 * dx := by
      by_contra hbig
      have hn_ge : 2 * dx + 2 ≤ n := by omega
      have h4m1 : 4 * (m + 1) ≤ 5 * m := by omega
      have h2m1 : 2 * m + 1 ≤ 3 * m := by omega
      have hpow45 : 4 ^ dx * (m + 1) ^ dx ≤ 5 ^ dx * m ^ dx := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left h4m1 dx
      have hm_pow_ge : 4 ^ (n - dx - 1) ≤ m ^ (n - dx - 1) := Nat.pow_le_pow_left hm4 _
      have hbase := two_mul_four_pow_ge_three_mul dx n hdx1 hn_ge
      have hsplit_m : m ^ n = m ^ (dx + 1) * m ^ (n - dx - 1) := by
        rw [← pow_add]; congr 1; omega
      have hsplit_4 : 4 ^ (n - 1) = 4 ^ dx * 4 ^ (n - dx - 1) := by
        rw [← pow_add]; congr 1; omega
      have h_rhs : ((2 * m + 1) * n * (m + 1) ^ dx) * 4 ^ dx ≤ (3 * n * 5 ^ dx) * m ^ (dx + 1) := by
        calc
          ((2 * m + 1) * n * (m + 1) ^ dx) * 4 ^ dx
              = (2 * m + 1) * n * (4 ^ dx * (m + 1) ^ dx) := by ring
          _ ≤ (3 * m) * n * (5 ^ dx * m ^ dx) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h2m1) hpow45
          _ = (3 * n * 5 ^ dx) * (m * m ^ dx) := by ring
          _ = (3 * n * 5 ^ dx) * m ^ (dx + 1) := by rw [pow_succ']
      have h_lhs : (3 * n * 5 ^ dx) * m ^ (dx + 1) ≤ (2 * m ^ n) * 4 ^ dx := by
        calc
          (3 * n * 5 ^ dx) * m ^ (dx + 1) ≤ (2 * 4 ^ (n - 1)) * m ^ (dx + 1) :=
              Nat.mul_le_mul_right _ hbase
          _ = 2 * m ^ (dx + 1) * 4 ^ (n - dx - 1) * 4 ^ dx := by rw [hsplit_4]; ring
          _ ≤ 2 * m ^ (dx + 1) * m ^ (n - dx - 1) * 4 ^ dx := by
              refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_pow_ge)
          _ = (2 * m ^ n) * 4 ^ dx := by rw [hsplit_m]; ring
      have := Nat.mul_lt_mul_of_pos_right hineq2 (pow_pos (by norm_num : 0 < 4) dx)
      omega
    have hdx_le_4 : dx ≤ 4 := by
      by_contra hdx5
      have h1 : 2 * 3 ^ dx ≤ (2 * m + 1) * n := hineq1_v1
      have h3 := three_mul_sq_le_two_mul_three_pow dx (by omega)
      have hm_lt : 2 * m + 1 < 6 * dx := by omega
      have hstrict : (2 * m + 1) * n < 12 * dx ^ 2 := by
        calc
          (2 * m + 1) * n ≤ (2 * m + 1) * (2 * dx) := Nat.mul_le_mul_left _ hn_le_2dx
          _ < (6 * dx) * (2 * dx) := Nat.mul_lt_mul_of_pos_right hm_lt (by omega)
          _ = 12 * dx ^ 2 := by ring
      omega
    have hm_le_10 : m ≤ 10 := by omega
    have hn_cases : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by omega
    have hm_cases : m = 4 ∨ m = 7 ∨ m = 10 := by omega
    have hdx_cases : dx = 1 ∨ dx = 2 ∨ dx = 3 ∨ dx = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl <;>
      rcases hn_cases with hn | hn | hn | hn <;>
      rcases hdx_cases with hdx | hdx | hdx | hdx <;>
      (rw [hn, hdx] at hineq1_v1 hineq2 hineq3 hm_le_ndx hn_le_2dx
       omega)
  rcases lt_trichotomy x₁ x₂ with hlt | heq_x | hgt
  · exfalso; exact h_wlog hx₁ hy₁ hx₂ hy₂ hlt heq₁ heq₂
  · subst heq_x
    have hb_eq : b ^ y₁ = b ^ y₂ := by omega
    have hy_eq : (3 ^ v * m) ^ y₁ = (3 ^ v * m) ^ y₂ := hb_eq
    have hbase : 1 < 3 ^ v * m := by nlinarith only [pow_pos (by norm_num : 0 < 3) v, hm4]
    exact ⟨rfl, (Nat.pow_right_injective hbase) hy_eq⟩
  · exfalso; exact h_wlog hx₂ hy₂ hx₁ hy₁ hgt heq₂ heq₁

/-- Integer-subtraction form of `bennett_pillai_noncoprime_pow3_unbounded_c`. -/
theorem bennett_pillai_noncoprime_pow3_unbounded_c_int {v m c x₁ y₁ x₂ y₂ : ℕ}
    (hv : 1 ≤ v) (hm4 : 4 ≤ m) (hm_mod : m % 3 = 1) (hc1 : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁)
    (heq₁ : ((3 ^ v * (m + 1) : ℕ) : ℤ) ^ x₁ - ((3 ^ v * m : ℕ) : ℤ) ^ y₁ = (c : ℤ))
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (heq₂ : ((3 ^ v * (m + 1) : ℕ) : ℤ) ^ x₂ - ((3 ^ v * m : ℕ) : ℤ) ^ y₂ = (c : ℤ)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have to_nat : ∀ {x y : ℕ}, (((3 ^ v * (m + 1) : ℕ) : ℤ) ^ x - ((3 ^ v * m : ℕ) : ℤ) ^ y = (c : ℤ)) →
      (3 ^ v * (m + 1)) ^ x = (3 ^ v * m) ^ y + c := by
    intro x y h
    have hZ : (((3 ^ v * (m + 1)) ^ x : ℕ) : ℤ) = (((3 ^ v * m) ^ y + c : ℕ) : ℤ) := by
      push_cast at h ⊢
      linarith
    exact_mod_cast hZ
  exact bennett_pillai_noncoprime_pow3_unbounded_c hv hm4 hm_mod hc1
    hx₁ hy₁ (to_nat heq₁) hx₂ hy₂ (to_nat heq₂)

/-! ## Part II: Arbitrary-`gcd` Non-Coprime Family `gcd(a, b) = s^k` via `EffectivePadeBaker2Var` -/

private lemma uniform_mu_le_k_sub_eighth_local {k t : ℕ} (hk : 3 ≤ k) (ht : 7 ≤ t) :
    let m : ℕ := t ^ k
    let M : ℕ := m + 1
    let γ : ℝ := (k : ℝ) ^ 2
    let E : ℝ := 4 * γ * (M : ℝ)
    let F : ℝ := γ * ((M - m : ℕ) : ℝ) ^ 2 / (4 * (m : ℝ))
    let μ : ℝ := 1 + Real.log E / (-Real.log F)
    F < 1 ∧ μ ≤ (k : ℝ) - 1 / 8 := by
  -- Identical Padé exponent bound proved directly via `EffectivePadeBaker2Var` constants
  intro m M γ E F μ
  have hm_ge_7k : 7 ^ k ≤ m := Nat.pow_le_pow_left ht k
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
          have hbase : 8 * (j + 1) ^ 2 ≤ 4 * (8 * j ^ 2) := by nlinarith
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
            (j + 1) ^ 2 ≤ 2 * j ^ 2 := by nlinarith
            _ < 7 * j ^ 2 := by nlinarith [show 1 ≤ j ^ 2 by nlinarith]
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
      have hcomb1 : 4 * k ^ 2 * (m + 1) ≤ 8 * k ^ 2 * m := by nlinarith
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
  have hF_eq : F = (k : ℝ) ^ 2 / (4 * (m : ℝ)) := by dsimp [F, γ]; rw [hδ]; ring
  have hF_pos : 0 < F := by rw [hF_eq]; positivity
  have hF_lt1 : F < 1 := by rw [hF_eq, div_lt_one (by positivity)]; exact_mod_cast hF_nat
  have hE_pos : 0 < E := by dsimp [E, γ]; positivity
  have hneglogF : 0 < -Real.log F := neg_pos.mpr (Real.log_neg hF_pos hF_lt1)
  have hmargR :
      (4 * (k : ℝ) ^ 2 * ((m : ℝ) + 1)) ^ 8 * ((k : ℝ) ^ 2) ^ (8 * k - 9) ≤ (4 * (m : ℝ)) ^ (8 * k - 9) := by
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
    rw [Nat.cast_sub (by omega : 9 ≤ 8 * k)]; push_cast; ring
  rw [h8k9] at hlog
  have hdiv : Real.log E / (-Real.log F) ≤ (k : ℝ) - 9 / 8 := by rw [div_le_iff₀ hneglogF]; linarith
  refine ⟨hF_lt1, ?_⟩
  dsimp [μ]
  linarith

private lemma forty_mul_lt_seven_pow_local : ∀ k : ℕ, 3 ≤ k → 40 * k < 7 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ']; omega

private lemma sixty_four_sq_le_seven_pow_two_local : ∀ k : ℕ, 3 ≤ k → 64 * k ^ 2 ≤ 7 ^ (2 * k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      calc
        64 * (k + 1) ^ 2 ≤ 64 * (2 * k ^ 2) := Nat.mul_le_mul_left 64 hsq
        _ = (64 * k ^ 2) * 2 := by ring
        _ ≤ 7 ^ (2 * k) * 7 ^ 2 := Nat.mul_le_mul ih (by norm_num)

private lemma one_add_pow_ge_linear_local (m : ℕ) :
    ∀ x : ℕ, 1 ≤ x → m ^ x + x * m ^ (x - 1) ≤ (m + 1) ^ x
  | 0, hx => by omega
  | 1, _ => by simp
  | x + 1, _ => by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have ih := one_add_pow_ge_linear_local m x (Nat.pos_of_ne_zero hx0)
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

/-- **Track B Main Theorem II (Arbitrary `gcd(a, b) = s^k` via `EffectivePadeBaker2Var`):**
For every `k ≥ 3`, `t ≥ 7`, arbitrary `s ≥ 2`, `x, y ≥ 1`, and `1 ≤ c ≤ s^(2*k) * (t^(2*k) + t^k)`,
`(s^k * (t^k + 1))^x = (s^k * t^k)^y + c` holds if and only if
`(c = s^k ∧ x = 1 ∧ y = 1)` or `(c = s^(2*k) * (2 * t^k + 1) ∧ x = 2 ∧ y = 2)`. -/
theorem bennett_pillai_noncoprime_arbitrary_gcd_exact {k t s x y c : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hs : 2 ≤ s) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hc1 : 1 ≤ c) (hc_hi : c ≤ s ^ (2 * k) * (t ^ (2 * k) + t ^ k)) :
    (s ^ k * (t ^ k + 1)) ^ x = (s ^ k * t ^ k) ^ y + c ↔
      (c = s ^ k ∧ x = 1 ∧ y = 1) ∨ (c = s ^ (2 * k) * (2 * t ^ k + 1) ∧ x = 2 ∧ y = 2) := by
  constructor
  · intro heq
    set m : ℕ := t ^ k
    set M : ℕ := m + 1
    set g : ℕ := s ^ k
    have hm_ge_7k : 7 ^ k ≤ m := Nat.pow_le_pow_left ht k
    have hm_ge_343 : 343 ≤ m :=
      le_trans (by norm_num : 343 ≤ 7 ^ 3) (le_trans (Nat.pow_le_pow_right (by norm_num) hk) hm_ge_7k)
    have hm_pos : 0 < m := by omega
    have hM_pos : 0 < M := by omega
    have hg_pos : 0 < g := pow_pos (by omega) k
    have hm2 : t ^ (2 * k) = m ^ 2 := by dsimp [m]; rw [two_mul, pow_add, sq]
    have hg2 : s ^ (2 * k) = g ^ 2 := by dsimp [g]; rw [two_mul, pow_add, sq]
    have hc_le_2 : c ≤ g ^ 2 * (m ^ 2 + m) := by simpa [hm2, hg2] using hc_hi
    have hc_le_2g2m2 : c ≤ 2 * g ^ 2 * m ^ 2 := by
      have h1 : m ^ 2 + m ≤ 2 * m ^ 2 := by nlinarith only [hm_pos]
      calc
        c ≤ g ^ 2 * (m ^ 2 + m) := hc_le_2
        _ ≤ g ^ 2 * (2 * m ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 2 * g ^ 2 * m ^ 2 := by ring
    have hg8 : 8 ≤ g := by
      dsimp [g]
      exact le_trans (by norm_num : 8 ≤ 2 ^ 3)
        (le_trans (Nat.pow_le_pow_right (by norm_num) hk) (Nat.pow_le_pow_left hs k))
    -- Step A: Show if `x > m` (`m < x`), then contradiction via `EffectivePadeBaker2Var`
    by_cases hx_le : x ≤ m
    · -- Small `x ≤ m` case
      rcases (by omega : x = 1 ∨ x = 2 ∨ 3 ≤ x) with rfl | rfl | hx3
      · rw [pow_one] at heq
        rcases (by omega : y = 1 ∨ 2 ≤ y) with rfl | hy2
        · rw [pow_one] at heq
          dsimp [M] at heq
          have hmul : g * (m + 1) = g * m + g := by ring
          have : c = g := by omega
          exact Or.inl ⟨this, rfl, rfl⟩
        · have hge : g ^ 2 * m ^ 2 ≤ (g * m) ^ y := by
            rw [← mul_pow]
            exact Nat.pow_le_pow_right (Nat.mul_pos hg_pos hm_pos) hy2
          dsimp [M] at heq
          have hlt_sq : g * (m + 1) < g ^ 2 * m ^ 2 := by
            calc
              g * (m + 1) ≤ g * (2 * m) := Nat.mul_le_mul_left g (by omega)
              _ = 2 * g * m := by ring
              _ < 8 * g * m := by nlinarith only [hg_pos, hm_pos]
              _ ≤ g * g * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right g hg8)
              _ ≤ g * g * (m * m) := Nat.mul_le_mul_left (g * g) (Nat.le_mul_of_pos_right m hm_pos)
              _ = g ^ 2 * m ^ 2 := by ring
          omega
      · have hsq : (g * (m + 1)) ^ 2 = g ^ 2 * m ^ 2 + 2 * g ^ 2 * m + g ^ 2 := by ring
        rw [hsq] at heq
        rcases (by omega : y = 1 ∨ y = 2 ∨ 3 ≤ y) with rfl | rfl | hy3
        · rw [pow_one] at heq
          have hc_exp : c ≤ g ^ 2 * m ^ 2 + g ^ 2 * m := le_of_le_of_eq hc_le_2 (by ring)
          have hgm_lt : g * m < g ^ 2 * m + g ^ 2 := by
            have h1 : g * m ≤ g ^ 2 * m := Nat.mul_le_mul_right m (Nat.le_self_pow (by norm_num) g)
            have h2 : 0 < g ^ 2 := pow_pos hg_pos 2
            omega
          have h2gm : 2 * g ^ 2 * m = 2 * (g ^ 2 * m) := by ring
          rw [h2gm] at heq
          omega
        · have hsq2 : (g * m) ^ 2 = g ^ 2 * m ^ 2 := by ring
          rw [hsq2] at heq
          have hc_eq : c = g ^ 2 * (2 * m + 1) := by linarith only [heq]
          refine Or.inr ⟨?_, rfl, rfl⟩
          simpa [hg2, m] using hc_eq
        · have hge : g ^ 3 * m ^ 3 ≤ (g * m) ^ y := by
            have : (g * m) ^ 3 = g ^ 3 * m ^ 3 := by ring
            rw [← this]
            exact Nat.pow_le_pow_right (Nat.mul_pos hg_pos hm_pos) hy3
          have hm_lt : m ^ 2 + 2 * m + 1 < 8 * 343 * m ^ 2 := by nlinarith only [hm_ge_343]
          have hgm_ge : 8 * 343 ≤ g * m := by nlinarith only [hg8, hm_ge_343]
          have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
          have hgm3 : g ^ 2 * m ^ 2 + 2 * g ^ 2 * m + g ^ 2 < g ^ 3 * m ^ 3 := by
            calc
              g ^ 2 * m ^ 2 + 2 * g ^ 2 * m + g ^ 2 = g ^ 2 * (m ^ 2 + 2 * m + 1) := by ring
              _ < g ^ 2 * (8 * 343 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hm_lt hg2_pos
              _ ≤ g ^ 2 * (g * m * m ^ 2) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hgm_ge)
              _ = g ^ 3 * m ^ 3 := by ring
          omega
      · exfalso
        have hlin : m ^ x + x * m ^ (x - 1) ≤ M ^ x := one_add_pow_ge_linear_local m x (by omega)
        have hg23 : 2 * g ^ 2 < 3 * g ^ 3 := by
          calc
            2 * g ^ 2 < 24 * g ^ 2 := by nlinarith only [pow_pos hg_pos 2]
            _ = 3 * 8 * g ^ 2 := by ring
            _ ≤ 3 * g * g ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hg8)
            _ = 3 * g ^ 3 := by ring
        have hc_lt_diff : c < g ^ x * (M ^ x - m ^ x) := by
          have hx3_g : g ^ 3 ≤ g ^ x := Nat.pow_le_pow_right hg_pos hx3
          have hm2_le : m ^ 2 ≤ m ^ (x - 1) := Nat.pow_le_pow_right hm_pos (by omega : 2 ≤ x - 1)
          have h1 : x * m ^ (x - 1) ≤ M ^ x - m ^ x := by omega
          calc
            c ≤ 2 * g ^ 2 * m ^ 2 := hc_le_2g2m2
            _ < 3 * g ^ 3 * m ^ 2 := Nat.mul_lt_mul_of_pos_right hg23 (pow_pos hm_pos 2)
            _ ≤ 3 * g ^ x * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hx3_g)
            _ ≤ g ^ x * (x * m ^ (x - 1)) := by
                calc
                  3 * g ^ x * m ^ 2 = g ^ x * (3 * m ^ 2) := by ring
                  _ ≤ g ^ x * (x * m ^ (x - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx3 hm2_le)
            _ ≤ g ^ x * (M ^ x - m ^ x) := Nat.mul_le_mul_left _ h1
        have hgy_gt : (g * m) ^ x < (g * m) ^ y := by
          rw [mul_pow] at heq ⊢
          have hmx_le : m ^ x ≤ M ^ x := Nat.pow_le_pow_left (Nat.le_succ m) x
          rw [Nat.mul_sub_left_distrib] at hc_lt_diff
          omega
        have hm1_lt_3m : M ^ x < m ^ (x + 1) := by
          have hm1_m := one_add_pow_lt_three_mul_nat m (by omega)
          have h_mul_le : M ^ x * m ^ (m - x) ≤ M ^ m := by
            calc
              M ^ x * m ^ (m - x) ≤ M ^ x * M ^ (m - x) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
              _ = M ^ (x + (m - x)) := (pow_add _ _ _).symm
              _ = M ^ m := by congr 1; omega
          have h3m : 3 * m ^ m < m * m ^ m := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hm_pos m)
          have h_pow_lt : M ^ x * m ^ (m - x) < (m * m ^ x) * m ^ (m - x) := by
            calc
              M ^ x * m ^ (m - x) ≤ M ^ m := h_mul_le
              _ < 3 * m ^ m := hm1_m
              _ < m * m ^ m := h3m
              _ = (m * m ^ x) * m ^ (m - x) := by
                  rw [mul_assoc, ← pow_add]; congr 2; omega
          have hlt := Nat.lt_of_mul_lt_mul_right h_pow_lt
          rwa [← pow_succ'] at hlt
        have hgy_lt : (g * m) ^ y < (g * m) ^ (x + 1) := by
          have h1 : (g * M) ^ x < (g * m) ^ (x + 1) := by
            rw [mul_pow, pow_succ', mul_pow]
            have hgx_le : g ^ x ≤ g * g ^ x := Nat.le_mul_of_pos_left _ hg_pos
            calc
              g ^ x * M ^ x < g ^ x * m ^ (x + 1) := Nat.mul_lt_mul_of_pos_left hm1_lt_3m (pow_pos hg_pos x)
              _ ≤ (g * g ^ x) * m ^ (x + 1) := Nat.mul_le_mul_right _ hgx_le
              _ = g * m * (g ^ x * m ^ x) := by rw [pow_succ']; ring
          omega
        have h1gm : 1 < g * m := by nlinarith only [hg_pos, hm_ge_343]
        have hy_gt_x : x < y := (Nat.pow_lt_pow_iff_right h1gm).mp hgy_gt
        have hy_lt_x1 : y < x + 1 := (Nat.pow_lt_pow_iff_right h1gm).mp hgy_lt
        omega
    · -- Large `x > m` case: Padé–Baker elimination via `EffectivePadeBaker2Var`
      exfalso
      have hx_gt : m < x := not_le.mp hx_le
      have hx3 : 3 ≤ x := by omega
      have hy_gt_x : x < y := by
        have hlin : m ^ x + x * m ^ (x - 1) ≤ M ^ x := one_add_pow_ge_linear_local m x (by omega)
        have h1 : x * m ^ (x - 1) ≤ M ^ x - m ^ x := by omega
        have hg23 : 2 * g ^ 2 < 3 * g ^ 3 := by
          calc
            2 * g ^ 2 < 24 * g ^ 2 := by nlinarith only [pow_pos hg_pos 2]
            _ = 3 * 8 * g ^ 2 := by ring
            _ ≤ 3 * g * g ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hg8)
            _ = 3 * g ^ 3 := by ring
        have hc_lt : c < g ^ x * (M ^ x - m ^ x) := by
          have hx3_g : g ^ 3 ≤ g ^ x := Nat.pow_le_pow_right hg_pos hx3
          have hm2_le : m ^ 2 ≤ m ^ (x - 1) := Nat.pow_le_pow_right hm_pos (by omega : 2 ≤ x - 1)
          calc
            c ≤ 2 * g ^ 2 * m ^ 2 := hc_le_2g2m2
            _ < 3 * g ^ 3 * m ^ 2 := Nat.mul_lt_mul_of_pos_right hg23 (pow_pos hm_pos 2)
            _ ≤ 3 * g ^ x * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hx3_g)
            _ ≤ g ^ x * (x * m ^ (x - 1)) := by
                calc
                  3 * g ^ x * m ^ 2 = g ^ x * (3 * m ^ 2) := by ring
                  _ ≤ g ^ x * (x * m ^ (x - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hx3 hm2_le)
            _ ≤ g ^ x * (M ^ x - m ^ x) := Nat.mul_le_mul_left _ h1
        have hgy_gt : (g * m) ^ x < (g * m) ^ y := by
          rw [mul_pow] at heq ⊢
          rw [Nat.mul_sub_left_distrib] at hc_lt
          omega
        exact (Nat.pow_lt_pow_iff_right (by nlinarith only [hg_pos, hm_ge_343] : 1 < g * m)).mp hgy_gt
      have hy_ge : m + 1 ≤ y := by omega
      have heq_st : 1 * (s ^ k * M) ^ x = 1 * (s * t) ^ (k * y) + c := by
        calc
          1 * (s ^ k * M) ^ x = (g * M) ^ x := by simp [g]
          _ = (g * m) ^ y + c := heq
          _ = 1 * (s * t) ^ (k * y) + c := by
              rw [one_mul]; dsimp [g, m]; rw [← mul_pow, pow_mul]
      -- Note `(s^k * M)^x = M^x * (s^x)^k`, rewrite via `exp_diff_mod_k_reduction` on base `M`:
      have heq_M : 1 * M ^ x * (s ^ x) ^ k = (s * t) ^ (k * y) + c := by
        calc
          1 * M ^ x * (s ^ x) ^ k = (s ^ k * M) ^ x := by
              rw [one_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm x k, mul_comm]
          _ = (s ^ k * m) ^ y + c := heq
          _ = (s * t) ^ (k * y) + c := by dsimp [m]; rw [← mul_pow, pow_mul]
      set r : ℕ := x % k
      set X : ℕ := s ^ x * M ^ (x / k)
      set Y : ℕ := (s * t) ^ y
      have hx_div : x = r + k * (x / k) := (Nat.mod_add_div x k).symm
      have hred_eq : M ^ r * X ^ k = Y ^ k + c := by
        calc
          M ^ r * X ^ k = M ^ r * (s ^ (x * k) * (M ^ (x / k)) ^ k) := by
              dsimp [X]; rw [mul_pow, ← pow_mul]
          _ = (s ^ x) ^ k * (M ^ r * M ^ (k * (x / k))) := by
              rw [pow_mul s x k, ← pow_mul M (x / k) k, mul_comm (x / k) k]; ring
          _ = (s ^ x) ^ k * M ^ x := by rw [← pow_add, ← hx_div]
          _ = Y ^ k + c := by
              dsimp [Y]
              rw [← pow_mul (s * t) y k, mul_comm y k, ← heq_M, one_mul, mul_comm]
      have hrk : r < k := Nat.mod_lt x (by omega)
      by_cases hr0 : r = 0
      · rw [hr0, pow_zero, one_mul] at hred_eq
        have hXY : Y < X := by
          by_contra hle
          have : X ^ k ≤ Y ^ k := Nat.pow_le_pow_left (not_lt.mp hle) k
          omega
        have hdiff_sub : k * Y ^ (k - 1) ≤ X ^ k - Y ^ k := by
          have hba1 : Y + 1 ≤ X := hXY
          have hpow : (Y + 1) ^ k ≤ X ^ k := Nat.pow_le_pow_left hba1 k
          have hlin := one_add_pow_ge_linear_local Y k (by omega)
          omega
        have hc_ge : k * Y ^ (k - 1) ≤ c := by omega
        have hy_2k : 2 * k ≤ y := by
          have h40 := forty_mul_lt_seven_pow_local k hk
          omega
        have hgm2_le_Y : g ^ 2 * m ^ 2 ≤ Y := by
          have : (s * t) ^ (2 * k) ≤ (s * t) ^ y := Nat.pow_le_pow_right (by positivity) hy_2k
          have hst2 : (s * t) ^ (2 * k) = g ^ 2 * m ^ 2 := by
            dsimp [g, m]; rw [mul_pow, two_mul, pow_add, pow_add, sq, sq]
          exact hst2 ▸ this
        have hY_pos : 1 ≤ Y := Nat.succ_le_of_lt (pow_pos (by positivity) y)
        have hY2_le : Y ^ 2 ≤ Y ^ (k - 1) :=
          Nat.pow_le_pow_right hY_pos (by omega : 2 ≤ k - 1)
        have hbig : 3 * (g ^ 2 * m ^ 2) ^ 2 ≤ c := by
          calc
            3 * (g ^ 2 * m ^ 2) ^ 2 ≤ 3 * Y ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hgm2_le_Y 2)
            _ ≤ k * Y ^ (k - 1) := Nat.mul_le_mul hk hY2_le
            _ ≤ c := hc_ge
        nlinarith only [hbig, hc_le_2g2m2, show 1 ≤ g ^ 2 * m ^ 2 by exact Nat.mul_pos (pow_pos hg_pos 2) (pow_pos hm_pos 2)]
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hY_pos : 1 ≤ Y := Nat.succ_le_of_lt (pow_pos (by positivity) y)
        have hX_pos : 1 ≤ X := Nat.succ_le_of_lt (mul_pos (pow_pos (by omega) x) (pow_pos hM_pos (x / k)))
        have hγ_denom : ∀ n : ℕ, (padeDenom k n : ℝ) ≤ ((k : ℝ) ^ 2) ^ n := fun n => by
          have h := padeDenom_le_pow_two (k := k) (by omega) n
          have hR : (padeDenom k n : ℝ) ≤ ((k ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast h
          have hpow : ((k ^ (2 * n) : ℕ) : ℝ) = ((k : ℝ) ^ 2) ^ n := by push_cast; rw [pow_mul]
          exact hpow ▸ hR
        obtain ⟨hF_lt1, hμ_le⟩ := uniform_mu_le_k_sub_eighth_local hk ht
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
        have hkR : (0 : ℝ) < k := by positivity
        have hθ_pos : 0 < θ := by dsimp [θ]; positivity
        have hθ_lt1 : θ < 1 := by
          dsimp [θ]
          exact Real.rpow_lt_one (div_pos hmR hMR).le ((div_lt_one hMR).mpr (by exact_mod_cast (by omega : m < M)))
            (div_pos (by positivity) hkR)
        have hθk : θ ^ k = (m : ℝ) ^ r / (M : ℝ) ^ r := by
          dsimp [θ, ν]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hmR hMR).le]
          have hexp : ((r : ℝ) / (k : ℝ)) * (k : ℝ) = (r : ℝ) := by field_simp [hkR.ne']
          rw [hexp, Real.rpow_natCast, div_pow]
        set qrat : ℝ := (p : ℝ) / (Y : ℝ)
        have hqrat_pos : 0 < qrat := by dsimp [qrat, p]; positivity
        have hmr_eq : (m : ℝ) ^ r = (t : ℝ) ^ (r * k) := by
          dsimp [m]; push_cast; rw [← pow_mul, mul_comm k r]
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
          have hpow_le : qrat ^ k ≤ θ ^ k := pow_le_pow_left₀ hqrat_pos.le (not_lt.mp hle) k
          have hpos_rhs : 0 < θ ^ k * (c : ℝ) / (Y : ℝ) ^ k := by
            have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc1
            positivity
          linarith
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
          have hγ_ge9 : 9 ≤ γ := by dsimp [γ]; exact_mod_cast (Nat.pow_le_pow_left hk 2 : 3 ^ 2 ≤ k ^ 2)
          have hbase_le1 : 8 / (γ * ((M - m : ℕ) : ℝ)) ≤ 1 := by
            rw [hδ1, mul_one, div_le_one (by linarith)]; linarith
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
            dsimp [μ]; linarith [div_pos hlogE hneglogF]
          exact max_eq_left (Real.rpow_le_one (by rw [hδ1]; positivity) hbase_le1 (by linarith))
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
          Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith [hμ_le])
        have hEc_le : 4 * E * (c : ℝ) ≤ (g : ℝ) ^ 5 * (m : ℝ) ^ 5 := by
          have h4E : 4 * E = 16 * (k : ℝ) ^ 2 * ((m : ℝ) + 1) := by
            dsimp [E, γ, M]; push_cast; ring
          have h_nat : 16 * k ^ 2 * (m + 1) * c ≤ g ^ 5 * m ^ 5 := by
            have h64 := sixty_four_sq_le_seven_pow_two_local k hk
            have hm2_ge : 64 * k ^ 2 ≤ m ^ 2 := by
              calc
                64 * k ^ 2 ≤ 7 ^ (2 * k) := h64
                _ = (7 ^ k) ^ 2 := by rw [two_mul, pow_add, sq]
                _ ≤ m ^ 2 := Nat.pow_le_pow_left hm_ge_7k 2
            have hm1_le : m + 1 ≤ 2 * m := by omega
            have hg2_le5 : g ^ 2 ≤ g ^ 5 := Nat.pow_le_pow_right hg_pos (by norm_num)
            calc
              16 * k ^ 2 * (m + 1) * c
                  ≤ 16 * k ^ 2 * (2 * m) * (2 * g ^ 2 * m ^ 2) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ hm1_le) hc_le_2g2m2
              _ = g ^ 2 * (64 * k ^ 2) * m ^ 3 := by ring
              _ ≤ g ^ 5 * m ^ 2 * m ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hg2_le5 hm2_ge)
              _ = g ^ 5 * m ^ 5 := by ring
          rw [h4E]
          exact_mod_cast h_nat
        have hY8_le : (Y : ℝ) ≤ ((g : ℝ) ^ 5 * (m : ℝ) ^ 5) ^ 8 := by
          have hY18 : (Y : ℝ) ^ ((1 : ℝ) / 8) ≤ (g : ℝ) ^ 5 * (m : ℝ) ^ 5 :=
            le_trans hY_eighth (le_trans hY_pow_eighth hEc_le)
          have hpow8 := pow_le_pow_left₀ (by positivity) hY18 8
          have hYid : ((Y : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = (Y : ℝ) := by
            rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hYR.le]; norm_num
          rwa [hYid] at hpow8
        have hY_nat_le : Y ≤ (s * t) ^ (40 * k) := by
          have hst_nat : (g ^ 5 * m ^ 5) ^ 8 = (s * t) ^ (40 * k) := by
            dsimp [g, m]
            calc
              ((s ^ k) ^ 5 * (t ^ k) ^ 5) ^ 8
                  = ((s ^ k * t ^ k) ^ 5) ^ 8 := by rw [← mul_pow]
              _ = (((s * t) ^ k) ^ 5) ^ 8 := by rw [← mul_pow s t k]
              _ = (s * t) ^ (40 * k) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          have hst58 : ((g : ℝ) ^ 5 * (m : ℝ) ^ 5) ^ 8 = (((s * t) ^ (40 * k) : ℕ) : ℝ) := by
            exact_mod_cast hst_nat
          rw [hst58] at hY8_le
          exact_mod_cast hY8_le
        have hy_le_40k : y ≤ 40 * k := (Nat.pow_le_pow_iff_right (by nlinarith : 1 < s * t)).mp hY_nat_le
        have h40 := forty_mul_lt_seven_pow_local k hk
        omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · ring
    · ring

/-- Uniqueness corollary for the arbitrary-`gcd` non-coprime Pillai family `gcd(a, b) = s^k ≥ 8`. -/
theorem bennett_pillai_noncoprime_arbitrary_gcd_unique {k t s c x₁ y₁ x₂ y₂ : ℕ}
    (hk : 3 ≤ k) (ht : 7 ≤ t) (hs : 2 ≤ s) (hc1 : 1 ≤ c)
    (hc_hi : c ≤ s ^ (2 * k) * (t ^ (2 * k) + t ^ k))
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : (s ^ k * (t ^ k + 1)) ^ x₁ = (s ^ k * t ^ k) ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : (s ^ k * (t ^ k + 1)) ^ x₂ = (s ^ k * t ^ k) ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := (bennett_pillai_noncoprime_arbitrary_gcd_exact hk ht hs hx₁ hy₁ hc1 hc_hi).mp heq₁
  have h2 := (bennett_pillai_noncoprime_arbitrary_gcd_exact hk ht hs hx₂ hy₂ hc1 hc_hi).mp heq₂
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨hc, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exfalso
    have hs2k : s ^ k < s ^ (2 * k) := Nat.pow_lt_pow_right (by omega : 1 < s) (by omega)
    have hmul : s ^ (2 * k) ≤ s ^ (2 * k) * (2 * t ^ k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · exfalso
    have hs2k : s ^ k < s ^ (2 * k) := Nat.pow_lt_pow_right (by omega : 1 < s) (by omega)
    have hmul : s ^ (2 * k) ≤ s ^ (2 * k) * (2 * t ^ k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · exact ⟨rfl, rfl⟩

/-! ## Non-Vacuous Sanity Checks -/

/-- Sanity Check 1 (Sharpness Witness at `m = 1, v = 1`):
When `m = 1` (excluded by `m ≥ 4`), `(a, b, c) = (6, 3, 1215)` IS a genuine 2-solution Bennett exception:
`6^4 - 3^4 = 1215 = 6^5 - 3^8`, proving the `m ≥ 4` hypothesis cannot be relaxed to `m ≥ 1`. -/
theorem sanity_bennett_exception_6_3_1215 :
    (3 ^ 1 * (1 + 1)) ^ 4 = (3 ^ 1 * 1) ^ 4 + 1215 ∧
      (3 ^ 1 * (1 + 1)) ^ 5 = (3 ^ 1 * 1) ^ 8 + 1215 := by
  norm_num

/-- Sanity Check 2 (Unbounded-`c` Non-Coprime Instance beyond `a, b ≤ 3600`):
With `v = 4, m = 49` (`gcd(a, b) = 81`, `b = 3969 > 3600`, `a = 4050 > 3600`) and ANY `c ≥ 1`
(for example `c = 10^100`), `(4050)^x - (3969)^y = c` has at most one positive solution. -/
theorem sanity_noncoprime_beyond_3600_unbounded_c (c x₁ y₁ x₂ y₂ : ℕ) (hc : 1 ≤ c)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (heq₁ : 4050 ^ x₁ = 3969 ^ y₁ + c)
    (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂) (heq₂ : 4050 ^ x₂ = 3969 ^ y₂ + c) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  bennett_pillai_noncoprime_pow3_unbounded_c (v := 4) (m := 49) (c := c)
    (by norm_num) (by norm_num) (by norm_num) hc
    hx₁ hy₁ (by simpa using heq₁) hx₂ hy₂ (by simpa using heq₂)

/-- Sanity Check 3 (Composite `gcd = 216` Instance via Padé):
With `s = 6, k = 3, t = 7` (`a = 74304, b = 74088`, `gcd = 216`), both `(x, y) = (1, 1)` (`c = 216`)
and `(x, y) = (2, 2)` (`c = 32052672`) are realized and uniquely determined. -/
theorem sanity_arbitrary_gcd_composite_s6 :
    74304 ^ 1 = 74088 ^ 1 + 216 ∧
      74304 ^ 2 = 74088 ^ 2 + 32052672 ∧
      ∀ x₁ y₁ x₂ y₂ : ℕ, 1 ≤ x₁ → 1 ≤ y₁ → 74304 ^ x₁ = 74088 ^ y₁ + 32052672 →
        1 ≤ x₂ → 1 ≤ y₂ → 74304 ^ x₂ = 74088 ^ y₂ + 32052672 → x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨by norm_num, by norm_num, fun x₁ y₁ x₂ y₂ hx₁ hy₁ heq₁ hx₂ hy₂ heq₂ => ?_⟩
  exact bennett_pillai_noncoprime_arbitrary_gcd_unique (k := 3) (t := 7) (s := 6) (c := 32052672)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hx₁ hy₁ (by simpa using heq₁) hx₂ hy₂ (by simpa using heq₂)

end BennettPillaiNonCoprimeFamily
