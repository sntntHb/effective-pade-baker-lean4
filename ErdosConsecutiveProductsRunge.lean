import Mathlib.Tactic

/-!
# Unconditional Runge & Monotonicity Elimination for Open Consecutive-Product Problems (`Erdős 686` & `Erdős 388`)

Matches the exact `Finset.Icc 1 k` formulation in `FormalConjectures/ErdosProblems/{686, 388}.lean`,
using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`, `0 sorry`, and zero `native_decide`.

## Main Theorems
1. **`erdos_686_twenty_five_k2_impossible` & `erdos_686_square_k2_impossible`:**
   `N = 25` and every square `N = s^2` with `2 ≤ s ≤ 5` (sharp: `N = 36, k = 2` has a solution)
   has no `k = 2` representation `N = ((m+1)(m+2)) / ((n+1)(n+2))` (`m ≥ n + 2`).
2. **`erdos_686_square_k4_impossible`:**
   For every `s` with `2 ≤ s ≤ 9` (in particular `N = 4` and `N = 25`, as well as `9, 16, 36, 49, 64, 81`),
   `N = s^2` has no `k = 4` representation `s^2 = ∏_{i=1}^4 (m+i) / ∏_{i=1}^4 (n+i)` (`m ≥ n + 4`).
3. **`erdos_686_four_k6_impossible` & `erdos_686_twenty_five_k6_impossible`:**
   Via Runge's sextic square identity `256 * P_6(n) + 756 * n^2 + 5292 * n + 10161 = (16*n^3 + 168*n^2 + 518*n + 441)^2`,
   neither `N = 4` nor `N = 25` has a `k = 6` representation (`m ≥ n + 6`). Together with `k = 2, 4, 8`,
   this unconditionally eliminates `N = 4` for `k ∈ {4, 6, 8}` and `N = 25` for `k ∈ {2, 4, 6, 8}`.
4. **`erdos_686_four_k8_impossible` & `erdos_686_twenty_five_k8_impossible`:**
   Via Runge's quartic square identity `(w^2 + 14*w + 28)^2 - P_8(n) = 64*w + 784` (`w = (n+1)*(n+8)`),
   neither `N = 4` nor `N = 25` has a `k = 8` representation (`m ≥ n + 8`).
5. **`erdos_388_equal_len_impossible`, `erdos_388_k6_k4_impossible`, & `erdos_388_k8_k4_impossible`:**
   Disjoint blocks of equal length `k ≥ 1` never have equal products, and neither `(k₁, k₂) = (6, 4)`
   nor `(k₁, k₂) = (8, 4)` has a disjoint solution `∏_{i=1}^{k₁} (m₁+i) = ∏_{j=1}^4 (m₂+j)` (`m₁ + k₁ ≤ m₂`).
6. **Non-Vacuous Sanity Checks (`sanity_*`):**
   Reproduces known witnesses under the exact `Finset.Icc 1 k` definition: Erdős 686 (`N = 9, k = 3` and
   `N = 36, k = 2`), MacLeod's Erdős 388 `(7, 4)` solution `8·9·10·11·12·13·14 = 63·64·65·66 = 17297280`,
   and the sharp overlap witness `2·3·4·5·6·7 = 7·8·9·10 = 5040` for `(6, 4)`.
-/

namespace ErdosConsecutiveProductsRunge

open scoped BigOperators

/-! ## Helper: Consecutive Block Products & `ℚ → ℕ` Reductions -/

def blockProd (k m : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 k, (m + i)

private lemma blockProd_pos (k m : ℕ) : 0 < blockProd k m := by
  unfold blockProd
  refine Finset.prod_pos fun i hi => ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  omega

private lemma blockProd_mono (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    blockProd k a ≤ blockProd k b := by
  unfold blockProd
  exact Finset.prod_le_prod' fun i _ => by omega

private lemma blockProd_strictMono :
    ∀ k : ℕ, 1 ≤ k → ∀ {a b : ℕ}, a < b → blockProd k a < blockProd k b
  | 0, hk, _, _, _ => by omega
  | 1, _, a, b, hab => by
      unfold blockProd
      simp only [Finset.Icc_self, Finset.prod_singleton]
      omega
  | k + 2, _, a, b, hab => by
      have ih := blockProd_strictMono (k + 1) (by omega) hab
      have hsucc : ∀ x : ℕ, blockProd (k + 2) x = blockProd (k + 1) x * (x + (k + 2)) := fun x => by
        unfold blockProd
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 2)]
      rw [hsucc a, hsucc b]
      calc
        blockProd (k + 1) a * (a + (k + 2)) < blockProd (k + 1) b * (a + (k + 2)) :=
          Nat.mul_lt_mul_of_pos_right ih (by omega)
        _ < blockProd (k + 1) b * (b + (k + 2)) :=
          Nat.mul_lt_mul_of_pos_left (by omega) (blockProd_pos (k + 1) b)

private lemma blockProd_ne_bracket {k target m₀ : ℕ}
    (hlt : blockProd k m₀ < target) (hgt : target < blockProd k (m₀ + 1)) :
    ∀ m : ℕ, blockProd k m ≠ target := by
  intro m hm
  rcases le_or_gt m m₀ with hle | hgt_m
  · have hle_p := blockProd_mono k hle
    omega
  · have hge_p := blockProd_mono k (by omega : m₀ + 1 ≤ m)
    omega

private lemma blockProd_2 (m : ℕ) : blockProd 2 m = (m + 1) * (m + 2) := by
  unfold blockProd
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]

private lemma blockProd_4 (m : ℕ) : blockProd 4 m = (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
  unfold blockProd
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton]

private lemma blockProd_8 (m : ℕ) :
    blockProd 8 m = (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) * (m + 8) := by
  unfold blockProd
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 8),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 7),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 6),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 5),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton]

private lemma ratio_eq_to_nat {N k n m : ℕ}
    (h : (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, ((m + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 k, ((n + i : ℕ) : ℚ))) :
    N * blockProd k n = blockProd k m := by
  have hden_pos : (0 : ℚ) < ∏ i ∈ Finset.Icc 1 k, ((n + i : ℕ) : ℚ) := by
    exact_mod_cast blockProd_pos k n
  have hq : (N : ℚ) * (∏ i ∈ Finset.Icc 1 k, ((n + i : ℕ) : ℚ)) =
      ∏ i ∈ Finset.Icc 1 k, ((m + i : ℕ) : ℚ) :=
    (eq_div_iff hden_pos.ne').mp h
  have hcast : ((N * blockProd k n : ℕ) : ℚ) = ((blockProd k m : ℕ) : ℚ) := by
    unfold blockProd
    push_cast
    simpa [Nat.cast_prod] using hq
  exact_mod_cast hcast

/-! ## Theorem 1: Erdős 686 (`N = 25, k = 2` Impossible) -/

/-- `N = 25` cannot be written as a `k = 2` ratio of disjoint consecutive products. -/
theorem erdos_686_twenty_five_k2_impossible :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 2 ∧
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 2, ((m + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 2, ((n + i : ℕ) : ℚ)) := by
  rintro ⟨n, m, _hm, h⟩
  have hnat := ratio_eq_to_nat h
  rw [blockProd_2, blockProd_2] at hnat
  by_cases hc : m ≤ 5 * n + 5 <;> nlinarith

/-- Every square `N = s^2` with `2 ≤ s ≤ 5` (sharp because `N = 36, k = 2` is realized)
has no `k = 2` Erdős 686 representation (`m ≥ n + 2`). -/
theorem erdos_686_square_k2_impossible {s : ℕ} (hs2 : 2 ≤ s) (hs5 : s ≤ 5) :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 2 ∧
      ((s ^ 2 : ℕ) : ℚ) =
        (∏ i ∈ Finset.Icc 1 2, ((m + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 2, ((n + i : ℕ) : ℚ)) := by
  rintro ⟨n, m, hm, h⟩
  have hnat := ratio_eq_to_nat h
  rw [blockProd_2, blockProd_2] at hnat
  have hid : ((s * (2 * n + 3)) ^ 2 : ℤ) - ((2 * m + 3) ^ 2 : ℤ) = (s ^ 2 : ℤ) - 1 := by
    have hz : ((s ^ 2 * ((n + 1) * (n + 2)) : ℕ) : ℤ) = (((m + 1) * (m + 2) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hz
    linear_combination 4 * hz
  have hgt : 2 * m + 3 < s * (2 * n + 3) := by
    by_contra hle
    have hle' : ((s * (2 * n + 3) : ℕ) : ℤ) ≤ ((2 * m + 3 : ℕ) : ℤ) := by
      exact_mod_cast not_lt.mp hle
    push_cast at hle'
    have hs4 : (4 : ℤ) ≤ (s : ℤ) ^ 2 := by
      exact_mod_cast (by nlinarith only [hs2] : 4 ≤ s ^ 2)
    have h0 : (0 : ℤ) ≤ (s : ℤ) * (2 * (n : ℤ) + 3) := by positivity
    nlinarith only [hid, hle', hs4, h0]
  have hfac : (s * (2 * n + 3) - (2 * m + 3)) * (s * (2 * n + 3) + (2 * m + 3)) = s ^ 2 - 1 := by
    have hs1 : 1 ≤ s ^ 2 := by nlinarith only [hs2]
    zify [hgt.le, hs1]
    linear_combination hid
  have hsum : s * (2 * n + 3) + (2 * m + 3) ≤ s ^ 2 - 1 := by
    have h1 : 1 ≤ s * (2 * n + 3) - (2 * m + 3) := by omega
    simpa [one_mul] using
      le_trans (Nat.mul_le_mul_right (s * (2 * n + 3) + (2 * m + 3)) h1) hfac.le
  interval_cases s
  · omega
  · omega
  · omega
  · have hn0 : n = 0 := by omega
    subst hn0
    have hm_le : m ≤ 3 := by omega
    interval_cases m <;> norm_num at hnat

/-! ## Theorem 2: Erdős 686 (`N = s^2`, `2 ≤ s ≤ 9`, `k = 4` Impossible; includes `N = 4, 25`) -/

/-- No square `N = s^2` with `2 ≤ s ≤ 9` (in particular `N = 4` and `N = 25`) has a `k = 4`
Erdős 686 representation. -/
theorem erdos_686_square_k4_impossible {s : ℕ} (hs2 : 2 ≤ s) (hs9 : s ≤ 9) :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 4 ∧
      ((s ^ 2 : ℕ) : ℚ) =
        (∏ i ∈ Finset.Icc 1 4, ((m + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 4, ((n + i : ℕ) : ℚ)) := by
  rintro ⟨n, m, hm, h⟩
  have hnat := ratio_eq_to_nat h
  rw [blockProd_4, blockProd_4] at hnat
  set u : ℕ := n ^ 2 + 5 * n + 5
  set v : ℕ := m ^ 2 + 5 * m + 5
  have hu_ge : 5 ≤ u := by dsimp [u]; nlinarith
  have hv_ge : 41 ≤ v := by dsimp [v]; nlinarith
  have hid_n : (n + 1) * (n + 2) * (n + 3) * (n + 4) + 1 = u ^ 2 := by dsimp [u]; ring
  have hid_m : (m + 1) * (m + 2) * (m + 3) * (m + 4) + 1 = v ^ 2 := by dsimp [v]; ring
  have hmain : (s * u) ^ 2 + 1 = v ^ 2 + s ^ 2 := by
    have h1 : (n + 1) * (n + 2) * (n + 3) * (n + 4) = u ^ 2 - 1 := by omega
    have h2 : (m + 1) * (m + 2) * (m + 3) * (m + 4) = v ^ 2 - 1 := by omega
    rw [h1, h2] at hnat
    have hu1 : 1 ≤ u ^ 2 := by nlinarith only [hu_ge]
    have hv1 : 1 ≤ v ^ 2 := by nlinarith only [hv_ge]
    zify [hu1, hv1] at hnat
    have hmainZ : (((s * u) ^ 2 + 1 : ℕ) : ℤ) = ((v ^ 2 + s ^ 2 : ℕ) : ℤ) := by
      push_cast
      linear_combination hnat
    exact_mod_cast hmainZ
  have hlt : v < s * u := by
    by_contra hle
    have hsq : (s * u) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
    have hs1 : 4 ≤ s ^ 2 := by nlinarith
    omega
  have hfactor : (s * u - v) * (s * u + v) + 1 = s ^ 2 := by
    zify [hlt.le]
    zify at hmain
    linarith
  have hsum : s * u + v ≤ (s * u - v) * (s * u + v) := by
    simpa [one_mul] using Nat.mul_le_mul_right (s * u + v) (by omega : 1 ≤ s * u - v)
  nlinarith

/-! ## Runge's Quartic Identity for `blockProd 8` -/

private def p8w (w : ℕ) : ℕ := w * (w + 6) * (w + 10) * (w + 12)

private def u8w (w : ℕ) : ℕ := w ^ 2 + 14 * w + 28

private lemma blockProd_8_eq_p8w (x : ℕ) :
    blockProd 8 x = p8w ((x + 1) * (x + 8)) := by
  rw [blockProd_8]
  dsimp [p8w]
  ring

private lemma runge_u8w_sq_eq (w : ℕ) :
    u8w w ^ 2 = p8w w + 64 * w + 784 := by
  dsimp [u8w, p8w]
  ring

private lemma p8w_le_of_le {a b : ℕ} (hab : a ≤ b) : p8w a ≤ p8w b := by
  dsimp [p8w]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hab (by omega)) (by omega)) (by omega)

private lemma four_mul_p8w_lt_double {w : ℕ} (hw : 8 ≤ w) :
    4 * p8w w < p8w (2 * w) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hid : p8w (2 * (u + 8)) = 4 * p8w (u + 8) +
      (12 * u ^ 4 + 496 * u ^ 3 + 7296 * u ^ 2 + 44640 * u + 94976) := by
    dsimp [p8w]
    ring
  rw [hid]
  omega

private lemma twenty_five_mul_p8w_lt_triple {w : ℕ} (hw : 18 ≤ w) :
    25 * p8w w < p8w (3 * w) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hid : p8w (3 * (u + 18)) = 25 * p8w (u + 18) +
      (56 * u ^ 4 + 4088 * u ^ 3 + 107856 * u ^ 2 + 1199808 * u + 4613760) := by
    dsimp [p8w]
    ring
  rw [hid]
  omega

/-! ## Theorem 3: Erdős 686 (`N = 4, k = 8` Impossible) -/

/-- `N = 4` has no `k = 8` Erdős 686 representation (`m ≥ n + 8`). -/
theorem erdos_686_four_k8_impossible :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 8 ∧
      (4 : ℚ) = (∏ i ∈ Finset.Icc 1 8, ((m + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 8, ((n + i : ℕ) : ℚ)) := by
  rintro ⟨n, m, _hm, h⟩
  have hnat := ratio_eq_to_nat h
  set w₁ : ℕ := (n + 1) * (n + 8)
  set w₂ : ℕ := (m + 1) * (m + 8)
  have hw1_ge : 8 ≤ w₁ := by dsimp [w₁]; nlinarith
  have hp_eq : 4 * p8w w₁ = p8w w₂ := by
    simpa [blockProd_8_eq_p8w] using hnat
  have hw2_lt : w₂ < 2 * w₁ := by
    by_contra hge
    have h1 := four_mul_p8w_lt_double hw1_ge
    have h2 := p8w_le_of_le (not_lt.mp hge)
    omega
  have hr1 := runge_u8w_sq_eq w₁
  have hr2 := runge_u8w_sq_eq w₂
  have h2sq : (2 * u8w w₁) ^ 2 = 4 * u8w w₁ ^ 2 := by ring
  have hu_lt : u8w w₂ < 2 * u8w w₁ := by
    have hsq_lt : u8w w₂ ^ 2 < (2 * u8w w₁) ^ 2 := by
      linarith only [hp_eq, hr1, hr2, hw2_lt, h2sq, Nat.zero_le w₁]
    by_contra hle
    have : (2 * u8w w₁) ^ 2 ≤ u8w w₂ ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
    omega
  have hgap : (2 * u8w w₁) ^ 2 + 64 * w₂ + 784 = u8w w₂ ^ 2 + 256 * w₁ + 3136 := by
    linarith only [hp_eq, hr1, hr2, h2sq]
  have hle_diff : 4 * u8w w₁ ≤ 256 * w₁ + 2353 := by
    have hu_sq_le : u8w w₂ ^ 2 ≤ (2 * u8w w₁ - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2pos : 1 ≤ 2 * u8w w₁ := by dsimp [u8w]; nlinarith only [Nat.zero_le w₁]
    have hid : (2 * u8w w₁ - 1) ^ 2 + 4 * u8w w₁ = (2 * u8w w₁) ^ 2 + 1 := by
      zify [h2pos]
      ring
    linarith only [hgap, hu_sq_le, hid, Nat.zero_le w₂]
  have hw1_le59 : w₁ ≤ 59 := by
    have hq : 4 * (w₁ ^ 2 + 14 * w₁ + 28) ≤ 256 * w₁ + 2353 := by simpa [u8w] using hle_diff
    by_contra hw60
    have hge60 : 60 ≤ w₁ := not_le.mp hw60
    have hlb : 256 * w₁ + 2354 ≤ 4 * (w₁ ^ 2 + 14 * w₁ + 28) := by nlinarith only [hge60]
    omega
  have hn_le4 : n ≤ 4 := by
    by_contra hn5
    have hn5' : 5 ≤ n := not_le.mp hn5
    have : 78 ≤ (n + 1) * (n + 8) := by nlinarith only [hn5']
    omega
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl
  · exact blockProd_ne_bracket (k := 8) (target := 4 * blockProd 8 0) (m₀ := 0)
      (by rw [blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
  · exact blockProd_ne_bracket (k := 8) (target := 4 * blockProd 8 1) (m₀ := 1)
      (by rw [blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
  · exact blockProd_ne_bracket (k := 8) (target := 4 * blockProd 8 2) (m₀ := 3)
      (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
  · exact blockProd_ne_bracket (k := 8) (target := 4 * blockProd 8 3) (m₀ := 4)
      (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
  · exact blockProd_ne_bracket (k := 8) (target := 4 * blockProd 8 4) (m₀ := 5)
      (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm

/-! ## Theorem 4: Erdős 686 (`N = 25, k = 8` Impossible) -/

/-- `N = 25` has no `k = 8` Erdős 686 representation (`m ≥ n + 8`). -/
theorem erdos_686_twenty_five_k8_impossible :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 8 ∧
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 8, ((m + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 8, ((n + i : ℕ) : ℚ)) := by
  rintro ⟨n, m, _hm, h⟩
  have hnat := ratio_eq_to_nat h
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 0) (m₀ := 1)
      (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
  · set w₁ : ℕ := (n + 1) * (n + 8)
    set w₂ : ℕ := (m + 1) * (m + 8)
    have hw1_ge : 18 ≤ w₁ := by dsimp [w₁]; nlinarith
    have hp_eq : 25 * p8w w₁ = p8w w₂ := by
      simpa [blockProd_8_eq_p8w] using hnat
    have hw2_lt : w₂ < 3 * w₁ := by
      by_contra hge
      have h1 := twenty_five_mul_p8w_lt_triple hw1_ge
      have h2 := p8w_le_of_le (not_lt.mp hge)
      omega
    have hr1 := runge_u8w_sq_eq w₁
    have hr2 := runge_u8w_sq_eq w₂
    have h5sq : (5 * u8w w₁) ^ 2 = 25 * u8w w₁ ^ 2 := by ring
    have hu_lt : u8w w₂ < 5 * u8w w₁ := by
      have hsq_lt : u8w w₂ ^ 2 < (5 * u8w w₁) ^ 2 := by
        linarith only [hp_eq, hr1, hr2, hw2_lt, h5sq, Nat.zero_le w₁]
      by_contra hle
      have : (5 * u8w w₁) ^ 2 ≤ u8w w₂ ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
      omega
    have hgap : (5 * u8w w₁) ^ 2 + 64 * w₂ + 784 = u8w w₂ ^ 2 + 1600 * w₁ + 19600 := by
      linarith only [hp_eq, hr1, hr2, h5sq]
    have hle_diff : 10 * u8w w₁ ≤ 1600 * w₁ + 18817 := by
      have hu_sq_le : u8w w₂ ^ 2 ≤ (5 * u8w w₁ - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h5pos : 1 ≤ 5 * u8w w₁ := by dsimp [u8w]; nlinarith only [Nat.zero_le w₁]
      have hid : (5 * u8w w₁ - 1) ^ 2 + 10 * u8w w₁ = (5 * u8w w₁) ^ 2 + 1 := by
        zify [h5pos]
        ring
      linarith only [hgap, hu_sq_le, hid, Nat.zero_le w₂]
    have hw1_le157 : w₁ ≤ 157 := by
      have hq : 10 * (w₁ ^ 2 + 14 * w₁ + 28) ≤ 1600 * w₁ + 18817 := by simpa [u8w] using hle_diff
      by_contra hw158
      have hge158 : 158 ≤ w₁ := not_le.mp hw158
      have hlb : 1600 * w₁ + 18818 ≤ 10 * (w₁ ^ 2 + 14 * w₁ + 28) := by nlinarith only [hge158]
      omega
    have hn_le8 : n ≤ 8 := by
      by_contra hn9
      have hn9' : 9 ≤ n := not_le.mp hn9
      have : 170 ≤ (n + 1) * (n + 8) := by nlinarith only [hn9']
      omega
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 1) (m₀ := 3)
        (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
    · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 2) (m₀ := 4)
        (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
    · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 3) (m₀ := 6)
        (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
    · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 4) (m₀ := 7)
        (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
    · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 5) (m₀ := 9)
        (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
    · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 6) (m₀ := 10)
        (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
    · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 7) (m₀ := 12)
        (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm
    · exact blockProd_ne_bracket (k := 8) (target := 25 * blockProd 8 8) (m₀ := 14)
        (by rw [blockProd_8, blockProd_8]; norm_num) (by rw [blockProd_8, blockProd_8]; norm_num) m hnat.symm

/-! ## Runge's Sextic Identity & Exhaustive Checkers for `blockProd 6` (`k = 6`) -/

private def p6Nat (m : ℕ) : ℕ :=
  (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)

private lemma blockProd_6 (m : ℕ) : blockProd 6 m = p6Nat m := by
  unfold blockProd p6Nat
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 6),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 5),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 4),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.prod_singleton]

private def v6 (m : ℕ) : ℕ := 16 * m ^ 3 + 168 * m ^ 2 + 518 * m + 441

private lemma runge_v6_sq_eq (m : ℕ) :
    256 * p6Nat m + 756 * m ^ 2 + 5292 * m + 10161 = v6 m ^ 2 := by
  dsimp [p6Nat, v6]
  ring

private lemma v6_mod_two (m : ℕ) : v6 m % 2 = 1 := by
  dsimp [v6]
  omega

private lemma four_mul_p6Nat_lt (n : ℕ) : 4 * p6Nat n < p6Nat (2 * n + 3) := by
  have hid : p6Nat (2 * n + 3) = 4 * p6Nat n +
      (60 * n ^ 6 + 1164 * n ^ 5 + 9300 * n ^ 4 + 39180 * n ^ 3 +
        91800 * n ^ 2 + 113376 * n + 57600) := by
    dsimp [p6Nat]
    ring
  rw [hid]
  omega

private lemma twenty_five_mul_p6Nat_lt (n : ℕ) : 25 * p6Nat n < p6Nat (5 * n + 14) := by
  have hid : p6Nat (5 * n + 14) = 25 * p6Nat n +
      (15600 * n ^ 6 + 327600 * n ^ 5 + 2861250 * n ^ 4 + 13303500 * n ^ 3 +
        34728750 * n ^ 2 + 48260100 * n + 27889200) := by
    dsimp [p6Nat]
    ring
  rw [hid]
  omega

private def checkP6Range (N : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, m₀ :: rest =>
      decide (p6Nat m₀ < N * p6Nat n ∧ N * p6Nat n < p6Nat (m₀ + 1)) && checkP6Range N (n + 1) rest

private lemma checkP6Range_sound {N : ℕ} :
    ∀ (ms : List ℕ) (n₀ n : ℕ), checkP6Range N n₀ ms = true → n₀ ≤ n → n < n₀ + ms.length →
      ∀ m : ℕ, N * blockProd 6 n ≠ blockProd 6 m
  | [], n₀, n, _, hle, hlt, _ => by simp at hlt; omega
  | m₀ :: rest, n₀, n, hchk, hle, hlt, m => by
      simp only [checkP6Range, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases eq_or_lt_of_le hle with rfl | hgt
      · have h1 : blockProd 6 m₀ < N * blockProd 6 n₀ := by simpa [blockProd_6] using hchk.1.1
        have h2 : N * blockProd 6 n₀ < blockProd 6 (m₀ + 1) := by simpa [blockProd_6] using hchk.1.2
        exact (blockProd_ne_bracket h1 h2 m).symm
      · simp only [List.length_cons] at hlt
        exact checkP6Range_sound rest (n₀ + 1) n hchk.2 (by omega) (by omega) m

private def checkP6DisjointSmall (N : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (N * p6Nat k < p6Nat (k + 6)) && checkP6DisjointSmall N k

private lemma checkP6DisjointSmall_sound {N : ℕ} :
    ∀ (B n : ℕ), checkP6DisjointSmall N B = true → n < B →
      ∀ m : ℕ, n + 6 ≤ m → N * blockProd 6 n ≠ blockProd 6 m
  | 0, n, _, hn, _ => by omega
  | B + 1, n, hchk, hn, m => by
      simp only [checkP6DisjointSmall, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hltB | rfl
      · exact checkP6DisjointSmall_sound B n hchk.2 hltB m
      · intro hm heq
        have hlt_disj : N * blockProd 6 n < blockProd 6 (n + 6) := by
          simpa [blockProd_6] using hchk.1
        have hmono : blockProd 6 (n + 6) ≤ blockProd 6 m := blockProd_mono 6 hm
        omega

/-! ## Theorems 4a & 4b: Erdős 686 (`N = 4` and `N = 25`, `k = 6` Impossible) -/

/-- `N = 4` has no `k = 6` Erdős 686 representation (`m ≥ n + 6`). -/
theorem erdos_686_four_k6_impossible :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 6 ∧
      (4 : ℚ) = (∏ i ∈ Finset.Icc 1 6, ((m + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 6, ((n + i : ℕ) : ℚ)) := by
  rintro ⟨n, m, hm, h⟩
  have hnat := ratio_eq_to_nat h
  have hp_eq : 4 * p6Nat n = p6Nat m := by
    simpa [blockProd_6] using hnat
  have hm_ub : m ≤ 2 * n + 2 := by
    by_contra hgt
    have hm_ge : 2 * n + 3 ≤ m := by omega
    have h1 := four_mul_p6Nat_lt n
    have h2 : p6Nat (2 * n + 3) ≤ p6Nat m := by
      simpa [blockProd_6] using blockProd_mono 6 hm_ge
    omega
  have hr1 := runge_v6_sq_eq n
  have hr2 := runge_v6_sq_eq m
  have h2sq : (2 * v6 n) ^ 2 = 4 * v6 n ^ 2 := by ring
  have hv_lt : v6 m < 2 * v6 n := by
    have htail : 756 * m ^ 2 + 5292 * m + 10161 < 4 * (756 * n ^ 2 + 5292 * n + 10161) := by
      nlinarith only [hm_ub]
    have hsq_lt : v6 m ^ 2 < (2 * v6 n) ^ 2 := by
      linarith only [hp_eq, hr1, hr2, h2sq, htail]
    by_contra hle
    have : (2 * v6 n) ^ 2 ≤ v6 m ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
    omega
  have hgap : (2 * v6 n) ^ 2 + (756 * m ^ 2 + 5292 * m + 10161) =
      v6 m ^ 2 + 4 * (756 * n ^ 2 + 5292 * n + 10161) := by
    linarith only [hp_eq, hr1, hr2, h2sq]
  have htail_ge : 756 * n ^ 2 + 5292 * n + 10161 ≤ 756 * m ^ 2 + 5292 * m + 10161 := by
    nlinarith only [hm]
  have hle_diff : 4 * v6 n ≤ 3 * (756 * n ^ 2 + 5292 * n + 10161) + 1 := by
    have hv_sq_le : v6 m ^ 2 ≤ (2 * v6 n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2pos : 1 ≤ 2 * v6 n := by dsimp [v6]; omega
    have hid : (2 * v6 n - 1) ^ 2 + 4 * v6 n = (2 * v6 n) ^ 2 + 1 := by
      zify [h2pos]
      ring
    linarith only [hgap, htail_ge, hv_sq_le, hid]
  have hn_le32 : n ≤ 32 := by
    have hq : 4 * (16 * n ^ 3 + 168 * n ^ 2 + 518 * n + 441) ≤
        3 * (756 * n ^ 2 + 5292 * n + 10161) + 1 := by
      simpa [v6] using hle_diff
    by_contra hn33
    have hn33' : 33 ≤ n := not_le.mp hn33
    have hlb : 3 * (756 * n ^ 2 + 5292 * n + 10161) + 2 ≤
        4 * (16 * n ^ 3 + 168 * n ^ 2 + 518 * n + 441) := by
      nlinarith only [hn33']
    omega
  by_cases hn20 : n < 20
  · have hchk0 : checkP6DisjointSmall 4 20 = true := by decide
    exact checkP6DisjointSmall_sound 20 n hchk0 hn20 m hm hnat
  · have hchk : checkP6Range 4 20 [26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39, 41] = true := by
      decide
    exact checkP6Range_sound [26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 39, 41]
      20 n hchk (by omega) (by norm_num; omega) m hnat

/-- `N = 25` has no `k = 6` Erdős 686 representation (`m ≥ n + 6`). -/
theorem erdos_686_twenty_five_k6_impossible :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 6 ∧
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 6, ((m + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 6, ((n + i : ℕ) : ℚ)) := by
  rintro ⟨n, m, hm, h⟩
  have hnat := ratio_eq_to_nat h
  have hp_eq : 25 * p6Nat n = p6Nat m := by
    simpa [blockProd_6] using hnat
  have hm_ub : m ≤ 5 * n + 13 := by
    by_contra hgt
    have hm_ge : 5 * n + 14 ≤ m := by omega
    have h1 := twenty_five_mul_p6Nat_lt n
    have h2 : p6Nat (5 * n + 14) ≤ p6Nat m := by
      simpa [blockProd_6] using blockProd_mono 6 hm_ge
    omega
  have hr1 := runge_v6_sq_eq n
  have hr2 := runge_v6_sq_eq m
  have h5sq : (5 * v6 n) ^ 2 = 25 * v6 n ^ 2 := by ring
  have hv_lt : v6 m < 5 * v6 n := by
    have htail : 756 * m ^ 2 + 5292 * m + 10161 < 25 * (756 * n ^ 2 + 5292 * n + 10161) := by
      nlinarith only [hm_ub]
    have hsq_lt : v6 m ^ 2 < (5 * v6 n) ^ 2 := by
      linarith only [hp_eq, hr1, hr2, h5sq, htail]
    by_contra hle
    have : (5 * v6 n) ^ 2 ≤ v6 m ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
    omega
  have hv_le_sub2 : v6 m ≤ 5 * v6 n - 2 := by
    have hm_odd := v6_mod_two m
    have hn_odd := v6_mod_two n
    omega
  have hgap : (5 * v6 n) ^ 2 + (756 * m ^ 2 + 5292 * m + 10161) =
      v6 m ^ 2 + 25 * (756 * n ^ 2 + 5292 * n + 10161) := by
    linarith only [hp_eq, hr1, hr2, h5sq]
  have htail_ge : 756 * n ^ 2 + 5292 * n + 10161 ≤ 756 * m ^ 2 + 5292 * m + 10161 := by
    nlinarith only [hm]
  have hle_diff : 20 * v6 n ≤ 24 * (756 * n ^ 2 + 5292 * n + 10161) + 4 := by
    have hv_sq_le : v6 m ^ 2 ≤ (5 * v6 n - 2) ^ 2 := Nat.pow_le_pow_left hv_le_sub2 2
    have h5pos : 2 ≤ 5 * v6 n := by dsimp [v6]; omega
    have hid : (5 * v6 n - 2) ^ 2 + 20 * v6 n = (5 * v6 n) ^ 2 + 4 := by
      zify [h5pos]
      ring
    linarith only [hgap, htail_ge, hv_sq_le, hid]
  have hn_le53 : n ≤ 53 := by
    have hq : 20 * (16 * n ^ 3 + 168 * n ^ 2 + 518 * n + 441) ≤
        24 * (756 * n ^ 2 + 5292 * n + 10161) + 4 := by
      simpa [v6] using hle_diff
    by_contra hn54
    have hn54' : 54 ≤ n := not_le.mp hn54
    have hlb : 24 * (756 * n ^ 2 + 5292 * n + 10161) + 5 ≤
        20 * (16 * n ^ 3 + 168 * n ^ 2 + 518 * n + 441) := by
      nlinarith only [hn54']
    omega
  by_cases hn6 : n < 6
  · have hchk0 : checkP6DisjointSmall 25 6 = true := by decide
    exact checkP6DisjointSmall_sound 6 n hchk0 hn6 m hm hnat
  · have hchk : checkP6Range 25 6
        [12, 14, 16, 17, 19, 21, 22, 24, 26, 28, 29, 31, 33, 34, 36, 38,
         40, 41, 43, 45, 46, 48, 50, 52, 53, 55, 57, 58, 60, 62, 64, 65,
         67, 69, 70, 72, 74, 75, 77, 79, 81, 82, 84, 86, 87, 89, 91, 93] = true := by
      decide
    exact checkP6Range_sound
      [12, 14, 16, 17, 19, 21, 22, 24, 26, 28, 29, 31, 33, 34, 36, 38,
       40, 41, 43, 45, 46, 48, 50, 52, 53, 55, 57, 58, 60, 62, 64, 65,
       67, 69, 70, 72, 74, 75, 77, 79, 81, 82, 84, 86, 87, 89, 91, 93]
      6 n hchk (by omega) (by norm_num; omega) m hnat

/-! ## Theorems 5 & 6: Erdős 388 Equal-Length & `(8, 4)` Runge Exclusion -/

/-- Equal-length disjoint blocks (`k ≥ 1`, `m₁ + k ≤ m₂`) never have equal products. -/
theorem erdos_388_equal_len_impossible {k m₁ m₂ : ℕ} (hk : 1 ≤ k) (hdisj : m₁ + k ≤ m₂) :
    (∏ i ∈ Finset.Icc 1 k, (m₁ + i)) ≠ ∏ j ∈ Finset.Icc 1 k, (m₂ + j) := by
  have hlt := blockProd_strictMono k hk (by omega : m₁ < m₂)
  exact hlt.ne

/-- Erdős 388 `(k₁, k₂) = (8, 4)` case is empty: no `m₁, m₂` with `m₁ + 8 ≤ m₂` satisfy
`∏_{i=1}^8 (m₁+i) = ∏_{j=1}^4 (m₂+j)`. -/
theorem erdos_388_k8_k4_impossible :
    ¬ ∃ (m₁ m₂ : ℕ), m₁ + 8 ≤ m₂ ∧
      (∏ i ∈ Finset.Icc 1 8, (m₁ + i)) = ∏ j ∈ Finset.Icc 1 4, (m₂ + j) := by
  rintro ⟨m₁, m₂, _hdisj, h⟩
  change blockProd 8 m₁ = blockProd 4 m₂ at h
  have h_p8 : p8w ((m₁ + 1) * (m₁ + 8)) = blockProd 4 m₂ := by
    rw [← blockProd_8_eq_p8w, h]
  set w₁ : ℕ := (m₁ + 1) * (m₁ + 8)
  set v : ℕ := m₂ ^ 2 + 5 * m₂ + 5
  have hv_id : blockProd 4 m₂ + 1 = v ^ 2 := by
    rw [blockProd_4]; dsimp [v]; ring
  have hr1 := runge_u8w_sq_eq w₁
  have hdiff : u8w w₁ ^ 2 = v ^ 2 + 64 * w₁ + 783 := by
    linarith only [h_p8, hv_id, hr1]
  have hv_lt : v < u8w w₁ := by
    by_contra hle
    have : u8w w₁ ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
    omega
  have hle_diff : 2 * u8w w₁ ≤ 64 * w₁ + 784 := by
    have hv_sq_le : v ^ 2 ≤ (u8w w₁ - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1pos : 1 ≤ u8w w₁ := by dsimp [u8w]; nlinarith only [Nat.zero_le w₁]
    have hid : (u8w w₁ - 1) ^ 2 + 2 * u8w w₁ = u8w w₁ ^ 2 + 1 := by
      zify [h1pos]
      ring
    linarith only [hdiff, hv_sq_le, hid]
  have hw1_le30 : w₁ ≤ 30 := by
    have hq : 2 * (w₁ ^ 2 + 14 * w₁ + 28) ≤ 64 * w₁ + 784 := by simpa [u8w] using hle_diff
    by_contra hw31
    have hge31 : 31 ≤ w₁ := not_le.mp hw31
    have hlb : 64 * w₁ + 785 ≤ 2 * (w₁ ^ 2 + 14 * w₁ + 28) := by nlinarith only [hge31]
    omega
  have hm1_le2 : m₁ ≤ 2 := by
    by_contra hm3
    have hm3' : 3 ≤ m₁ := not_le.mp hm3
    have : 44 ≤ (m₁ + 1) * (m₁ + 8) := by nlinarith only [hm3']
    omega
  rcases (by omega : m₁ = 0 ∨ m₁ = 1 ∨ m₁ = 2) with rfl | rfl | rfl
  · exact blockProd_ne_bracket (k := 4) (target := blockProd 8 0) (m₀ := 11)
      (by rw [blockProd_4, blockProd_8]; norm_num) (by rw [blockProd_4, blockProd_8]; norm_num) m₂ h.symm
  · exact blockProd_ne_bracket (k := 4) (target := blockProd 8 1) (m₀ := 22)
      (by rw [blockProd_4, blockProd_8]; norm_num) (by rw [blockProd_4, blockProd_8]; norm_num) m₂ h.symm
  · exact blockProd_ne_bracket (k := 4) (target := blockProd 8 2) (m₀ := 34)
      (by rw [blockProd_4, blockProd_8]; norm_num) (by rw [blockProd_4, blockProd_8]; norm_num) m₂ h.symm

private def p4Nat (m : ℕ) : ℕ := (m + 1) * (m + 2) * (m + 3) * (m + 4)

private def checkP6EqP4Brackets : List (ℕ × ℕ) → Bool
  | [] => true
  | (m₁, m₀) :: rest =>
      decide (p4Nat m₀ < p6Nat m₁ ∧ p6Nat m₁ < p4Nat (m₀ + 1)) && checkP6EqP4Brackets rest

private lemma checkP6EqP4Brackets_sound :
    ∀ (entries : List (ℕ × ℕ)) (m₁ : ℕ),
      checkP6EqP4Brackets entries = true →
      (∃ p ∈ entries, p.1 = m₁) →
      ∀ m₂ : ℕ, blockProd 6 m₁ ≠ blockProd 4 m₂
  | [], _, _, ⟨p, hp, _⟩, _ => by simp at hp
  | (a, m₀) :: rest, m₁, hchk, ⟨p, hp, hpm⟩, m₂ => by
      simp only [checkP6EqP4Brackets, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · have h1 : blockProd 4 m₀ < blockProd 6 a := by simpa [blockProd_4, blockProd_6, p4Nat] using hchk.1.1
        have h2 : blockProd 6 a < blockProd 4 (m₀ + 1) := by simpa [blockProd_4, blockProd_6, p4Nat] using hchk.1.2
        have hm_eq : a = m₁ := hpm
        rw [← hm_eq]
        exact (blockProd_ne_bracket h1 h2 m₂).symm
      · exact checkP6EqP4Brackets_sound rest m₁ hchk.2 ⟨p, hrest, hpm⟩ m₂

/-- Erdős 388 `(k₁, k₂) = (6, 4)` disjoint case is empty: no `m₁, m₂` with `m₁ + 6 ≤ m₂` satisfy
`∏_{i=1}^6 (m₁+i) = ∏_{j=1}^4 (m₂+j)`. (Sharpness of disjointness is witnessed by `m₁ = 1, m₂ = 6`.) -/
theorem erdos_388_k6_k4_impossible :
    ¬ ∃ (m₁ m₂ : ℕ), m₁ + 6 ≤ m₂ ∧
      (∏ i ∈ Finset.Icc 1 6, (m₁ + i)) = ∏ j ∈ Finset.Icc 1 4, (m₂ + j) := by
  rintro ⟨m₁, m₂, hdisj, h⟩
  change blockProd 6 m₁ = blockProd 4 m₂ at h
  by_cases hm21 : 21 ≤ m₁
  · have hp_eq : p6Nat m₁ = blockProd 4 m₂ := by
      simpa [blockProd_6] using h
    set v : ℕ := m₂ ^ 2 + 5 * m₂ + 5
    have hv_id : blockProd 4 m₂ + 1 = v ^ 2 := by
      rw [blockProd_4]; dsimp [v]; ring
    have hr1 := runge_v6_sq_eq m₁
    have hdiff : v6 m₁ ^ 2 = (16 * v) ^ 2 + 756 * m₁ ^ 2 + 5292 * m₁ + 9905 := by
      have h256 : (16 * v) ^ 2 = 256 * v ^ 2 := by ring
      linarith only [hp_eq, hv_id, hr1, h256]
    have hv_lt : 16 * v < v6 m₁ := by
      by_contra hle
      have : v6 m₁ ^ 2 ≤ (16 * v) ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
      omega
    have htail_lt : 756 * m₁ ^ 2 + 5292 * m₁ + 9906 < 2 * v6 m₁ := by
      have : 756 * m₁ ^ 2 + 5292 * m₁ + 9906 < 2 * (16 * m₁ ^ 3 + 168 * m₁ ^ 2 + 518 * m₁ + 441) := by
        nlinarith only [hm21]
      exact this
    have hv_sq_le : (16 * v) ^ 2 ≤ (v6 m₁ - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1pos : 1 ≤ v6 m₁ := by dsimp [v6]; omega
    have hid : (v6 m₁ - 1) ^ 2 + 2 * v6 m₁ = v6 m₁ ^ 2 + 1 := by
      zify [h1pos]
      ring
    linarith only [hdiff, htail_lt, hv_sq_le, hid]
  · have hm_lt21 : m₁ < 21 := not_le.mp hm21
    rcases eq_or_ne m₁ 1 with rfl | hne1
    · have h5040 : blockProd 6 1 = 5040 := by rw [blockProd_6]; norm_num [p6Nat]
      have hmono : 7920 ≤ blockProd 4 m₂ := by
        calc 7920 = blockProd 4 7 := by rw [blockProd_4]
          _ ≤ blockProd 4 m₂ := blockProd_mono 4 (by omega : 7 ≤ m₂)
      omega
    · let L : List (ℕ × ℕ) :=
        [(0, 2), (2, 9), (3, 13), (4, 17), (5, 21), (6, 26), (7, 30), (8, 35), (9, 41), (10, 46),
         (11, 52), (12, 57), (13, 63), (14, 70), (15, 76), (16, 83), (17, 89), (18, 96), (19, 103), (20, 110)]
      have hchk : checkP6EqP4Brackets L = true := by decide
      have hm_fin : ∀ x ∈ Finset.range 21, x ≠ 1 → L.any (fun p => p.1 == x) = true := by decide
      obtain ⟨p, hp_mem, hp_eq⟩ :=
        List.any_eq_true.mp (hm_fin m₁ (Finset.mem_range.mpr hm_lt21) hne1)
      have hmem : ∃ p ∈ L, p.1 = m₁ := ⟨p, hp_mem, beq_iff_eq.mp hp_eq⟩
      exact checkP6EqP4Brackets_sound L m₁ hchk hmem m₂ h

/-! ## Non-Vacuous Sanity Checks (Exact `Finset.Icc 1 k` Witnesses) -/

/-- Sanity Check 1 (Erdős 686): `N = 9, k = 3, n = 11, m = 25` (`26·27·28 / (12·13·14) = 9`). -/
theorem sanity_erdos_686_nine_witness :
    25 ≥ 11 + 3 ∧
      (9 : ℚ) = (∏ i ∈ Finset.Icc 1 3, ((25 + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 3, ((11 + i : ℕ) : ℚ)) := by
  refine ⟨by norm_num, ?_⟩
  norm_num [Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]

/-- Sanity Check 2 (Erdős 686): `N = 36, k = 2, n = 0, m = 7` (`8·9 / (1·2) = 36`). -/
theorem sanity_erdos_686_thirtysix_k2_witness :
    7 ≥ 0 + 2 ∧
      (36 : ℚ) = (∏ i ∈ Finset.Icc 1 2, ((7 + i : ℕ) : ℚ)) / (∏ i ∈ Finset.Icc 1 2, ((0 + i : ℕ) : ℚ)) := by
  refine ⟨by norm_num, ?_⟩
  norm_num [Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]

/-- Sanity Check 3 (Erdős 388 MacLeod witness): `8·9·10·11·12·13·14 = 63·64·65·66 = 17297280`. -/
theorem sanity_erdos_388_macleod_witness :
    3 < 7 ∧ 3 < 4 ∧ 7 + 7 ≤ 62 ∧
      (∏ i ∈ Finset.Icc 1 7, (7 + i)) = ∏ j ∈ Finset.Icc 1 4, (62 + j) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]

/-- Sanity Check 4 (Erdős 388 `(6, 4)` Overlap Sharpness):
`2·3·4·5·6·7 = 7·8·9·10 = 5040` at `m₁ = 1, m₂ = 6` (`m₁ + 6 = 7 > 6 = m₂`), proving disjointness
`m₁ + 6 ≤ m₂` is sharp in `erdos_388_k6_k4_impossible`. -/
theorem sanity_erdos_388_k6_k4_overlap_sharp :
    (∏ i ∈ Finset.Icc 1 6, (1 + i)) = ∏ j ∈ Finset.Icc 1 4, (6 + j) := by
  norm_num [Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]

end ErdosConsecutiveProductsRunge
