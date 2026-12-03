import Mathlib.Tactic

/-!
# Unconditional Structural Barriers for Open Erdős Covering & Coloring Problems (`Erdős #273` & `Erdős #617`)

Using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`, `0 sorry`,
`0 warnings`, and zero `native_decide`.

## Main Theorems

### Part I: Erdős #273 (Strict Covering Systems with Moduli `p - 1`, `p ≥ 5` Prime)
1. **`covering_system_reciprocal_sum_ge_one`:**
   Every finite covering system `S` of `ℤ` satisfies `1 ≤ ∑ c ∈ S, (1 : ℚ) / c.2`.
2. **`covering_system_even_moduli_parity_split`:**
   If every modulus in a covering system `S` is even (as holds for all `p - 1` with `p ≥ 3` odd prime),
   then both the even-residue and odd-residue subfamilies have reciprocal sum at least `1 / 2`.
3. **`erdos273_no_covering_primes_le_67` & `erdos273_must_use_prime_ge_71`:**
   No distinct-moduli covering system of `ℤ` can be built from moduli `p - 1` using only primes
   `5 ≤ p ≤ 67` (since `∑_{5 ≤ p ≤ 67} 1/(p - 1) = 42085271 / 42120060 < 1`); any solution to
   Erdős #273 must use at least one prime `p ≥ 71`.
4. **`sanity_classic_covering_system`:**
   Verifies Erdős's classic 1950 covering system `{(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)}` (`p ∈ {3, 5, 7, 13}`).

### Part II: Erdős #617 (Sharpness Witnesses & Circulant Structural Barriers)
1. **`erdos617_r2_K5_balanced_witness` & `erdos617_r3_K9_balanced_witness`:**
   Explicit balanced edge colorings of `K₅` (`r = 2`, `n = 2² + 1`, boundary sharpness showing
   `r ≥ 3` is necessary) and `K₉` (`r = 3`, `n = 3²`, sharpness showing `r² + 1` is tight).
2. **`erdos617_circulant_zero_reduction`:**
   Any `ZMod n`-circulant coloring has a missing-color `K_{r+1}` iff it has a `0`-containing one.
3. **`erdos617_r3_circulant_impossible`:**
   No symmetric `ZMod 10`-circulant `3`-coloring of `K₁₀` can avoid a missing-color `K₄`
   (proved uniformly via `{0, 2, 4, 6} ⊆ ZMod 10`).
-/

namespace ErdosStructuralBarriers

open scoped BigOperators

/-! ## Part I: Erdős #273 Covering-System Structural Barriers -/

/-- A finite covering system of `ℤ` given by residue-modulus pairs `(a, m) ∈ ℤ × ℕ` with `m > 0`. -/
def IsCoveringSystem (S : Finset (ℤ × ℕ)) : Prop :=
  (∀ c ∈ S, 0 < c.2) ∧ ∀ x : ℤ, ∃ c ∈ S, (c.2 : ℤ) ∣ (x - c.1)

private def coverSet (M : ℕ) (c : ℤ × ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun n => (c.2 : ℤ) ∣ ((n : ℤ) - c.1))

private lemma mod_eq_of_int_dvd_sub {n₁ n₂ m : ℕ} (hm : 0 < m) (h : (m : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)) :
    n₁ % m = n₂ % m := by
  have hze : ((n₁ : ℤ) % m) = ((n₂ : ℤ) % m) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  have hcast : ((n₁ % m : ℕ) : ℤ) = ((n₂ % m : ℕ) : ℤ) := by
    simpa [Int.natCast_emod] using hze
  have _ := hm
  exact_mod_cast hcast

private lemma coverSet_card_le {M : ℕ} (c : ℤ × ℕ) (hm : 0 < c.2) (hdvd : c.2 ∣ M) :
    (coverSet M c).card ≤ M / c.2 := by
  have h_maps : ∀ n ∈ coverSet M c, n / c.2 ∈ Finset.range (M / c.2) := by
    intro n hn
    have hlt : n < M := (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    rw [Finset.mem_range]
    by_contra hge
    have hle : M / c.2 ≤ n / c.2 := not_lt.mp hge
    have hmul : M ≤ c.2 * (n / c.2) := by
      calc M = c.2 * (M / c.2) := (Nat.mul_div_cancel' hdvd).symm
        _ ≤ c.2 * (n / c.2) := Nat.mul_le_mul_left c.2 hle
    have hdiv_le : c.2 * (n / c.2) ≤ n := Nat.mul_div_le n c.2
    omega
  have h_inj : Set.InjOn (fun n => n / c.2) (coverSet M c) := by
    intro n₁ hn₁ n₂ hn₂ hdiv_eq
    dsimp only at hdiv_eq
    have hd1 : (c.2 : ℤ) ∣ (n₁ : ℤ) - c.1 := (Finset.mem_filter.mp hn₁).2
    have hd2 : (c.2 : ℤ) ∣ (n₂ : ℤ) - c.1 := (Finset.mem_filter.mp hn₂).2
    have hd12 : (c.2 : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
      have hsub : (n₁ : ℤ) - (n₂ : ℤ) = ((n₁ : ℤ) - c.1) - ((n₂ : ℤ) - c.1) := by ring
      rw [hsub]
      exact dvd_sub hd1 hd2
    have hmod := mod_eq_of_int_dvd_sub hm hd12
    calc n₁ = c.2 * (n₁ / c.2) + n₁ % c.2 := (Nat.div_add_mod n₁ c.2).symm
      _ = c.2 * (n₂ / c.2) + n₂ % c.2 := by rw [hdiv_eq, hmod]
      _ = n₂ := Nat.div_add_mod n₂ c.2
  calc (coverSet M c).card
      ≤ (Finset.range (M / c.2)).card := Finset.card_le_card_of_injOn (fun n => n / c.2) h_maps h_inj
    _ = M / c.2 := Finset.card_range (M / c.2)

private lemma nat_le_sum_to_rat_sum (T : Finset (ℤ × ℕ)) (M K : ℕ) (hM : 0 < M)
    (hdiv : ∀ c ∈ T, c.2 ∣ M) (hpos : ∀ c ∈ T, 0 < c.2)
    (hle : K ≤ ∑ c ∈ T, M / c.2) :
    (K : ℚ) / (M : ℚ) ≤ ∑ c ∈ T, (1 : ℚ) / (c.2 : ℚ) := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have hq : (K : ℚ) ≤ ∑ c ∈ T, ((M / c.2 : ℕ) : ℚ) := by
    exact_mod_cast hle
  have hsum_eq : ∑ c ∈ T, ((M / c.2 : ℕ) : ℚ) = (M : ℚ) * ∑ c ∈ T, (1 : ℚ) / (c.2 : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc_pos : (0 : ℚ) < (c.2 : ℚ) := by exact_mod_cast hpos c hc
    have hmul : c.2 * (M / c.2) = M := Nat.mul_div_cancel' (hdiv c hc)
    have hcast : ((c.2 : ℚ) * ((M / c.2 : ℕ) : ℚ)) = (M : ℚ) := by exact_mod_cast hmul
    field_simp [hc_pos.ne']
    linarith [hcast]
  rw [hsum_eq] at hq
  exact (div_le_iff₀' hM_pos).mpr hq

/-- **Covering System Density Lower Bound:**
For any finite covering system `S` of `ℤ`, `1 ≤ ∑ c ∈ S, (1 : ℚ) / c.2`. -/
theorem covering_system_reciprocal_sum_ge_one {S : Finset (ℤ × ℕ)} (hcov : IsCoveringSystem S) :
    (1 : ℚ) ≤ ∑ c ∈ S, (1 : ℚ) / (c.2 : ℚ) := by
  rcases hcov with ⟨hpos, hcover⟩
  let M : ℕ := ∏ c ∈ S, c.2
  have hM_pos : 0 < M := Finset.prod_pos fun c hc => hpos c hc
  have hM_dvd : ∀ c ∈ S, c.2 ∣ M := fun c hc => Finset.dvd_prod_of_mem Prod.snd hc
  have hsub : Finset.range M ⊆ S.biUnion (coverSet M) := by
    intro n hn
    obtain ⟨c, hcS, hc_dvd⟩ := hcover (n : ℤ)
    exact Finset.mem_biUnion.mpr ⟨c, hcS, Finset.mem_filter.mpr ⟨hn, hc_dvd⟩⟩
  have hcard : M ≤ ∑ c ∈ S, M / c.2 := by
    calc M = (Finset.range M).card := (Finset.card_range M).symm
      _ ≤ (S.biUnion (coverSet M)).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ S, (coverSet M c).card := Finset.card_biUnion_le
      _ ≤ ∑ c ∈ S, M / c.2 :=
          Finset.sum_le_sum fun c hc => coverSet_card_le c (hpos c hc) (hM_dvd c hc)
  have hrat := nat_le_sum_to_rat_sum S M M hM_pos hM_dvd hpos hcard
  have hM_q_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
  simpa [div_self hM_q_pos.ne'] using hrat

/-- **Parity-Split Density Barrier for Even-Moduli Covering Systems:**
If every modulus in `S` is even (as in Erdős #273, where every modulus `p - 1` with `p ≥ 3` is even),
then both the even-residue and odd-residue parts satisfy `1/2 ≤ ∑ 1 / m_i`. -/
theorem covering_system_even_moduli_parity_split {S : Finset (ℤ × ℕ)}
    (hcov : IsCoveringSystem S) (heven : ∀ c ∈ S, 2 ∣ c.2) :
    (1 / 2 : ℚ) ≤ ∑ c ∈ S.filter (fun c => 2 ∣ c.1), (1 : ℚ) / (c.2 : ℚ) ∧
      (1 / 2 : ℚ) ≤ ∑ c ∈ S.filter (fun c => ¬ 2 ∣ c.1), (1 : ℚ) / (c.2 : ℚ) := by
  classical
  rcases hcov with ⟨hpos, hcover⟩
  obtain ⟨c₀, hc₀, _⟩ := hcover 0
  let M : ℕ := ∏ c ∈ S, c.2
  have hM_pos : 0 < M := Finset.prod_pos fun c hc => hpos c hc
  have hM_dvd : ∀ c ∈ S, c.2 ∣ M := fun c hc => Finset.dvd_prod_of_mem Prod.snd hc
  have h2_dvd_M : 2 ∣ M := dvd_trans (heven c₀ hc₀) (hM_dvd c₀ hc₀)
  let L : ℕ := M / 2
  have hM_eq : M = 2 * L := (Nat.mul_div_cancel' h2_dvd_M).symm
  let S_even := S.filter (fun c => 2 ∣ c.1)
  let S_odd := S.filter (fun c => ¬ 2 ∣ c.1)
  let E := (Finset.range L).image (fun k => 2 * k)
  let O := (Finset.range L).image (fun k => 2 * k + 1)
  have hE_card : E.card = L := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  have hO_card : O.card = L := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  have hE_sub : E ⊆ S_even.biUnion (coverSet M) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    obtain ⟨c, hcS, hc_dvd⟩ := hcover ((2 * k : ℕ) : ℤ)
    have h2_dvd_c1 : (2 : ℤ) ∣ c.1 := by
      have h2m : (2 : ℤ) ∣ (c.2 : ℤ) := Int.natCast_dvd_natCast.mpr (heven c hcS)
      have h2sub : (2 : ℤ) ∣ ((2 * k : ℕ) : ℤ) - c.1 := dvd_trans h2m hc_dvd
      have h2k : (2 : ℤ) ∣ ((2 * k : ℕ) : ℤ) := ⟨(k : ℤ), by push_cast; ring⟩
      have hsub : c.1 = ((2 * k : ℕ) : ℤ) - (((2 * k : ℕ) : ℤ) - c.1) := by ring
      rw [hsub]
      exact dvd_sub h2k h2sub
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, h2_dvd_c1⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hM_eq]; exact by have := Finset.mem_range.mp hk; omega), hc_dvd⟩
  have hO_sub : O ⊆ S_odd.biUnion (coverSet M) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    obtain ⟨c, hcS, hc_dvd⟩ := hcover ((2 * k + 1 : ℕ) : ℤ)
    have h2_ndvd_c1 : ¬ (2 : ℤ) ∣ c.1 := by
      intro h2c1
      have h2m : (2 : ℤ) ∣ (c.2 : ℤ) := Int.natCast_dvd_natCast.mpr (heven c hcS)
      have h2sub : (2 : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ) - c.1 := dvd_trans h2m hc_dvd
      have h2odd : (2 : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ) := by
        have hadd : ((2 * k + 1 : ℕ) : ℤ) = (((2 * k + 1 : ℕ) : ℤ) - c.1) + c.1 := by ring
        rw [hadd]
        exact dvd_add h2sub h2c1
      omega
    refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, h2_ndvd_c1⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hM_eq]; exact by have := Finset.mem_range.mp hk; omega), hc_dvd⟩
  have hE_le : L ≤ ∑ c ∈ S_even, M / c.2 := by
    calc L = E.card := hE_card.symm
      _ ≤ (S_even.biUnion (coverSet M)).card := Finset.card_le_card hE_sub
      _ ≤ ∑ c ∈ S_even, (coverSet M c).card := Finset.card_biUnion_le
      _ ≤ ∑ c ∈ S_even, M / c.2 := Finset.sum_le_sum fun c hc => by
          have hcS := (Finset.mem_filter.mp hc).1
          exact coverSet_card_le c (hpos c hcS) (hM_dvd c hcS)
  have hO_le : L ≤ ∑ c ∈ S_odd, M / c.2 := by
    calc L = O.card := hO_card.symm
      _ ≤ (S_odd.biUnion (coverSet M)).card := Finset.card_le_card hO_sub
      _ ≤ ∑ c ∈ S_odd, (coverSet M c).card := Finset.card_biUnion_le
      _ ≤ ∑ c ∈ S_odd, M / c.2 := Finset.sum_le_sum fun c hc => by
          have hcS := (Finset.mem_filter.mp hc).1
          exact coverSet_card_le c (hpos c hcS) (hM_dvd c hcS)
  have hM_q_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
  have hhalf : (L : ℚ) / (M : ℚ) = (1 / 2 : ℚ) := by
    have hMq : (M : ℚ) = 2 * (L : ℚ) := by exact_mod_cast hM_eq
    have hL_ne : (L : ℚ) ≠ 0 := by linarith
    rw [hMq]
    field_simp [hL_ne]
  refine ⟨?_, ?_⟩
  · have := nat_le_sum_to_rat_sum S_even M L hM_pos
      (fun c hc => hM_dvd c (Finset.mem_filter.mp hc).1)
      (fun c hc => hpos c (Finset.mem_filter.mp hc).1) hE_le
    rwa [hhalf] at this
  · have := nat_le_sum_to_rat_sum S_odd M L hM_pos
      (fun c hc => hM_dvd c (Finset.mem_filter.mp hc).1)
      (fun c hc => hpos c (Finset.mem_filter.mp hc).1) hO_le
    rwa [hhalf] at this

private def moduli5to67 : Finset ℕ :=
  {4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60, 66}

private lemma mem_moduli5to67_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp67 : p ≤ 67) :
    p - 1 ∈ moduli5to67 := by
  interval_cases p <;> first | exact absurd hp (by decide) | decide

/-- **Erdős #273 Threshold Barrier (`p ≤ 67` Impossible):**
No distinct-moduli covering system of `ℤ` can use only moduli `p - 1` with primes `5 ≤ p ≤ 67`,
because `∑_{5 ≤ p ≤ 67} 1/(p - 1) = 42085271 / 42120060 < 1`. -/
theorem erdos273_no_covering_primes_le_67 {S : Finset (ℤ × ℕ)}
    (hcov : IsCoveringSystem S)
    (hinj : (S : Set (ℤ × ℕ)).InjOn Prod.snd)
    (hmod : ∀ c ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ≤ 67 ∧ c.2 = p - 1) : False := by
  have hge := covering_system_reciprocal_sum_ge_one hcov
  have himg_eq : ∑ c ∈ S, (1 : ℚ) / (c.2 : ℚ) = ∑ m ∈ S.image Prod.snd, (1 : ℚ) / (m : ℚ) :=
    (Finset.sum_image (f := fun m : ℕ => (1 : ℚ) / (m : ℚ)) hinj).symm
  have hsub : S.image Prod.snd ⊆ moduli5to67 := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨c, hcS, rfl⟩
    rcases hmod c hcS with ⟨p, hp, hp5, hp67, hcm⟩
    rw [hcm]
    exact mem_moduli5to67_of_prime hp hp5 hp67
  have hle_mod : ∑ m ∈ S.image Prod.snd, (1 : ℚ) / (m : ℚ) ≤ ∑ m ∈ moduli5to67, (1 : ℚ) / (m : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
  have hsum_lt : ∑ m ∈ moduli5to67, (1 : ℚ) / (m : ℚ) < 1 := by
    unfold moduli5to67
    simp
    norm_num
  linarith

/-- **Erdős #273 Sharp Prime Barrier (`p ≥ 71` Required):**
Any distinct-moduli covering system of `ℤ` whose moduli are all of the form `p - 1` with
primes `p ≥ 5` must include at least one prime `p ≥ 71`. -/
theorem erdos273_must_use_prime_ge_71 {S : Finset (ℤ × ℕ)}
    (hcov : IsCoveringSystem S)
    (hinj : (S : Set (ℤ × ℕ)).InjOn Prod.snd)
    (hmod : ∀ c ∈ S, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ c.2 = p - 1) :
    ∃ c ∈ S, ∃ p : ℕ, p.Prime ∧ 71 ≤ p ∧ c.2 = p - 1 := by
  by_contra hnone
  push Not at hnone
  refine erdos273_no_covering_primes_le_67 hcov hinj fun c hc => ?_
  rcases hmod c hc with ⟨p, hp, hp5, hcm⟩
  refine ⟨p, hp, hp5, ?_, hcm⟩
  by_contra hgt
  have hp68 : 68 ≤ p := not_le.mp hgt
  have h71 : p = 68 ∨ p = 69 ∨ p = 70 ∨ 71 ≤ p := by omega
  rcases h71 with rfl | rfl | rfl | hp71
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact hnone c hc p hp hp71 hcm

/-- **Sanity Check (Erdős 1950 Covering System):**
The classic system `{(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)}` covers `ℤ` (using `p - 1` for
`p ∈ {3, 5, 7, 13}` and `m = 3`). -/
theorem sanity_classic_covering_system :
    IsCoveringSystem ({(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)} : Finset (ℤ × ℕ)) := by
  refine ⟨by decide, fun x => ?_⟩
  have hmod : x % 12 = 0 ∨ x % 12 = 1 ∨ x % 12 = 2 ∨ x % 12 = 3 ∨
      x % 12 = 4 ∨ x % 12 = 5 ∨ x % 12 = 6 ∨ x % 12 = 7 ∨
      x % 12 = 8 ∨ x % 12 = 9 ∨ x % 12 = 10 ∨ x % 12 = 11 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · exact ⟨(0, 2), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(1, 4), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(0, 2), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(0, 3), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(0, 2), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(5, 6), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(0, 2), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(7, 12), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(0, 2), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(0, 3), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(0, 2), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩
  · exact ⟨(5, 6), by decide, Int.dvd_iff_emod_eq_zero.mpr (by dsimp only; omega)⟩

/-! ## Part II: Erdős #617 Balanced-Coloring Witnesses & Circulant Barriers -/

/-- Exact formalization of Erdős #617's target property: there exists an `(r + 1)`-clique missing some color `k`. -/
def HasMissingColorClique {V : Type} [DecidableEq V] {r : ℕ} (coloring : Sym2 V → Fin r) : Prop :=
  ∃ (S : Finset V) (k : Fin r), S.card = r + 1 ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k

private def pentagonColor (x y : Fin 5) : Fin 2 :=
  if (x - y).val = 1 ∨ (x - y).val = 4 then 0 else 1

private lemma pentagonColor_symm (x y : Fin 5) : pentagonColor x y = pentagonColor y x := by
  fin_cases x <;> fin_cases y <;> decide

/-- **Boundary Sharpness (`r = 2`, `K₅ = K_{2²+1}`):**
The hypothesis `r ≥ 3` in Erdős #617 is sharp: `K₅` admits a `2`-coloring in which every triangle
uses both colors (proved directly via the 5-cycle / pentagram decomposition). -/
theorem erdos617_r2_K5_balanced_witness :
    ∃ coloring : Sym2 (Fin 5) → Fin 2, ¬ HasMissingColorClique coloring := by
  refine ⟨Sym2.lift ⟨pentagonColor, pentagonColor_symm⟩, ?_⟩
  rintro ⟨S, k, hcard, hmiss⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have hok : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → ∀ col : Fin 2,
      pentagonColor x y = col ∨ pentagonColor x z = col ∨ pentagonColor y z = col := by decide
  rcases hok a b c hab hac hbc k with h1 | h2 | h3
  · exact hmiss a (by simp) b (by simp) hab (by simpa [Sym2.lift_mk] using h1)
  · exact hmiss a (by simp) c (by simp) hac (by simpa [Sym2.lift_mk] using h2)
  · exact hmiss b (by simp) c (by simp) hbc (by simpa [Sym2.lift_mk] using h3)

private def gridColor (u v : Fin 3 × Fin 3) : Fin 3 :=
  if u.2 = v.2 then 0 else if u.1 = v.1 then 1 else 2

private lemma gridColor_symm (u v : Fin 3 × Fin 3) : gridColor u v = gridColor v u := by
  dsimp [gridColor]
  by_cases h2 : u.2 = v.2
  · simp [h2]
  · have h2' : v.2 ≠ u.2 := Ne.symm h2
    simp only [h2, h2', ↓reduceIte]
    by_cases h1 : u.1 = v.1 <;> simp [h1, eq_comm]

/-- **Vertex-Count Sharpness (`r = 3`, `K₉ = K_{3²}`):**
Replacing `r² + 1` by `r²` fails for `r = 3`: the `3 × 3` grid `3`-coloring of `K₉` ensures every
`4`-clique contains horizontal (`0`), vertical (`1`), and diagonal (`2`) edges. -/
theorem erdos617_r3_K9_balanced_witness :
    ∃ coloring : Sym2 (Fin 3 × Fin 3) → Fin 3, ¬ HasMissingColorClique coloring := by
  refine ⟨Sym2.lift ⟨gridColor, gridColor_symm⟩, ?_⟩
  rintro ⟨S, k, hcard, hmiss⟩
  have hm' : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → gridColor u v ≠ k := fun u hu v hv huv => by
    simpa [Sym2.lift_mk] using hmiss u hu v hv huv
  fin_cases k
  · have hcard_lt : (Finset.univ : Finset (Fin 3)).card < S.card := by simp [hcard]
    obtain ⟨u, hu, v, hv, huv, heq2⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (fun x _ => Finset.mem_univ x.2)
    have hc0 : gridColor u v = 0 := by simp [gridColor, heq2]
    exact absurd hc0 (hm' u hu v hv huv)
  · have hcard_lt : (Finset.univ : Finset (Fin 3)).card < S.card := by simp [hcard]
    obtain ⟨u, hu, v, hv, huv, heq1⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (fun x _ => Finset.mem_univ x.1)
    have hc1 : gridColor u v = 1 := by
      have hne2 : u.2 ≠ v.2 := fun h2 => huv (Prod.ext heq1 h2)
      simp [gridColor, hne2, heq1]
    exact absurd hc1 (hm' u hu v hv huv)
  · have hcard_lt2 : (Finset.univ : Finset (Fin 3)).card < S.card := by simp [hcard]
    obtain ⟨u, hu, v, hv, huv, heq2⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt2
      (fun x _ => Finset.mem_univ x.2)
    have hnot_all_row : ∃ w ∈ S, w.2 ≠ u.2 := by
      by_contra hall
      push Not at hall
      have hsub : S ⊆ (Finset.univ : Finset (Fin 3)).image (fun i => (i, u.2)) := fun x hx =>
        Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, Prod.ext rfl (hall x hx).symm⟩
      have hle := Finset.card_le_card hsub
      have himg : ((Finset.univ : Finset (Fin 3)).image (fun i => (i, u.2))).card ≤ 3 := by
        simpa using Finset.card_image_le (f := fun i : Fin 3 => (i, u.2)) (s := Finset.univ)
      omega
    obtain ⟨w, hw, hw2⟩ := hnot_all_row
    by_cases hwu1 : w.1 = u.1
    · have hwv1 : w.1 ≠ v.1 := by
        intro h
        have : u.1 = v.1 := hwu1.symm.trans h
        exact huv (Prod.ext this heq2)
      have hwv2 : w.2 ≠ v.2 := by rw [← heq2]; exact hw2
      have hc2 : gridColor w v = 2 := by simp [gridColor, hwv2, hwv1]
      exact absurd hc2 (hm' w hw v hv (fun h => hwv2 (congrArg Prod.snd h)))
    · have hc2 : gridColor u w = 2 := by simp [gridColor, hw2.symm, Ne.symm hwu1]
      exact absurd hc2 (hm' u hu w hw (fun h => hw2 (congrArg Prod.snd h.symm)))

/-- Circulant coloring on `ZMod n` induced by a symmetric distance coloring `f : ZMod n → Fin r`. -/
def circulantColoring {n r : ℕ} (f : ZMod n → Fin r) (hf : ∀ d, f (-d) = f d) :
    Sym2 (ZMod n) → Fin r :=
  Sym2.lift ⟨fun u v => f (u - v), fun u v => by dsimp only; rw [← neg_sub v u, hf (v - u)]⟩

/-- **Circulant Zero-Normalization Reduction:**
A `ZMod n`-circulant coloring has a missing-color `(r + 1)`-clique iff it has one containing `0`. -/
theorem erdos617_circulant_zero_reduction {n r : ℕ} (f : ZMod n → Fin r)
    (hf : ∀ d, f (-d) = f d) :
    HasMissingColorClique (circulantColoring f hf) ↔
      ∃ (S : Finset (ZMod n)) (k : Fin r), (0 : ZMod n) ∈ S ∧ S.card = r + 1 ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → circulantColoring f hf s(u, v) ≠ k := by
  constructor
  · rintro ⟨S, k, hcard, hmiss⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨x₀, hx₀⟩
    let S' : Finset (ZMod n) := S.image (fun x => x - x₀)
    refine ⟨S', k, Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩, ?_, ?_⟩
    · rw [Finset.card_image_of_injective S (fun a b hab => by exact sub_left_inj.mp hab), hcard]
    · intro u' hu' v' hv' huv'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => huv' (by rw [h])
      have hdiff : (u - x₀) - (v - x₀) = u - v := by ring
      have hcol : circulantColoring f hf s(u - x₀, v - x₀) = circulantColoring f hf s(u, v) := by
        simp [circulantColoring, hdiff]
      rw [hcol]
      exact hmiss u hu v hv huv
  · rintro ⟨S, k, _, hcard, hmiss⟩
    exact ⟨S, k, hcard, hmiss⟩

/-- **Circulant Impossibility for `r = 3` (`K₁₀`):**
Every symmetric `ZMod 10`-circulant `3`-coloring of `K₁₀` has a missing-color `K₄`,
proved uniformly via `S = {0, 2, 4, 6}` (whose edge differences lie in `{±2, ±4}`). -/
theorem erdos617_r3_circulant_impossible (f : ZMod 10 → Fin 3) (hf : ∀ d, f (-d) = f d) :
    HasMissingColorClique (circulantColoring f hf) := by
  let S : Finset (ZMod 10) := {0, 2, 4, 6}
  have hcard : S.card = 4 := by decide
  have hcol_ne : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f (u - v) = f 2 ∨ f (u - v) = f 4 := by
    intro u hu v hv huv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl (by rw [show (0 : ZMod 10) - 2 = -2 by decide, hf 2])
    · exact Or.inr (by rw [show (0 : ZMod 10) - 4 = -4 by decide, hf 4])
    · exact Or.inr (by rw [show (0 : ZMod 10) - 6 = 4 by decide])
    · exact Or.inl (by rw [show (2 : ZMod 10) - 0 = 2 by decide])
    · exact absurd rfl huv
    · exact Or.inl (by rw [show (2 : ZMod 10) - 4 = -2 by decide, hf 2])
    · exact Or.inr (by rw [show (2 : ZMod 10) - 6 = -4 by decide, hf 4])
    · exact Or.inr (by rw [show (4 : ZMod 10) - 0 = 4 by decide])
    · exact Or.inl (by rw [show (4 : ZMod 10) - 2 = 2 by decide])
    · exact absurd rfl huv
    · exact Or.inl (by rw [show (4 : ZMod 10) - 6 = -2 by decide, hf 2])
    · exact Or.inr (by rw [show (6 : ZMod 10) - 0 = -4 by decide, hf 4])
    · exact Or.inr (by rw [show (6 : ZMod 10) - 2 = 4 by decide])
    · exact Or.inl (by rw [show (6 : ZMod 10) - 4 = 2 by decide])
    · exact absurd rfl huv
  have hex_all : ∀ a b : Fin 3, ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by decide
  obtain ⟨k, hk2, hk4⟩ := hex_all (f 2) (f 4)
  refine ⟨S, k, hcard, fun u hu v hv huv => ?_⟩
  simp only [circulantColoring, Sym2.lift_mk]
  rcases hcol_ne u hu v hv huv with h2 | h4
  · rw [h2]; exact hk2.symm
  · rw [h4]; exact hk4.symm

end ErdosStructuralBarriers
