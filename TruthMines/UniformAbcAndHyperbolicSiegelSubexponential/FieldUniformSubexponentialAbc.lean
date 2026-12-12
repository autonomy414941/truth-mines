import TruthMines.NumberFieldSubexponentialAbc.ArcsAndPrimes
import TruthMines.NumberFieldSubexponentialAbc.SubexponentialBound
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.BlichfeldtShellAndIdealLattice

/-!
# Field-Uniform Discriminant-Polynomial Sub-Exponential `abc` Inequality Across Number Fields

This module proves an unconditional **field-uniform** sub-exponential `abc` bound across all
algebraic number fields `F` of bounded degree `[F : ℚ] ≤ d_max`, with **explicit polynomial
discriminant dependence** and **zero dependence on class number `h_F` or unit regulator `R_F`**:

$$\log^+ h_F(x) \;\le\; C(d_{\max}) \cdot
  \left(\frac{\log |\mathrm{discr}(F)|}{[F : \mathbb{Q}]} +
    \frac{R_0 \log \log R_0}{\log R_0}\right), \qquad R_0 = \max\bigl(r_F(x),\, 16\bigr),$$

equivalently

$$h_F(x) \;\le\; |\mathrm{discr}(F)|^{C(d_{\max}) / [F : \mathbb{Q}]} \cdot
  \exp\!\left(C(d_{\max}) \, \frac{R_0 \log \log R_0}{\log R_0}\right).$$

Compared against Győry–Le Fourn (*Acta Arithmetica* 214, 2024, Theorems A, B, E) and
`TruthMines.NumberFieldSubexponentialAbc`:
1. **Elimination of `fieldExponent F = h_F * w_F` and `Units.fundSystem F`**:
   `extract_exponent_one_proximity_data` works directly at `y = abcInvolution x` (exponent `1`),
   replacing `[F : ℚ] * log (8 * fieldExponent F)` by `[F : ℚ] * log 8`.
2. **Place-by-Place Projective Tuple Height Bound (`logHeight_pastenPsi_discriminant_free_le`)**:
   Evaluates `NumberField.mulHeight_eq` directly on `pastenPsi m q v_vec y ϖ` using the cancelled
   remainder-ideal ratios `ϖ_i = Γ_{j_i} / Γ_{j_*}` from `exists_fractional_power_lattice_approx`,
   dropping negative archimedean Minkowski slacks `-δ_arch(j_i, w) < 0` and isolating the single
   reference slack `δ_arch(j_*, w) ≤ n * log 3 + (1 / 2) * log |discr F|`.
3. **Field-Uniform Degree-Only Constants (`uniformAbcConst d_max`)**:
   Proves `uniform_number_field_abc_posLog_bound`, `uniform_number_field_abc_discriminant_polynomial`,
   and the homogeneous `a + b = c` triple theorem `uniform_number_field_abc_triple_bound` across all
   number fields `F` with `Module.finrank ℚ F ≤ d_max`.
4. **Full-Torus Uniform `ℓ¹`-Ball Covering Lower Bound (`torus_l1_ball_covering_lower_bound`)**:
   Proves via a measure-free finite grid injection (as the unweighted periodic wrap-around
   ball-covering companion to `weighted_torus_l1_partition_card_ge` in
   `TruthMines.AbcSingleCenterPadeBarrier.SimplicialAndTorusGeometry`) that covering **every** point
   of `[0, 1)^r` modulo `ℤ^r` by `N` flat-torus wrap-around `ℓ¹`-balls of radius `R > 0` requires
   `r! ≤ N * (2 R)^r` (hence `N ≥ (m / (2 e))^r` at average radius `R / r = 1 / m`). This applies to
   uniform full-torus `ℓ¹`-ball covering schemes quantifying over all `x ∈ [0, 1)^r`; it does not
   rule out approximation methods that exploit arithmetic structure of actual valuation orbits
   without covering the entire torus.
-/

set_option autoImplicit false

namespace TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

open scoped Classical Finset BigOperators NumberField nonZeroDivisors
open NumberField MeasureTheory
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: Discriminant-Free Exponent-1 Adelic Proximity Extraction -/

/-- **Exponent-1 Adelic Proximity Extraction Theorem**:
For any `x ∈ K \ {0, 1}`, scale `d ≥ 1`, and radical bound `logarithmicRadical x ≤ W`, extracts
active finite places `S_fin`, positive integer exponents `e_fin : FinitePlace K → ℕ`, and
archimedean weights `g_arch : InfinitePlace K → ℝ` directly for `y = abcInvolution x` (with zero
class-number or torsion-exponent power), capturing `Height.logHeight₁ x / d` up to
`[K : ℚ] * W + [K : ℚ] * Real.log 8`. -/
theorem extract_exponent_one_proximity_data {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    {W : ℝ} (hW_rad : logarithmicRadical x ≤ W)
    {d : ℕ} (hd : 1 ≤ d) :
    let y : K := abcInvolution x
    let n_K : ℝ := (Module.finrank ℚ K : ℝ)
    ∃ (S_fin : Finset (FinitePlace K))
      (e_fin : FinitePlace K → ℕ)
      (g_arch : InfinitePlace K → ℝ),
      (∀ v ∈ S_fin, (1 : ℝ) < v x) ∧
      (∀ v ∈ S_fin, 1 ≤ e_fin v) ∧
      (∀ v ∈ S_fin,
        0 < (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹ ∧
          (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹ ≤ 1) ∧
      (∑ v ∈ S_fin,
          -Real.log ((((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹)) =
        (∑ v ∈ S_fin,
          (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ∧
      (∀ v ∈ S_fin, v y = 1 ∧
        ∀ q : ℕ, q ≤ d →
          v (y - 1) ≤ ((((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹) ^ q) ∧
      (∀ w : InfinitePlace K, 0 ≤ g_arch w) ∧
      (∀ w : InfinitePlace K, 0 < g_arch w →
        1 / 2 ≤ w y ∧ w y ≤ 2 ∧
          ∀ q : ℕ, q ≤ d → w (y - 1) ≤ Real.exp (-(q : ℝ) * g_arch w)) ∧
      Height.logHeight₁ x / (d : ℝ) - n_K * W - n_K * Real.log 8 ≤
        (∑ v ∈ S_fin,
            (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) ∧
      (∑ v ∈ S_fin,
          (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
        (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) ≤
          Height.logHeight₁ x / (d : ℝ) := by
  intro y n_K
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let ord_x : FinitePlace K → ℤ :=
    fun v => FractionalIdeal.count K v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)
  let k_v : FinitePlace K → ℕ := fun v => (-ord_x v).toNat
  have hvx_gt :
      ∀ v : FinitePlace K, (1 : ℝ) < v x →
        v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (k_v v) ∧
        Real.posLog (v x) =
          (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ∧
        v y = 1 ∧
        v (y - 1) = (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v v))⁻¹ := by
    intro v hvx
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := zero_lt_one.trans hgt
    have hv_eq := finitePlace_eq_absNorm_zpow_neg_count v hx0
    change v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ord_x v) at hv_eq
    have hneg_pos : 0 < -ord_x v := by
      by_contra hle
      push Not at hle
      have h1 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ord_x v) ≤ 1 :=
        zpow_le_one_of_nonpos₀ hgt.le hle
      linarith [hv_eq]
    have hkv_cast : ((k_v v : ℕ) : ℤ) = -ord_x v := Int.toNat_of_nonneg hneg_pos.le
    have hvx_pow : v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (k_v v) := by
      rw [hv_eq, ← hkv_cast, zpow_natCast]
    have hposLog :
        Real.posLog (v x) =
          (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      rw [Real.posLog_eq_log_max_one (apply_nonneg v x), max_eq_right hvx.le, hvx_pow, Real.log_pow]
    have hv1 : v (1 : K) = 1 := map_one v
    have hle1 : v x ≤ max (v (x - 1)) 1 := by
      have h := FinitePlace.add_le v (x - 1) 1
      rwa [sub_add_cancel, hv1] at h
    have hvx_le : v x ≤ v (x - 1) := by
      rcases le_max_iff.mp hle1 with h | h
      · exact h
      · linarith
    have hvsub_le : v (x - 1) ≤ v x := by
      have h := FinitePlace.add_le v x (-1)
      rw [← sub_eq_add_neg, map_neg_eq_map, hv1] at h
      exact h.trans (max_eq_left hvx.le).le
    have hvsub_eq : v (x - 1) = v x := le_antisymm hvsub_le hvx_le
    have hvy1 : v y = 1 := by
      dsimp only [y, abcInvolution]
      rw [map_div₀, hvsub_eq, div_self (zero_lt_one.trans hvx).ne']
    have hvy_sub : v (y - 1) = (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (k_v v))⁻¹ := by
      dsimp only [y]
      rw [abcInvolution_sub_one hx1, map_inv₀, hvsub_eq, hvx_pow]
    exact ⟨hvx_pow, hposLog, hvy1, hvy_sub⟩
  let e_fin : FinitePlace K → ℕ := fun v => k_v v / d
  let S_fin : Finset (FinitePlace K) :=
    (abcFinSupport x hx0 hx1).filter fun v => (1 : ℝ) < v x ∧ 1 ≤ e_fin v
  let g_arch : InfinitePlace K → ℝ :=
    fun w => max 0 (Real.log (w x / 8) / (d : ℝ))
  refine ⟨S_fin, e_fin, g_arch, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (Finset.mem_filter.mp hv).2.1
  · intro v hv
    exact (Finset.mem_filter.mp hv).2.2
  · intro v _
    have hN1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    exact ⟨inv_pos.mpr (pow_pos (zero_lt_one.trans_le hN1) _),
      inv_le_one_of_one_le₀ (one_le_pow₀ hN1)⟩
  · refine Finset.sum_congr rfl fun v _ => ?_
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    rw [Real.log_inv, neg_neg, Real.log_pow]
  · intro v hv
    have hvx : (1 : ℝ) < v x := (Finset.mem_filter.mp hv).2.1
    obtain ⟨_, _, hvy1, hvy_sub⟩ := hvx_gt v hvx
    refine ⟨hvy1, fun q hqd => ?_⟩
    rw [hvy_sub, ← inv_pow]
    have hN1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hmul_le : q * e_fin v ≤ k_v v :=
      (Nat.mul_le_mul_right (e_fin v) hqd).trans (Nat.mul_div_le (k_v v) d)
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm (e_fin v) q]
    exact inv_anti₀ (pow_pos (zero_lt_one.trans_le hN1) _) (pow_le_pow_right₀ hN1 hmul_le)
  · intro w
    exact le_max_left 0 _
  · intro w hgw
    have hlog_pos : 0 < Real.log (w x / 8) / (d : ℝ) := by
      by_contra hle
      push Not at hle
      have : g_arch w = 0 := max_eq_left hle
      linarith
    have hgw_eq : g_arch w = Real.log (w x / 8) / (d : ℝ) := max_eq_right hlog_pos.le
    have hlog_num_pos : 0 < Real.log (w x / 8) := by
      have hm := mul_pos hlog_pos hd_pos
      rwa [div_mul_cancel₀ _ hd_pos.ne'] at hm
    have hwx_gt8 : (8 : ℝ) < w x := by
      by_contra hle
      push Not at hle
      have h1 : w x / 8 ≤ 1 := (div_le_one (by norm_num)).mpr hle
      have hnp : Real.log (w x / 8) ≤ 0 :=
        Real.log_nonpos (div_nonneg (apply_nonneg w x) (by norm_num)) h1
      linarith
    have hinv_prox := infinitePlace_involution_pow_sub_one_le w hx1 (le_refl 1) (by simpa using hwx_gt8)
    simp only [pow_one, Nat.cast_one, mul_one] at hinv_prox
    have hwy_le2 : w y ≤ 2 := by
      have htri : w y ≤ w (1 : K) + w (y - 1) := by
        have h := w.val.add_le 1 (y - 1)
        rwa [add_sub_cancel] at h
      rw [map_one] at htri
      have hsub_le1 : w (y - 1) ≤ 1 := hinv_prox.2.trans ((div_le_one (by linarith)).mpr hwx_gt8.le)
      linarith
    refine ⟨hinv_prox.1, hwy_le2, fun q hqd => ?_⟩
    have h8_div : 8 / w x = Real.exp (-(d : ℝ) * g_arch w) := by
      rw [hgw_eq]
      have hmul : -(d : ℝ) * (Real.log (w x / 8) / (d : ℝ)) = -Real.log (w x / 8) := by
        field_simp [hd_pos.ne']
      rw [hmul, Real.exp_neg, Real.exp_log (div_pos (by linarith) (by norm_num)), inv_div]
    calc
      w (y - 1) ≤ 8 / w x := hinv_prox.2
      _ = Real.exp (-(d : ℝ) * g_arch w) := h8_div
      _ ≤ Real.exp (-(q : ℝ) * g_arch w) := by
          apply Real.exp_le_exp.mpr
          have hq_le_d : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hqd
          nlinarith [hgw]
  · -- Lower bound on `G_tot`
    have hHx :
        Height.logHeight₁ x =
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) +
            ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
      NumberField.logHeight₁_eq x
    have hfin_supp :
        (∑ᶠ v : FinitePlace K, Real.posLog (v x)) =
          ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      refine Finset.mem_coe.mpr ((mem_abcFinSupport_iff hx0 hx1 v).mpr (Or.inl ?_))
      intro hv1; apply hv; rw [hv1, Real.posLog_one]
    have hfin_low :
        (∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x)) / (d : ℝ) - n_K * W ≤
          ∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      have hsub_S : S_fin ⊆ abcFinSupport x hx0 hx1 := Finset.filter_subset _ _
      have hext :
          (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
            ∑ v ∈ abcFinSupport x hx0 hx1,
              (if v ∈ S_fin then
                (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
              else 0) := by
        rw [← Finset.sum_filter]
        congr 1; ext v; simp only [Finset.mem_filter]
        exact ⟨fun hv => ⟨hsub_S hv, hv⟩, fun h => h.2⟩
      rw [hext, Finset.sum_div]
      have hrad_le :
          (∑ v ∈ abcFinSupport x hx0 hx1,
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ n_K * W := by
        rw [← finrank_mul_logarithmicRadical_eq hx0 hx1]
        exact mul_le_mul_of_nonneg_left hW_rad (finrank_rat_cast_pos K).le
      suffices hpt :
          ∀ v ∈ abcFinSupport x hx0 hx1,
            Real.posLog (v x) / (d : ℝ) -
                Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
              if v ∈ S_fin then
                (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
              else 0 by
        have hsum_pt := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib] at hsum_pt
        linarith
      intro v hv
      have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        Real.log_nonneg (by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
      by_cases hvS : v ∈ S_fin
      · simp only [hvS, ↓reduceIte]
        have hvx : (1 : ℝ) < v x := (Finset.mem_filter.mp hvS).2.1
        rw [(hvx_gt v hvx).2.1]
        have hdiv_lt : (k_v v : ℝ) / (d : ℝ) - 1 ≤ (e_fin v : ℝ) := by
          dsimp only [e_fin]
          rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
          have hnat : k_v v < d * (k_v v / d + 1) := by
            have h1 := Nat.div_add_mod (k_v v) d
            have h2 := Nat.mod_lt (k_v v) (zero_lt_one.trans_le hd)
            nlinarith
          have hc : (k_v v : ℝ) < (d : ℝ) * ((k_v v / d : ℕ) + 1) := by exact_mod_cast hnat
          linarith
        have hm := mul_le_mul_of_nonneg_right hdiv_lt hlogN_nn
        linarith [show (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) -
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
          ((k_v v : ℝ) / (d : ℝ) - 1) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by ring]
      · simp only [hvS, ↓reduceIte]
        by_cases hvx : (1 : ℝ) < v x
        · have he0 : e_fin v = 0 := by
            by_contra hne
            exact hvS (Finset.mem_filter.mpr ⟨hv, hvx, Nat.one_le_iff_ne_zero.mpr hne⟩)
          have hk_lt : k_v v < d := (Nat.div_eq_zero_iff.mp he0).resolve_left (by omega)
          have hk_le : (k_v v : ℝ) / (d : ℝ) ≤ 1 := by
            rw [div_le_one hd_pos]; exact_mod_cast hk_lt.le
          rw [(hvx_gt v hvx).2.1]
          have hm := mul_le_mul_of_nonneg_right hk_le hlogN_nn
          linarith [show (k_v v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) / (d : ℝ) =
            ((k_v v : ℝ) / (d : ℝ)) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) by ring]
        · have hpos0 : Real.posLog (v x) = 0 := by
            rw [Real.posLog_eq_log_max_one (apply_nonneg v x), max_eq_left (by linarith), Real.log_one]
          rw [hpos0, zero_div]; linarith
    have harch_low :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) / (d : ℝ) -
            n_K * Real.log 8 ≤
          ∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w := by
      have hlog8_pos : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
      have hpt :
          ∀ w : InfinitePlace K,
            (w.mult : ℝ) * (Real.posLog (w x) / (d : ℝ)) - (w.mult : ℝ) * Real.log 8 ≤
              (w.mult : ℝ) * g_arch w := by
        intro w
        suffices h1 : Real.posLog (w x) / (d : ℝ) - Real.log 8 ≤ g_arch w by
          nlinarith [show (0 : ℝ) ≤ (w.mult : ℝ) from Nat.cast_nonneg _]
        by_cases hwx1 : 1 < w x
        · have hwx_pos : 0 < w x := zero_lt_one.trans hwx1
          rw [Real.posLog_eq_log_max_one (apply_nonneg w x), max_eq_right hwx1.le]
          have h2 : Real.log (w x) / (d : ℝ) - Real.log 8 / (d : ℝ) ≤ g_arch w := by
            have hrw : Real.log (w x) / (d : ℝ) - Real.log 8 / (d : ℝ) =
                Real.log (w x / 8) / (d : ℝ) := by
              rw [Real.log_div hwx_pos.ne' (by norm_num), sub_div]
            rw [hrw]
            exact le_max_right 0 _
          have h3 : Real.log 8 / (d : ℝ) ≤ Real.log 8 := div_le_self hlog8_pos.le hd_ge1
          linarith
        · have hpos0 : Real.posLog (w x) = 0 := by
            rw [Real.posLog_eq_log_max_one (apply_nonneg w x), max_eq_left (by linarith), Real.log_one]
          rw [hpos0, zero_div]
          linarith [le_max_left (0 : ℝ) (Real.log (w x / 8) / (d : ℝ))]
      have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun (w : InfinitePlace K) _ => hpt w
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_pt
      have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = n_K := by
        dsimp only [n_K]; exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
      have hsum_div :
          (∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.posLog (w x) / (d : ℝ))) =
            (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) / (d : ℝ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ => (mul_div_assoc _ _ _).symm
      rw [hsum_mult, hsum_div] at hsum_pt
      exact hsum_pt
    rw [hHx, hfin_supp, add_div]
    linarith
  · -- Upper bound on `G_tot`
    have hHx :
        Height.logHeight₁ x =
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) +
            ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
      NumberField.logHeight₁_eq x
    have hfin_supp :
        (∑ᶠ v : FinitePlace K, Real.posLog (v x)) =
          ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      rw [Function.mem_support] at hv
      refine Finset.mem_coe.mpr ((mem_abcFinSupport_iff hx0 hx1 v).mpr (Or.inl ?_))
      intro hv1; apply hv; rw [hv1, Real.posLog_one]
    have hfin_up :
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x)) / (d : ℝ) := by
      rw [Finset.sum_div]
      calc
        (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
          ≤ ∑ v ∈ S_fin, Real.posLog (v x) / (d : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvx : (1 : ℝ) < v x := (Finset.mem_filter.mp hv).2.1
              rw [(hvx_gt v hvx).2.1]
              have he_le : (e_fin v : ℝ) ≤ (k_v v : ℝ) / (d : ℝ) := by
                dsimp only [e_fin]
                rw [le_div_iff₀ hd_pos]
                have hnat : (k_v v / d) * d ≤ k_v v := by rw [mul_comm]; exact Nat.mul_div_le _ _
                exact_mod_cast hnat
              have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
                Real.log_nonneg (by
                  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
              have hm := mul_le_mul_of_nonneg_right he_le hlogN_nn
              rwa [div_mul_eq_mul_div] at hm
        _ ≤ ∑ v ∈ abcFinSupport x hx0 hx1, Real.posLog (v x) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                div_nonneg Real.posLog_nonneg hd_pos.le
    have harch_up :
        (∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w) ≤
          (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w x)) / (d : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      dsimp only [g_arch]
      refine max_le (div_nonneg Real.posLog_nonneg hd_pos.le) ?_
      by_cases hwx : w x ≤ 1
      · have hle1 : w x / 8 ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
        have hnp : Real.log (w x / 8) ≤ 0 :=
          Real.log_nonpos (div_nonneg (apply_nonneg w x) (by norm_num)) hle1
        exact (div_nonpos_of_nonpos_of_nonneg hnp hd_pos.le).trans
          (div_nonneg Real.posLog_nonneg hd_pos.le)
      · push Not at hwx
        rw [Real.posLog_eq_log_max_one (apply_nonneg w x), max_eq_right hwx.le]
        refine div_le_div_of_nonneg_right ?_ hd_pos.le
        exact Real.log_le_log (div_pos (zero_lt_one.trans hwx) (by norm_num)) (by linarith)
    rw [hHx, hfin_supp, add_div]
    linarith


/-! ## Section 2: Place-by-Place Discriminant-Free Projective Tuple Height Bound -/

/-- Archimedean log-ratio bound on `Γ j₁ / Γ j₂` at active infinite places (`1 / 2 ≤ w y ≤ 2`),
supplying hypothesis `hL_log` of `exists_discriminant_explicit_shell_pigeonhole` with zero
class-number or regulator dependence. -/
lemma active_log_ratio_le {K : Type*} [Field K] [NumberField K]
    {y : K} {R_0 : ℝ} {P_y : Finset (FinitePlace K)}
    (hsum_Py : (∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * R_0)
    {A : ℕ} (hA : 0 < A)
    (p_err : ℕ → FinitePlace K → ℝ)
    (hp_err : ∀ j : ℕ, ∀ u ∈ P_y, -1 / 2 < p_err j u ∧ p_err j u ≤ 1 / 2)
    (Γ : ℕ → K) (hΓ_ne : ∀ j : ℕ, Γ j ≠ 0)
    (δ_arch : ℕ → InfinitePlace K → ℝ)
    (hδ_spec : ∀ (j : ℕ) (w : InfinitePlace K),
      0 < δ_arch j w ∧
        δ_arch j w ≤
          (Module.finrank ℚ K : ℝ) * Real.log 3 +
            (1 / 2) * Real.log |(NumberField.discr K : ℝ)| ∧
        Real.log (w (Γ j)) =
          Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) +
            ((j : ℝ) / (A : ℝ)) * Real.log (w y) +
            (∑ u ∈ P_y, p_err j u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) /
              (Module.finrank ℚ K : ℝ) -
            δ_arch j w / (w.mult : ℝ))
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ Finset.Icc 1 (A / 4)) (hj₂ : j₂ ∈ Finset.Icc 1 (A / 4))
    {w : InfinitePlace K} (hw_lo : 1 / 2 ≤ w y) (hw_hi : w y ≤ 2) :
    |Real.log (w (Γ j₁ / Γ j₂))| ≤
      1 + R_0 + 2 * (Module.finrank ℚ K : ℝ) +
        (1 / 2) * Real.log |(NumberField.discr K : ℝ)| := by
  let n : ℕ := Module.finrank ℚ K
  have hn_rpos : (0 : ℝ) < (n : ℝ) := finrank_rat_cast_pos K
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_y : |Real.log (w y)| ≤ 1 := by
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_log (by norm_num) hw_lo
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
      linarith
    · exact (Real.log_le_log (by linarith) hw_hi).trans hlog2_le1
  have hΓ₁_pos : 0 < w (Γ j₁) := InfinitePlace.pos_iff.mpr (hΓ_ne j₁)
  have hΓ₂_pos : 0 < w (Γ j₂) := InfinitePlace.pos_iff.mpr (hΓ_ne j₂)
  rw [map_div₀, Real.log_div hΓ₁_pos.ne' hΓ₂_pos.ne',
    (hδ_spec j₁ w).2.2, (hδ_spec j₂ w).2.2]
  have hdiff_eq :
      (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
        ((j₁ : ℝ) / (A : ℝ)) * Real.log (w y) +
        (∑ u ∈ P_y, p_err j₁ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
        δ_arch j₁ w / (w.mult : ℝ)) -
      (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
        ((j₂ : ℝ) / (A : ℝ)) * Real.log (w y) +
        (∑ u ∈ P_y, p_err j₂ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
        δ_arch j₂ w / (w.mult : ℝ)) =
      (((j₁ : ℝ) - (j₂ : ℝ)) / (A : ℝ)) * Real.log (w y) +
        (∑ u ∈ P_y, (p_err j₁ u - p_err j₂ u) *
          Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
        (δ_arch j₁ w - δ_arch j₂ w) / (w.mult : ℝ) := by
    have hsum_eq :
        (∑ u ∈ P_y, p_err j₁ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) -
          (∑ u ∈ P_y, p_err j₂ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) =
        ∑ u ∈ P_y, (p_err j₁ u - p_err j₂ u) *
          Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hdiv_eq :
        (∑ u ∈ P_y, p_err j₁ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
          (∑ u ∈ P_y, p_err j₂ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) =
        (∑ u ∈ P_y, (p_err j₁ u - p_err j₂ u) *
          Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) := by
      rw [← sub_div, hsum_eq]
    calc
      (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
          ((j₁ : ℝ) / (A : ℝ)) * Real.log (w y) +
          (∑ u ∈ P_y, p_err j₁ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
          δ_arch j₁ w / (w.mult : ℝ)) -
        (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (n : ℝ)) +
          ((j₂ : ℝ) / (A : ℝ)) * Real.log (w y) +
          (∑ u ∈ P_y, p_err j₂ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
          δ_arch j₂ w / (w.mult : ℝ))
        = (((j₁ : ℝ) - (j₂ : ℝ)) / (A : ℝ)) * Real.log (w y) +
            ((∑ u ∈ P_y, p_err j₁ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
              (∑ u ∈ P_y, p_err j₂ u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ)) -
            (δ_arch j₁ w - δ_arch j₂ w) / (w.mult : ℝ) := by ring
      _ = (((j₁ : ℝ) - (j₂ : ℝ)) / (A : ℝ)) * Real.log (w y) +
            (∑ u ∈ P_y, (p_err j₁ u - p_err j₂ u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ) -
            (δ_arch j₁ w - δ_arch j₂ w) / (w.mult : ℝ) := by rw [hdiv_eq]
  change |(_ - _)| ≤ _
  rw [hdiff_eq]
  have hA_rpos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hj₁_le : (j₁ : ℝ) ≤ (A : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hj₁).2.trans (Nat.div_le_self A 4)
  have hj₂_le : (j₂ : ℝ) ≤ (A : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hj₂).2.trans (Nat.div_le_self A 4)
  have hj_diff_le1 : |((j₁ : ℝ) - (j₂ : ℝ)) / (A : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hA_rpos, div_le_one hA_rpos, abs_le]
    have h1 : (0 : ℝ) ≤ (j₁ : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (j₂ : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have ht1 : |(((j₁ : ℝ) - (j₂ : ℝ)) / (A : ℝ)) * Real.log (w y)| ≤ 1 := by
    rw [abs_mul]
    calc
      |((j₁ : ℝ) - (j₂ : ℝ)) / (A : ℝ)| * |Real.log (w y)| ≤ 1 * 1 :=
        mul_le_mul hj_diff_le1 hlog_y (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have ht2 :
      |(∑ u ∈ P_y, (p_err j₁ u - p_err j₂ u) *
        Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ)| ≤ R_0 := by
    rw [abs_div, abs_of_pos hn_rpos, div_le_iff₀' hn_rpos]
    calc
      |∑ u ∈ P_y, (p_err j₁ u - p_err j₂ u) *
          Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)|
        ≤ ∑ u ∈ P_y, |(p_err j₁ u - p_err j₂ u) *
            Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) :=
            Real.log_nonneg (by
              exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal).le)
          rw [abs_mul, abs_of_nonneg hlogN_nn]
          have hp₁ := hp_err j₁ u hu
          have hp₂ := hp_err j₂ u hu
          have habs_p : |p_err j₁ u - p_err j₂ u| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith
      _ ≤ (n : ℝ) * R_0 := hsum_Py
  have ht3 :
      |(δ_arch j₁ w - δ_arch j₂ w) / (w.mult : ℝ)| ≤
        2 * (n : ℝ) + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| := by
    have hmult1 : (1 : ℝ) ≤ (w.mult : ℝ) := Nat.one_le_cast.mpr InfinitePlace.mult_pos
    have hδ₁ := hδ_spec j₁ w
    have hδ₂ := hδ_spec j₂ w
    have hlog3 : Real.log 3 < 2 := log_three_lt_two
    have hnum :
        |δ_arch j₁ w - δ_arch j₂ w| ≤
          2 * (n : ℝ) + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| := by
      rw [abs_le]
      exact ⟨by nlinarith [hδ₁.1, hδ₂.1, hδ₁.2.1, hδ₂.2.1],
        by nlinarith [hδ₁.1, hδ₂.1, hδ₁.2.1, hδ₂.2.1]⟩
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hmult1)]
    exact (div_le_self (abs_nonneg _) hmult1).trans hnum
  have htri1 := abs_sub
    ((((j₁ : ℝ) - (j₂ : ℝ)) / (A : ℝ)) * Real.log (w y) +
      (∑ u ∈ P_y, (p_err j₁ u - p_err j₂ u) *
        Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ))
    ((δ_arch j₁ w - δ_arch j₂ w) / (w.mult : ℝ))
  have htri2 := abs_add_le
    ((((j₁ : ℝ) - (j₂ : ℝ)) / (A : ℝ)) * Real.log (w y))
    ((∑ u ∈ P_y, (p_err j₁ u - p_err j₂ u) *
      Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / (n : ℝ))
  linarith

/-- **Place-by-Place Projective Tuple Height Upper Bound**:
Evaluates `Height.logHeight (pastenPsi m q v_vec y ϖ)` directly from `NumberField.mulHeight_eq`
across all finite and infinite places of `K` without choosing principal ideal generators or a
fundamental unit system. Negative archimedean Minkowski slacks `-δ_arch(j_i, w) < 0` are dropped,
leaving only `7 * Height.logHeight₁ y`, `(2 * paramK m q / μ) * (n * R_0)`, and the single
reference slack `(paramK m q) * n * (2 * n + (1 / 2) * log |discr K|)`. -/
theorem logHeight_pastenPsi_discriminant_free_le {K : Type*} [Field K] [NumberField K]
    {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    {A μ : ℕ} (hA : 0 < A) (hμ : 1 ≤ μ)
    {y : K} (hy0 : y ≠ 0)
    {R_0 : ℝ} (hR0_nn : 0 ≤ R_0)
    (P_y : Finset (FinitePlace K)) (ord_y : FinitePlace K → ℤ)
    (hvy_not : ∀ v : FinitePlace K, v ∉ P_y → v y = 1)
    (hvy_in : ∀ v ∈ P_y, v y = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-ord_y v))
    (hsum_Py : (∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * R_0)
    (htot_var :
      (∑ u ∈ P_y, ((ord_y u).natAbs : ℝ) *
          Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) +
        (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) =
          2 * Height.logHeight₁ y)
    (f : ℕ → FinitePlace K → ℤ) (p_err : ℕ → FinitePlace K → ℝ)
    (hfp : ∀ (j : ℕ), ∀ u ∈ P_y,
      (f j u : ℝ) = (ord_y u : ℝ) * ((j : ℝ) / (A : ℝ)) + p_err j u)
    (Γ : ℕ → K) (hΓ_ne : ∀ j : ℕ, Γ j ≠ 0)
    (δ_arch : ℕ → InfinitePlace K → ℝ)
    (hδ_spec : ∀ (j : ℕ) (w : InfinitePlace K),
      0 < δ_arch j w ∧
        δ_arch j w ≤
          (Module.finrank ℚ K : ℝ) * Real.log 3 +
            (1 / 2) * Real.log |(NumberField.discr K : ℝ)| ∧
        Real.log (w (Γ j)) =
          Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * (Module.finrank ℚ K : ℝ)) +
            ((j : ℝ) / (A : ℝ)) * Real.log (w y) +
            (∑ u ∈ P_y, p_err j u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) /
              (Module.finrank ℚ K : ℝ) -
            δ_arch j w / (w.mult : ℝ))
    {j_star : ℕ} {j_sel : Fin m → ℕ}
    {ϖ : Fin m → K}
    (hϖ_eq : ∀ i : Fin m, ϖ i = Γ (j_sel i) / Γ j_star)
    (hv_ϖ_not : ∀ i : Fin m, ∀ v : FinitePlace K, v ∉ P_y → v (ϖ i) = 1)
    (hv_ϖ_in : ∀ i : Fin m, ∀ v ∈ P_y,
      v (ϖ i) =
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(f (j_sel i) v - f j_star v)))
    (hp_diff : ∀ (i : Fin m), ∀ u ∈ P_y,
      |p_err (j_sel i) u - p_err j_star u| ≤ 1 / (μ : ℝ))
    (hv_approx : ∀ i : Fin m,
      |(((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
          (v_vec i : ℝ) / ((m : ℝ) * (q : ℝ))| ≤
        1 / (4 * (m : ℝ) * (q : ℝ))) :
    let n : ℝ := (Module.finrank ℚ K : ℝ)
    Height.logHeight (pastenPsi m q v_vec y ϖ) ≤
      7 * Height.logHeight₁ y +
        (2 * (paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) +
        (paramK m q : ℝ) * n *
          (2 * n + (1 / 2) * Real.log |(NumberField.discr K : ℝ)|) := by
  intro n
  have hn_pos : 0 < n := finrank_rat_cast_pos K
  have hmq_pos : (0 : ℝ) < (m : ℝ) * (q : ℝ) := by positivity
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hlog_discr_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg hdiscr_ge1
  let ι := PastenCol m q v_vec
  let s₀ : ι := ⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq hv)⟩
  have hι_ne : Nonempty ι := ⟨s₀⟩
  let ψ : ι → K := pastenPsi m q v_vec y ϖ
  have hψ_s₀ : ψ s₀ = 1 := by
    dsimp only [ψ, pastenPsi, s₀]
    simp
  have hψ_ne : ψ ≠ 0 := Function.ne_iff.mpr ⟨s₀, by rw [hψ_s₀]; exact one_ne_zero⟩
  have hϖ_ne : ∀ i : Fin m, ϖ i ≠ 0 :=
    fun i => by rw [hϖ_eq i]; exact div_ne_zero (hΓ_ne _) (hΓ_ne _)
  have hψ_pt_ne : ∀ s : ι, ψ s ≠ 0 := by
    intro s
    dsimp only [ψ, pastenPsi]
    exact mul_ne_zero (zpow_ne_zero _ hy0)
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ_ne i))
  -- Common grid weight bound: `|s.1.1 + ∑ i, s.1.2 i * ((j_sel i - j_star) / A)| ≤ 7 / 2`
  have hgrid_coeff :
      ∀ s : ι,
        (∑ i : Fin m, (s.1.2 i : ℝ)) ≤ (paramK m q : ℝ) ∧
        |(s.1.1 : ℝ) +
          ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))| ≤
            7 / 2 := by
    intro s
    have hy_sum_le : (∑ i : Fin m, (s.1.2 i : ℝ)) ≤ (paramK m q : ℝ) := by
      exact_mod_cast (gridS_bounds hm hq hv s.2).1
    have hV_w :
        ∀ p ∈ gridV m q v_vec,
          0 ≤ (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ∧
            (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ≤ 2 := by
      intro p hp
      obtain ⟨_, h0, hlt⟩ := (mem_gridV_iff hm hq hv).mp hp
      have h0_r : (0 : ℝ) ≤ (m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
          ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ) := by exact_mod_cast h0
      have hlt_r : (m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
          ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ) ≤ (paramK m q : ℝ) := by exact_mod_cast hlt.le
      have hK_le : (paramK m q : ℝ) ≤ 2 * ((m : ℝ) * (q : ℝ)) := by
        dsimp only [paramK, paramD]; push_cast
        have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hq_r : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith only [hm_r, hq_r]
      have hcomb :
          (p.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) =
            ((m : ℝ) * (q : ℝ) * (p.1 : ℝ) +
              ∑ i : Fin m, (v_vec i : ℝ) * (p.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) := by
        field_simp [hmq_pos.ne']
      rw [hcomb]
      exact ⟨div_nonneg h0_r hmq_pos.le, (div_le_iff₀ hmq_pos).mpr (by linarith)⟩
    have hgrid_x :
        0 ≤ (s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ∧
          (s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)) ≤ 3 := by
      rcases Finset.mem_union.mp s.2 with hV | himg
      · obtain ⟨h1, h2⟩ := hV_w s.1 hV; exact ⟨h1, by linarith⟩
      · rcases Finset.mem_image.mp himg with ⟨p, hp, heq⟩
        obtain ⟨h1, h2⟩ := hV_w p hp
        rw [← heq]; push_cast; exact ⟨by linarith, by linarith⟩
    let δ_arc : Fin m → ℝ :=
      fun i => (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) -
        (v_vec i : ℝ) / ((m : ℝ) * (q : ℝ))
    have harc_sum : |∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i| ≤ 1 / 2 := by
      calc
        |∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i|
          ≤ ∑ i : Fin m, |(s.1.2 i : ℝ) * δ_arc i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hv_approx i) (Nat.cast_nonneg _)
        _ = (∑ i : Fin m, (s.1.2 i : ℝ)) * (1 / (4 * (m : ℝ) * (q : ℝ))) := by
            rw [← Finset.sum_mul]
        _ ≤ (paramK m q : ℝ) * (1 / (4 * (m : ℝ) * (q : ℝ))) :=
            mul_le_mul_of_nonneg_right hy_sum_le (by positivity)
        _ ≤ 1 / 2 := by
            have hK_le : (paramK m q : ℝ) ≤ 2 * ((m : ℝ) * (q : ℝ)) := by
              dsimp only [paramK, paramD]; push_cast
              have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hq_r : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
              nlinarith only [hm_r, hq_r]
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            linarith
    have hsplit :
        (s.1.1 : ℝ) + ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) =
          ((s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ))) +
            ∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i := by
      dsimp only [δ_arc]
      rw [Finset.sum_div, add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨hy_sum_le, ?_⟩
    rw [hsplit]
    have htri := abs_add_le
      ((s.1.1 : ℝ) + (∑ i : Fin m, (v_vec i : ℝ) * (s.1.2 i : ℝ)) / ((m : ℝ) * (q : ℝ)))
      (∑ i : Fin m, (s.1.2 i : ℝ) * δ_arc i)
    rw [abs_of_nonneg hgrid_x.1] at htri
    linarith [hgrid_x.2]
  -- Decompose `Height.logHeight ψ` into infinite-place sum + `P_y` finite-place sum
  have hsup_ge1 : ∀ (φ : AbsoluteValue K ℝ), 1 ≤ ⨆ s : ι, φ (ψ s) := by
    intro φ
    have h1 : φ (ψ s₀) = 1 := by rw [hψ_s₀, map_one]
    rw [← h1]
    exact Finite.le_ciSup_of_le s₀ le_rfl
  have hfin_not_Py : ∀ v : FinitePlace K, v ∉ P_y → (⨆ s : ι, v (ψ s)) = 1 := by
    intro v hv_not
    have hpt : ∀ s : ι, v (ψ s) = 1 := by
      intro s
      dsimp only [ψ, pastenPsi]
      rw [map_mul, map_zpow₀, hvy_not v hv_not, one_zpow, one_mul, map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [map_pow, hv_ϖ_not i v hv_not, one_pow]
    simp_rw [hpt]
    exact ciSup_const
  have hfinprod_Py :
      (∏ᶠ v : FinitePlace K, ⨆ s : ι, v (ψ s)) = ∏ v ∈ P_y, ⨆ s : ι, v (ψ s) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    exact hv (hfin_not_Py v hnot)
  have hlogH_eq :
      Height.logHeight ψ =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ s : ι, w (ψ s))) +
          (∑ v ∈ P_y, Real.log (⨆ s : ι, v (ψ s))) := by
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hψ_ne, hfinprod_Py,
      Real.log_mul
        (Finset.prod_pos fun w _ => pow_pos (zero_lt_one.trans_le (hsup_ge1 w.val)) _).ne'
        (Finset.prod_pos fun v _ => zero_lt_one.trans_le (hsup_ge1 v.val)).ne',
      Real.log_prod (fun w _ => (pow_pos (zero_lt_one.trans_le (hsup_ge1 w.val)) _).ne'),
      Real.log_prod (fun v _ => (zero_lt_one.trans_le (hsup_ge1 v.val)).ne')]
    congr 1
    exact Finset.sum_congr rfl fun w _ => Real.log_pow _ _
  -- Bound each infinite-place term
  have hinf_bound :
      ∀ w : InfinitePlace K,
        Real.log (⨆ s : ι, w (ψ s)) ≤
          (7 / 2) * |Real.log (w y)| +
            ((paramK m q : ℝ) / (μ : ℝ)) * R_0 +
            (paramK m q : ℝ) * (δ_arch j_star w / (w.mult : ℝ)) := by
    intro w
    set M_w : ℝ :=
      (7 / 2) * |Real.log (w y)| +
        ((paramK m q : ℝ) / (μ : ℝ)) * R_0 +
        (paramK m q : ℝ) * (δ_arch j_star w / (w.mult : ℝ))
    have hsup_le : (⨆ s : ι, w (ψ s)) ≤ Real.exp M_w := by
      refine ciSup_le fun s => ?_
      have hwψ_pos : 0 < w (ψ s) := InfinitePlace.pos_iff.mpr (hψ_pt_ne s)
      rw [← Real.exp_log hwψ_pos]
      apply Real.exp_le_exp.mpr
      have hwy_pos : 0 < w y := InfinitePlace.pos_iff.mpr hy0
      have hlog_ψ :
          Real.log (w (ψ s)) =
            (s.1.1 : ℝ) * Real.log (w y) +
              ∑ i : Fin m, (s.1.2 i : ℝ) * Real.log (w (ϖ i)) := by
        dsimp only [ψ, pastenPsi]
        rw [map_mul, Real.log_mul
          (InfinitePlace.pos_iff.mpr (zpow_ne_zero _ hy0)).ne'
          (InfinitePlace.pos_iff.mpr
            (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ_ne i))).ne',
          map_zpow₀, Real.log_zpow, map_prod,
          Real.log_prod (fun i _ => (InfinitePlace.pos_iff.mpr (pow_ne_zero _ (hϖ_ne i))).ne')]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [map_pow, Real.log_pow]
      have hlog_ϖ :
          ∀ i : Fin m,
            Real.log (w (ϖ i)) =
              (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                  Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
                (δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ) := by
        intro i
        rw [hϖ_eq i, map_div₀,
          Real.log_div (InfinitePlace.pos_iff.mpr (hΓ_ne _)).ne'
            (InfinitePlace.pos_iff.mpr (hΓ_ne _)).ne',
          (hδ_spec (j_sel i) w).2.2, (hδ_spec j_star w).2.2]
        have hs :
            (∑ u ∈ P_y, p_err (j_sel i) u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) -
              (∑ u ∈ P_y, p_err j_star u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) =
            ∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have hdiv_s :
            (∑ u ∈ P_y, p_err (j_sel i) u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
              (∑ u ∈ P_y, p_err j_star u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n =
            (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n := by
          dsimp only [n]
          rw [← sub_div, hs]
        change
          (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * n) +
              ((j_sel i : ℝ) / (A : ℝ)) * Real.log (w y) +
              (∑ u ∈ P_y, p_err (j_sel i) u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
              δ_arch (j_sel i) w / (w.mult : ℝ)) -
            (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * n) +
              ((j_star : ℝ) / (A : ℝ)) * Real.log (w y) +
              (∑ u ∈ P_y, p_err j_star u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
              δ_arch j_star w / (w.mult : ℝ)) = _
        calc
          (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * n) +
              ((j_sel i : ℝ) / (A : ℝ)) * Real.log (w y) +
              (∑ u ∈ P_y, p_err (j_sel i) u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
              δ_arch (j_sel i) w / (w.mult : ℝ)) -
            (Real.log 3 + Real.log |(NumberField.discr K : ℝ)| / (2 * n) +
              ((j_star : ℝ) / (A : ℝ)) * Real.log (w y) +
              (∑ u ∈ P_y, p_err j_star u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
              δ_arch j_star w / (w.mult : ℝ))
            = (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                ((∑ u ∈ P_y, p_err (j_sel i) u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
                  (∑ u ∈ P_y, p_err j_star u * Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n) -
                (δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ) := by ring
          _ = (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                  Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
                (δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ) := by rw [hdiv_s]
      simp_rw [hlog_ϖ] at hlog_ψ
      have hrearrange :
          (s.1.1 : ℝ) * Real.log (w y) +
            ∑ i : Fin m, (s.1.2 i : ℝ) *
              ((((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                  Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
                (δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ)) =
          ((s.1.1 : ℝ) +
            ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) *
            Real.log (w y) +
          (∑ i : Fin m, (s.1.2 i : ℝ) *
            ((∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n)) +
          (∑ i : Fin m, (s.1.2 i : ℝ) *
            (-(δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ))) := by
        rw [add_mul, Finset.sum_mul]
        have hpt :
            ∀ i : Fin m,
              (s.1.2 i : ℝ) *
                ((((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                  (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                    Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n -
                  (δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ)) =
              (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) * Real.log (w y) +
                ((s.1.2 i : ℝ) *
                  ((∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                    Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n) +
                (s.1.2 i : ℝ) *
                  (-(δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ))) :=
          fun _ => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring
      rw [hlog_ψ, hrearrange]
      obtain ⟨hy_sum, hcoeff_le⟩ := hgrid_coeff s
      have hb1 :
          ((s.1.1 : ℝ) +
            ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) *
            Real.log (w y) ≤ (7 / 2) * |Real.log (w y)| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
      have hb2 :
          (∑ i : Fin m, (s.1.2 i : ℝ) *
            ((∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
              Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n)) ≤
            ((paramK m q : ℝ) / (μ : ℝ)) * R_0 := by
        have hσ_le :
            ∀ i : Fin m,
              (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n ≤ R_0 / (μ : ℝ) := by
          intro i
          rw [div_le_iff₀' hn_pos]
          have h1 :
              (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) ≤
                (1 / (μ : ℝ)) * (n * R_0) := by
            calc
              (∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                  Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ))
                ≤ ∑ u ∈ P_y, (1 / (μ : ℝ)) *
                    Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) := by
                  refine Finset.sum_le_sum fun u hu => ?_
                  have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ) :=
                    Real.log_nonneg (by
                      exact_mod_cast
                        (NumberField.HeightOneSpectrum.one_lt_absNorm u.maximalIdeal).le)
                  exact mul_le_mul_of_nonneg_right
                    ((le_abs_self _).trans (hp_diff i u hu)) hlogN_nn
              _ = (1 / (μ : ℝ)) *
                    (∑ u ∈ P_y, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) := by
                  rw [← Finset.mul_sum]
              _ ≤ (1 / (μ : ℝ)) * (n * R_0) :=
                  mul_le_mul_of_nonneg_left hsum_Py (by positivity)
          linarith [show (1 / (μ : ℝ)) * (n * R_0) = n * (R_0 / (μ : ℝ)) by ring]
        calc
          (∑ i : Fin m, (s.1.2 i : ℝ) *
              ((∑ u ∈ P_y, (p_err (j_sel i) u - p_err j_star u) *
                Real.log (Ideal.absNorm u.maximalIdeal.asIdeal : ℝ)) / n))
            ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (R_0 / (μ : ℝ)) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hσ_le i) (Nat.cast_nonneg _)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) * (R_0 / (μ : ℝ)) := by rw [← Finset.sum_mul]
          _ ≤ (paramK m q : ℝ) * (R_0 / (μ : ℝ)) :=
              mul_le_mul_of_nonneg_right hy_sum (div_nonneg hR0_nn hμ_pos.le)
          _ = ((paramK m q : ℝ) / (μ : ℝ)) * R_0 := by ring
      have hb3 :
          (∑ i : Fin m, (s.1.2 i : ℝ) *
            (-(δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ))) ≤
            (paramK m q : ℝ) * (δ_arch j_star w / (w.mult : ℝ)) := by
        have hmult_pos : (0 : ℝ) < (w.mult : ℝ) :=
          Nat.cast_pos.mpr InfinitePlace.mult_pos
        calc
          (∑ i : Fin m, (s.1.2 i : ℝ) *
              (-(δ_arch (j_sel i) w - δ_arch j_star w) / (w.mult : ℝ)))
            ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (δ_arch j_star w / (w.mult : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              refine div_le_div_of_nonneg_right ?_ hmult_pos.le
              linarith [(hδ_spec (j_sel i) w).1]
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) * (δ_arch j_star w / (w.mult : ℝ)) := by
              rw [← Finset.sum_mul]
          _ ≤ (paramK m q : ℝ) * (δ_arch j_star w / (w.mult : ℝ)) :=
              mul_le_mul_of_nonneg_right hy_sum
                (div_nonneg (hδ_spec j_star w).1.le hmult_pos.le)
      dsimp only [M_w]
      linarith
    have hlog_le := Real.log_le_log (zero_lt_one.trans_le (hsup_ge1 w.val)) hsup_le
    rwa [Real.log_exp] at hlog_le
  -- Bound each finite-place term `v ∈ P_y`
  have hfin_bound :
      ∀ v ∈ P_y,
        Real.log (⨆ s : ι, v (ψ s)) ≤
          ((7 / 2) * ((ord_y v).natAbs : ℝ) + (paramK m q : ℝ) / (μ : ℝ)) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    intro v hv_in
    have hgt : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hlogN_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg hgt.le
    set M_v : ℝ :=
      ((7 / 2) * ((ord_y v).natAbs : ℝ) + (paramK m q : ℝ) / (μ : ℝ)) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
    have hsup_le : (⨆ s : ι, v (ψ s)) ≤ Real.exp M_v := by
      refine ciSup_le fun s => ?_
      have hvψ_pos : 0 < v (ψ s) := FinitePlace.pos_iff.mpr (hψ_pt_ne s)
      rw [← Real.exp_log hvψ_pos]
      apply Real.exp_le_exp.mpr
      have hlog_ψ :
          Real.log (v (ψ s)) =
            -(ord_y v * s.1.1 +
                ∑ i : Fin m, (s.1.2 i : ℤ) * (f (j_sel i) v - f j_star v) : ℤ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        dsimp only [ψ, pastenPsi]
        rw [map_mul,
          Real.log_mul (FinitePlace.pos_iff.mpr (zpow_ne_zero _ hy0)).ne'
            (FinitePlace.pos_iff.mpr
              (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hϖ_ne i))).ne',
          map_zpow₀, hvy_in v hv_in, ← zpow_mul, Real.log_zpow,
          map_prod,
          Real.log_prod (fun i _ => (FinitePlace.pos_iff.mpr (pow_ne_zero _ (hϖ_ne i))).ne')]
        have hsum_i :
            (∑ i : Fin m, Real.log (v ((ϖ i) ^ (s.1.2 i)))) =
              ∑ i : Fin m,
                (-((s.1.2 i : ℤ) * (f (j_sel i) v - f j_star v)) : ℝ) *
                  Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_pow, hv_ϖ_in i v hv_in, ← zpow_natCast _ (s.1.2 i), ← zpow_mul,
            Real.log_zpow]
          push_cast
          ring
        rw [hsum_i, ← Finset.sum_mul]
        push_cast
        rw [Finset.sum_neg_distrib]
        ring
      rw [hlog_ψ]
      refine mul_le_mul_of_nonneg_right ?_ hlogN_nn
      obtain ⟨hy_sum, hcoeff_le⟩ := hgrid_coeff s
      have hdecomp :
          -((ord_y v * s.1.1 +
              ∑ i : Fin m, (s.1.2 i : ℤ) * (f (j_sel i) v - f j_star v) : ℤ) : ℝ) =
            -(ord_y v : ℝ) *
              ((s.1.1 : ℝ) +
                ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) -
            ∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v) := by
        push_cast
        have hdiff_i :
            ∀ i : Fin m,
              (f (j_sel i) v : ℝ) - (f j_star v : ℝ) =
                (ord_y v : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) +
                  (p_err (j_sel i) v - p_err j_star v) := by
          intro i
          rw [hfp (j_sel i) v hv_in, hfp j_star v hv_in]
          ring
        simp_rw [hdiff_i]
        have hlin :
            ∀ i : Fin m,
              (s.1.2 i : ℝ) *
                ((ord_y v : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)) +
                  (p_err (j_sel i) v - p_err j_star v)) =
              (ord_y v : ℝ) *
                ((s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) +
                (s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v) :=
          fun _ => by ring
        simp_rw [hlin]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hdecomp]
      have ho_abs : |(ord_y v : ℝ)| = ((ord_y v).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have ha1 :
          -(ord_y v : ℝ) *
            ((s.1.1 : ℝ) +
              ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ))) ≤
            (7 / 2) * ((ord_y v).natAbs : ℝ) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg, ho_abs]
        nlinarith [abs_nonneg
          ((s.1.1 : ℝ) +
            ∑ i : Fin m, (s.1.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ)))]
      have ha2 :
          -(∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v)) ≤
            (paramK m q : ℝ) / (μ : ℝ) := by
        refine (neg_le_abs _).trans ?_
        calc
          |∑ i : Fin m, (s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v)|
            ≤ ∑ i : Fin m, |(s.1.2 i : ℝ) * (p_err (j_sel i) v - p_err j_star v)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin m, (s.1.2 i : ℝ) * (1 / (μ : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hp_diff i v hv_in) (Nat.cast_nonneg _)
          _ = (∑ i : Fin m, (s.1.2 i : ℝ)) / (μ : ℝ) := by rw [← Finset.sum_mul, mul_one_div]
          _ ≤ (paramK m q : ℝ) / (μ : ℝ) := div_le_div_of_nonneg_right hy_sum hμ_pos.le
      linarith
    have hlog_le := Real.log_le_log (zero_lt_one.trans_le (hsup_ge1 v.val)) hsup_le
    rwa [Real.log_exp] at hlog_le
  -- Combine infinite and finite bounds across all places
  have hsum_inf :
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ s : ι, w (ψ s))) ≤
        (7 / 2) * (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
          ((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) +
          (paramK m q : ℝ) * (∑ w : InfinitePlace K, δ_arch j_star w) := by
    have hsum_mult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = n := by
      dsimp only [n]; exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
    calc
      (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ s : ι, w (ψ s)))
        ≤ ∑ w : InfinitePlace K,
            (w.mult : ℝ) *
              ((7 / 2) * |Real.log (w y)| +
                ((paramK m q : ℝ) / (μ : ℝ)) * R_0 +
                (paramK m q : ℝ) * (δ_arch j_star w / (w.mult : ℝ))) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hinf_bound w) (Nat.cast_nonneg _)
      _ = (7 / 2) * (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
            ((paramK m q : ℝ) / (μ : ℝ)) * ((∑ w : InfinitePlace K, (w.mult : ℝ)) * R_0) +
            (paramK m q : ℝ) * (∑ w : InfinitePlace K, δ_arch j_star w) := by
          have hpt :
              ∀ w : InfinitePlace K,
                (w.mult : ℝ) *
                  ((7 / 2) * |Real.log (w y)| +
                    ((paramK m q : ℝ) / (μ : ℝ)) * R_0 +
                    (paramK m q : ℝ) * (δ_arch j_star w / (w.mult : ℝ))) =
                (7 / 2) * ((w.mult : ℝ) * |Real.log (w y)|) +
                  (((paramK m q : ℝ) / (μ : ℝ)) * ((w.mult : ℝ) * R_0) +
                  (paramK m q : ℝ) * δ_arch j_star w) := by
            intro w
            have hm_ne : (w.mult : ℝ) ≠ 0 :=
              (Nat.cast_pos.mpr InfinitePlace.mult_pos).ne'
            field_simp [hm_ne]
            ring
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
      _ = (7 / 2) * (∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)|) +
            ((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) +
            (paramK m q : ℝ) * (∑ w : InfinitePlace K, δ_arch j_star w) := by
          rw [hsum_mult]
  have hsum_δ_le :
      (∑ w : InfinitePlace K, δ_arch j_star w) ≤
        n * (2 * n + (1 / 2) * Real.log |(NumberField.discr K : ℝ)|) := by
    have hlog3 : Real.log 3 < 2 := log_three_lt_two
    have hcard_inf : (Fintype.card (InfinitePlace K) : ℝ) ≤ n := by
      have h1 : Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
        calc
          Fintype.card (InfinitePlace K)
            = ∑ _w : InfinitePlace K, 1 := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          _ ≤ ∑ w : InfinitePlace K, w.mult :=
                Finset.sum_le_sum fun _ _ => InfinitePlace.mult_pos
          _ = Module.finrank ℚ K := InfinitePlace.sum_mult_eq
      dsimp only [n]; exact_mod_cast h1
    calc
      (∑ w : InfinitePlace K, δ_arch j_star w)
        ≤ ∑ _w : InfinitePlace K, (2 * n + (1 / 2) * Real.log |(NumberField.discr K : ℝ)|) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have h := (hδ_spec j_star w).2.1
          change δ_arch j_star w ≤ n * Real.log 3 + (1 / 2) * Real.log |(NumberField.discr K : ℝ)| at h
          nlinarith
      _ = (Fintype.card (InfinitePlace K) : ℝ) *
            (2 * n + (1 / 2) * Real.log |(NumberField.discr K : ℝ)|) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ n * (2 * n + (1 / 2) * Real.log |(NumberField.discr K : ℝ)|) :=
          mul_le_mul_of_nonneg_right hcard_inf (by positivity)
  have hsum_fin :
      (∑ v ∈ P_y, Real.log (⨆ s : ι, v (ψ s))) ≤
        (7 / 2) *
          (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
          ((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) := by
    calc
      (∑ v ∈ P_y, Real.log (⨆ s : ι, v (ψ s)))
        ≤ ∑ v ∈ P_y,
            (((7 / 2) * ((ord_y v).natAbs : ℝ) + (paramK m q : ℝ) / (μ : ℝ)) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
          Finset.sum_le_sum fun v hv => hfin_bound v hv
      _ = (7 / 2) *
            (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            ((paramK m q : ℝ) / (μ : ℝ)) *
              (∑ v ∈ P_y, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) := by
          have hlin :
              ∀ v : FinitePlace K,
                ((7 / 2) * ((ord_y v).natAbs : ℝ) + (paramK m q : ℝ) / (μ : ℝ)) *
                  Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
                (7 / 2) *
                  (((ord_y v).natAbs : ℝ) *
                    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
                ((paramK m q : ℝ) / (μ : ℝ)) *
                  Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
            fun _ => by ring
          simp_rw [hlin]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (7 / 2) *
            (∑ v ∈ P_y, ((ord_y v).natAbs : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
            ((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) := by
          have hm := mul_le_mul_of_nonneg_left hsum_Py (by positivity : 0 ≤ (paramK m q : ℝ) / (μ : ℝ))
          linarith
  rw [hlogH_eq]
  have hm_δ := mul_le_mul_of_nonneg_left hsum_δ_le (Nat.cast_nonneg (paramK m q))
  rw [← mul_assoc] at hm_δ
  have h2K :
      (2 * (paramK m q : ℝ) / (μ : ℝ)) * (n * R_0) =
        2 * (((paramK m q : ℝ) / (μ : ℝ)) * (n * R_0)) := by ring
  linarith [hsum_inf, hsum_fin, htot_var, hm_δ, h2K]


/-! ## Section 3: Degree-Only Explicit Constants & Field-Uniform Sub-Exponential `abc` Theorems -/

/-- Degree-only net proximity constant `4096 * (n^2 + 1)`. -/
noncomputable def uniformNetC (n : ℕ) : ℝ :=
  4096 * ((n : ℝ) ^ 2 + 1)

/-- Degree-only logarithmic radical floor `1024 * uniformNetC n`. -/
noncomputable def uniformLogFloor (n : ℕ) : ℝ :=
  1024 * uniformNetC n

/-- Degree-only radical cutoff `exp (uniformLogFloor n)`, independent of `|discr K|`, `h_K`, and `R_K`. -/
noncomputable def uniformRadFloor (n : ℕ) : ℝ :=
  Real.exp (uniformLogFloor n)

/-- Degree-only pigeonhole exponent coefficient dominating all ideal-bucket, Blichfeldt-shell,
polar-box, fractional-error, and Fejér-arc factors. -/
noncomputable def uniformStarC (n : ℕ) : ℝ :=
  1048576 * ((n : ℝ) ^ 2 + 1) * uniformNetC n

/-- Degree-only main exponent constant for `Height.logHeight₁ x`. -/
noncomputable def uniformExpC (n : ℕ) : ℝ :=
  2 * uniformStarC n + 100000 * uniformNetC n

/-- Single-degree quantitative constant `uniformDegreeConst n` valid at `R_0 = max (logarithmicRadical x) 16`. -/
noncomputable def uniformDegreeConst (n : ℕ) : ℝ :=
  (n : ℝ) * uniformExpC n *
    (1 + uniformRadFloor n * Real.log (Real.log (uniformRadFloor n)) / Real.log (uniformRadFloor n))

/-- Field-uniform sub-exponential `abc` constant across all number fields `F` with
`Module.finrank ℚ F ≤ d_max`. -/
noncomputable def uniformAbcConst (d_max : ℕ) : ℝ :=
  1 + ∑ n ∈ Finset.Icc 1 d_max, uniformDegreeConst n

lemma uniformNetC_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ∧
    8192 ≤ uniformNetC n ∧
    4096 * (n : ℝ) ^ 2 ≤ uniformNetC n ∧
    (n : ℝ) ≤ uniformNetC n ∧
    64 ≤ uniformLogFloor n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hd : uniformNetC n = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
  have hlf : uniformLogFloor n = 1024 * uniformNetC n := rfl
  exact ⟨hn1, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma uniform_large_W_bounds {n : ℕ} (hn : 1 ≤ n)
    {W : ℝ} (hW_floor : uniformRadFloor n ≤ W) :
    0 < W ∧
    16 ≤ W ∧
    1 ≤ W ∧
    1024 * uniformNetC n ≤ Real.log W ∧
    64 ≤ Real.log W ∧
    1 ≤ Real.log (Real.log W) ∧
    W / Real.log W ≤ W * Real.log (Real.log W) / Real.log W ∧
    Real.log W ≤ W * Real.log (Real.log W) / Real.log W ∧
    64 ≤ W * Real.log (Real.log W) / Real.log W ∧
    W ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) := by
  obtain ⟨_, hCnet, _, _, hLF_ge64⟩ := uniformNetC_bounds hn
  have hW_pos : 0 < W := (Real.exp_pos (uniformLogFloor n)).trans_le hW_floor
  have hlogW_ge_LF : uniformLogFloor n ≤ Real.log W := by
    have h := Real.log_le_log (Real.exp_pos (uniformLogFloor n)) hW_floor
    rwa [Real.log_exp] at h
  have hlogW_ge1024 : 1024 * uniformNetC n ≤ Real.log W := hlogW_ge_LF
  have hlogW_ge64 : 64 ≤ Real.log W := hLF_ge64.trans hlogW_ge_LF
  have hW_ge16 : 16 ≤ W := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero); linarith
    have h16 : (16 : ℝ) ≤ Real.exp (uniformLogFloor n) := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (uniformLogFloor n) := Real.exp_le_exp.mpr (by linarith)
    exact h16.trans hW_floor
  have hW1 : 1 ≤ W := by linarith
  have hloglogW_ge1 : 1 ≤ Real.log (Real.log W) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have h2 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [exp_half_le_two, Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hlogW_le_div : Real.log W ≤ W / Real.log W := by
    rw [le_div_iff₀ (by linarith)]
    have h1 := log_le_sqrt_of_one_le hW1
    calc
      Real.log W * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
        mul_self_le_mul_self (by linarith) h1
      _ = W := Real.mul_self_sqrt hW_pos.le
  have hdiv_le_Ψ : W / Real.log W ≤ W * Real.log (Real.log W) / Real.log W := by
    rw [mul_comm W, mul_div_assoc]
    calc
      W / Real.log W = 1 * (W / Real.log W) := (one_mul _).symm
      _ ≤ Real.log (Real.log W) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_right hloglogW_ge1 (div_nonneg hW_pos.le (by linarith))
  have hlogW_le_Ψ : Real.log W ≤ W * Real.log (Real.log W) / Real.log W :=
    hlogW_le_div.trans hdiv_le_Ψ
  have hΨ_ge64 : 64 ≤ W * Real.log (Real.log W) / Real.log W := hlogW_ge64.trans hlogW_le_Ψ
  have hW_le_expΨ : W ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) := by
    calc
      W = Real.exp (Real.log W) := (Real.exp_log hW_pos).symm
      _ ≤ Real.exp (W * Real.log (Real.log W) / Real.log W) := Real.exp_le_exp.mpr hlogW_le_Ψ
  exact ⟨hW_pos, hW_ge16, hW1, hlogW_ge1024, hlogW_ge64, hloglogW_ge1,
    hdiv_le_Ψ, hlogW_le_Ψ, hΨ_ge64, hW_le_expΨ⟩

private lemma uniform_adelic_contradiction
    {n d q : ℕ} {W Δ_K H_x H_y G_tot B_arch psi_height : ℝ}
    (hn : 1 ≤ n)
    (hW_floor : uniformRadFloor n ≤ W)
    (hΔ_nn : 0 ≤ Δ_K)
    (hd_ge1 : 1 ≤ d)
    (hq_pos : 0 < q)
    (hq_gt : d / 2 < q)
    (hHy_le_two : H_y ≤ 2 * H_x)
    (hHxd_hi : H_x / (d : ℝ) ≤ 2 * (4 * (n : ℝ) * W + 4 * uniformNetC n * Δ_K))
    (hG_le_2X0 : G_tot ≤ 2 * (4 * (n : ℝ) * W + 4 * uniformNetC n * Δ_K))
    (hn_logB : (n : ℝ) * Real.log B_arch = G_tot - uniformNetC n * (W / Real.log W + Δ_K))
    (hadelic :
      (G_tot - (n : ℝ) * Real.log B_arch) / 2 ≤
        psi_height / (paramD (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) +
          (n : ℝ) * Real.log B_arch / ((Nat.floor ((1 / 4) * Real.log W) : ℝ) + 1) +
          30 * (n : ℝ) * ((Nat.floor ((1 / 4) * Real.log W) : ℝ) + 2) *
            (2 : ℝ) ^ (Nat.floor ((1 / 4) * Real.log W)))
    (hupper :
      psi_height ≤
        7 * H_y +
          (2 * (paramK (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) /
              (Nat.floor ((1 / 4) * Real.log W) : ℝ)) * ((n : ℝ) * W) +
          (paramK (Nat.floor ((1 / 4) * Real.log W)) q : ℝ) * (n : ℝ) *
            (2 * (n : ℝ) + (1 / 2) * Δ_K)) :
    False := by
  obtain ⟨hn_ge1, hCnet_ge8192, _, _, _⟩ := uniformNetC_bounds hn
  obtain ⟨hW_pos, _, hW1, hlogW_ge1024, hlogW_ge64, _, _, _, _, _⟩ :=
    uniform_large_W_bounds hn hW_floor
  let C_net : ℝ := uniformNetC n
  let X_0 : ℝ := 4 * (n : ℝ) * W + 4 * C_net * Δ_K
  let G_net : ℝ := C_net * (W / Real.log W + Δ_K)
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hCnet_pos : 0 < C_net := by linarith only [hCnet_ge8192]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hX0_pos : 0 < X_0 := by
    dsimp only [X_0]
    have : 0 < (n : ℝ) * W := mul_pos (zero_lt_one.trans_le hn_ge1) hW_pos
    have : 0 ≤ C_net * Δ_K := mul_nonneg hCnet_pos.le hΔ_nn
    linarith
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hμ_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ_ge1)
  have hm_le : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
  have hm1_ge : (1 / 4) * Real.log W ≤ (m : ℝ) + 1 :=
    (Nat.lt_floor_add_one ((1 / 4) * Real.log W)).le
  have hm_ge_eighth : (1 / 8) * Real.log W ≤ (m : ℝ) := by
    have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge16
    linarith only [hm1_ge, this, hlogW_ge64]
  have hq_ge_half : (d : ℝ) / 2 ≤ (q : ℝ) := by
    have hnat : d < 2 * q := by omega
    have hc : (d : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hnat
    linarith only [hc]
  have hD_pos : (0 : ℝ) < (paramD m q : ℝ) := by
    dsimp only [paramD]; positivity
  have hD_lo : ((1 / 4) * Real.log W) * ((d : ℝ) / 2) ≤ (paramD m q : ℝ) := by
    have hD_ge : ((m : ℝ) + 1) * ((d : ℝ) / 2) ≤ (paramD m q : ℝ) := by
      dsimp only [paramD]; push_cast
      exact mul_le_mul_of_nonneg_left hq_ge_half (by positivity)
    exact (mul_le_mul_of_nonneg_right hm1_ge (by positivity)).trans hD_ge
  have hKD : (paramK m q : ℝ) ≤ 2 * (paramD m q : ℝ) := by
    dsimp only [paramK, paramD]; push_cast
    have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith only [hm2_r, hq0]
  have hW_div_ge64 : 64 ≤ W / Real.log W := by
    refine hlogW_ge64.trans ?_
    rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
    have h1 := log_le_sqrt_of_one_le hW1
    calc
      Real.log W * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
        mul_self_le_mul_self (by linarith only [hlogW_ge64]) h1
      _ = W := Real.mul_self_sqrt hW_pos.le
  have hlogW_ge8192 : 8192 ≤ Real.log W := by nlinarith only [hlogW_ge1024, hCnet_ge8192]
  have ht1a :
      (7 * H_y) / (paramD m q : ℝ) ≤
        896 * (n : ℝ) * (W / Real.log W) + (1 / 8) * C_net * Δ_K := by
    have hHy_d : H_y ≤ 4 * X_0 * (d : ℝ) := by
      have hh : H_x ≤ 2 * X_0 * (d : ℝ) := (div_le_iff₀ hd_pos).mp hHxd_hi
      linarith only [hHy_le_two, hh]
    have hstep : (7 * H_y) / (paramD m q : ℝ) ≤ 224 * (X_0 / Real.log W) := by
      rw [div_le_iff₀ hD_pos]
      have hm := mul_le_mul_of_nonneg_left hD_lo
        (by positivity : 0 ≤ 224 * (X_0 / Real.log W))
      have hsimp :
          (224 * (X_0 / Real.log W)) * (((1 / 4) * Real.log W) * ((d : ℝ) / 2)) =
            7 * (4 * X_0 * (d : ℝ)) := by
        field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]; ring
      rw [hsimp] at hm
      linarith only [hHy_d, hm]
    have hsplit_X0 :
        224 * (X_0 / Real.log W) =
          896 * (n : ℝ) * (W / Real.log W) +
            (896 / Real.log W) * (C_net * Δ_K) := by
      dsimp only [X_0]; field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]; ring
    have h896 : 896 / Real.log W ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith only [hlogW_ge64])]; linarith only [hlogW_ge8192]
    have hm_Δ := mul_le_mul_of_nonneg_right h896 (mul_nonneg hCnet_pos.le hΔ_nn)
    linarith only [hstep, hsplit_X0, hm_Δ]
  have ht1b :
      ((2 * (paramK m q : ℝ) / (m : ℝ)) * ((n : ℝ) * W)) / (paramD m q : ℝ) ≤
        32 * (n : ℝ) * (W / Real.log W) := by
    have hrew :
        ((2 * (paramK m q : ℝ) / (m : ℝ)) * ((n : ℝ) * W)) / (paramD m q : ℝ) =
          ((2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ))) * ((n : ℝ) * W) := by
      field_simp [hD_pos.ne', hm_pos.ne']
    rw [hrew]
    have ha : (paramK m q : ℝ) / (paramD m q : ℝ) ≤ 2 := (div_le_iff₀ hD_pos).mpr hKD
    have hb : 2 / (m : ℝ) ≤ 16 / Real.log W := by
      rw [div_le_div_iff₀ hm_pos (by linarith only [hlogW_ge64])]
      linarith only [hm_ge_eighth]
    calc
      ((2 / (m : ℝ)) * ((paramK m q : ℝ) / (paramD m q : ℝ))) * ((n : ℝ) * W)
        ≤ ((16 / Real.log W) * 2) * ((n : ℝ) * W) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hb ha (by positivity) (by positivity))
            (mul_nonneg (zero_le_one.trans hn_ge1) hW_pos.le)
      _ = 32 * (n : ℝ) * (W / Real.log W) := by ring
  have ht1c :
      ((paramK m q : ℝ) * (n : ℝ) * (2 * (n : ℝ) + (1 / 2) * Δ_K)) / (paramD m q : ℝ) ≤
        4 * (n : ℝ) ^ 2 * (W / Real.log W) + (1 / 16) * C_net * Δ_K := by
    have hrew :
        ((paramK m q : ℝ) * (n : ℝ) * (2 * (n : ℝ) + (1 / 2) * Δ_K)) / (paramD m q : ℝ) =
          ((paramK m q : ℝ) / (paramD m q : ℝ)) *
            ((n : ℝ) * (2 * (n : ℝ) + (1 / 2) * Δ_K)) := by
      field_simp [hD_pos.ne']
    rw [hrew]
    have ha : (paramK m q : ℝ) / (paramD m q : ℝ) ≤ 2 := (div_le_iff₀ hD_pos).mpr hKD
    have h1 :
        ((paramK m q : ℝ) / (paramD m q : ℝ)) *
            ((n : ℝ) * (2 * (n : ℝ) + (1 / 2) * Δ_K)) ≤
          4 * (n : ℝ) ^ 2 + (n : ℝ) * Δ_K := by
      have hm := mul_le_mul_of_nonneg_right ha
        (mul_nonneg (zero_le_one.trans hn_ge1) (by linarith only [hn_ge1, hΔ_nn] : 0 ≤ 2 * (n : ℝ) + (1 / 2) * Δ_K))
      linarith only [hm]
    have h2 : 4 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * (W / Real.log W) := by
      have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hsq, hW_div_ge64]
    have h3 : (n : ℝ) * Δ_K ≤ (1 / 16) * C_net * Δ_K := by
      have hd : C_net = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
      have hnc : (n : ℝ) ≤ (1 / 16) * C_net := by nlinarith only [hd, hn_ge1]
      exact mul_le_mul_of_nonneg_right hnc hΔ_nn
    linarith only [h1, h2, h3]
  have hrhs1 :
      psi_height / (paramD m q : ℝ) ≤
        (928 * (n : ℝ) + 4 * (n : ℝ) ^ 2) * (W / Real.log W) +
          (3 / 16) * C_net * Δ_K := by
    have hdiv := div_le_div_of_nonneg_right hupper hD_pos.le
    rw [add_div, add_div] at hdiv
    linarith only [hdiv, ht1a, ht1b, ht1c]
  have hrhs2 :
      (n : ℝ) * Real.log B_arch / ((m : ℝ) + 1) ≤
        32 * (n : ℝ) * (W / Real.log W) + (1 / 16) * C_net * Δ_K := by
    have hlogB_le : (n : ℝ) * Real.log B_arch ≤ 2 * X_0 := by
      have hGn_nn : 0 ≤ G_net := mul_nonneg hCnet_pos.le (by linarith only [hW_div_ge64, hΔ_nn])
      linarith only [hn_logB, hG_le_2X0, hGn_nn]
    have h1 :
        (n : ℝ) * Real.log B_arch / ((m : ℝ) + 1) ≤ (2 * X_0) / ((1 / 4) * Real.log W) :=
      div_le_div₀ (by positivity) hlogB_le (by linarith only [hlogW_ge64]) hm1_ge
    have h2 :
        (2 * X_0) / ((1 / 4) * Real.log W) =
          32 * (n : ℝ) * (W / Real.log W) + (32 / Real.log W) * (C_net * Δ_K) := by
      dsimp only [X_0]; field_simp [(by linarith only [hlogW_ge64] : Real.log W ≠ 0)]; ring
    have h32 : 32 / Real.log W ≤ 1 / 16 := by
      rw [div_le_iff₀ (by linarith only [hlogW_ge64])]; linarith only [hlogW_ge8192]
    have hm_Δ := mul_le_mul_of_nonneg_right h32 (mul_nonneg hCnet_pos.le hΔ_nn)
    linarith only [h1, h2, hm_Δ]
  have hrhs3 :
      30 * (n : ℝ) * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤ 30 * (n : ℝ) * (W / Real.log W) := by
    have hm_pow := m_add_two_mul_two_pow_le_div_log hW1 hlogW_ge64 hm_le
    calc
      30 * (n : ℝ) * ((m : ℝ) + 2) * (2 : ℝ) ^ m
        = (30 * (n : ℝ)) * (((m : ℝ) + 2) * (2 : ℝ) ^ m) := by ring
      _ ≤ (30 * (n : ℝ)) * (W / Real.log W) :=
          mul_le_mul_of_nonneg_left hm_pow (by linarith only [hn_ge1])
      _ = 30 * (n : ℝ) * (W / Real.log W) := by ring
  have hlhs_eq : (G_tot - (n : ℝ) * Real.log B_arch) / 2 = (1 / 2) * G_net := by
    change _ = (1 / 2) * (uniformNetC n * (W / Real.log W + Δ_K))
    linarith only [hn_logB]
  have hrhs_le_quarter :
      psi_height / (paramD m q : ℝ) +
          (n : ℝ) * Real.log B_arch / ((m : ℝ) + 1) +
          30 * (n : ℝ) * ((m : ℝ) + 2) * (2 : ℝ) ^ m ≤
        (1 / 4) * G_net := by
    have hcoefW : 990 * (n : ℝ) + 4 * (n : ℝ) ^ 2 ≤ (1 / 4) * C_net := by
      have hd : C_net = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
      nlinarith only [hd, hn_ge1]
    have hmW := mul_le_mul_of_nonneg_right hcoefW (by linarith only [hW_div_ge64] : 0 ≤ W / Real.log W)
    have hGn_def : G_net = C_net * (W / Real.log W + Δ_K) := rfl
    linarith only [hrhs1, hrhs2, hrhs3, hmW, hGn_def]
  have hGn_pos : 0 < G_net :=
    mul_pos hCnet_pos (by linarith only [hW_div_ge64, hΔ_nn])
  linarith only [hadelic, hlhs_eq, hrhs_le_quarter, hGn_pos]

private lemma uniform_pigeonhole_card_ge_arc_threshold
    {n d A M_shell B_id card_Py card_Jset : ℕ} {W Δ_K G_tot B_arch : ℝ}
    (hn_pos : 1 ≤ n)
    (hW_floor : uniformRadFloor n ≤ W)
    (hΔ_nn : 0 ≤ Δ_K)
    (hd_ge1 : 1 ≤ d)
    (hM_pos : 1 ≤ M_shell)
    (hBid_ge1_nat : 1 ≤ B_id)
    (hBid_real_le : (B_id : ℝ) ≤ (3 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K))
    (hJ_ge_d4 : (d : ℝ) / 4 ≤ ((A / 4 : ℕ) : ℝ))
    (hAd_le : 1 + (A : ℝ) / (d : ℝ) ≤ 21 * (4 * (n : ℝ) * W + 4 * uniformNetC n * Δ_K))
    (hsqrt_d_ge :
      Real.exp (uniformStarC n * (W * Real.log (Real.log W) / Real.log W + Δ_K)) ≤
        Real.sqrt (d : ℝ))
    (hcard_Py : (card_Py : ℝ) ≤ 3 * (n : ℝ) * W / Real.log W)
    (hB1 : 1 ≤ B_arch)
    (hG_le_2X0 : G_tot ≤ 2 * (4 * (n : ℝ) * W + 4 * uniformNetC n * Δ_K))
    (hn_logB : (n : ℝ) * Real.log B_arch = G_tot - uniformNetC n * (W / Real.log W + Δ_K))
    (hexpG_div_M :
      Real.exp G_tot / (M_shell : ℝ) ≤
        4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K + uniformNetC n * (W / Real.log W + Δ_K)))
    (hJset_card_raw :
      ((A / 4 : ℕ) : ℝ) * (M_shell : ℝ) ≤
        (card_Jset : ℝ) *
          (((B_id : ℝ) ^ (n + 1)) *
            (((Nat.floor ((1 / 4) * Real.log W) : ℕ) : ℝ) ^ card_Py) *
            ((544 * (((n : ℝ) + 1) * Real.log B_arch +
              (1 + W + 2 * (n : ℝ) + (1 / 2) * Δ_K))) ^ n) *
            Real.exp G_tot)) :
    let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
    131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤ (card_Jset : ℝ) := by
  intro m
  obtain ⟨hn_ge1, hCnet_ge8192, _, hn_le_Cnet, _⟩ := uniformNetC_bounds hn_pos
  obtain ⟨hW_pos, hW_ge16, hW1, _, hlogW_ge64, _, hdiv_le_Ψ, _, hΨ_ge64, hW_le_expΨ⟩ :=
    uniform_large_W_bounds hn_pos hW_floor
  set C_net : ℝ := uniformNetC n
  set C_star : ℝ := uniformStarC n
  set Ψ_W : ℝ := W * Real.log (Real.log W) / Real.log W
  let X_0 : ℝ := 4 * (n : ℝ) * W + 4 * C_net * Δ_K
  let G_net : ℝ := C_net * (W / Real.log W + Δ_K)
  let L_rel : ℝ := 1 + W + 2 * (n : ℝ) + (1 / 2) * Δ_K
  let L_tot : ℝ := ((n : ℝ) + 1) * Real.log B_arch + L_rel
  have hCnet_pos : 0 < C_net := by linarith only [hCnet_ge8192]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hμ_ge1 : 1 ≤ m := by omega
  have hX0_le : X_0 ≤ 4 * C_net * (W + Δ_K) := by
    dsimp only [X_0]
    nlinarith only [hn_le_Cnet, hW_pos, hCnet_pos, hΔ_nn]
  have hW_add_Δ : W + Δ_K ≤ Real.exp (Ψ_W + Δ_K) := by
    calc
      W + Δ_K ≤ W * (1 + Δ_K) := by nlinarith only [hW1, hΔ_nn]
      _ ≤ Real.exp Ψ_W * Real.exp Δ_K :=
        mul_le_mul hW_le_expΨ (by linarith [Real.add_one_le_exp Δ_K]) (by linarith only [hΔ_nn])
          (Real.exp_pos _).le
      _ = Real.exp (Ψ_W + Δ_K) := (Real.exp_add _ _).symm
  have hL_one : 1 ≤ L_rel := by dsimp only [L_rel]; nlinarith only [hW_ge16, hn_ge1, hΔ_nn]
  have hM_rpos : (0 : ℝ) < (M_shell : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM_pos)
  have hJset_div :
      (d : ℝ) / 4 ≤
        (card_Jset : ℝ) *
          (((B_id : ℝ) ^ (n + 1)) * ((m : ℝ) ^ card_Py) *
            ((544 * L_tot) ^ n) * (Real.exp G_tot / (M_shell : ℝ))) := by
    have h1 := (le_div_iff₀ hM_rpos).mpr hJset_card_raw
    have hrw :
        (card_Jset : ℝ) *
            (((B_id : ℝ) ^ (n + 1)) * ((m : ℝ) ^ card_Py) *
              ((544 * L_tot) ^ n) * Real.exp G_tot) / (M_shell : ℝ) =
        (card_Jset : ℝ) *
          (((B_id : ℝ) ^ (n + 1)) * ((m : ℝ) ^ card_Py) *
            ((544 * L_tot) ^ n) * (Real.exp G_tot / (M_shell : ℝ))) := by
      ring
    rw [hrw] at h1
    exact hJ_ge_d4.trans h1
  have hm_le_W : (m : ℝ) ≤ W := by
    have h1 : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
    have h2 : Real.log W ≤ W := (log_le_sqrt_of_one_le hW1).trans (by
      have hm' : 1 * Real.sqrt W ≤ Real.sqrt W * Real.sqrt W :=
        mul_le_mul_of_nonneg_right
          (by have := Real.sqrt_le_sqrt hW1; rwa [Real.sqrt_one] at this)
          (Real.sqrt_nonneg W)
      rwa [one_mul, Real.mul_self_sqrt hW_pos.le] at hm')
    linarith only [h1, h2, hlogW_ge64]
  have hlog_d_le : Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) :=
    log_le_sqrt_of_one_le (Nat.one_le_cast.mpr hd_ge1)
  have hCW_nn : 0 ≤ C_net * (W + Δ_K) :=
    mul_nonneg hCnet_pos.le (by linarith only [hW_pos, hΔ_nn])
  have hArc_pre :
      4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ))) ≤
        Real.exp (800000 * C_net * (Ψ_W + Δ_K)) := by
    have hW6 : (m : ℝ) ^ 6 ≤ (Real.exp Ψ_W) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hm_le_W.trans hW_le_expΨ) 6
    rw [← Real.exp_nat_mul] at hW6
    have h21 : 4 * 131072 * (21 * X_0) ≤ (45000000 * C_net) * Real.exp (Ψ_W + Δ_K) := by
      calc
        4 * 131072 * (21 * X_0) ≤ (45000000 * C_net) * (W + Δ_K) := by
          linarith only [hX0_le, hCW_nn]
        _ ≤ (45000000 * C_net) * Real.exp (Ψ_W + Δ_K) :=
            mul_le_mul_of_nonneg_left hW_add_Δ (by positivity)
    calc
      4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))
        ≤ (4 * 131072 * (21 * X_0)) * (m : ℝ) ^ 6 := by
          have hm6_nn : 0 ≤ (m : ℝ) ^ 6 := by positivity
          nlinarith only [hm6_nn, hAd_le]
      _ ≤ ((45000000 * C_net) * Real.exp (Ψ_W + Δ_K)) * Real.exp (6 * Ψ_W) :=
          mul_le_mul h21 hW6 (by positivity) (by positivity)
      _ ≤ (Real.exp (45000000 * C_net) * Real.exp (Ψ_W + Δ_K)) * Real.exp (6 * Ψ_W) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (self_le_exp _) (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (45000000 * C_net + (Ψ_W + Δ_K) + 6 * Ψ_W) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (800000 * C_net * (Ψ_W + Δ_K)) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hΨ_ge64, hΔ_nn, hCnet_ge8192]
  have hBid_ge1 : (1 : ℝ) ≤ (B_id : ℝ) := by exact_mod_cast hBid_ge1_nat
  have hBid_pow : ((B_id : ℝ) ^ (n + 1)) ≤ Real.exp (C_net * (Ψ_W + Δ_K)) := by
    have h3_exp : (3 : ℝ) ≤ Real.exp 2 := by
      have hh := Real.add_one_le_exp (2 : ℝ); linarith only [hh]
    have hBid_le : (B_id : ℝ) ≤ Real.exp (2 * (n : ℝ) + (1 / 2) * Δ_K) := by
      calc
        (B_id : ℝ) ≤ (3 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K) := hBid_real_le
        _ ≤ (Real.exp 2) ^ n * Real.exp ((1 / 2) * Δ_K) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h3_exp n) (Real.exp_pos _).le
        _ = Real.exp (2 * (n : ℝ) + (1 / 2) * Δ_K) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    calc
      ((B_id : ℝ) ^ (n + 1))
        ≤ (Real.exp (2 * (n : ℝ) + (1 / 2) * Δ_K)) ^ (n + 1) :=
          pow_le_pow_left₀ (by linarith only [hBid_ge1]) hBid_le (n + 1)
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * (2 * (n : ℝ) + (1 / 2) * Δ_K)) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (C_net * (Ψ_W + Δ_K)) := by
          apply Real.exp_le_exp.mpr
          push_cast
          have hd : C_net = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
          have h1 : ((n : ℝ) + 1) * (2 * (n : ℝ)) ≤ C_net * Ψ_W := by
            have ha : ((n : ℝ) + 1) * (2 * (n : ℝ)) ≤ C_net := by nlinarith only [hd, hn_ge1]
            nlinarith only [ha, hΨ_ge64, hCnet_pos]
          have h2 : ((n : ℝ) + 1) * ((1 / 2) * Δ_K) ≤ C_net * Δ_K := by
            have hb : (1 / 2) * ((n : ℝ) + 1) ≤ C_net := by nlinarith only [hd, hn_ge1]
            have hm := mul_le_mul_of_nonneg_right hb hΔ_nn
            linarith only [hm]
          linarith only [h1, h2]
  have hm_Py : ((m : ℝ) ^ card_Py) ≤ Real.exp (C_net * (Ψ_W + Δ_K)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ_ge1)
    have hm_le_logW : (m : ℝ) ≤ Real.log W := by
      have h1 : (m : ℝ) ≤ (1 / 4) * Real.log W := Nat.floor_le (by linarith only [hlogW_ge64])
      linarith only [h1, hlogW_ge64]
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hμ_ge1)
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (Real.log W) :=
      Real.log_le_log hm_pos hm_le_logW
    calc
      ((m : ℝ) ^ card_Py) = (Real.exp (Real.log (m : ℝ))) ^ card_Py := by
        rw [Real.exp_log hm_pos]
      _ = Real.exp ((card_Py : ℝ) * Real.log (m : ℝ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((3 * (n : ℝ) * W / Real.log W) * Real.log (Real.log W)) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul hcard_Py hlogm_le hlogm_nn (by positivity)
      _ ≤ Real.exp (C_net * (Ψ_W + Δ_K)) := by
        apply Real.exp_le_exp.mpr
        have hrw : (3 * (n : ℝ) * W / Real.log W) * Real.log (Real.log W) =
            3 * (n : ℝ) * Ψ_W := by ring
        rw [hrw]
        have h3n : 3 * (n : ℝ) ≤ C_net := by
          have hd : C_net = 4096 * ((n : ℝ) ^ 2 + 1) := rfl
          nlinarith only [hd, hn_ge1]
        nlinarith only [h3n, hΨ_ge64, hCnet_pos, hΔ_nn]
  have hLtot_ge1 : 1 ≤ L_tot := by
    dsimp only [L_tot]
    have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
    nlinarith only [hn_ge1, hlogB_nn, hL_one]
  have hLtot_pow :
      ((544 * L_tot) ^ n) ≤
        Real.exp ((30000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) := by
    have hlogB_le : Real.log B_arch ≤ 8 * C_net * (W + Δ_K) := by
      have hlogB_nn : 0 ≤ Real.log B_arch := Real.log_nonneg hB1
      have h1 : Real.log B_arch ≤ (n : ℝ) * Real.log B_arch := by nlinarith only [hn_ge1, hlogB_nn]
      have hGn_nn : 0 ≤ G_net := by dsimp only [G_net]; positivity
      linarith only [h1, hGn_nn, hn_logB, hG_le_2X0, hX0_le]
    have hLrel_le : L_rel ≤ 4 * C_net * (W + Δ_K) := by
      dsimp only [L_rel]
      nlinarith only [hW_ge16, hn_le_Cnet, hCnet_ge8192, hΔ_nn]
    have h544_le :
        544 * L_tot ≤ Real.exp ((15000 * ((n : ℝ) + 1) * C_net) * (Ψ_W + Δ_K)) := by
      have h1 : 544 * L_tot ≤ (7000 * ((n : ℝ) + 1) * C_net) * (W + Δ_K) := by
        dsimp only [L_tot]
        set Z : ℝ := (((n : ℝ) + 1) * C_net) * (W + Δ_K)
        have hZ_nn : 0 ≤ Z :=
          mul_nonneg (by nlinarith only [hn_ge1, hCnet_pos]) (by linarith only [hW_pos, hΔ_nn])
        have hmul_W : ((n : ℝ) + 1) * Real.log B_arch ≤ 8 * Z := by
          have hm := mul_le_mul_of_nonneg_left hlogB_le (by linarith only [hn_ge1] : 0 ≤ (n : ℝ) + 1)
          have hrw : ((n : ℝ) + 1) * (8 * C_net * (W + Δ_K)) = 8 * Z := by dsimp only [Z]; ring
          rwa [hrw] at hm
        have hLrel2 : L_rel ≤ 4 * Z := by
          have hm := mul_le_mul_of_nonneg_right (by linarith only [hn_ge1] : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1)) hCW_nn
          have hrw : (4 * ((n : ℝ) + 1)) * (C_net * (W + Δ_K)) = 4 * Z := by dsimp only [Z]; ring
          rw [hrw] at hm
          have hLrel_le' : L_rel ≤ 4 * (C_net * (W + Δ_K)) := by linarith only [hLrel_le]
          exact hLrel_le'.trans hm
        have hrw7 : (7000 * ((n : ℝ) + 1) * C_net) * (W + Δ_K) = 7000 * Z := by dsimp only [Z]; ring
        rw [hrw7]
        linarith only [hmul_W, hLrel2, hZ_nn]
      calc
        544 * L_tot ≤ (7000 * ((n : ℝ) + 1) * C_net) * Real.exp (Ψ_W + Δ_K) :=
          h1.trans (mul_le_mul_of_nonneg_left hW_add_Δ (by positivity))
        _ ≤ Real.exp (7000 * ((n : ℝ) + 1) * C_net) * Real.exp (Ψ_W + Δ_K) :=
          mul_le_mul_of_nonneg_right (self_le_exp _) (Real.exp_pos _).le
        _ = Real.exp (7000 * ((n : ℝ) + 1) * C_net + (Ψ_W + Δ_K)) :=
          (Real.exp_add _ _).symm
        _ ≤ Real.exp ((15000 * ((n : ℝ) + 1) * C_net) * (Ψ_W + Δ_K)) := by
          apply Real.exp_le_exp.mpr
          have hCn1 : 8192 ≤ ((n : ℝ) + 1) * C_net := by nlinarith only [hn_ge1, hCnet_ge8192]
          nlinarith only [hCn1, hΨ_ge64, hΔ_nn]
    calc
      ((544 * L_tot) ^ n)
        ≤ (Real.exp ((15000 * ((n : ℝ) + 1) * C_net) * (Ψ_W + Δ_K))) ^ n :=
          pow_le_pow_left₀ (by linarith only [hLtot_ge1]) h544_le n
      _ = Real.exp ((n : ℝ) * ((15000 * ((n : ℝ) + 1) * C_net) * (Ψ_W + Δ_K))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((30000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) := by
          apply Real.exp_le_exp.mpr
          have h2n : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) ^ 2 + 1) := by nlinarith only [hn_ge1]
          have hpos : 0 ≤ 15000 * C_net * (Ψ_W + Δ_K) := by positivity
          have hm' := mul_le_mul_of_nonneg_right h2n hpos
          linarith only [hm']
  have hexp_M : Real.exp G_tot / (M_shell : ℝ) ≤ Real.exp (2 * C_net * (Ψ_W + Δ_K)) := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have hh := Real.add_one_lt_exp (one_ne_zero); linarith only [hh]
    have h4_2n : 4 * (2 : ℝ) ^ n ≤ Real.exp (2 + (n : ℝ)) := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2_le_e 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h2n : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
        calc
          (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2_le_e n
          _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      calc
        4 * (2 : ℝ) ^ n ≤ Real.exp 2 * Real.exp (n : ℝ) :=
          mul_le_mul h4 h2n (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 + (n : ℝ)) := (Real.exp_add _ _).symm
    have hGnet_le : G_net ≤ C_net * (Ψ_W + Δ_K) := by
      dsimp only [G_net]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hdiv_le_Ψ Δ_K) hCnet_pos.le
    calc
      Real.exp G_tot / (M_shell : ℝ)
        ≤ 4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K + G_net) := hexpG_div_M
      _ ≤ Real.exp (2 + (n : ℝ)) * Real.exp ((1 / 2) * Δ_K + C_net * (Ψ_W + Δ_K)) :=
          mul_le_mul h4_2n (Real.exp_le_exp.mpr (by linarith only [hGnet_le]))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (2 + (n : ℝ) + ((1 / 2) * Δ_K + C_net * (Ψ_W + Δ_K))) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * C_net * (Ψ_W + Δ_K)) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hn_le_Cnet, hCnet_ge8192, hΨ_ge64, hΔ_nn]
  set P_buck : ℝ :=
    ((B_id : ℝ) ^ (n + 1)) * ((m : ℝ) ^ card_Py) *
      ((544 * L_tot) ^ n) * (Real.exp G_tot / (M_shell : ℝ))
  have hPbuck_pos : 0 < P_buck := by
    dsimp only [P_buck]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hμ_ge1)
    positivity
  have hPbuck_le :
      P_buck ≤ Real.exp ((40000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) := by
    have h12 :
        ((B_id : ℝ) ^ (n + 1)) * ((m : ℝ) ^ card_Py) ≤
          Real.exp (2 * C_net * (Ψ_W + Δ_K)) := by
      calc
        ((B_id : ℝ) ^ (n + 1)) * ((m : ℝ) ^ card_Py)
          ≤ Real.exp (C_net * (Ψ_W + Δ_K)) * Real.exp (C_net * (Ψ_W + Δ_K)) :=
            mul_le_mul hBid_pow hm_Py (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * C_net * (Ψ_W + Δ_K)) := by rw [← Real.exp_add]; ring_nf
    have h123 :
        ((B_id : ℝ) ^ (n + 1)) * ((m : ℝ) ^ card_Py) * ((544 * L_tot) ^ n) ≤
          Real.exp ((2 * C_net + 30000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) := by
      calc
        ((B_id : ℝ) ^ (n + 1)) * ((m : ℝ) ^ card_Py) * ((544 * L_tot) ^ n)
          ≤ Real.exp (2 * C_net * (Ψ_W + Δ_K)) *
              Real.exp ((30000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) :=
            mul_le_mul h12 hLtot_pow (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((2 * C_net + 30000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) := by
            rw [← Real.exp_add]; ring_nf
    calc
      P_buck
        ≤ Real.exp ((2 * C_net + 30000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) *
            Real.exp (2 * C_net * (Ψ_W + Δ_K)) :=
          mul_le_mul h123 hexp_M (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((4 * C_net + 30000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((40000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) := by
          apply Real.exp_le_exp.mpr
          have hcoef : 4 * C_net + 30000 * ((n : ℝ) ^ 2 + 1) * C_net ≤
              40000 * ((n : ℝ) ^ 2 + 1) * C_net := by
            have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
            nlinarith only [hsq, hCnet_pos]
          exact mul_le_mul_of_nonneg_right hcoef (by linarith only [hΨ_ge64, hΔ_nn])
  have hprod_exp :
      (4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck ≤
        Real.sqrt (d : ℝ) := by
    calc
      (4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck
        ≤ Real.exp (800000 * C_net * (Ψ_W + Δ_K)) *
            Real.exp ((40000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) :=
          mul_le_mul hArc_pre hPbuck_le hPbuck_pos.le (Real.exp_pos _).le
      _ = Real.exp ((800000 * C_net + 40000 * ((n : ℝ) ^ 2 + 1) * C_net) * (Ψ_W + Δ_K)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (C_star * (Ψ_W + Δ_K)) := by
          apply Real.exp_le_exp.mpr
          have hd : C_star = 1048576 * ((n : ℝ) ^ 2 + 1) * C_net := rfl
          have hcoef : 800000 * C_net + 40000 * ((n : ℝ) ^ 2 + 1) * C_net ≤ C_star := by
            have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge1]
            nlinarith only [hd, hsq1, hCnet_pos]
          exact mul_le_mul_of_nonneg_right hcoef (by linarith only [hΨ_ge64, hΔ_nn])
      _ ≤ Real.sqrt (d : ℝ) := hsqrt_d_ge
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hd_ge1)
  have hmul_log :
      (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ)) * (4 * P_buck) ≤
        (card_Jset : ℝ) * (4 * P_buck) := by
    have h1 :
        ((4 * (131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)))) * P_buck) * Real.log (d : ℝ) ≤
          Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
      mul_le_mul hprod_exp hlog_d_le hlogd_nn (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hd_pos.le] at h1
    have h2 : (d : ℝ) ≤ (card_Jset : ℝ) * (4 * P_buck) := by
      dsimp only [P_buck]
      linarith only [hJset_div]
    linarith only [h1, h2]
  exact le_of_mul_le_mul_right hmul_log (by positivity)

private lemma uniform_blichfeldt_shell_bounds
    {n : ℕ} {W D_abs Δ_K G_tot : ℝ}
    (hn_pos : 1 ≤ n)
    (hW_floor : uniformRadFloor n ≤ W)
    (hdiscr_ge1 : 1 ≤ D_abs)
    (hΔ_def : Δ_K = Real.log D_abs)
    (hG_lo :
      (4 * (n : ℝ) * W + 4 * uniformNetC n * Δ_K) - (n : ℝ) * W - (n : ℝ) * Real.log 8 ≤ G_tot) :
    ∃ (B_arch : ℝ) (M_shell : ℕ),
      1 ≤ B_arch ∧
      (n : ℝ) * Real.log B_arch = G_tot - uniformNetC n * (W / Real.log W + Δ_K) ∧
      (n : ℝ) * Real.log (2 * B_arch) < G_tot ∧
      1 ≤ M_shell ∧
      ((M_shell + 1 : ℕ) : ℝ) * Real.sqrt D_abs < (B_arch / 2) ^ n ∧
      Real.exp G_tot / (M_shell : ℝ) ≤
        4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K + uniformNetC n * (W / Real.log W + Δ_K)) ∧
      Real.sqrt D_abs = Real.exp ((1 / 2) * Δ_K) := by
  obtain ⟨hn_ge1, hCnet_ge8192, _, hn_le_Cnet, _⟩ := uniformNetC_bounds hn_pos
  obtain ⟨hW_pos, hW_ge16, hW1, hlogW_ge1024, hlogW_ge64, _, _, _, _, _⟩ :=
    uniform_large_W_bounds hn_pos hW_floor
  have hn_rpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
  have hdiscr_pos : 0 < D_abs := zero_lt_one.trans_le hdiscr_ge1
  have hΔ_nn : 0 ≤ Δ_K := by rw [hΔ_def]; exact Real.log_nonneg hdiscr_ge1
  set C_net : ℝ := uniformNetC n
  let X_0 : ℝ := 4 * (n : ℝ) * W + 4 * C_net * Δ_K
  let G_net : ℝ := C_net * (W / Real.log W + Δ_K)
  have hCnet_pos : 0 < C_net := by linarith only [hCnet_ge8192]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog8_le3 : Real.log 8 ≤ 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]; push_cast
    linarith only [hlog2_le1]
  have hG_diff_ge : (n : ℝ) * W + 3 * C_net * Δ_K ≤ G_tot - G_net := by
    have h2 : (n : ℝ) * Real.log 8 ≤ 3 * (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog8_le3 hn_rpos.le).trans_eq (mul_comm _ _)
    have h3 : 3 * (n : ℝ) ≤ (n : ℝ) * W := by
      calc
        3 * (n : ℝ) = (n : ℝ) * 3 := by ring
        _ ≤ (n : ℝ) * W := mul_le_mul_of_nonneg_left (by linarith only [hW_ge16]) hn_rpos.le
    have hCnetW : C_net * (W / Real.log W) ≤ (n : ℝ) * W := by
      have hdiv : C_net / Real.log W ≤ 1 := by
        rw [div_le_one (by linarith only [hlogW_ge64])]
        linarith only [hlogW_ge1024, hCnet_pos]
      calc
        C_net * (W / Real.log W) = (C_net / Real.log W) * W := by ring
        _ ≤ 1 * W := mul_le_mul_of_nonneg_right hdiv hW_pos.le
        _ ≤ (n : ℝ) * W := mul_le_mul_of_nonneg_right hn_ge1 hW_pos.le
    have hGn_def : G_net = C_net * (W / Real.log W) + C_net * Δ_K := by dsimp only [G_net]; ring
    linarith only [hG_lo, h2, h3, hCnetW, hGn_def]
  let B_arch : ℝ := Real.exp ((G_tot - G_net) / (n : ℝ))
  have hG_diff_nn : 0 ≤ G_tot - G_net := by
    have h1 : 0 ≤ (n : ℝ) * W := mul_nonneg hn_rpos.le hW_pos.le
    have h2 : 0 ≤ 3 * C_net * Δ_K := by positivity
    linarith only [h1, h2, hG_diff_ge]
  have hB1 : 1 ≤ B_arch :=
    Real.one_le_exp (div_nonneg hG_diff_nn hn_rpos.le)
  have hn_logB : (n : ℝ) * Real.log B_arch = G_tot - G_net := by
    dsimp only [B_arch]
    rw [Real.log_exp, mul_div_cancel₀ _ hn_rpos.ne']
  have hG_gt_shell : (n : ℝ) * Real.log (2 * B_arch) < G_tot := by
    have hlog2B :
        (n : ℝ) * Real.log (2 * B_arch) =
          (n : ℝ) * Real.log 2 + (G_tot - G_net) := by
      rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hB1).ne', mul_add, hn_logB]
    have hW_div_ge64 : 64 ≤ W / Real.log W := hlogW_ge64.trans (by
      rw [le_div_iff₀ (by linarith only [hlogW_ge64])]
      have h1 := log_le_sqrt_of_one_le hW1
      calc
        Real.log W * Real.log W ≤ Real.sqrt W * Real.sqrt W :=
          mul_self_le_mul_self (by linarith only [hlogW_ge64]) h1
        _ = W := Real.mul_self_sqrt hW_pos.le)
    have hGn_gt : (n : ℝ) * Real.log 2 < G_net := by
      dsimp only [G_net]
      nlinarith only [hn_ge1, hn_le_Cnet, hlog2_le1, hW_div_ge64, hCnet_pos, hΔ_nn]
    linarith only [hlog2B, hGn_gt]
  let V_shell : ℝ := (B_arch / 2) ^ n / Real.sqrt D_abs
  have hsqrt_discr_exp : Real.sqrt D_abs = Real.exp ((1 / 2) * Δ_K) := by
    rw [hΔ_def, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiscr_pos]
    ring_nf
  have hB_pow_eq : (B_arch / 2) ^ n = Real.exp (G_tot - G_net) / (2 : ℝ) ^ n := by
    rw [div_pow]; congr 1; dsimp only [B_arch]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_rpos.ne']
  have hV_ge16 : 16 ≤ V_shell := by
    dsimp only [V_shell]
    rw [hB_pow_eq, div_div, le_div_iff₀ (mul_pos (pow_pos (by norm_num) n) (Real.sqrt_pos.mpr hdiscr_pos))]
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have hh := Real.add_one_lt_exp (one_ne_zero); linarith only [hh]
    have h16_exp : (16 : ℝ) ≤ Real.exp 4 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le_e 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2n_exp : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc
        (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2_le_e n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    calc
      16 * ((2 : ℝ) ^ n * Real.sqrt D_abs)
        ≤ Real.exp 4 * (Real.exp (n : ℝ) * Real.exp ((1 / 2) * Δ_K)) := by
          rw [hsqrt_discr_exp]
          exact mul_le_mul h16_exp
            (mul_le_mul_of_nonneg_right h2n_exp (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (4 + (n : ℝ) + (1 / 2) * Δ_K) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (G_tot - G_net) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hn_ge1, hW_ge16, hCnet_ge8192, hΔ_nn, hG_diff_ge]
  let M_shell : ℕ := Nat.floor (V_shell / 2)
  have hM_ge8 : 8 ≤ M_shell := Nat.le_floor (by linarith only [hV_ge16])
  have hM_pos : 1 ≤ M_shell := by omega
  have hvol_shell : ((M_shell + 1 : ℕ) : ℝ) * Real.sqrt D_abs < (B_arch / 2) ^ n := by
    have hM_le : (M_shell : ℝ) ≤ V_shell / 2 := Nat.floor_le (by linarith only [hV_ge16])
    have hlt_V : ((M_shell + 1 : ℕ) : ℝ) < V_shell := by push_cast; linarith only [hM_le, hV_ge16]
    have hm := mul_lt_mul_of_pos_right hlt_V (Real.sqrt_pos.mpr hdiscr_pos)
    have hV_mul : V_shell * Real.sqrt D_abs = (B_arch / 2) ^ n :=
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hdiscr_pos).ne'
    rwa [hV_mul] at hm
  have hM_ge_quarter : V_shell / 4 ≤ (M_shell : ℝ) := by
    have hlt : V_shell / 2 < (M_shell : ℝ) + 1 := Nat.lt_floor_add_one (V_shell / 2)
    linarith only [hlt, hV_ge16]
  have hexpG_div_M :
      Real.exp G_tot / (M_shell : ℝ) ≤
        4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K + G_net) := by
    have hM_rpos : (0 : ℝ) < (M_shell : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM_pos)
    rw [div_le_iff₀ hM_rpos]
    have h1 : V_shell / 4 = Real.exp (G_tot - G_net) / (4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K)) := by
      dsimp only [V_shell]
      rw [hB_pow_eq, hsqrt_discr_exp]
      field_simp
    have h2 :
        Real.exp G_tot =
          (4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K + G_net)) * (V_shell / 4) := by
      rw [h1, Real.exp_add]
      have hden_ne : (4 * (2 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K)) ≠ 0 := by positivity
      field_simp [hden_ne]
      rw [← Real.exp_add]
      congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left hM_ge_quarter (by positivity)
  exact ⟨B_arch, M_shell, hB1, hn_logB, hG_gt_shell, hM_pos, hvol_shell, hexpG_div_M, hsqrt_discr_exp⟩

/-- Core discriminant-explicit contradiction theorem at radical scale
`W = max (logarithmicRadical x) (uniformRadFloor (Module.finrank ℚ K))`:
proves `Height.logHeight₁ x ≤ exp (uniformExpC [K : ℚ] * (W * log log W / log W + log |discr K|))`
with constants depending **only on `[K : ℚ]`**. -/
theorem logHeight₁_le_exp_uniform_at_large_W {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let n : ℕ := Module.finrank ℚ K
    let W : ℝ := max (logarithmicRadical x) (uniformRadFloor n)
    let Δ_K : ℝ := Real.log |(NumberField.discr K : ℝ)|
    Height.logHeight₁ x ≤
      Real.exp (uniformExpC n * (W * Real.log (Real.log W) / Real.log W + Δ_K)) := by
  intro n W Δ_K
  by_contra h_gt
  push Not at h_gt
  have hn_pos : 1 ≤ n := finrank_rat_pos K
  obtain ⟨hn_ge1, hCnet_ge8192, hCnet_sq, hn_le_Cnet, _⟩ := uniformNetC_bounds hn_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
  have hW_rad : logarithmicRadical x ≤ W := le_max_left _ _
  have hW_floor : uniformRadFloor n ≤ W := le_max_right _ _
  obtain ⟨hW_pos, hW_ge16, hW1, hlogW_ge1024, hlogW_ge64, hloglogW_ge1,
      hdiv_le_Ψ, hlogW_le_Ψ, hΨ_ge64, hW_le_expΨ⟩ :=
    uniform_large_W_bounds hn_pos hW_floor
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hdiscr_ge1
  have hΔ_nn : 0 ≤ Δ_K := Real.log_nonneg hdiscr_ge1
  set C_net : ℝ := uniformNetC n
  set C_star : ℝ := uniformStarC n
  set Ψ_W : ℝ := W * Real.log (Real.log W) / Real.log W
  set H_x : ℝ := Height.logHeight₁ x
  set y : K := abcInvolution x
  set H_y : ℝ := Height.logHeight₁ y
  set X_0 : ℝ := 4 * (n : ℝ) * W + 4 * C_net * Δ_K
  have hCnet_pos : 0 < C_net := by linarith
  have hCstar_pos : 0 < C_star := by
    have hd : C_star = 1048576 * ((n : ℝ) ^ 2 + 1) * C_net := rfl
    nlinarith
  have hX0_ge : 4 * (n : ℝ) * W ≤ X_0 := by dsimp only [X_0]; nlinarith
  have hX0_pos : 0 < X_0 := by nlinarith
  have hX0_le : X_0 ≤ 4 * C_net * (W + Δ_K) := by dsimp only [X_0]; nlinarith
  have hW_add_Δ : W + Δ_K ≤ Real.exp (Ψ_W + Δ_K) := by
    calc
      W + Δ_K ≤ W * (1 + Δ_K) := by nlinarith
      _ ≤ Real.exp Ψ_W * Real.exp Δ_K :=
        mul_le_mul hW_le_expΨ (by linarith [Real.add_one_le_exp Δ_K]) (by linarith)
          (Real.exp_pos _).le
      _ = Real.exp (Ψ_W + Δ_K) := (Real.exp_add _ _).symm
  -- 1. Dyadic scale `d = ⌊H_x / X_0⌋₊`
  have h20000X0_exp : 20000 * X_0 ≤ Real.exp (100000 * C_net * (Ψ_W + Δ_K)) := by
    calc
      20000 * X_0 ≤ (80000 * C_net) * (W + Δ_K) := by linarith
      _ ≤ Real.exp (80000 * C_net) * Real.exp (Ψ_W + Δ_K) :=
          mul_le_mul (self_le_exp _) hW_add_Δ (by positivity) (Real.exp_pos _).le
      _ = Real.exp (80000 * C_net + (Ψ_W + Δ_K)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (100000 * C_net * (Ψ_W + Δ_K)) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hΨ_ge64, hΔ_nn, hCnet_ge8192]
  have hHx_split :
      Real.exp (2 * C_star * (Ψ_W + Δ_K)) * (20000 * X_0) < H_x := by
    have h1 :
        Real.exp (2 * C_star * (Ψ_W + Δ_K)) * (20000 * X_0) ≤
          Real.exp (uniformExpC n * (Ψ_W + Δ_K)) := by
      calc
        Real.exp (2 * C_star * (Ψ_W + Δ_K)) * (20000 * X_0)
          ≤ Real.exp (2 * C_star * (Ψ_W + Δ_K)) *
              Real.exp (100000 * C_net * (Ψ_W + Δ_K)) :=
            mul_le_mul_of_nonneg_left h20000X0_exp (Real.exp_pos _).le
        _ = Real.exp (uniformExpC n * (Ψ_W + Δ_K)) := by
            rw [← Real.exp_add]
            congr 1
            have hd : uniformExpC n = 2 * C_star + 100000 * C_net := rfl
            rw [hd]; ring
    exact h1.trans_lt h_gt
  have hHx_ge_20000X0 : 20000 * X_0 ≤ H_x := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * C_star * (Ψ_W + Δ_K)) := Real.one_le_exp (by positivity)
    nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hHx_gt_2nlog2 : 2 * ((n : ℝ) * Real.log 2) < H_x := by
    nlinarith [hX0_ge, hW_ge16, hn_ge1, hlog2_le1, hHx_ge_20000X0]
  have hHy_ge_half : H_x / 2 ≤ H_y := by
    have h := logHeight₁_le_abcInvolution_add hx0 hx1
    change H_x ≤ H_y + (n : ℝ) * Real.log 2 at h
    linarith
  have hHy_le_two : H_y ≤ 2 * H_x := by
    have h := logHeight₁_abcInvolution_le hx0
    change H_y ≤ H_x + (n : ℝ) * Real.log 2 at h
    have hnn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg hn_rpos.le (Real.log_nonneg (by norm_num))
    linarith
  have hHy1 : 1 ≤ H_y := by nlinarith [hX0_ge, hW_ge16, hn_ge1, hHx_ge_20000X0, hHy_ge_half]
  have hy0 : y ≠ 0 := abcInvolution_ne_zero hx0 hx1
  have hy1 : y ≠ 1 := abcInvolution_ne_one hx1
  let d : ℕ := Nat.floor (H_x / X_0)
  have hratio_ge20000 : (20000 : ℝ) ≤ H_x / X_0 := (le_div_iff₀ hX0_pos).mpr hHx_ge_20000X0
  have hd_ge20000 : 20000 ≤ d := Nat.le_floor hratio_ge20000
  have hd_ge16384 : 16384 ≤ d := by omega
  have hd_ge1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd_ge1)
  have hd_le_ratio : (d : ℝ) ≤ H_x / X_0 := Nat.floor_le (by positivity)
  have hratio_le_2d : (H_x / X_0) / 2 ≤ (d : ℝ) := by
    have hlt : H_x / X_0 < (d : ℝ) + 1 := Nat.lt_floor_add_one (H_x / X_0)
    linarith
  have hHxd_lo : X_0 ≤ H_x / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos, mul_comm]
    exact (le_div_iff₀ hX0_pos).mp hd_le_ratio
  have hHxd_hi : H_x / (d : ℝ) ≤ 2 * X_0 := by
    rw [div_le_iff₀ hd_pos]
    have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hratio_le_2d
    have h2 := (div_le_iff₀ hX0_pos).mp h1
    linarith
  have hsqrt_d_ge : Real.exp (C_star * (Ψ_W + Δ_K)) ≤ Real.sqrt (d : ℝ) := by
    have hd_ge_exp2 : Real.exp (2 * C_star * (Ψ_W + Δ_K)) ≤ (d : ℝ) := by
      have hprod : Real.exp (2 * C_star * (Ψ_W + Δ_K)) * (2 * X_0) ≤ H_x :=
        (mul_le_mul_of_nonneg_left (by linarith [hX0_pos] : 2 * X_0 ≤ 20000 * X_0)
          (Real.exp_pos _).le).trans hHx_split.le
      have hdiv : Real.exp (2 * C_star * (Ψ_W + Δ_K)) ≤ (H_x / X_0) / 2 := by
        rw [div_div, le_div_iff₀ (mul_pos hX0_pos two_pos), mul_comm X_0 2]
        exact hprod
      exact hdiv.trans hratio_le_2d
    have hsq : Real.exp (2 * C_star * (Ψ_W + Δ_K)) =
        Real.exp (C_star * (Ψ_W + Δ_K)) * Real.exp (C_star * (Ψ_W + Δ_K)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsr := Real.sqrt_le_sqrt hd_ge_exp2
    rwa [hsq, Real.sqrt_mul_self (Real.exp_pos _).le] at hsr
  -- 2. Fractional-power Minkowski lattice approximation on `y`
  obtain ⟨P_y, ord_y, A, f, p_err, Γ, 𝔟, δ_arch,
      hA_pos, hvx_not_mem, hvy_not, hvy_in, hcard_Py, hsum_Py, htot_var, hA_lower, hA_upper,
      hfp_spec, hΓ_ne, h𝔟_norm, hδ_spec, hratio_spec⟩ :=
    exists_fractional_power_lattice_approx hx0 hx1 hHy1 hW_ge16 hW_rad
  have h4W_le_X0 : 4 * W ≤ X_0 :=
    (le_of_eq (by ring : 4 * W = (4 * (1 : ℝ)) * W)).trans
      ((mul_le_mul_of_nonneg_right (by linarith only [hn_ge1] : 4 * (1 : ℝ) ≤ 4 * (n : ℝ))
        hW_pos.le).trans hX0_ge)
  have hX0_ge1 : 1 ≤ X_0 := by linarith only [h4W_le_X0, hW_ge16]
  have hA_ge_2d : 2 * (d : ℝ) ≤ (A : ℝ) := by
    have h1 : (d : ℝ) * X_0 ≤ H_x := (le_div_iff₀ hX0_pos).mp hd_le_ratio
    have h2 : 4 * (d : ℝ) * W ≤ (d : ℝ) * X_0 := by
      calc
        4 * (d : ℝ) * W = (d : ℝ) * (4 * W) := by ring
        _ ≤ (d : ℝ) * X_0 := mul_le_mul_of_nonneg_left h4W_le_X0 hd_pos.le
    have h3 : 4 * (d : ℝ) * W ≤ 2 * ((A : ℝ) * W) := by linarith only [h1, h2, hHy_ge_half, hA_lower]
    have h4 : (2 * (d : ℝ)) * (2 * W) ≤ (A : ℝ) * (2 * W) := by linarith only [h3]
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hJ_ge1 : 1 ≤ A / 4 := by
    have h40000 : (40000 : ℝ) ≤ (A : ℝ) := by
      have hd2 : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge20000
      linarith only [hd2, hA_ge_2d]
    have hA_nat : 40000 ≤ A := by exact_mod_cast h40000
    omega
  have hJ_ge_d4 : (d : ℝ) / 4 ≤ ((A / 4 : ℕ) : ℝ) := by
    have hdiv_mod : 4 * (A / 4) + A % 4 = A := Nat.div_add_mod A 4
    have hmod_lt : A % 4 < 4 := Nat.mod_lt A (by norm_num)
    have h4J : (A : ℝ) - 4 ≤ 4 * ((A / 4 : ℕ) : ℝ) := by
      have hnat : A ≤ 4 * (A / 4) + 4 := by omega
      have hr : (A : ℝ) ≤ 4 * ((A / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
      linarith only [hr]
    have hd20000 : (20000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge20000
    linarith only [hA_ge_2d, h4J, hd20000]
  have hAd_le : 1 + (A : ℝ) / (d : ℝ) ≤ 21 * X_0 := by
    have hA_d : (A : ℝ) / (d : ℝ) ≤ 20 * X_0 := by
      rw [div_le_iff₀ hd_pos]
      have hHx_le : H_x ≤ 2 * X_0 * (d : ℝ) := (div_le_iff₀ hd_pos).mp hHxd_hi
      linarith only [hHx_le, hA_upper, hHy_le_two]
    linarith only [hA_d, hX0_ge1]
  -- 3. Exponent-1 proximity extraction at scale `d`
  obtain ⟨S_fin, e_fin, g_arch, hS_vx, _, hδ_bounds, hδ_log_eq,
      hv_prox_y, hg_nn, hw_active_y, hG_lo, hG_hi⟩ :=
    extract_exponent_one_proximity_data hx0 hx1 hW_rad hd_ge1
  have hdisj : Disjoint S_fin P_y :=
    Finset.disjoint_left.mpr fun v hvS => hvx_not_mem v (hS_vx v hvS)
  let δ_fin : FinitePlace K → ℝ :=
    fun v => (((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (e_fin v))⁻¹
  let G_tot : ℝ :=
    (∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g_arch w
  let G_net : ℝ := C_net * (W / Real.log W + Δ_K)
  have hG_le_2X0 : G_tot ≤ 2 * X_0 := hG_hi.trans hHxd_hi
  have hG_lo' : X_0 - (n : ℝ) * W - (n : ℝ) * Real.log 8 ≤ G_tot := by
    have h1 : H_x / (d : ℝ) - (n : ℝ) * W - (n : ℝ) * Real.log 8 ≤ G_tot := hG_lo
    linarith only [hHxd_lo, h1]
  -- 4. Continuous Blichfeldt shell radius `B_arch` and multiplicity `M_shell`
  obtain ⟨B_arch, M_shell, hB1, hn_logB, hG_gt_shell, hM_pos, hvol_shell,
      hexpG_div_M, hsqrt_discr_exp⟩ :=
    uniform_blichfeldt_shell_bounds hn_pos hW_floor hdiscr_ge1 rfl hG_lo'
  -- 5. Simultaneous discriminant-explicit pigeonhole
  let m : ℕ := Nat.floor ((1 / 4) * Real.log W)
  have hm_ge16 : 16 ≤ m := Nat.le_floor (by linarith only [hlogW_ge64])
  have hm_ge2 : 2 ≤ m := by omega
  have hμ_ge1 : 1 ≤ m := by omega
  let L_rel : ℝ := 1 + W + 2 * (n : ℝ) + (1 / 2) * Δ_K
  have hL_one : 1 ≤ L_rel := by dsimp only [L_rel]; nlinarith only [hW_ge16, hn_ge1, hΔ_nn]
  have hL_log :
      ∀ j₁ ∈ Finset.Icc 1 (A / 4), ∀ j₂ ∈ Finset.Icc 1 (A / 4), 𝔟 j₁ = 𝔟 j₂ →
        ∀ w : InfinitePlace K, 0 < g_arch w → |Real.log (w (Γ j₁ / Γ j₂))| ≤ L_rel := by
    intro j₁ hj₁ j₂ hj₂ _ w hgw
    obtain ⟨hw_lo, hw_hi, _⟩ := hw_active_y w hgw
    exact active_log_ratio_le hsum_Py hA_pos p_err
      (fun j u hu => ⟨(hfp_spec j u hu).2.1, (hfp_spec j u hu).2.2⟩)
      Γ hΓ_ne δ_arch hδ_spec hj₁ hj₂ hw_lo hw_hi
  let B_id : ℕ := Nat.floor ((3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)|)
  obtain ⟨Jset, ρ_map, hJset_ne, hJset_sub, hJset_card_raw,
      hρ_ne, hw_ρ_bounds, h𝔟_pair, hp_diff_pair, hv_res_pair, hw_arch_pair⟩ :=
    exists_discriminant_explicit_shell_pigeonhole P_y Γ hΓ_ne 𝔟 h𝔟_norm f p_err
      (fun j u hu => ⟨(hfp_spec j u hu).2.1, (hfp_spec j u hu).2.2⟩)
      (fun j₁ j₂ hsame => ⟨(hratio_spec j₁ j₂ hsame).1, (hratio_spec j₁ j₂ hsame).2.1⟩)
      hJ_ge1 hμ_ge1 S_fin e_fin hdisj g_arch hg_nn hL_one hL_log hM_pos hB1 hvol_shell hG_gt_shell
  -- Verify `hN_large` for `exists_good_prime_and_arc_points`
  have hBid_ge1 : 1 ≤ B_id := (h𝔟_norm 0).1.trans (h𝔟_norm 0).2
  have hBid_real_le : (B_id : ℝ) ≤ (3 : ℝ) ^ n * Real.exp ((1 / 2) * Δ_K) := by
    have hf : (B_id : ℝ) ≤ (3 : ℝ) ^ n * Real.sqrt |(NumberField.discr K : ℝ)| :=
      Nat.floor_le (by positivity)
    rwa [hsqrt_discr_exp] at hf
  have hN_large :
      131072 * (m : ℝ) ^ 6 * (1 + (A : ℝ) / (d : ℝ)) * Real.log (d : ℝ) ≤ (Jset.card : ℝ) :=
    uniform_pigeonhole_card_ge_arc_threshold hn_pos hW_floor hΔ_nn hd_ge1 hM_pos hBid_ge1
      hBid_real_le hJ_ge_d4 hAd_le hsqrt_d_ge hcard_Py hB1 hG_le_2X0 hn_logB hexpG_div_M
      hJset_card_raw
  -- 6. Good prime `q ∈ (d / 2, d]`, Fejér arc points, and adelic height determinant contradiction
  obtain ⟨j_star, hj_star⟩ := hJset_ne
  have hJ_range : ∀ j ∈ Jset, 1 ≤ j ∧ j ≤ A / 4 :=
    fun j hj => Finset.mem_Icc.mp (hJset_sub hj)
  obtain ⟨q, j_sel, v_vec, hq_prime, hq_gt, hq_le, hj_mem, hv_mod, hv_approx, hv_le_real⟩ :=
    exists_good_prime_and_arc_points hA_pos hm_ge2 hd_ge16384 hj_star hJ_range hN_large
  have hv_le_int : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ) := by
    intro i
    have hr := hv_le_real i
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  let ρ_star : K := ((ρ_map j_star : 𝓞 K) : K)
  let ρ : Fin m → K := fun i => ((ρ_map (j_sel i) : 𝓞 K) : K)
  let ϖ : Fin m → K := fun i => Γ (j_sel i) / Γ j_star
  have hρ_star_ne : ρ_star ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hρ_ne j_star hj_star)
  have hρ_i_ne : ∀ i : Fin m, ρ i ≠ 0 :=
    fun i => NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (hρ_ne (j_sel i) (hj_mem i))
  have hϖ_ne : ∀ i : Fin m, ϖ i ≠ 0 :=
    fun i => div_ne_zero (hΓ_ne (j_sel i)) (hΓ_ne j_star)
  have hv_int_star : ∀ v : FinitePlace K, v ρ_star ≤ 1 := by
    intro v
    dsimp only [ρ_star]
    rw [← NumberField.FinitePlace.norm_embedding_eq,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (ρ_map j_star)
  have hv_int_ρ : ∀ (v : FinitePlace K) (i : Fin m), v (ρ i) ≤ 1 := by
    intro v i
    dsimp only [ρ]
    rw [← NumberField.FinitePlace.norm_embedding_eq,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal (ρ_map (j_sel i))
  have hv_unit_y : ∀ v ∈ S_fin, v y = 1 := fun v hv => (hv_prox_y v hv).1
  have hv_ϖ_not : ∀ i : Fin m, ∀ v : FinitePlace K, v ∉ P_y → v (ϖ i) = 1 :=
    fun i v hv_not =>
      (hratio_spec (j_sel i) j_star (h𝔟_pair (j_sel i) (hj_mem i) j_star hj_star)).2.1 v hv_not
  have hv_ϖ_in : ∀ i : Fin m, ∀ v ∈ P_y,
      v (ϖ i) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-(f (j_sel i) v - f j_star v)) :=
    fun i v hv_in =>
      (hratio_spec (j_sel i) j_star (h𝔟_pair (j_sel i) (hj_mem i) j_star hj_star)).2.2 v hv_in
  have hv_unit_ϖ : ∀ v ∈ S_fin, ∀ i : Fin m, v (ϖ i) = 1 :=
    fun v hv i => hv_ϖ_not i v (Finset.disjoint_left.mp hdisj hv)
  have hv_prox_yq : ∀ v ∈ S_fin, v (y - 1) ≤ (δ_fin v) ^ q :=
    fun v hv => (hv_prox_y v hv).2 q hq_le
  have hv_prox_f : ∀ v ∈ S_fin, ∀ i : Fin m, v (ρ i * ϖ i - ρ_star) ≤ δ_fin v :=
    fun v hv i => hv_res_pair (j_sel i) (hj_mem i) j_star hj_star v hv
  have hw_ρs : ∀ w : InfinitePlace K, w ρ_star ≤ B_arch :=
    fun w => (hw_ρ_bounds j_star hj_star w).2
  have hw_ρ : ∀ (w : InfinitePlace K) (i : Fin m), w (ρ i) ≤ B_arch :=
    fun w i => (hw_ρ_bounds (j_sel i) (hj_mem i) w).2
  have hw_active : ∀ w : InfinitePlace K, 0 < g_arch w →
      1 / 2 ≤ w y ∧
      w (y - 1) ≤ Real.exp (-(q : ℝ) * g_arch w) ∧
      ∀ i : Fin m, w (ρ i * ϖ i / ρ_star - 1) ≤ Real.exp (-g_arch w) := by
    intro w hgw
    obtain ⟨hlo, _, hsub⟩ := hw_active_y w hgw
    exact ⟨hlo, hsub q hq_le, fun i => hw_arch_pair (j_sel i) (hj_mem i) j_star hj_star w hgw⟩
  have hadelic := adelic_height_determinant_bound
    hm_ge2 hq_prime hv_le_int hv_mod hy0 hy1 hϖ_ne hρ_star_ne hρ_i_ne
    hv_int_star hv_int_ρ S_fin δ_fin
    (fun v hv => (hδ_bounds v hv).1) (fun v hv => (hδ_bounds v hv).2)
    hv_unit_y hv_unit_ϖ hv_prox_yq hv_prox_f hB1 hw_ρs hw_ρ g_arch hg_nn hw_active
  dsimp only at hadelic
  have hδ_inv_log :
      ∑ v ∈ S_fin, Real.log (δ_fin v)⁻¹ =
        ∑ v ∈ S_fin, (e_fin v : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    simp_rw [Real.log_inv]
    exact hδ_log_eq
  rw [hδ_inv_log] at hadelic
  have hupper := logHeight_pastenPsi_discriminant_free_le
    hm_ge2 hq_prime.two_le hv_le_int hA_pos hμ_ge1 hy0 hW_pos.le
    P_y ord_y hvy_not hvy_in hsum_Py htot_var
    f p_err (fun j u hu => (hfp_spec j u hu).1)
    Γ hΓ_ne δ_arch hδ_spec (fun _ => rfl) hv_ϖ_not hv_ϖ_in
    (fun i u hu => hp_diff_pair (j_sel i) (hj_mem i) j_star hj_star u hu)
    hv_approx
  dsimp only at hupper
  exact uniform_adelic_contradiction hn_pos hW_floor hΔ_nn hd_ge1 hq_prime.pos hq_gt
    hHy_le_two hHxd_hi hG_le_2X0 hn_logB hadelic hupper

lemma uniformDegreeConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < uniformDegreeConst n := by
  obtain ⟨hn1, hCnet, _, _, hLF⟩ := uniformNetC_bounds hn
  have hCstar : 0 < uniformStarC n := by
    unfold uniformStarC
    nlinarith
  have hCexp : 0 < uniformExpC n := by
    unfold uniformExpC
    linarith
  obtain ⟨_, hW16, _, _, _, _, _, _, _, _⟩ :=
    uniform_large_W_bounds hn (le_refl (uniformRadFloor n))
  have hΨ_ge2 :
      2 ≤ uniformRadFloor n * Real.log (Real.log (uniformRadFloor n)) /
            Real.log (uniformRadFloor n) :=
    two_le_W_mul_log_log_div_log hW16
  unfold uniformDegreeConst
  positivity

lemma uniformAbcConst_pos (d_max : ℕ) : 0 < uniformAbcConst d_max := by
  unfold uniformAbcConst
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 d_max, uniformDegreeConst n := by
    refine Finset.sum_nonneg fun n hn => ?_
    exact (uniformDegreeConst_pos (Finset.mem_Icc.mp hn).1).le
  linarith

lemma uniformDegreeConst_le_uniformAbcConst {n d_max : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d_max) :
    uniformDegreeConst n ≤ uniformAbcConst d_max := by
  unfold uniformAbcConst
  have hsingle :
      uniformDegreeConst n ≤ ∑ k ∈ Finset.Icc 1 d_max, uniformDegreeConst k :=
    Finset.single_le_sum
      (fun k hk => (uniformDegreeConst_pos (Finset.mem_Icc.mp hk).1).le)
      (Finset.mem_Icc.mpr ⟨hn, hnd⟩)
  linarith

/-- **Single-Degree Discriminant-Explicit Sub-Exponential `abc` Bound**:
For every algebraic number field `K` of degree `n = Module.finrank ℚ K` and every `x ∈ K \ {0, 1}`,
with `R_0 = max (logarithmicRadical x) 16`:
`Real.posLog (absoluteLogHeight x) ≤ uniformDegreeConst n * (Real.log |(NumberField.discr K : ℝ)| / n + R_0 * log (log R_0) / log R_0)`,
where `uniformDegreeConst n` depends **only on `n = [K : ℚ]`** (zero dependence on `h_K` or `R_K`). -/
theorem uniform_number_field_abc_single_degree_bound {K : Type*} [Field K] [NumberField K]
    {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let n : ℕ := Module.finrank ℚ K
    let R_0 : ℝ := max (logarithmicRadical x) 16
    Real.posLog (absoluteLogHeight x) ≤
      uniformDegreeConst n *
        (Real.log |(NumberField.discr K : ℝ)| / (n : ℝ) +
          R_0 * Real.log (Real.log R_0) / Real.log R_0) := by
  intro n R_0
  have hn_pos : 1 ≤ n := finrank_rat_pos K
  obtain ⟨hn_ge1, hCnet, _, _, _⟩ := uniformNetC_bounds hn_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
  have hCexp_pos : 0 < uniformExpC n := by
    unfold uniformExpC uniformStarC
    nlinarith
  let W_n : ℝ := uniformRadFloor n
  obtain ⟨_, hWn_ge16, _, _, _, _, _, _, _, _⟩ :=
    uniform_large_W_bounds hn_pos (le_refl W_n)
  have hΨ_Wn_ge2 : 2 ≤ W_n * Real.log (Real.log W_n) / Real.log W_n :=
    two_le_W_mul_log_log_div_log hWn_ge16
  have hR0_ge16 : 16 ≤ R_0 := le_max_right _ _
  have hΨ_R0_ge2 : 2 ≤ R_0 * Real.log (Real.log R_0) / Real.log R_0 :=
    two_le_W_mul_log_log_div_log hR0_ge16
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  set Δ_K : ℝ := Real.log |(NumberField.discr K : ℝ)|
  have hΔ_nn : 0 ≤ Δ_K := Real.log_nonneg hdiscr_ge1
  set W : ℝ := max (logarithmicRadical x) W_n
  have hW_ge16 : 16 ≤ W := hWn_ge16.trans (le_max_right _ _)
  have hΨ_W_nn : 0 ≤ W * Real.log (Real.log W) / Real.log W := by
    have := two_le_W_mul_log_log_div_log hW_ge16; linarith
  have hexp_bound := logHeight₁_le_exp_uniform_at_large_W hx0 hx1
  dsimp only at hexp_bound
  have habs_le_exp :
      absoluteLogHeight x ≤
        Real.exp (uniformExpC n * (W * Real.log (Real.log W) / Real.log W + Δ_K)) := by
    unfold absoluteLogHeight
    exact (div_le_self (Height.zero_le_logHeight₁ x) hn_ge1).trans hexp_bound
  have hposLog_le :
      Real.posLog (absoluteLogHeight x) ≤
        uniformExpC n * (W * Real.log (Real.log W) / Real.log W + Δ_K) := by
    rw [Real.posLog_eq_log_max_one (absoluteLogHeight_nonneg x)]
    have hmax_le :
        max 1 (absoluteLogHeight x) ≤
          Real.exp (uniformExpC n * (W * Real.log (Real.log W) / Real.log W + Δ_K)) :=
      max_le (Real.one_le_exp (mul_nonneg hCexp_pos.le (by positivity))) habs_le_exp
    have hlog := Real.log_le_log (lt_max_of_lt_left zero_lt_one) hmax_le
    rwa [Real.log_exp] at hlog
  have hposLog_scaled :
      Real.posLog (absoluteLogHeight x) ≤
        ((n : ℝ) * uniformExpC n) *
          (Δ_K / (n : ℝ) + W * Real.log (Real.log W) / Real.log W) := by
    have h1 :
        uniformExpC n * (W * Real.log (Real.log W) / Real.log W + Δ_K) ≤
          ((n : ℝ) * uniformExpC n) *
            (Δ_K / (n : ℝ) + W * Real.log (Real.log W) / Real.log W) := by
      have hdiv_eq : ((n : ℝ) * uniformExpC n) * (Δ_K / (n : ℝ)) = uniformExpC n * Δ_K := by
        field_simp [hn_rpos.ne']
      have hΨ_scale :
          uniformExpC n * (W * Real.log (Real.log W) / Real.log W) ≤
            ((n : ℝ) * uniformExpC n) * (W * Real.log (Real.log W) / Real.log W) := by
        calc
          uniformExpC n * (W * Real.log (Real.log W) / Real.log W)
            = 1 * (uniformExpC n * (W * Real.log (Real.log W) / Real.log W)) := (one_mul _).symm
          _ ≤ (n : ℝ) * (uniformExpC n * (W * Real.log (Real.log W) / Real.log W)) :=
              mul_le_mul_of_nonneg_right hn_ge1 (mul_nonneg hCexp_pos.le hΨ_W_nn)
          _ = ((n : ℝ) * uniformExpC n) * (W * Real.log (Real.log W) / Real.log W) :=
              (mul_assoc _ _ _).symm
      linarith
    exact hposLog_le.trans h1
  set Ψ_Wn : ℝ := W_n * Real.log (Real.log W_n) / Real.log W_n
  set Ψ_R0 : ℝ := R_0 * Real.log (Real.log R_0) / Real.log R_0
  have hΨW_le : W * Real.log (Real.log W) / Real.log W ≤ (1 + Ψ_Wn) * Ψ_R0 := by
    rcases le_or_gt (logarithmicRadical x) W_n with hsmall | hlarge
    · have hW_eq : W = W_n := max_eq_right hsmall
      rw [hW_eq]
      change Ψ_Wn ≤ (1 + Ψ_Wn) * Ψ_R0
      nlinarith [hΨ_Wn_ge2, hΨ_R0_ge2]
    · have hW_eq : W = logarithmicRadical x := max_eq_left hlarge.le
      have hR0_eq : R_0 = logarithmicRadical x := max_eq_left (hWn_ge16.trans hlarge.le)
      have hsame : W * Real.log (Real.log W) / Real.log W = Ψ_R0 := by
        dsimp only [Ψ_R0]; rw [hW_eq, hR0_eq]
      rw [hsame]
      nlinarith [hΨ_Wn_ge2, hΨ_R0_ge2]
  have hΔ_scale : Δ_K / (n : ℝ) ≤ (1 + Ψ_Wn) * (Δ_K / (n : ℝ)) := by
    have hΔn_nn : 0 ≤ Δ_K / (n : ℝ) := div_nonneg hΔ_nn hn_rpos.le
    nlinarith [hΨ_Wn_ge2]
  calc
    Real.posLog (absoluteLogHeight x)
      ≤ ((n : ℝ) * uniformExpC n) *
          (Δ_K / (n : ℝ) + W * Real.log (Real.log W) / Real.log W) := hposLog_scaled
    _ ≤ ((n : ℝ) * uniformExpC n) *
          ((1 + Ψ_Wn) * (Δ_K / (n : ℝ)) + (1 + Ψ_Wn) * Ψ_R0) :=
        mul_le_mul_of_nonneg_left (add_le_add hΔ_scale hΨW_le) (by positivity)
    _ = uniformDegreeConst n * (Δ_K / (n : ℝ) + Ψ_R0) := by
        unfold uniformDegreeConst
        dsimp only [Ψ_Wn, W_n]
        ring

/-- **Field-Uniform Sub-Exponential `abc` Bound (`log⁺ h_F(x)` Form)**:
For every degree bound `d_max : ℕ`, every algebraic number field `F` with
`Module.finrank ℚ F ≤ d_max`, and every `x ∈ F \ {0, 1}`, with
`R_0 = max (logarithmicRadical x) 16`:
`Real.posLog (absoluteLogHeight x) ≤ uniformAbcConst d_max * (Real.log |(NumberField.discr F : ℝ)| / [F : ℚ] + R_0 * log (log R_0) / log R_0)`.

The constant `uniformAbcConst d_max > 0` depends **only on `d_max`** and is completely independent
of the field `F`, its class number `h_F`, its unit regulator `R_F`, and its discriminant. -/
theorem uniform_number_field_abc_posLog_bound (d_max : ℕ)
    {F : Type*} [Field F] [NumberField F] (hdeg : Module.finrank ℚ F ≤ d_max)
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let R_0 : ℝ := max (logarithmicRadical x) 16
    Real.posLog (absoluteLogHeight x) ≤
      uniformAbcConst d_max *
        (Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
          R_0 * Real.log (Real.log R_0) / Real.log R_0) := by
  intro R_0
  have hn_pos : 1 ≤ Module.finrank ℚ F := finrank_rat_pos F
  have hsingle := uniform_number_field_abc_single_degree_bound hx0 hx1
  dsimp only at hsingle
  have hC_le : uniformDegreeConst (Module.finrank ℚ F) ≤ uniformAbcConst d_max :=
    uniformDegreeConst_le_uniformAbcConst hn_pos hdeg
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hΔ_nn : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) :=
    div_nonneg (Real.log_nonneg hdiscr_ge1) (finrank_rat_cast_pos F).le
  have hΨ_nn : 0 ≤ R_0 * Real.log (Real.log R_0) / Real.log R_0 := by
    have := two_le_W_mul_log_log_div_log (le_max_right (logarithmicRadical x) 16)
    linarith
  exact hsingle.trans (mul_le_mul_of_nonneg_right hC_le (add_nonneg hΔ_nn hΨ_nn))

/-- **Field-Uniform Discriminant-Polynomial Sub-Exponential `abc` Bound (`h_F(x)` Form)**:
For every degree bound `d_max : ℕ`, every algebraic number field `F` with
`Module.finrank ℚ F ≤ d_max`, and every `x ∈ F \ {0, 1}`, with
`R_0 = max (logarithmicRadical x) 16`:
`absoluteLogHeight x ≤ |discr F| ^ (uniformAbcConst d_max / [F : ℚ]) * exp (uniformAbcConst d_max * (R_0 * log (log R_0) / log R_0))`. -/
theorem uniform_number_field_abc_discriminant_polynomial (d_max : ℕ)
    {F : Type*} [Field F] [NumberField F] (hdeg : Module.finrank ℚ F ≤ d_max)
    {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let R_0 : ℝ := max (logarithmicRadical x) 16
    let C := uniformAbcConst d_max
    absoluteLogHeight x ≤
      |(NumberField.discr F : ℝ)| ^ (C / (Module.finrank ℚ F : ℝ)) *
        Real.exp (C * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) := by
  intro R_0 C
  have hpos := uniform_number_field_abc_posLog_bound d_max hdeg hx0 hx1
  dsimp only at hpos
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hdiscr_pos : 0 < |(NumberField.discr F : ℝ)| := zero_lt_one.trans_le hdiscr_ge1
  calc
    absoluteLogHeight x
      ≤ Real.exp (Real.posLog (absoluteLogHeight x)) := self_le_exp_posLog _
    _ ≤ Real.exp
          (C * (Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
            R_0 * Real.log (Real.log R_0) / Real.log R_0)) :=
        Real.exp_le_exp.mpr hpos
    _ = Real.exp (Real.log |(NumberField.discr F : ℝ)| * (C / (Module.finrank ℚ F : ℝ))) *
          Real.exp (C * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = |(NumberField.discr F : ℝ)| ^ (C / (Module.finrank ℚ F : ℝ)) *
          Real.exp (C * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) := by
        rw [← Real.rpow_def_of_pos hdiscr_pos]

/-- **Field-Uniform `ε`-Sub-Exponential `abc` Theorem Across Number Fields of Bounded Degree**:
For every `d_max : ℕ` and every `ε > 0`, there exist explicit constants `C > 0` and `κ > 0`
(depending **only on `d_max` and `ε`**) such that for **every** number field `F` with
`Module.finrank ℚ F ≤ d_max` and every `x ∈ F \ {0, 1}`,
`absoluteLogHeight x ≤ C * |discr F| ^ (κ / [F : ℚ]) * Real.exp (ε * logarithmicRadical x)`. -/
theorem uniform_number_field_abc_eps_subexponential (d_max : ℕ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
        ∀ (F : Type*) [Field F] [NumberField F],
          Module.finrank ℚ F ≤ d_max →
          ∀ x : F, x ≠ 0 → x ≠ 1 →
            absoluteLogHeight x ≤
              C * |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
                Real.exp (ε * logarithmicRadical x) := by
  intro ε hε
  let κ : ℝ := uniformAbcConst d_max
  have hκ_pos : 0 < κ := uniformAbcConst_pos d_max
  let W_ε : ℝ := max 16 (Real.exp ((2 * κ / ε) ^ 2 + 1))
  have hWε_ge16 : 16 ≤ W_ε := le_max_left _ _
  let C : ℝ := Real.exp (κ * W_ε)
  refine ⟨C, κ, Real.exp_pos _, hκ_pos, ?_⟩
  intro F _ _ hdeg x hx0 hx1
  have hpoly := uniform_number_field_abc_discriminant_polynomial d_max hdeg hx0 hx1
  dsimp only at hpoly
  set R_0 : ℝ := max (logarithmicRadical x) 16
  have hrad_nn : 0 ≤ logarithmicRadical x := logarithmicRadical_nonneg x
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hpow_nn : 0 ≤ |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) :=
    Real.rpow_nonneg (zero_le_one.trans hdiscr_ge1) _
  rcases le_or_gt (logarithmicRadical x) W_ε with hsmall | hlarge
  · have hR0_le : R_0 ≤ W_ε := max_le hsmall hWε_ge16
    have hR0_ge16 : 16 ≤ R_0 := le_max_right _ _
    have hlogR0_ge2 : 2 ≤ Real.log R_0 := by
      have hexp2_le16 : Real.exp 2 ≤ 16 := by
        have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact hexp2_le16.trans hR0_ge16
    have hratio_le1 : Real.log (Real.log R_0) / Real.log R_0 ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h := self_le_exp (Real.log (Real.log R_0))
      rwa [Real.exp_log (by linarith)] at h
    have hΨ_le_Wε : R_0 * Real.log (Real.log R_0) / Real.log R_0 ≤ W_ε := by
      rw [mul_div_assoc]
      calc
        R_0 * (Real.log (Real.log R_0) / Real.log R_0)
          ≤ R_0 * 1 := mul_le_mul_of_nonneg_left hratio_le1 (by linarith)
        _ = R_0 := mul_one R_0
        _ ≤ W_ε := hR0_le
    have hexp_le_C :
        Real.exp (κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) ≤ C :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΨ_le_Wε hκ_pos.le)
    calc
      absoluteLogHeight x
        ≤ |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) * C :=
          hpoly.trans (mul_le_mul_of_nonneg_left hexp_le_C hpow_nn)
      _ = C * |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) * 1 := by ring
      _ ≤ C * |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
            Real.exp (ε * logarithmicRadical x) :=
          mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg hε.le hrad_nn))
            (mul_nonneg (Real.exp_pos _).le hpow_nn)
  · have hR0_eq : R_0 = logarithmicRadical x := max_eq_left (hWε_ge16.trans hlarge.le)
    have hexp_le_rad : Real.exp ((2 * κ / ε) ^ 2 + 1) ≤ R_0 := by
      rw [hR0_eq]
      exact (le_max_right 16 _).trans hlarge.le
    have hlogR0_ge : (2 * κ / ε) ^ 2 + 1 ≤ Real.log R_0 := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le_rad
      rwa [Real.log_exp] at h
    have hlogR0_ge1 : 1 ≤ Real.log R_0 := by
      have : 0 ≤ (2 * κ / ε) ^ 2 := sq_nonneg _
      linarith
    have hsqrt_log_ge : 2 * κ / ε ≤ Real.sqrt (Real.log R_0) := by
      have h1 : (2 * κ / ε) ^ 2 ≤ Real.log R_0 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hloglog_div : Real.log (Real.log R_0) / Real.log R_0 ≤ 1 / Real.sqrt (Real.log R_0) := by
      have hsq := log_le_sqrt_of_one_le hlogR0_ge1
      have hsr_pos : 0 < Real.sqrt (Real.log R_0) := Real.sqrt_pos.mpr (by linarith)
      rw [div_le_div_iff₀ (by linarith) hsr_pos, one_mul]
      calc
        Real.log (Real.log R_0) * Real.sqrt (Real.log R_0)
          ≤ Real.sqrt (Real.log R_0) * Real.sqrt (Real.log R_0) :=
            mul_le_mul_of_nonneg_right hsq hsr_pos.le
        _ = Real.log R_0 := Real.mul_self_sqrt (by linarith)
    have hκ_ratio_le : κ * (Real.log (Real.log R_0) / Real.log R_0) ≤ ε := by
      have hsr_pos : 0 < Real.sqrt (Real.log R_0) := Real.sqrt_pos.mpr (by linarith)
      have h1 : 1 / Real.sqrt (Real.log R_0) ≤ ε / (2 * κ) := by
        rw [div_le_div_iff₀ hsr_pos (by positivity), one_mul]
        have h2 := (div_le_iff₀ hε).mp hsqrt_log_ge
        linarith
      calc
        κ * (Real.log (Real.log R_0) / Real.log R_0)
          ≤ κ * (1 / Real.sqrt (Real.log R_0)) :=
            mul_le_mul_of_nonneg_left hloglog_div hκ_pos.le
        _ ≤ κ * (ε / (2 * κ)) := mul_le_mul_of_nonneg_left h1 hκ_pos.le
        _ = ε / 2 := by field_simp [hκ_pos.ne']
        _ ≤ ε := by linarith
    have hexp_le_ε :
        Real.exp (κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) ≤
          Real.exp (ε * logarithmicRadical x) := by
      apply Real.exp_le_exp.mpr
      have hrw :
          κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0) =
            (κ * (Real.log (Real.log R_0) / Real.log R_0)) * logarithmicRadical x := by
        rw [hR0_eq]; ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hκ_ratio_le hrad_nn
    have hC_ge1 : 1 ≤ C := Real.one_le_exp (mul_nonneg hκ_pos.le (by linarith))
    calc
      absoluteLogHeight x
        ≤ |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
            Real.exp (ε * logarithmicRadical x) :=
          hpoly.trans (mul_le_mul_of_nonneg_left hexp_le_ε hpow_nn)
      _ = 1 * |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
            Real.exp (ε * logarithmicRadical x) := by ring
      _ ≤ C * |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
            Real.exp (ε * logarithmicRadical x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge1 hpow_nn)
            (Real.exp_pos _).le

/-- **Field-Uniform Homogeneous `a + b = c` Projective Height Theorem**:
For every `d_max : ℕ` and every `ε > 0`, there exist `C > 0` and `κ > 0` (depending **only on
`d_max` and `ε`**) such that for **every** number field `F` with `Module.finrank ℚ F ≤ d_max` and
all `a, b, c ∈ F \ {0}` with `a + b = c`,
`Height.logHeight ![a, b, c] / [F : ℚ] ≤ C * |discr F| ^ (κ / [F : ℚ]) * Real.exp (ε * logarithmicRadical (a / c))`. -/
theorem uniform_number_field_abc_triple_bound (d_max : ℕ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
        ∀ (F : Type*) [Field F] [NumberField F],
          Module.finrank ℚ F ≤ d_max →
          ∀ (a b c : F), a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
            Height.logHeight ![a, b, c] / (Module.finrank ℚ F : ℝ) ≤
              C * |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
                Real.exp (ε * logarithmicRadical (a / c)) := by
  intro ε hε
  obtain ⟨C₀, κ, hC₀_pos, hκ_pos, hsub⟩ := uniform_number_field_abc_eps_subexponential d_max ε hε
  refine ⟨C₀ + 1, κ, by linarith, hκ_pos, ?_⟩
  intro F _ _ hdeg a b c ha hb hc habc
  let x : F := a / c
  have hx0 : x ≠ 0 := div_ne_zero ha hc
  have h1x_eq : 1 - x = b / c := by
    dsimp only [x]
    rw [one_sub_div hc, ← habc, add_sub_cancel_left]
  have h1x_ne : 1 - x ≠ 0 := by rw [h1x_eq]; exact div_ne_zero hb hc
  have hx1 : x ≠ 1 := fun h => h1x_ne (by rw [h, sub_self])
  have hx_bound := hsub F hdeg x hx0 hx1
  let t : Fin 3 → F := ![x, 1 - x, 1]
  have hsmul : (c⁻¹) • ![a, b, c] = t := by
    ext i; fin_cases i
    · simp only [t, x, Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp [hc]
    · simp only [t, h1x_eq, Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp [hc]
    · simp [t, hc]
  have hlog_eq : Height.logHeight ![a, b, c] = Height.logHeight t := by
    rw [← Height.logHeight_smul_eq_logHeight ![a, b, c] (inv_ne_zero hc), hsmul]
  have ht_ne : t ≠ 0 := Function.ne_iff.mpr ⟨2, by simp [t]⟩
  have harch_pt : ∀ w : InfinitePlace F, (⨆ i : Fin 3, w (t i)) ≤ 2 * max (w x) 1 := by
    intro w
    have hmax1 : 1 ≤ max (w x) 1 := le_max_right _ _
    have hmaxx : w x ≤ max (w x) 1 := le_max_left _ _
    refine ciSup_le fun i => ?_
    fin_cases i
    · simp only [t, Fin.zero_eta, Matrix.cons_val_zero]; linarith
    · simp only [t, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have htri : w (1 - x) ≤ w (1 : F) + w (-x) := by
        rw [sub_eq_add_neg]; exact w.val.add_le 1 (-x)
      have hneg : w (-x) = w x := w.val.map_neg x
      rw [map_one, hneg] at htri
      linarith
    · simp only [t, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        map_one]
      linarith
  have harch_prod :
      (∏ w : InfinitePlace F, (⨆ i : Fin 3, w (t i)) ^ w.mult) ≤
        (2 : ℝ) ^ (Module.finrank ℚ F) *
          ∏ w : InfinitePlace F, (max (w x) 1) ^ w.mult := by
    calc
      (∏ w : InfinitePlace F, (⨆ i : Fin 3, w (t i)) ^ w.mult)
        ≤ ∏ w : InfinitePlace F, (2 * max (w x) 1) ^ w.mult := by
          refine Finset.prod_le_prod₀
            (fun w _ => pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass w.val t) _)
            fun w _ => pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass w.val t) (harch_pt w) _
      _ = (2 : ℝ) ^ (Module.finrank ℚ F) *
            ∏ w : InfinitePlace F, (max (w x) 1) ^ w.mult := by
          simp_rw [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hfin_pt : ∀ v : FinitePlace F, (⨆ i : Fin 3, v (t i)) ≤ max (v x) 1 := by
    intro v
    refine ciSup_le fun i => ?_
    fin_cases i
    · simp only [t, Fin.zero_eta, Matrix.cons_val_zero]; exact le_max_left _ _
    · simp only [t, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hna : v (1 - x) ≤ max (v (1 : F)) (v (-x)) := by
        rw [sub_eq_add_neg]; exact FinitePlace.add_le v 1 (-x)
      rw [map_one, map_neg_eq_map, max_comm] at hna
      exact hna
    · simp only [t, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        map_one]
      exact le_max_right _ _
  have hsupp_t : (fun v : FinitePlace F => ⨆ i : Fin 3, v (t i)).HasFiniteMulSupport := by
    refine Function.HasFiniteMulSupport.iSup fun i => ?_
    fin_cases i
    · exact FinitePlace.hasFiniteMulSupport hx0
    · exact FinitePlace.hasFiniteMulSupport h1x_ne
    · exact FinitePlace.hasFiniteMulSupport one_ne_zero
  have hsupp_x : (fun v : FinitePlace F => max (v x) 1).HasFiniteMulSupport := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx0) fun v hv => ?_
    rw [Function.mem_mulSupport] at hv ⊢
    intro hv1; apply hv; rw [hv1, max_self]
  have hfin_prod :
      (∏ᶠ v : FinitePlace F, ⨆ i : Fin 3, v (t i)) ≤
        ∏ᶠ v : FinitePlace F, max (v x) 1 :=
    finprod_le_finprod₀ hsupp_t
      (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val t) hsupp_x hfin_pt
  have hmul_le :
      Height.mulHeight t ≤ (2 : ℝ) ^ (Module.finrank ℚ F) * Height.mulHeight₁ x := by
    rw [NumberField.mulHeight_eq ht_ne, NumberField.mulHeight₁_eq x, ← mul_assoc]
    exact mul_le_mul harch_prod hfin_prod
      (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val t)
      (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun w _ => pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _))
  have hlog_le :
      Height.logHeight t ≤ (Module.finrank ℚ F : ℝ) * Real.log 2 + Height.logHeight₁ x := by
    rw [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
    have hlog := Real.log_le_log (Height.mulHeight_pos t) hmul_le
    rwa [Real.log_mul (by positivity) (Height.mulHeight₁_ne_zero x), Real.log_pow] at hlog
  have hdiv_le :
      Height.logHeight ![a, b, c] / (Module.finrank ℚ F : ℝ) ≤
        Real.log 2 + absoluteLogHeight x := by
    have hn_pos := finrank_rat_cast_pos F
    calc
      Height.logHeight ![a, b, c] / (Module.finrank ℚ F : ℝ)
        = Height.logHeight t / (Module.finrank ℚ F : ℝ) := by rw [hlog_eq]
      _ ≤ ((Module.finrank ℚ F : ℝ) * Real.log 2 + Height.logHeight₁ x) /
            (Module.finrank ℚ F : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = Real.log 2 + absoluteLogHeight x := by
          rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']; rfl
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hpow_ge1 : 1 ≤ |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) :=
    Real.one_le_rpow hdiscr_ge1 (div_nonneg hκ_pos.le (finrank_rat_cast_pos F).le)
  have hexp_ge1 : 1 ≤ Real.exp (ε * logarithmicRadical x) :=
    Real.one_le_exp (mul_nonneg hε.le (logarithmicRadical_nonneg x))
  have h1_le_rhs :
      1 ≤ |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
            Real.exp (ε * logarithmicRadical x) :=
    one_le_mul_of_one_le_of_one_le hpow_ge1 hexp_ge1
  calc
    Height.logHeight ![a, b, c] / (Module.finrank ℚ F : ℝ)
      ≤ Real.log 2 + absoluteLogHeight x := hdiv_le
    _ ≤ 1 * (|(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
            Real.exp (ε * logarithmicRadical x)) +
          C₀ * |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
            Real.exp (ε * logarithmicRadical x) :=
        add_le_add (by linarith) hx_bound
    _ = (C₀ + 1) * |(NumberField.discr F : ℝ)| ^ (κ / (Module.finrank ℚ F : ℝ)) *
          Real.exp (ε * logarithmicRadical (a / c)) := by
        dsimp only [x]; ring


/-! ## Section 4: Torus `ℓ¹`-Ball Covering Lower Bound & Combinatorial Bucketing Barrier -/

private lemma mul_pow_add_pow_le_succ_pow (r m : ℕ) :
    (r + 1) * m ^ r + m ^ (r + 1) ≤ (m + 1) ^ (r + 1) := by
  induction r with
  | zero =>
    simp
    omega
  | succ r ih =>
    change (r + 2) * m ^ (r + 1) + m ^ (r + 2) ≤ (m + 1) ^ (r + 2)
    have hmul :
        ((r + 1) * m ^ r + m ^ (r + 1)) * (m + 1) ≤ (m + 1) ^ (r + 2) := by
      have h1 := Nat.mul_le_mul_right (m + 1) ih
      simpa only [pow_succ] using h1
    have hexpand :
        ((r + 1) * m ^ r + m ^ (r + 1)) * (m + 1) =
          (r + 2) * m ^ (r + 1) + m ^ (r + 2) + (r + 1) * m ^ r := by
      simp only [pow_succ]
      ring
    omega

private lemma sum_shift_pow_le (r K : ℕ) :
    (r + 1) * ∑ s ∈ Finset.range (K + 1), (s + r) ^ r ≤ (K + r + 1) ^ (r + 1) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have h := mul_pow_add_pow_le_succ_pow r r
    omega
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h := mul_pow_add_pow_le_succ_pow r (K + 1 + r)
    have hrw1 : K + 1 + r + 1 = K + 1 + 1 + r := by omega
    have hrw2 : K + 1 + r + 1 = K + 2 + r := by omega
    have hrw3 : K + r + 1 = K + 1 + r := by omega
    rw [hrw3] at ih
    have htot :
        (r + 1) * ∑ s ∈ Finset.range (K + 1), (s + r) ^ r +
          (r + 1) * (K + 1 + r) ^ r ≤ (K + 1 + r + 1) ^ (r + 1) := by
      omega
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

/-- Finite integer `ℓ¹`-ball `{d : Fin r → ℤ | ∑ i, |d i| ≤ K}`. -/
def intL1Ball (r K : ℕ) : Finset (Fin r → ℤ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.Icc (-(K : ℤ)) (K : ℤ)).filter
    fun d => (∑ i : Fin r, (d i).natAbs) ≤ K

lemma mem_intL1Ball_iff {r K : ℕ} {d : Fin r → ℤ} :
    d ∈ intL1Ball r K ↔ (∑ i : Fin r, (d i).natAbs) ≤ K := by
  simp only [intL1Ball, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hi : (d i).natAbs ≤ K :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  have hcast : |(d i)| ≤ (K : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  exact abs_le.mp hcast

lemma card_intL1Ball_mul_factorial_le (r K : ℕ) :
    (intL1Ball r K).card * Nat.factorial r ≤ 2 ^ r * (K + r) ^ r := by
  induction r generalizing K with
  | zero =>
    have hcard : (intL1Ball 0 K).card ≤ 1 := by
      have h1 : (intL1Ball 0 K).card ≤ Fintype.card (Fin 0 → ℤ) := Finset.card_le_univ _
      simpa using h1
    simp only [Nat.factorial_zero, mul_one, pow_zero]
    exact hcard
  | succ r ih =>
    let φ : (Fin (r + 1) → ℤ) → ℤ × (Fin r → ℤ) := fun d => (d 0, Fin.tail d)
    have hφ_inj : Function.Injective φ := by
      intro d₁ d₂ h
      have h0 : d₁ 0 = d₂ 0 := congrArg Prod.fst h
      have ht : Fin.tail d₁ = Fin.tail d₂ := congrArg Prod.snd h
      rw [← Fin.cons_self_tail d₁, ← Fin.cons_self_tail d₂, h0, ht]
    let U : Finset (ℤ × (Fin r → ℤ)) :=
      (Finset.range (K + 1)).biUnion fun t =>
        ({(t : ℤ), -(t : ℤ)} : Finset ℤ) ×ˢ intL1Ball r (K - t)
    have hsub : (intL1Ball (r + 1) K).image φ ⊆ U := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
      have hsum : (d 0).natAbs + ∑ i : Fin r, (Fin.tail d i).natAbs ≤ K := by
        have h1 := mem_intL1Ball_iff.mp hd
        rwa [Fin.sum_univ_succ] at h1
      let t : ℕ := (d 0).natAbs
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · change d 0 ∈ ({(t : ℤ), -(t : ℤ)} : Finset ℤ)
        rcases Int.natAbs_eq (d 0) with hpos | hneg
        · exact Finset.mem_insert.mpr (Or.inl hpos)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hneg))
      · change Fin.tail d ∈ intL1Ball r (K - t)
        exact mem_intL1Ball_iff.mpr (by omega)
    have hcard_le :
        (intL1Ball (r + 1) K).card ≤
          ∑ t ∈ Finset.range (K + 1), 2 * (intL1Ball r (K - t)).card := by
      calc
        (intL1Ball (r + 1) K).card
          = ((intL1Ball (r + 1) K).image φ).card :=
            (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ U.card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ Finset.range (K + 1),
              (({(t : ℤ), -(t : ℤ)} : Finset ℤ) ×ˢ intL1Ball r (K - t)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.range (K + 1), 2 * (intL1Ball r (K - t)).card := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Finset.card_product]
            have h2 : ({(t : ℤ), -(t : ℤ)} : Finset ℤ).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            exact Nat.mul_le_mul_right _ h2
    calc
      (intL1Ball (r + 1) K).card * Nat.factorial (r + 1)
        ≤ (∑ t ∈ Finset.range (K + 1), 2 * (intL1Ball r (K - t)).card) *
            ((r + 1) * Nat.factorial r) := by
          rw [Nat.factorial_succ]
          exact Nat.mul_le_mul_right _ hcard_le
      _ = ∑ t ∈ Finset.range (K + 1),
            2 * (r + 1) * ((intL1Ball r (K - t)).card * Nat.factorial r) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t ∈ Finset.range (K + 1),
            2 * (r + 1) * (2 ^ r * (K - t + r) ^ r) :=
          Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ (ih (K - t))
      _ = 2 ^ (r + 1) * ((r + 1) * ∑ t ∈ Finset.range (K + 1), (K - t + r) ^ r) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by rw [pow_succ]; ring
      _ = 2 ^ (r + 1) * ((r + 1) * ∑ s ∈ Finset.range (K + 1), (s + r) ^ r) := by
          congr 2
          simpa using (Finset.sum_range_reflect (fun s => (s + r) ^ r) (K + 1))
      _ ≤ 2 ^ (r + 1) * (K + r + 1) ^ (r + 1) :=
          Nat.mul_le_mul_left _ (sum_shift_pow_le r K)
      _ = 2 ^ (r + 1) * (K + (r + 1)) ^ (r + 1) := by ring_nf

/-- **Full-Torus Wrap-Around `ℓ¹`-Ball Covering Lower Bound**:
Unweighted periodic wrap-around ball-covering companion to
`TruthMines.AbcSingleCenterPadeBarrier.SimplicialAndTorusGeometry.weighted_torus_l1_partition_card_ge`:
if `N` centers `c : Fin N → Fin r → ℝ` cover **every** point of `[0, 1)^r` modulo `ℤ^r` by
flat-torus `ℓ¹`-balls of radius `R > 0` — i.e., for every `x : Fin r → ℝ` with
`∀ i, 0 ≤ x i ∧ x i < 1`, there exist `k : Fin N` and `n : Fin r → ℤ` such that
`∑ i, |x i - c k i - (n i : ℝ)| ≤ R` — then `(Nat.factorial r : ℝ) ≤ (N : ℝ) * (2 * R) ^ r`. -/
theorem torus_l1_ball_covering_lower_bound {r N : ℕ} {R : ℝ} (hR : 0 < R)
    (c : Fin N → Fin r → ℝ)
    (hcov : ∀ x : Fin r → ℝ, (∀ i : Fin r, 0 ≤ x i ∧ x i < 1) →
      ∃ (k : Fin N) (n : Fin r → ℤ),
        (∑ i : Fin r, |x i - c k i - (n i : ℝ)|) ≤ R) :
    (Nat.factorial r : ℝ) ≤ (N : ℝ) * (2 * R) ^ r := by
  have hN_pos_nat : 0 < N := by
    obtain ⟨k, _, _⟩ := hcov (fun _ => 0) (fun _ => ⟨le_rfl, zero_lt_one⟩)
    exact Fin.pos k
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
    exact_mod_cast hN_pos_nat
  -- Step 1: Finite grid injection on `(Fin r → Fin M)` for every `M ≥ 1`
  have hgrid_bound :
      ∀ M : ℕ, 1 ≤ M →
        (Nat.factorial r : ℝ) ≤
          (N : ℝ) * (2 * (R + (2 * (r : ℝ)) / (M : ℝ))) ^ r := by
    intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM)
    have hM_zpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (zero_lt_one.trans_le hM)
    have hex_kn :
        ∀ a : Fin r → Fin M,
          ∃ (k : Fin N) (n : Fin r → ℤ),
            (∑ i : Fin r, |((a i : ℕ) : ℝ) / (M : ℝ) - c k i - (n i : ℝ)|) ≤ R := by
      intro a
      refine hcov (fun i => ((a i : ℕ) : ℝ) / (M : ℝ)) fun i => ?_
      refine ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_lt_one hM_pos).mpr ?_⟩
      exact_mod_cast (a i).isLt
    choose k_a n_a hkn_le using hex_kn
    let m_floor : Fin N → Fin r → ℤ := fun k i => Int.floor ((M : ℝ) * c k i)
    let K_M : ℕ := Nat.floor ((M : ℝ) * R) + r
    let d_a : (Fin r → Fin M) → (Fin r → ℤ) :=
      fun a i => ((a i : ℕ) : ℤ) - (M : ℤ) * (n_a a i) - m_floor (k_a a) i
    have hd_mem : ∀ a : Fin r → Fin M, d_a a ∈ intL1Ball r K_M := by
      intro a
      rw [mem_intL1Ball_iff]
      have hsum_real : (∑ i : Fin r, ((d_a a i).natAbs : ℝ)) < (M : ℝ) * R + (r : ℝ) := by
        have hpt :
            ∀ i : Fin r,
              ((d_a a i).natAbs : ℝ) <
                |((a i : ℕ) : ℝ) - (M : ℝ) * c (k_a a) i - (M : ℝ) * (n_a a i : ℝ)| + 1 := by
          intro i
          rw [Nat.cast_natAbs, Int.cast_abs]
          have hcast :
              (d_a a i : ℝ) =
                (((a i : ℕ) : ℝ) - (M : ℝ) * c (k_a a) i - (M : ℝ) * (n_a a i : ℝ)) +
                  ((M : ℝ) * c (k_a a) i - (m_floor (k_a a) i : ℝ)) := by
            dsimp only [d_a]
            push_cast
            ring
          rw [hcast]
          have hf1 : 0 ≤ (M : ℝ) * c (k_a a) i - (m_floor (k_a a) i : ℝ) :=
            sub_nonneg.mpr (Int.floor_le _)
          have hf2 : (M : ℝ) * c (k_a a) i - (m_floor (k_a a) i : ℝ) < 1 := by
            have := Int.lt_floor_add_one ((M : ℝ) * c (k_a a) i)
            linarith
          have habs_f : |(M : ℝ) * c (k_a a) i - (m_floor (k_a a) i : ℝ)| < 1 := by
            rwa [abs_of_nonneg hf1]
          linarith [abs_add_le
            (((a i : ℕ) : ℝ) - (M : ℝ) * c (k_a a) i - (M : ℝ) * (n_a a i : ℝ))
            ((M : ℝ) * c (k_a a) i - (m_floor (k_a a) i : ℝ))]
        have hlt := Finset.sum_lt_sum_of_nonempty
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr_pos))
          fun i _ => hpt i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hlt
        have hscaled :
            (∑ i : Fin r,
                |((a i : ℕ) : ℝ) - (M : ℝ) * c (k_a a) i - (M : ℝ) * (n_a a i : ℝ)|) ≤
              (M : ℝ) * R := by
          have hm := mul_le_mul_of_nonneg_left (hkn_le a) hM_pos.le
          rw [Finset.mul_sum] at hm
          refine (le_of_eq ?_).trans hm
          refine Finset.sum_congr rfl fun i _ => ?_
          calc
            |((a i : ℕ) : ℝ) - (M : ℝ) * c (k_a a) i - (M : ℝ) * (n_a a i : ℝ)|
              = |(M : ℝ) * (((a i : ℕ) : ℝ) / (M : ℝ) - c (k_a a) i - (n_a a i : ℝ))| := by
                congr 1; field_simp [hM_pos.ne']
            _ = (M : ℝ) * |((a i : ℕ) : ℝ) / (M : ℝ) - c (k_a a) i - (n_a a i : ℝ)| := by
                rw [abs_mul, abs_of_pos hM_pos]
        linarith
      have hfloor_lt :
          (∑ i : Fin r, (d_a a i).natAbs) ≤ Nat.floor ((M : ℝ) * R) + r := by
        have hlt_fl :
            (∑ i : Fin r, ((d_a a i).natAbs : ℝ)) <
              ((Nat.floor ((M : ℝ) * R) + 1 + r : ℕ) : ℝ) := by
          push_cast
          linarith [Nat.lt_floor_add_one ((M : ℝ) * R)]
        have hnat_lt :
            (∑ i : Fin r, (d_a a i).natAbs) < Nat.floor ((M : ℝ) * R) + 1 + r := by
          exact_mod_cast hlt_fl
        omega
      exact hfloor_lt
    let Ψ : (Fin r → Fin M) → Fin N × (Fin r → ℤ) := fun a => (k_a a, d_a a)
    have hΨ_inj : Function.Injective Ψ := by
      intro a₁ a₂ hEq
      have hk : k_a a₁ = k_a a₂ := congrArg Prod.fst hEq
      have hd : d_a a₁ = d_a a₂ := congrArg Prod.snd hEq
      funext i
      have hdi : d_a a₁ i = d_a a₂ i := congrFun hd i
      have hmod1 :
          (d_a a₁ i + m_floor (k_a a₁) i) % (M : ℤ) = ((a₁ i : ℕ) : ℤ) := by
        have hrw :
            d_a a₁ i + m_floor (k_a a₁) i =
              ((a₁ i : ℕ) : ℤ) + (M : ℤ) * (-n_a a₁ i) := by
          dsimp only [d_a]; ring
        rw [hrw, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (a₁ i).isLt)]
      have hmod2 :
          (d_a a₂ i + m_floor (k_a a₂) i) % (M : ℤ) = ((a₂ i : ℕ) : ℤ) := by
        have hrw :
            d_a a₂ i + m_floor (k_a a₂) i =
              ((a₂ i : ℕ) : ℤ) + (M : ℤ) * (-n_a a₂ i) := by
          dsimp only [d_a]; ring
        rw [hrw, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast (a₂ i).isLt)]
      rw [hdi, hk] at hmod1
      have hval_eq : (a₁ i : ℕ) = (a₂ i : ℕ) := by
        have hz : ((a₁ i : ℕ) : ℤ) = ((a₂ i : ℕ) : ℤ) := hmod1.symm.trans hmod2
        exact_mod_cast hz
      exact Fin.ext hval_eq
    have hsub_prod :
        (Finset.univ : Finset (Fin r → Fin M)).image Ψ ⊆
          (Finset.univ : Finset (Fin N)) ×ˢ intL1Ball r K_M := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hd_mem a⟩
    have hcard_grid : M ^ r ≤ N * (intL1Ball r K_M).card := by
      have hc1 : ((Finset.univ : Finset (Fin r → Fin M)).image Ψ).card = M ^ r := by
        rw [Finset.card_image_of_injective _ hΨ_inj, Finset.card_univ,
          Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      have hc2 :
          ((Finset.univ : Finset (Fin N)) ×ˢ intL1Ball r K_M).card =
            N * (intL1Ball r K_M).card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [← hc1, ← hc2]
      exact Finset.card_le_card hsub_prod
    have hmul_fac :
        M ^ r * Nat.factorial r ≤ N * (2 ^ r * (K_M + r) ^ r) := by
      calc
        M ^ r * Nat.factorial r
          ≤ (N * (intL1Ball r K_M).card) * Nat.factorial r :=
            Nat.mul_le_mul_right _ hcard_grid
        _ = N * ((intL1Ball r K_M).card * Nat.factorial r) := by ring
        _ ≤ N * (2 ^ r * (K_M + r) ^ r) :=
            Nat.mul_le_mul_left N (card_intL1Ball_mul_factorial_le r K_M)
    have hreal :
        (M : ℝ) ^ r * (Nat.factorial r : ℝ) ≤
          (N : ℝ) * ((2 : ℝ) ^ r * ((K_M : ℝ) + (r : ℝ)) ^ r) := by
      exact_mod_cast hmul_fac
    have hKM_le : (K_M : ℝ) + (r : ℝ) ≤ (M : ℝ) * (R + (2 * (r : ℝ)) / (M : ℝ)) := by
      dsimp only [K_M]
      push_cast
      have hf : (Nat.floor ((M : ℝ) * R) : ℝ) ≤ (M : ℝ) * R := Nat.floor_le (by positivity)
      have hrw : (M : ℝ) * (R + (2 * (r : ℝ)) / (M : ℝ)) = (M : ℝ) * R + 2 * (r : ℝ) := by
        field_simp [hM_pos.ne']
      linarith
    have hrhs_M :
        (N : ℝ) * ((2 : ℝ) ^ r * ((K_M : ℝ) + (r : ℝ)) ^ r) ≤
          ((N : ℝ) * (2 * (R + (2 * (r : ℝ)) / (M : ℝ))) ^ r) * (M : ℝ) ^ r := by
      have hp := pow_le_pow_left₀ (by positivity) hKM_le r
      calc
        (N : ℝ) * ((2 : ℝ) ^ r * ((K_M : ℝ) + (r : ℝ)) ^ r)
          ≤ (N : ℝ) * ((2 : ℝ) ^ r * ((M : ℝ) * (R + (2 * (r : ℝ)) / (M : ℝ))) ^ r) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hp (by positivity))
              (by positivity)
        _ = ((N : ℝ) * (2 * (R + (2 * (r : ℝ)) / (M : ℝ))) ^ r) * (M : ℝ) ^ r := by
            rw [mul_pow, mul_pow]
            ring
    have hcomb :
        (Nat.factorial r : ℝ) * (M : ℝ) ^ r ≤
          ((N : ℝ) * (2 * (R + (2 * (r : ℝ)) / (M : ℝ))) ^ r) * (M : ℝ) ^ r := by
      linarith
    exact le_of_mul_le_mul_right hcomb (pow_pos hM_pos r)
  -- Step 2: Let `M → ∞` using `exp u ≤ 1 + 2 u` for `0 ≤ u ≤ 1 / 2`
  by_contra hlt
  push Not at hlt
  set P₀ : ℝ := (N : ℝ) * (2 * R) ^ r
  have hP₀_pos : 0 < P₀ := by dsimp only [P₀]; positivity
  set gap : ℝ := (Nat.factorial r : ℝ) - P₀
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  let M : ℕ :=
    Nat.ceil (max ((4 * (r : ℝ) ^ 2) / R) ((8 * (r : ℝ) ^ 2 * P₀) / (R * gap))) + 1
  have hM_ge1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM_ge1)
  have hM_gt1 : (4 * (r : ℝ) ^ 2) / R < (M : ℝ) := by
    have h1 : (4 * (r : ℝ) ^ 2) / R ≤
        max ((4 * (r : ℝ) ^ 2) / R) ((8 * (r : ℝ) ^ 2 * P₀) / (R * gap)) := le_max_left _ _
    have h2 := Nat.le_ceil (max ((4 * (r : ℝ) ^ 2) / R) ((8 * (r : ℝ) ^ 2 * P₀) / (R * gap)))
    dsimp only [M]; push_cast; linarith
  have hM_gt2 : (8 * (r : ℝ) ^ 2 * P₀) / (R * gap) < (M : ℝ) := by
    have h1 : (8 * (r : ℝ) ^ 2 * P₀) / (R * gap) ≤
        max ((4 * (r : ℝ) ^ 2) / R) ((8 * (r : ℝ) ^ 2 * P₀) / (R * gap)) := le_max_right _ _
    have h2 := Nat.le_ceil (max ((4 * (r : ℝ) ^ 2) / R) ((8 * (r : ℝ) ^ 2 * P₀) / (R * gap)))
    dsimp only [M]; push_cast; linarith
  set δ : ℝ := (2 * (r : ℝ)) / (M : ℝ)
  set u : ℝ := (r : ℝ) * (δ / R)
  have hu_nn : 0 ≤ u := by dsimp only [u, δ]; positivity
  have hu_eq : u = (2 * (r : ℝ) ^ 2) / ((M : ℝ) * R) := by
    dsimp only [u, δ]; field_simp [hM_pos.ne', hR.ne']
  have hu_le_half : u ≤ 1 / 2 := by
    rw [hu_eq, div_le_iff₀ (mul_pos hM_pos hR)]
    have h1 := (div_lt_iff₀ hR).mp hM_gt1
    linarith
  have hu_lt_gap : 2 * P₀ * u < gap := by
    rw [hu_eq]
    have h1 : 2 * P₀ * ((2 * (r : ℝ) ^ 2) / ((M : ℝ) * R)) =
        (4 * (r : ℝ) ^ 2 * P₀) / ((M : ℝ) * R) := by ring
    rw [h1, div_lt_iff₀ (mul_pos hM_pos hR)]
    have h2 := (div_lt_iff₀ (mul_pos hR hgap_pos)).mp hM_gt2
    nlinarith [hP₀_pos, hr_rpos]
  have hexp_u : Real.exp u ≤ 1 + 2 * u := by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : (1 - u) * Real.exp u ≤ 1 := by
      calc
        (1 - u) * Real.exp u
          ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h3 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
    exact le_of_mul_le_mul_left (h2.trans h3) (by linarith)
  have hpow_ratio :
      (2 * (R + δ)) ^ r ≤ (2 * R) ^ r * (1 + 2 * u) := by
    have hrw : 2 * (R + δ) = (2 * R) * (1 + δ / R) := by
      field_simp [hR.ne']
    rw [hrw, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (1 + δ / R) ^ r
        ≤ (Real.exp (δ / R)) ^ r :=
          pow_le_pow_left₀ (by dsimp only [δ]; positivity)
            (by linarith [Real.add_one_le_exp (δ / R)]) r
      _ = Real.exp u := by
          dsimp only [u]; rw [← Real.exp_nat_mul]
      _ ≤ 1 + 2 * u := hexp_u
  have hM_ineq := hgrid_bound M hM_ge1
  have hP_upper :
      (N : ℝ) * (2 * (R + δ)) ^ r < (Nat.factorial r : ℝ) := by
    calc
      (N : ℝ) * (2 * (R + δ)) ^ r
        ≤ (N : ℝ) * ((2 * R) ^ r * (1 + 2 * u)) :=
          mul_le_mul_of_nonneg_left hpow_ratio hN_pos.le
      _ = P₀ + 2 * P₀ * u := by dsimp only [P₀]; ring
      _ < P₀ + gap := by linarith
      _ = (Nat.factorial r : ℝ) := by dsimp only [gap]; ring
  linarith

lemma pow_self_le_exp_pow_mul_factorial (r : ℕ) :
    (r : ℝ) ^ r ≤ (Real.exp 1) ^ r * (Nat.factorial r : ℝ) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp
    · have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have hstep : ((r + 1 : ℕ) : ℝ) ^ r ≤ Real.exp 1 * (r : ℝ) ^ r := by
        have hrw : ((r + 1 : ℕ) : ℝ) = (r : ℝ) * (1 + 1 / (r : ℝ)) := by
          push_cast; field_simp [hr_rpos.ne']
        rw [hrw, mul_pow, mul_comm ((r : ℝ) ^ r)]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_rpos.le r)
        calc
          (1 + 1 / (r : ℝ)) ^ r
            ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / (r : ℝ))]) r
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul, mul_one_div, div_self hr_rpos.ne']
      calc
        ((r + 1 : ℕ) : ℝ) ^ (r + 1)
          = ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ r := by rw [pow_succ, mul_comm]
        _ ≤ ((r + 1 : ℕ) : ℝ) * (Real.exp 1 * (r : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = Real.exp 1 * ((r : ℝ) ^ r * ((r + 1 : ℕ) : ℝ)) := by ring
        _ ≤ Real.exp 1 * (((Real.exp 1) ^ r * (Nat.factorial r : ℝ)) * ((r + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _))
              (Real.exp_pos 1).le
        _ = (Real.exp 1) ^ (r + 1) * (Nat.factorial (r + 1) : ℝ) := by
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            ring

/-- **Exponential Lower Bound for Full-Torus Uniform `ℓ¹`-Ball Coverings (`N ≥ (m / (2 e))^r`)**:
Covering **every** point of `[0, 1)^r` modulo `ℤ^r` by `N` flat-torus `ℓ¹`-balls of average
per-coordinate radius `R / r = 1 / m` (`1 ≤ r`, `0 < m`) requires at least
`((m : ℝ) / (2 * Real.exp 1)) ^ r ≤ (N : ℝ)` balls (cf. the weighted cube-partition bound
`weighted_torus_l1_partition_card_ge` in
`TruthMines.AbcSingleCenterPadeBarrier.SimplicialAndTorusGeometry`).

At dimension `r ≍ W / log W` and radius scale `m ≍ log W`, any pigeonhole step based on covering the
entire torus `[0, 1)^r` by `ℓ¹`-balls of radius `r / m` requires
`N ≥ exp(Ω(W * log log W / log W))` buckets; note that because `hcov` quantifies over all points of
`[0, 1)^r`, this lower bound applies specifically to full-torus `ℓ¹`-covering schemes and does not
by itself prove a lower bound against approximation methods restricted to actual valuation
orbits. -/
theorem torus_l1_ball_exponential_bucket_barrier {r N : ℕ} (hr : 1 ≤ r) {m : ℝ} (hm : 0 < m)
    (c : Fin N → Fin r → ℝ)
    (hcov : ∀ x : Fin r → ℝ, (∀ i : Fin r, 0 ≤ x i ∧ x i < 1) →
      ∃ (k : Fin N) (n : Fin r → ℤ),
        (∑ i : Fin r, |x i - c k i - (n i : ℝ)|) ≤ (r : ℝ) / m) :
    (m / (2 * Real.exp 1)) ^ r ≤ (N : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hr)
  have hR_pos : 0 < (r : ℝ) / m := div_pos hr_pos hm
  have hlow := torus_l1_ball_covering_lower_bound hR_pos c hcov
  have hstirling := pow_self_le_exp_pow_mul_factorial r
  have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h1 :
      (r : ℝ) ^ r ≤
        (Real.exp 1) ^ r * ((N : ℝ) * (2 * ((r : ℝ) / m)) ^ r) :=
    hstirling.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
  have hrw :
      (Real.exp 1) ^ r * ((N : ℝ) * (2 * ((r : ℝ) / m)) ^ r) =
        (N : ℝ) * ((2 * Real.exp 1 / m) ^ r * (r : ℝ) ^ r) := by
    have hbase :
        Real.exp 1 * (2 * ((r : ℝ) / m)) = (2 * Real.exp 1 / m) * (r : ℝ) := by ring
    calc
      (Real.exp 1) ^ r * ((N : ℝ) * (2 * ((r : ℝ) / m)) ^ r)
        = (N : ℝ) * (Real.exp 1 * (2 * ((r : ℝ) / m))) ^ r := by rw [mul_pow]; ring
      _ = (N : ℝ) * ((2 * Real.exp 1 / m) ^ r * (r : ℝ) ^ r) := by rw [hbase, mul_pow]
  rw [hrw] at h1
  have hcancel : (1 : ℝ) ≤ (N : ℝ) * (2 * Real.exp 1 / m) ^ r := by
    have h2 : 1 * (r : ℝ) ^ r ≤ ((N : ℝ) * (2 * Real.exp 1 / m) ^ r) * (r : ℝ) ^ r := by
      linarith
    exact le_of_mul_le_mul_right h2 (pow_pos hr_pos r)
  have hpos_den : 0 < (2 * Real.exp 1 / m) ^ r := by positivity
  have hdiv : (m / (2 * Real.exp 1)) ^ r * (2 * Real.exp 1 / m) ^ r = 1 := by
    rw [← mul_pow]
    have hne : 2 * Real.exp 1 ≠ 0 := by positivity
    have h1' : (m / (2 * Real.exp 1)) * (2 * Real.exp 1 / m) = 1 := by
      field_simp [hm.ne', hne]
    rw [h1', one_pow]
  have hm_both := mul_le_mul_of_nonneg_left hcancel (by positivity : 0 ≤ (m / (2 * Real.exp 1)) ^ r)
  have hrhs_eq :
      (m / (2 * Real.exp 1)) ^ r * ((N : ℝ) * (2 * Real.exp 1 / m) ^ r) = (N : ℝ) := by
    calc
      (m / (2 * Real.exp 1)) ^ r * ((N : ℝ) * (2 * Real.exp 1 / m) ^ r)
        = (N : ℝ) * ((m / (2 * Real.exp 1)) ^ r * (2 * Real.exp 1 / m) ^ r) := by ring
      _ = (N : ℝ) := by rw [hdiv, mul_one]
  simpa only [mul_one, hrhs_eq] using hm_both

end TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
