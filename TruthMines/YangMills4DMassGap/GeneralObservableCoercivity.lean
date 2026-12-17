module

public import TruthMines.YangMills4DMassGap.TwoSliceAndReferenceScaleBridge

/-!
# General-Observable `Ω(β⁻²)` Conditional-Gibbs Coercivity, Nonlinear Plaquette Products, and Perimeter-Scaled Rectangular Wilson Loop Correlator Drops

Extends the sharp `e^{-12 β}`-free, `N`-uniform, 4D-volume-uniform `Ω(β⁻²)` Dyson–Schwinger
conditional-Gibbs coercivity framework from linear plaquette sums to **arbitrary `C²` lattice
observables**, **nonlinear / multi-plaquette polynomial products**, and **arbitrary-size planar
rectangular Wilson loops `W_{R × T}`**:

1. **Universal `𝔰𝔲(N)` Dyson–Schwinger Casimir Kernel & General `C²` Coercivity**
   (`dsCasimirKernel`, `wilsonExpectation_sq_dsCasimirKernel_le`,
   `dysonSchwinger_general_C2_secondVar`, `linkGibbsUpdate_fluct_general_C2_ge_inv_beta_sq`):
   - Proves the universal `L²(μ_β)` moment bound
     `⟨(dsCasimirKernel β e₀)²⟩_{N, L, β} ≤ 288 (N² - 1) β²` (`N ≥ 2`, `β > 0`, `∀ μ, 2 ≤ L μ`).
   - Proves the exact non-perturbative second-order Dyson–Schwinger identity for any `C²` observable
     `F` along link `e₀` and deduces the general `e^{-12 β}`-free conditional-Gibbs lower bound:
     `⟨Δ_{e₀} F⟩_β² / (288 (N² - 1) β²) ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β`.

2. **Commutation of `linkGibbsUpdate` with Plaquette-Disjoint Casimir Eigenfunctions &
   Multi-Link `pastLinkGibbsFluctSum` Scaling**
   (`HasSingleLinkCasimirEigen`, `hasSingleLinkCasimirEigen_linkGibbsUpdate`,
   `pastLinkGibbsFluctSum_ge_length_mul_of_casimirEigen`):
   - Proves that whenever `e₁ ≠ e₀` and `sharedIncidentPlaquettes e₁ e₀ = ∅`, the single-link
     conditional Gibbs heat-bath operator `linkGibbsUpdate e₁ β` preserves `C²` regularity and
     exact Casimir eigenvalues along `e₀`.
   - Inducts along any pairwise plaquette-disjoint list `es` of links to yield an additive
     `|es|`-fold lower bound on `pastLinkGibbsFluctSum N L es β F`.

3. **Nonlinear / Bilinear & Degree-`n` Plaquette Monomials**
   (`nonlinear_plaquette_mul_indep_inv_beta_sq`, `separatedPlaquetteProduct_inv_beta_sq`):
   - Upgrades bilinear and `n`-fold separated plaquette products `∏_{j : Fin n} P_{p_j}` to
     `e^{-12 β}`-free `Ω(n / β²)` conditional-Gibbs coercivity.

4. **Arbitrary-Size Planar Rectangular Wilson Loops `W_{R × T}` (`1 ≤ R < L μ`, `1 ≤ T < L ν`)**
   (`planarRectLoopHolonomy`, `planarRectWilsonLoopRe`, `planarRectWilsonLoopRe_gaugeTransform`,
   `planarRectWilsonLoopRe_perimeter_pastLinkGibbsFluctSum_ge_inv_beta_sq`,
   `spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq`):
   - Proves exact local `SU(N)` gauge invariance and exact Casimir eigenvalue `-((N² - 1) / N)`
     along every boundary link of `W_{R × T}`.
   - Uses `R + T - 1` pairwise plaquette-disjoint boundary links (the entire bottom edge plus
     all non-corner right-edge links) to prove **perimeter-scaled `Ω((R + T - 1) / β²)`**
     `e^{-12 β}`-free conditional-Gibbs coercivity and positive-time connected-correlator drop
     `((R + T - 1) (N² - 1) / (576 N² β²)) * ⟨W_{R × T}⟩_β² ≤ C_{W_{R × T}}(0) - C_{W_{R × T}}(τ)`
     for every `1 ≤ τ ≤ 2 M - 1` (`L 0 = 2 M`, `M ≥ 2`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Universal `𝔰𝔲(N)` Dyson–Schwinger Casimir Kernel & General `C²` Coercivity -/

/-- Universal single-link `𝔰𝔲(N)` Dyson–Schwinger Casimir kernel
`K_ds(β, e₀, U) = ∑_{α : Fin N × Fin N} ((actionFirstVar β e₀ T_α U)² - actionSecondVar β e₀ T_α U)`. -/
noncomputable def dsCasimirKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (U : GaugeConfig N L) : ℝ :=
  ∑ α : Fin N × Fin N,
    ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
      actionSecondVar β e₀ (suGenerator N α) U)

private theorem continuous_actionFirstVar_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : GaugeConfig N L => actionFirstVar β e₀ B U) := by
  unfold actionFirstVar
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hc : Continuous (fun U : GaugeConfig N L => B * (rootedIncidentHolonomy U e₀ p).1) :=
    continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
  unfold Matrix.trace Matrix.diag
  refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
  have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
    exact (continuous_apply a).comp (continuous_apply a)
  exact he.comp hc

private theorem continuous_actionSecondVar_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : GaugeConfig N L => actionSecondVar β e₀ B U) := by
  unfold actionSecondVar
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  have hc : Continuous (fun U : GaugeConfig N L => B ^ 2 * (rootedIncidentHolonomy U e₀ p).1) :=
    continuous_const.matrix_mul (continuous_rootedIncidentHolonomy e₀ p)
  unfold Matrix.trace Matrix.diag
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
  have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
    exact (continuous_apply a).comp (continuous_apply a)
  exact he.comp hc

theorem continuous_dsCasimirKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) :
    Continuous (dsCasimirKernel (N := N) (L := L) β e₀) :=
  continuous_finsetSum _ fun α _ =>
    ((continuous_actionFirstVar_p23 β e₀ (suGenerator N α)).pow 2).sub
      (continuous_actionSecondVar_p23 β e₀ (suGenerator N α))

private theorem wilsonExpectation_mono_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f₁ f₂ : GaugeConfig N L → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hle : ∀ U, f₁ U ≤ f₂ U) :
    wilsonExpectation N L β f₁ ≤ wilsonExpectation N L β f₂ := by
  unfold wilsonExpectation
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
  exact integral_mono
    ((hf₁.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hf₂.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    fun U => mul_le_mul_of_nonneg_right (hle U) (le_of_lt (boltzmannWeight_pos β U))

/-- **Universal `L²(μ_β)` Moment Bound for the `𝔰𝔲(N)` Dyson–Schwinger Casimir Kernel**:
For every `N ≥ 2`, `β > 0`, 4D torus `L` (`∀ μ, 2 ≤ L μ`), and link `e₀ : Link4D L`:
`⟨(dsCasimirKernel β e₀)²⟩_{N, L, β} ≤ 288 * (N² - 1) * β²`. -/
theorem wilsonExpectation_sq_dsCasimirKernel_le
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (e₀ : Link4D L) :
    wilsonExpectation N L β (fun U => (dsCasimirKernel β e₀ U) ^ 2) ≤
      288 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  let A : GaugeConfig N L → ℝ := fun U =>
    ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 2
  let D : GaugeConfig N L → ℝ := fun U =>
    ∑ α : Fin N × Fin N, actionSecondVar β e₀ (suGenerator N α) U
  have hK_eq : ∀ U : GaugeConfig N L, dsCasimirKernel β e₀ U = A U - D U := fun U =>
    Finset.sum_sub_distrib _ _
  have hc1 : ∀ α : Fin N × Fin N,
      Continuous (fun U : GaugeConfig N L => actionFirstVar β e₀ (suGenerator N α) U) :=
    fun α => continuous_actionFirstVar_p23 β e₀ (suGenerator N α)
  have hc2 : ∀ α : Fin N × Fin N,
      Continuous (fun U : GaugeConfig N L => actionSecondVar β e₀ (suGenerator N α) U) :=
    fun α => continuous_actionSecondVar_p23 β e₀ (suGenerator N α)
  have hA_cont : Continuous A := continuous_finsetSum _ fun α _ => (hc1 α).pow 2
  have hD_cont : Continuous D := continuous_finsetSum _ fun α _ => hc2 α
  have hN_sub_nn : 0 ≤ (N : ℝ) - 1 / (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h1d : 1 / (N : ℝ) ≤ 1 := (div_le_one hNr_pos).mpr h1
    linarith
  have hD_abs : ∀ U : GaugeConfig N L, |D U| ≤ 6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) := by
    intro U
    have hD_eq : D U = (β / (N : ℝ)) * (((N : ℝ) - 1 / (N : ℝ)) *
        ∑ p ∈ incidentPlaquettes e₀, ((rootedIncidentHolonomy U e₀ p).1.trace).re) := by
      dsimp only [D]; unfold actionSecondVar
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hre : (∑ α : Fin N × Fin N,
          (((suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1).trace).re) =
          ((∑ α : Fin N × Fin N, (suGenerator N α) ^ 2 * (rootedIncidentHolonomy U e₀ p).1).trace).re := by
        rw [← Complex.re_sum, ← Matrix.trace_sum]
      rw [hre, ← Finset.sum_mul, sum_suGenerator_sq hN1, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hD_eq, abs_mul, abs_of_nonneg (div_nonneg (le_of_lt hβ) (le_of_lt hNr_pos)),
      abs_mul, abs_of_nonneg hN_sub_nn]
    have hsum_le : |∑ p ∈ incidentPlaquettes e₀, ((rootedIncidentHolonomy U e₀ p).1.trace).re| ≤
        6 * (N : ℝ) := by
      calc
        |∑ p ∈ incidentPlaquettes e₀, ((rootedIncidentHolonomy U e₀ p).1.trace).re|
            ≤ ∑ p ∈ incidentPlaquettes e₀, |((rootedIncidentHolonomy U e₀ p).1.trace).re| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ incidentPlaquettes e₀, (N : ℝ) :=
          Finset.sum_le_sum fun p _ =>
            abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1)
        _ = ((incidentPlaquettes e₀).card : ℝ) * (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 6 * (N : ℝ) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_incidentPlaquettes_le_six e₀) (le_of_lt hNr_pos)
    have hmul_le := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_le hN_sub_nn)
      (div_nonneg (le_of_lt hβ) (le_of_lt hNr_pos))
    exact hmul_le.trans (le_of_eq (by field_simp [hNr]))
  have hED_le : wilsonExpectation N L β D ≤ 6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) := by
    have h := wilsonExpectation_mono_p23 β (f₁ := D) (f₂ := fun _ => 6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)))
      hD_cont continuous_const fun U => (le_abs_self (D U)).trans (hD_abs U)
    rwa [wilsonExpectation_const] at h
  have hED2_le : wilsonExpectation N L β (fun U => (D U) ^ 2) ≤
      36 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by
    have hpt : ∀ U : GaugeConfig N L, (D U) ^ 2 ≤ 36 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by
      intro U
      have h1 : (D U) ^ 2 ≤ (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 := by
        rw [← sq_abs (D U)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hD_abs U) 2
      have hrat : (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 - 1 := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hNr_pos)]
        nlinarith [hN2_sub_pos]
      have h2 : (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 =
          36 * β ^ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2 := by ring
      rw [h2] at h1
      have h3 : 36 * β ^ 2 * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) ^ 2 ≤
          36 * β ^ 2 * ((N : ℝ) ^ 2 - 1) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
      linarith
    have h := wilsonExpectation_mono_p23 β (f₁ := fun U => (D U) ^ 2)
      (f₂ := fun _ => 36 * ((N : ℝ) ^ 2 - 1) * β ^ 2) (hD_cont.pow 2) continuous_const hpt
    rwa [wilsonExpectation_const] at h
  have hEA2_le : wilsonExpectation N L β (fun U => (A U) ^ 2) ≤
      108 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by
    have hpt_cs : ∀ U : GaugeConfig N L,
        (A U) ^ 2 ≤ ((N : ℝ) ^ 2) *
          ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 4 := by
      intro U
      let s : Finset (Fin N × Fin N) := Finset.univ
      let a : Fin N × Fin N → ℝ := fun α => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2
      have hcard : (s.card : ℝ) = (N : ℝ) ^ 2 := by
        simp [s, Fintype.card_prod, sq]
      have hnn : 0 ≤ ∑ α ∈ s, ∑ γ ∈ s, (a α - a γ) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ α ∈ s, ∑ γ ∈ s, (a α - a γ) ^ 2 =
          2 * (s.card : ℝ) * (∑ α ∈ s, (a α) ^ 2) - 2 * (∑ α ∈ s, a α) ^ 2 := by
        have hsub : ∀ α γ : Fin N × Fin N,
            (a α - a γ) ^ 2 = (a α) ^ 2 - 2 * a α * a γ + (a γ) ^ 2 := fun _ _ => by ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : (∑ α ∈ s, ∑ _γ ∈ s, (a α) ^ 2) = (s.card : ℝ) * ∑ α ∈ s, (a α) ^ 2 := by
          simp [Finset.mul_sum]
        have h2 : (∑ _α ∈ s, ∑ γ ∈ s, (a γ) ^ 2) = (s.card : ℝ) * ∑ γ ∈ s, (a γ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        have hmid : (∑ α ∈ s, ∑ γ ∈ s, 2 * a α * a γ) = 2 * (∑ α ∈ s, a α) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun γ _ => by ring
        rw [h1, h2, hmid]; ring
      have hpow4 : ∀ α : Fin N × Fin N, (a α) ^ 2 = (actionFirstVar β e₀ (suGenerator N α) U) ^ 4 :=
        fun α => by dsimp only [a]; ring
      simp_rw [hpow4] at hexp
      rw [hcard] at hexp
      linarith
    have hE_le_sum4 : wilsonExpectation N L β (fun U => (A U) ^ 2) ≤
        ((N : ℝ) ^ 2) * ∑ α : Fin N × Fin N,
          wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 4) := by
      have h1 := wilsonExpectation_mono_p23 β (f₁ := fun U => (A U) ^ 2)
        (f₂ := fun U => ((N : ℝ) ^ 2) *
          ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 4)
        (hA_cont.pow 2)
        (continuous_const.mul (continuous_finsetSum _ fun α _ => (hc1 α).pow 4)) hpt_cs
      rw [wilsonExpectation_const_mul] at h1
      have hsum_eq : wilsonExpectation N L β
          (fun U => ∑ α : Fin N × Fin N, (actionFirstVar β e₀ (suGenerator N α) U) ^ 4) =
          ∑ α : Fin N × Fin N,
            wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 4) := by
        unfold wilsonExpectation
        rw [← Finset.sum_div]
        apply congrArg (· / partitionFunction N L β)
        simp_rw [Finset.sum_mul]
        exact integral_finsetSum (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
            (actionFirstVar β e₀ (suGenerator N α) U) ^ 4 * boltzmannWeight β U)
          Finset.univ fun α _ =>
          (((hc1 α).pow 4).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rwa [hsum_eq] at h1
    have h4_le_2 : ∀ α : Fin N × Fin N,
        wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 4) ≤
          (18 * β / (N : ℝ)) *
            wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2) := by
      intro α
      rw [wilsonExpectation_pow_four_firstVar_eq_three_mul hL β e₀
          (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN1 α)]
      have hle := wilsonExpectation_mono_p23 β
        (f₁ := fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2 *
          actionSecondVar β e₀ (suGenerator N α) U)
        (f₂ := fun U => (6 * β / (N : ℝ)) * (actionFirstVar β e₀ (suGenerator N α) U) ^ 2)
        (((hc1 α).pow 2).mul (hc2 α))
        (continuous_const.mul ((hc1 α).pow 2)) fun U => by
        have hY := (le_abs_self _).trans
          (abs_actionSecondVar_suGenerator_le hN1 (le_of_lt hβ) e₀ α U)
        have h := mul_le_mul_of_nonneg_left hY (sq_nonneg (actionFirstVar β e₀ (suGenerator N α) U))
        linarith
      rw [wilsonExpectation_const_mul] at hle
      exact (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 3)).trans
        (le_of_eq (by ring))
    have hsum_sq_eq_ED : (∑ α : Fin N × Fin N,
        wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2)) =
        wilsonExpectation N L β D := by
      have hstep : ∀ α : Fin N × Fin N,
          wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2) =
          wilsonExpectation N L β (fun U => actionSecondVar β e₀ (suGenerator N α) U) :=
        fun α => wilsonExpectation_sq_firstVar_eq_secondVar hL β e₀
          (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN1 α)
      simp_rw [hstep]
      unfold wilsonExpectation D
      rw [← Finset.sum_div]
      apply congrArg (· / partitionFunction N L β)
      simp_rw [Finset.sum_mul]
      exact (integral_finsetSum (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
          actionSecondVar β e₀ (suGenerator N α) U * boltzmannWeight β U)
        Finset.univ fun α _ =>
        ((hc2 α).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).symm
    calc
      wilsonExpectation N L β (fun U => (A U) ^ 2)
          ≤ ((N : ℝ) ^ 2) * ∑ α : Fin N × Fin N,
              (18 * β / (N : ℝ)) *
                wilsonExpectation N L β (fun U => (actionFirstVar β e₀ (suGenerator N α) U) ^ 2) :=
            hE_le_sum4.trans (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun α _ => h4_le_2 α) (sq_nonneg _))
      _ = ((N : ℝ) ^ 2) * ((18 * β / (N : ℝ)) * wilsonExpectation N L β D) := by
            rw [← Finset.mul_sum, hsum_sq_eq_ED]
      _ ≤ ((N : ℝ) ^ 2) * ((18 * β / (N : ℝ)) * (6 * β * (((N : ℝ) ^ 2 - 1) / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hED_le (by positivity)) (sq_nonneg _)
      _ = 108 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by field_simp [hNr]; ring
  have hpt_K2 : ∀ U : GaugeConfig N L, (dsCasimirKernel β e₀ U) ^ 2 ≤ 2 * (A U) ^ 2 + 2 * (D U) ^ 2 := by
    intro U
    have hnn : 0 ≤ (A U + D U) ^ 2 := sq_nonneg _
    have hid : 2 * (A U) ^ 2 + 2 * (D U) ^ 2 - (dsCasimirKernel β e₀ U) ^ 2 = (A U + D U) ^ 2 := by
      rw [hK_eq U]; ring
    linarith
  have hK2 := wilsonExpectation_mono_p23 β (f₁ := fun U => (dsCasimirKernel β e₀ U) ^ 2)
    (f₂ := fun U => (2 : ℝ) * (A U) ^ 2 + (2 : ℝ) * (D U) ^ 2)
    ((continuous_dsCasimirKernel β e₀).pow 2)
    ((continuous_const.mul (hA_cont.pow 2)).add (continuous_const.mul (hD_cont.pow 2))) hpt_K2
  rw [wilsonExpectation_add β
      (f := fun U => (2 : ℝ) * (A U) ^ 2) (g := fun U => (2 : ℝ) * (D U) ^ 2)
      (continuous_const.mul (hA_cont.pow 2)) (continuous_const.mul (hD_cont.pow 2)),
    wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hK2
  linarith

/-- **Universal Cauchy–Schwarz Conditional-Gibbs Coercivity Bound**:
For EVERY continuous observable `F : GaugeConfig N L → ℝ`, `N ≥ 2`, `β > 0`, `∀ μ, 2 ≤ L μ`,
and link `e₀ : Link4D L`:
`⟨(F - linkGibbsUpdate e₀ β F) * dsCasimirKernel β e₀⟩_β² / (288 (N² - 1) β²)
  ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β`. -/
theorem linkGibbsUpdate_fluct_ge_dsCasimirKernel_inner_sq_div
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (e₀ : Link4D L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    (wilsonExpectation N L β
        (fun U => (F U - linkGibbsUpdate e₀ β F U) * dsCasimirKernel β e₀ U)) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) ≤
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  let K : GaugeConfig N L → ℝ := dsCasimirKernel β e₀
  let Δ : GaugeConfig N L → ℝ := fun U => F U - linkGibbsUpdate e₀ β F U
  have hK_cont : Continuous K := continuous_dsCasimirKernel β e₀
  have hΔ_cont : Continuous Δ := hF.sub (continuous_linkGibbsUpdate e₀ β hF)
  let W_upper : ℝ := 288 * ((N : ℝ) ^ 2 - 1) * β ^ 2
  have hW_pos : 0 < W_upper := by positivity
  have hEK2_le : wilsonExpectation N L β (fun U => (K U) ^ 2) ≤ W_upper :=
    wilsonExpectation_sq_dsCasimirKernel_le hN hL hβ e₀
  set m_val : ℝ := wilsonExpectation N L β (fun U => Δ U * K U)
  set t₀ : ℝ := -m_val / W_upper
  have hquad_nn : 0 ≤ wilsonExpectation N L β (fun U => (t₀ * K U + Δ U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hquad_exp : wilsonExpectation N L β (fun U => (t₀ * K U + Δ U) ^ 2) =
      t₀ ^ 2 * wilsonExpectation N L β (fun U => (K U) ^ 2) +
        (2 * t₀) * m_val + wilsonExpectation N L β (fun U => (Δ U) ^ 2) := by
    have hpt : (fun U : GaugeConfig N L => (t₀ * K U + Δ U) ^ 2) =
        fun U => (t₀ ^ 2 * (K U) ^ 2 + (2 * t₀) * (Δ U * K U)) + (Δ U) ^ 2 := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => t₀ ^ 2 * (K U) ^ 2 + (2 * t₀) * (Δ U * K U))
        (g := fun U => (Δ U) ^ 2)
        ((continuous_const.mul (hK_cont.pow 2)).add
          (continuous_const.mul (hΔ_cont.mul hK_cont)))
        (hΔ_cont.pow 2),
      wilsonExpectation_add β
        (f := fun U => t₀ ^ 2 * (K U) ^ 2)
        (g := fun U => (2 * t₀) * (Δ U * K U))
        (continuous_const.mul (hK_cont.pow 2))
        (continuous_const.mul (hΔ_cont.mul hK_cont)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul]
  rw [hquad_exp] at hquad_nn
  have ht2_le : t₀ ^ 2 * wilsonExpectation N L β (fun U => (K U) ^ 2) ≤ t₀ ^ 2 * W_upper :=
    mul_le_mul_of_nonneg_left hEK2_le (sq_nonneg t₀)
  have ht_alg : t₀ ^ 2 * W_upper + (2 * t₀) * m_val = -(m_val ^ 2 / W_upper) := by
    dsimp only [t₀]; field_simp [ne_of_gt hW_pos]; ring
  linarith

/-! ### General `C²` Single-Link Second-Order Dyson–Schwinger Identity -/

/-- `F` is `C²` along the one-parameter left `SU(N)` translation
`t ↦ singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U` with continuous, uniformly bounded
first and second derivatives `F1, F2`. -/
structure HasSingleLinkC2Deriv {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian) (hBtr : B.trace = 0)
    (F : GaugeConfig N L → ℝ) (F1 F2 : ℝ → GaugeConfig N L → ℝ) : Prop where
  cont_F : Continuous F
  cont_F1 : ∀ t : ℝ, Continuous (F1 t)
  cont_F2 : ∀ t : ℝ, Continuous (F2 t)
  bdd_F1 : ∃ C1 : ℝ, ∀ (t : ℝ) (U : GaugeConfig N L), |F1 t U| ≤ C1
  bdd_F2 : ∃ C2 : ℝ, ∀ (t : ℝ) (U : GaugeConfig N L), |F2 t U| ≤ C2
  deriv_F : ∀ (U : GaugeConfig N L) (t : ℝ),
    HasDerivAt (fun s => F (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * U)) (F1 t U) t
  deriv_F1 : ∀ (U : GaugeConfig N L) (t : ℝ),
    HasDerivAt (fun s => F1 s U) (F2 t U) t

private theorem sunExp_add_p23 {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (s t : ℝ) :
    sunExp B hBH hBtr (s + t) = sunExp B hBH hBtr s * sunExp B hBH hBtr t := by
  apply Subtype.ext
  exact TruthMines.Core.unitaryExp_add B s t

private theorem sunExp_zero_p23 {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) :
    sunExp B hBH hBtr 0 = 1 := by
  apply Subtype.ext
  exact TruthMines.Core.unitaryExp_zero B

private theorem singleLinkMultiplier_mul_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (V W : SUN N) :
    singleLinkMultiplier e₀ (V * W) = singleLinkMultiplier e₀ V * singleLinkMultiplier e₀ W := by
  funext e; unfold singleLinkMultiplier
  by_cases h : e = e₀
  · subst h; simp
  · simp [h]

private theorem singleLinkMultiplier_one_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e₀ : Link4D L) :
    singleLinkMultiplier (N := N) e₀ 1 = 1 := by
  funext e; unfold singleLinkMultiplier
  by_cases h : e = e₀
  · subst h; simp
  · simp [h]

private theorem hasSingleLinkC2Deriv_F1_shift_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₀ : Link4D L} {B : Matrix (Fin N) (Fin N) ℂ} {hBH : B.IsHermitian} {hBtr : B.trace = 0}
    {F : GaugeConfig N L → ℝ} {F1 F2 : ℝ → GaugeConfig N L → ℝ}
    (hC2 : HasSingleLinkC2Deriv e₀ B hBH hBtr F F1 F2) (t : ℝ) (U : GaugeConfig N L) :
    F1 t U = F1 0 (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
  have hd1 : HasDerivAt
      (fun s => F (singleLinkMultiplier e₀ (sunExp B hBH hBtr (s + t)) * U)) (F1 t U) 0 := by
    have hcomp := (hC2.deriv_F U (0 + t)).comp 0 ((hasDerivAt_id (0 : ℝ)).add_const t)
    simpa only [Function.comp_def, id_eq, zero_add, mul_one] using hcomp
  have hfn : (fun s => F (singleLinkMultiplier e₀ (sunExp B hBH hBtr (s + t)) * U)) =
      fun s => F (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) *
        (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U)) := by
    funext s
    rw [sunExp_add_p23, singleLinkMultiplier_mul_p23, mul_assoc]
  rw [hfn] at hd1
  exact hd1.unique (hC2.deriv_F (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) 0)

private theorem hasDerivAt_integral_compact_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (G G' : ℝ → GaugeConfig N L → ℝ) (t₀ : ℝ)
    (hG_cont : ∀ t : ℝ, Continuous (G t)) (hG'_cont : Continuous (G' t₀))
    (hG'_bdd : ∃ C : ℝ, ∀ (t : ℝ) (U : GaugeConfig N L), |G' t U| ≤ C)
    (h_deriv : ∀ (U : GaugeConfig N L) (t : ℝ), HasDerivAt (fun r => G r U) (G' t U) t) :
    HasDerivAt (fun t => ∫ U : GaugeConfig N L, G t U ∂(configHaar N L))
      (∫ U : GaugeConfig N L, G' t₀ U ∂(configHaar N L)) t₀ := by
  rcases hG'_bdd with ⟨C, hC⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) (bound := fun _ => C)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hG_cont t).aestronglyMeasurable)
    ((hG_cont t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hG'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U t _ => by rw [Real.norm_eq_abs]; exact hC t U)
    (integrable_const C)
    (Filter.Eventually.of_forall fun U t _ => h_deriv U t)).2

private noncomputable def actCurve_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian)
    (hBtr : B.trace = 0) (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  wilsonAction β (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U)

private noncomputable def actCurve1_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
    ((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im

private noncomputable def actCurve2_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (U : GaugeConfig N L) : ℝ :=
  (β / (N : ℝ)) * ∑ p ∈ incidentPlaquettes e₀,
    (((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re

private theorem hasDerivAt_re_trace_unitaryExpCurve_p23 {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s => ((TruthMines.Core.unitaryExpCurve W B s).trace).re)
      (-((B * TruthMines.Core.unitaryExpCurve W B t).trace).im) t := by
  have hsum : (fun s => ((TruthMines.Core.unitaryExpCurve W B s).trace).re) =
      fun s => ∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B s i i).re) := by
    funext s
    change Complex.reAddGroupHom (∑ i : Fin N, TruthMines.Core.unitaryExpCurve W B s i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hsum]
  have hd : HasDerivAt
      (fun s => ∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B s i i).re))
      (∑ i : Fin N, ((Complex.I * (TruthMines.Core.unitaryExpCurve W B t * B) i i).re)) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_entry W B i i t)
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] using h1
  convert hd using 1
  have htr : (B * TruthMines.Core.unitaryExpCurve W B t).trace =
      (TruthMines.Core.unitaryExpCurve W B t * B).trace := Matrix.trace_mul_comm _ _
  rw [htr]
  have him : ((TruthMines.Core.unitaryExpCurve W B t * B).trace).im =
      ∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve W B t * B) i i).im := by
    change Complex.imAddGroupHom (∑ i : Fin N, (TruthMines.Core.unitaryExpCurve W B t * B) i i) = _
    exact map_sum Complex.imAddGroupHom _ _
  rw [him, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]

private theorem hasDerivAt_im_trace_B_mul_unitaryExpCurve_p23 {N : ℕ}
    (W B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s => ((B * TruthMines.Core.unitaryExpCurve W B s).trace).im)
      (((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace).re t := by
  have hsum : (fun s => ((B * TruthMines.Core.unitaryExpCurve W B s).trace).im) =
      fun s => ∑ i : Fin N, ∑ j : Fin N, (B i j * TruthMines.Core.unitaryExpCurve W B s j i).im := by
    funext s
    change Complex.imAddGroupHom
        (∑ i : Fin N, ∑ j : Fin N, B i j * TruthMines.Core.unitaryExpCurve W B s j i) = _
    rw [map_sum Complex.imAddGroupHom]
    exact Finset.sum_congr rfl fun i _ => map_sum Complex.imAddGroupHom _ _
  rw [hsum]
  have hd : HasDerivAt
      (fun s => ∑ i : Fin N, ∑ j : Fin N, (B i j * TruthMines.Core.unitaryExpCurve W B s j i).im)
      (∑ i : Fin N, ∑ j : Fin N,
        (B i j * (Complex.I * (TruthMines.Core.unitaryExpCurve W B t * B) j i)).im) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      ((TruthMines.Core.hasDerivAt_unitaryExpCurve_entry W B j i t).const_mul (B i j))
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] using h1
  convert hd using 1
  have htr : ((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace =
      (B * (TruthMines.Core.unitaryExpCurve W B t * B)).trace := by
    calc
      ((B ^ 2) * TruthMines.Core.unitaryExpCurve W B t).trace
          = ((B * B) * TruthMines.Core.unitaryExpCurve W B t).trace := by rw [sq]
      _ = (B * (B * TruthMines.Core.unitaryExpCurve W B t)).trace := by rw [Matrix.mul_assoc]
      _ = ((B * TruthMines.Core.unitaryExpCurve W B t) * B).trace := Matrix.trace_mul_comm _ _
      _ = (B * (TruthMines.Core.unitaryExpCurve W B t * B)).trace := by rw [Matrix.mul_assoc]
  rw [htr]
  have hre : (B * (TruthMines.Core.unitaryExpCurve W B t * B)).trace.re =
      ∑ i : Fin N, ∑ j : Fin N, (B i j * (TruthMines.Core.unitaryExpCurve W B t * B) j i).re := by
    change Complex.reAddGroupHom
        (∑ i : Fin N, ∑ j : Fin N, B i j * (TruthMines.Core.unitaryExpCurve W B t * B) j i) = _
    rw [map_sum Complex.reAddGroupHom]
    exact Finset.sum_congr rfl fun i _ => map_sum Complex.reAddGroupHom _ _
  rw [hre]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hmul : B i j * (Complex.I * (TruthMines.Core.unitaryExpCurve W B t * B) j i) =
      Complex.I * (B i j * (TruthMines.Core.unitaryExpCurve W B t * B) j i) := by ring
  rw [hmul, Complex.mul_im]
  simp

private theorem hasDerivAt_actCurve_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    (B : Matrix (Fin N) (Fin N) ℂ) (hBH : B.IsHermitian) (hBtr : B.trace = 0)
    (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun s => actCurve_p23 β e₀ B hBH hBtr s U) (actCurve1_p23 β e₀ B t U) t := by
  have hsplit : (fun s => actCurve_p23 β e₀ B hBH hBtr s U) =
      fun s =>
        β * ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)) \ incidentPlaquettes e₀,
            (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) +
        β * ∑ p ∈ incidentPlaquettes e₀,
            (1 - ((TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B s).trace.re) /
              (N : ℝ)) := by
    funext s
    unfold actCurve_p23 wilsonAction
    rw [← mul_add, ← Finset.sum_sdiff (Finset.subset_univ (incidentPlaquettes e₀))]
    apply congrArg (β * ·)
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hnot : e₀ ∉ boundaryFinset p := by
        intro hmem; exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hmem⟩)
      have hre := re_trace_plaquette_singleLinkMultiplier hL U e₀ (sunExp B hBH hBtr s) p
      simp only [hnot, ↓reduceIte] at hre
      rw [hre]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hmem : e₀ ∈ boundaryFinset p := (Finset.mem_filter.mp hp).2
      have hre := re_trace_plaquette_singleLinkMultiplier hL U e₀ (sunExp B hBH hBtr s) p
      simp only [hmem, ↓reduceIte] at hre
      rw [hre]
      rfl
  rw [hsplit]
  have hd_inc : HasDerivAt
      (fun s => β * ∑ p ∈ incidentPlaquettes e₀,
        (1 - ((TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B s).trace.re) /
          (N : ℝ)))
      (β * ∑ p ∈ incidentPlaquettes e₀,
        (0 - (-((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im) /
          (N : ℝ))) t := by
    refine HasDerivAt.const_mul β (HasDerivAt.fun_sum fun p _ => ?_)
    exact (hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_re_trace_unitaryExpCurve_p23 (rootedIncidentHolonomy U e₀ p).1 B t).div_const
        (N : ℝ))
  have htot := hd_inc.const_add
    (β * ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)) \ incidentPlaquettes e₀,
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))
  convert htot using 1
  unfold actCurve1_p23
  simp only [zero_sub, neg_div, neg_neg]
  rw [← Finset.sum_div]; ring

private theorem hasDerivAt_actCurve1_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (e₀ : Link4D L) (B : Matrix (Fin N) (Fin N) ℂ) (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun s => actCurve1_p23 β e₀ B s U) (actCurve2_p23 β e₀ B t U) t := by
  unfold actCurve1_p23 actCurve2_p23
  exact HasDerivAt.const_mul (β / (N : ℝ))
    (HasDerivAt.fun_sum fun p _ =>
      hasDerivAt_im_trace_B_mul_unitaryExpCurve_p23 (rootedIncidentHolonomy U e₀ p).1 B t)

/-- **Exact Non-Perturbative General `C²` Second-Order Dyson–Schwinger Identity**:
For ANY observable `F : GaugeConfig N L → ℝ` satisfying `HasSingleLinkC2Deriv e₀ B hBH hBtr F F1 F2`
along link `e₀` and traceless Hermitian `B ∈ 𝔰𝔲(N)`, and every `β ∈ ℝ` (`∀ μ, 2 ≤ L μ`):
`⟨F2 0⟩_{N, L, β} = ⟨(F - linkGibbsUpdate e₀ β F) * ((actionFirstVar β e₀ B)² - actionSecondVar β e₀ B)⟩_{N, L, β}`. -/
theorem dysonSchwinger_general_C2_secondVar
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0)
    {F : GaugeConfig N L → ℝ} {F1 F2 : ℝ → GaugeConfig N L → ℝ}
    (hC2 : HasSingleLinkC2Deriv e₀ B hBH hBtr F F1 F2) :
    wilsonExpectation N L β (F2 0) =
      wilsonExpectation N L β (fun U =>
        (F U - linkGibbsUpdate e₀ β F U) *
          ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U)) := by
  let S : ℝ → GaugeConfig N L → ℝ := actCurve_p23 β e₀ B hBH hBtr
  let S1 : ℝ → GaugeConfig N L → ℝ := actCurve1_p23 β e₀ B
  let S2 : ℝ → GaugeConfig N L → ℝ := actCurve2_p23 β e₀ B
  let Q : GaugeConfig N L → ℝ := linkGibbsUpdate e₀ β F
  let g : ℝ → GaugeConfig N L → ℝ := fun t U =>
    F (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) - Q U
  have hQ_cont : Continuous Q := continuous_linkGibbsUpdate e₀ β hC2.cont_F
  have hexp_cont : ∀ t : ℝ, Continuous (fun U : GaugeConfig N L => Real.exp (-S t U)) :=
    fun t => (continuous_boltzmannWeight β).comp (continuous_const.mul continuous_id)
  have hg_cont : ∀ t : ℝ, Continuous (g t) := fun t =>
    (hC2.cont_F.comp (continuous_const.mul continuous_id)).sub hQ_cont
  have hs1_cont : ∀ t : ℝ, Continuous (S1 t) := by
    intro t; unfold S1 actCurve1_p23
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  have hs2_cont0 : Continuous (S2 0) := by
    unfold S2 actCurve2_p23
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        B ^ 2 * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B 0) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  -- Uniform bounds on `exp(-S)`, `g`, `S1`, `S2`, `F1`, `F2`
  have hexp_bdd : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ t U, |Real.exp (-S t U)| ≤ B0 := by
    refine ⟨Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))),
      le_of_lt (Real.exp_pos _), fun t U => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    let Ut := singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U
    calc
      -S t U ≤ |S t U| := neg_le_abs _
      _ = |β| * |∑ p : Plaquette4D L,
            (1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))| := by
            unfold S actCurve_p23 wilsonAction; exact abs_mul _ _
      _ ≤ |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
            calc
              |∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))|
                  ≤ ∑ p : Plaquette4D L, |1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
                refine Finset.sum_le_sum fun p _ => ?_
                by_cases hN0 : N = 0
                · subst hN0; norm_num
                · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                  have habs : |((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ)| ≤ 1 := by
                    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
                    exact abs_re_trace_le_dim_of_mem_unitaryGroup
                      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy Ut p).2).1)
                  have htri := abs_sub (1 : ℝ) (((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))
                  rw [abs_one] at htri; linarith
              _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hg_bdd : ∃ Bg : ℝ, 0 ≤ Bg ∧ ∀ t U, |g t U| ≤ Bg := by
    obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn hC2.cont_F.continuousOn
    obtain ⟨CQ, hCQ⟩ := isCompact_univ.exists_bound_of_continuousOn hQ_cont.continuousOn
    refine ⟨max CF 0 + max CQ 0, by positivity, fun t U => ?_⟩
    have h1 : |F (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U)| ≤ max CF 0 := by
      have h := hCF (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) (Set.mem_univ _)
      rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    have h2 : |Q U| ≤ max CQ 0 := by
      have h := hCQ U (Set.mem_univ _)
      rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    have htri := abs_sub (F (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U)) (Q U)
    dsimp only [g]; linarith
  have hs1_bdd : ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ t U, |S1 t U| ≤ B1 := by
    let M : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖
    refine ⟨(|β| / (N : ℝ)) * (6 * M), by positivity, fun t U => ?_⟩
    unfold S1 actCurve1_p23
    rw [abs_mul, abs_div, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          ((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, M := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hW : TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t ∈
            Matrix.unitaryGroup (Fin N) ℂ :=
          Submonoid.mul_mem _
            ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1)
            (TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t)
        calc
          |((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im|
              ≤ ‖(B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace‖ :=
            Complex.abs_im_le_norm _
          _ ≤ ∑ i : Fin N, ∑ j : Fin N,
                ‖B i j * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t j i‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            change ‖∑ j : Fin N, B i j * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t j i‖ ≤ _
            exact norm_sum_le _ _
          _ ≤ M := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW j i)
      _ = ((incidentPlaquettes e₀).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * M := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_incidentPlaquettes_le_six e₀)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hs2_bdd : ∃ B2 : ℝ, 0 ≤ B2 ∧ ∀ t U, |S2 t U| ≤ B2 := by
    let M : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖(B ^ 2) i j‖
    refine ⟨(|β| / (N : ℝ)) * (6 * M), by positivity, fun t U => ?_⟩
    unfold S2 actCurve2_p23
    rw [abs_mul, abs_div, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          (((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |(((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, M := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hW : TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t ∈
            Matrix.unitaryGroup (Fin N) ℂ :=
          Submonoid.mul_mem _
            ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1)
            (TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t)
        calc
          |(((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re|
              ≤ ‖((B ^ 2) * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace‖ :=
            Complex.abs_re_le_norm _
          _ ≤ ∑ i : Fin N, ∑ j : Fin N,
                ‖(B ^ 2) i j * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t j i‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            change ‖∑ j : Fin N, (B ^ 2) i j * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t j i‖ ≤ _
            exact norm_sum_le _ _
          _ ≤ M := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW j i)
      _ = ((incidentPlaquettes e₀).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * M := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_incidentPlaquettes_le_six e₀)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rcases hexp_bdd with ⟨B0, hB0, hE⟩
  rcases hg_bdd with ⟨Bg, hBg, hG⟩
  rcases hs1_bdd with ⟨B1, hB1, hS1⟩
  rcases hs2_bdd with ⟨B2, hB2, hS2⟩
  rcases hC2.bdd_F1 with ⟨C1, hC1⟩
  rcases hC2.bdd_F2 with ⟨C2, hC2b⟩
  let C1' : ℝ := max C1 0
  let C2' : ℝ := max C2 0
  have hC1_nn : 0 ≤ C1' := le_max_right _ _
  have hC2_nn : 0 ≤ C2' := le_max_right _ _
  -- Constancy of `I(t) = ∫ g(t, U) exp(-S(t, U))` and `J(t) = ∫ F1(t, U) exp(-S(t, U))`
  have hI_const : ∀ t : ℝ,
      ∫ U : GaugeConfig N L, g t U * Real.exp (-S t U) ∂(configHaar N L) =
        ∫ U : GaugeConfig N L, (F U - Q U) * boltzmannWeight β U ∂(configHaar N L) := by
    intro t
    let Φ_I : GaugeConfig N L → ℝ := fun W => (F W - Q W) * boltzmannWeight β W
    have hfn : (fun U : GaugeConfig N L => g t U * Real.exp (-S t U)) =
        fun U => Φ_I (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
      funext U
      dsimp only [Φ_I, g, S, actCurve_p23, boltzmannWeight]
      have hupd : singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U =
          Function.update U e₀ (sunExp B hBH hBtr t * U e₀) := by
        funext e; unfold singleLinkMultiplier
        by_cases h : e = e₀
        · subst h; simp
        · simp [h]
      have hQeq : Q (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) = Q U := by
        rw [hupd]; exact linkGibbsUpdate_update_self e₀ β F U _
      rw [hQeq]
    rw [hfn]
    exact integral_mul_left_eq_self (μ := configHaar N L) Φ_I
      (singleLinkMultiplier e₀ (sunExp B hBH hBtr t))
  have hJ_const : ∀ t : ℝ,
      ∫ U : GaugeConfig N L, F1 t U * Real.exp (-S t U) ∂(configHaar N L) =
        ∫ U : GaugeConfig N L, F1 0 U * boltzmannWeight β U ∂(configHaar N L) := by
    intro t
    let Φ_J : GaugeConfig N L → ℝ := fun W => F1 0 W * boltzmannWeight β W
    have hfn : (fun U : GaugeConfig N L => F1 t U * Real.exp (-S t U)) =
        fun U => Φ_J (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
      funext U
      dsimp only [Φ_J, S, actCurve_p23, boltzmannWeight]
      rw [hasSingleLinkC2Deriv_F1_shift_p23 hC2 t U]
    rw [hfn]
    exact integral_mul_left_eq_self (μ := configHaar N L) Φ_J
      (singleLinkMultiplier e₀ (sunExp B hBH hBtr t))
  -- Differentiate `I(t)` once (`I1`), twice (`I2`), and `J(t)` once (`J1`)
  let I1 : ℝ → GaugeConfig N L → ℝ := fun t U => (F1 t U - g t U * S1 t U) * Real.exp (-S t U)
  let I2 : ℝ → GaugeConfig N L → ℝ := fun t U =>
    (F2 t U - 2 * F1 t U * S1 t U + g t U * ((S1 t U) ^ 2 - S2 t U)) * Real.exp (-S t U)
  let J1 : ℝ → GaugeConfig N L → ℝ := fun t U => (F2 t U - F1 t U * S1 t U) * Real.exp (-S t U)
  have hI1_deriv : ∀ U t, HasDerivAt (fun s => g s U * Real.exp (-S s U)) (I1 t U) t := by
    intro U t
    have hdg : HasDerivAt (fun s => g s U) (F1 t U) t := by
      simpa only [sub_zero] using (hC2.deriv_F U t).fun_sub (hasDerivAt_const t (Q U))
    have hde : HasDerivAt (fun s => Real.exp (-S s U)) (-S1 t U * Real.exp (-S t U)) t := by
      have h1 := ((hasDerivAt_actCurve_p23 hL β e₀ B hBH hBtr U t).neg).exp
      simpa [mul_comm] using h1
    convert hdg.mul hde using 1
    dsimp only [I1]; ring
  have hI2_deriv : ∀ U t, HasDerivAt (fun s => I1 s U) (I2 t U) t := by
    intro U t
    have hdg : HasDerivAt (fun s => g s U) (F1 t U) t := by
      simpa only [sub_zero] using (hC2.deriv_F U t).fun_sub (hasDerivAt_const t (Q U))
    have hd1 : HasDerivAt (fun s => F1 s U - g s U * S1 s U)
        (F2 t U - (F1 t U * S1 t U + g t U * S2 t U)) t :=
      (hC2.deriv_F1 U t).sub (hdg.mul (hasDerivAt_actCurve1_p23 β e₀ B U t))
    have hde : HasDerivAt (fun s => Real.exp (-S s U)) (-S1 t U * Real.exp (-S t U)) t := by
      have h1 := ((hasDerivAt_actCurve_p23 hL β e₀ B hBH hBtr U t).neg).exp
      simpa [mul_comm] using h1
    convert hd1.mul hde using 1
    dsimp only [I2]; ring
  have hJ1_deriv : ∀ U t, HasDerivAt (fun s => F1 s U * Real.exp (-S s U)) (J1 t U) t := by
    intro U t
    have hde : HasDerivAt (fun s => Real.exp (-S s U)) (-S1 t U * Real.exp (-S t U)) t := by
      have h1 := ((hasDerivAt_actCurve_p23 hL β e₀ B hBH hBtr U t).neg).exp
      simpa [mul_comm] using h1
    convert (hC2.deriv_F1 U t).mul hde using 1
    dsimp only [J1]; ring
  have hI1_bdd : ∃ C, ∀ t U, |I1 t U| ≤ C := by
    refine ⟨(C1' + Bg * B1) * B0, fun t U => ?_⟩
    dsimp only [I1]; rw [abs_mul]
    have h1 : |F1 t U - g t U * S1 t U| ≤ C1' + Bg * B1 :=
      (abs_sub _ _).trans (add_le_add ((hC1 t U).trans (le_max_left _ _))
        (by rw [abs_mul]; exact mul_le_mul (hG t U) (hS1 t U) (abs_nonneg _) hBg))
    exact mul_le_mul h1 (hE t U) (abs_nonneg _) (by positivity)
  have hI2_bdd : ∃ C, ∀ t U, |I2 t U| ≤ C := by
    refine ⟨(C2' + 2 * C1' * B1 + Bg * (B1 ^ 2 + B2)) * B0, fun t U => ?_⟩
    dsimp only [I2]; rw [abs_mul]
    have h1 : |F2 t U - 2 * F1 t U * S1 t U + g t U * ((S1 t U) ^ 2 - S2 t U)| ≤
        C2' + 2 * C1' * B1 + Bg * (B1 ^ 2 + B2) := by
      have ha := abs_add_le (F2 t U - 2 * F1 t U * S1 t U) (g t U * ((S1 t U) ^ 2 - S2 t U))
      have hb := abs_sub (F2 t U) (2 * F1 t U * S1 t U)
      have hc : |2 * F1 t U * S1 t U| ≤ 2 * C1' * B1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((hC1 t U).trans (le_max_left _ _)) (by norm_num))
          (hS1 t U) (abs_nonneg _) (by positivity)
      have hd : |g t U * ((S1 t U) ^ 2 - S2 t U)| ≤ Bg * (B1 ^ 2 + B2) := by
        rw [abs_mul]
        refine mul_le_mul (hG t U) ?_ (abs_nonneg _) hBg
        have hs := abs_sub ((S1 t U) ^ 2) (S2 t U)
        have hsq : |(S1 t U) ^ 2| ≤ B1 ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS1 t U) 2
        linarith [hS2 t U]
      have h2 : |F2 t U| ≤ C2' := (hC2b t U).trans (le_max_left C2 0); linarith
    exact mul_le_mul h1 (hE t U) (abs_nonneg _) (by positivity)
  have hJ1_bdd : ∃ C, ∀ t U, |J1 t U| ≤ C := by
    refine ⟨(C2' + C1' * B1) * B0, fun t U => ?_⟩
    dsimp only [J1]; rw [abs_mul]
    have h1 : |F2 t U - F1 t U * S1 t U| ≤ C2' + C1' * B1 :=
      (abs_sub _ _).trans (add_le_add ((hC2b t U).trans (le_max_left _ _))
        (by rw [abs_mul]; exact mul_le_mul ((hC1 t U).trans (le_max_left _ _)) (hS1 t U) (abs_nonneg _) hC1_nn))
    exact mul_le_mul h1 (hE t U) (abs_nonneg _) (by positivity)
  have hI1_zero : ∀ t : ℝ, ∫ U : GaugeConfig N L, I1 t U ∂(configHaar N L) = 0 := by
    intro t
    have h1 := hasDerivAt_integral_compact_p23 (fun s U => g s U * Real.exp (-S s U)) I1 t
      (fun s => (hg_cont s).mul (hexp_cont s))
      (((hC2.cont_F1 t).sub ((hg_cont t).mul (hs1_cont t))).mul (hexp_cont t))
      hI1_bdd hI1_deriv
    have h2 : HasDerivAt (fun s => ∫ U : GaugeConfig N L, g s U * Real.exp (-S s U) ∂(configHaar N L)) 0 t := by
      have hfn : (fun s => ∫ U : GaugeConfig N L, g s U * Real.exp (-S s U) ∂(configHaar N L)) =
          fun _ => ∫ U : GaugeConfig N L, (F U - Q U) * boltzmannWeight β U ∂(configHaar N L) :=
        funext hI_const
      rw [hfn]; exact hasDerivAt_const t _
    exact h1.unique h2
  have hI2_zero : ∫ U : GaugeConfig N L, I2 0 U ∂(configHaar N L) = 0 := by
    have h1 := hasDerivAt_integral_compact_p23 I1 I2 0
      (fun s => ((hC2.cont_F1 s).sub ((hg_cont s).mul (hs1_cont s))).mul (hexp_cont s))
      ((((hC2.cont_F2 0).sub ((continuous_const.mul (hC2.cont_F1 0)).mul (hs1_cont 0))).add
        ((hg_cont 0).mul (((hs1_cont 0).pow 2).sub hs2_cont0))).mul (hexp_cont 0))
      hI2_bdd hI2_deriv
    have h2 : HasDerivAt (fun s => ∫ U : GaugeConfig N L, I1 s U ∂(configHaar N L)) 0 0 := by
      have hfn : (fun s => ∫ U : GaugeConfig N L, I1 s U ∂(configHaar N L)) = fun _ => 0 :=
        funext hI1_zero
      rw [hfn]; exact hasDerivAt_const 0 (0 : ℝ)
    exact h1.unique h2
  have hJ1_zero : ∫ U : GaugeConfig N L, J1 0 U ∂(configHaar N L) = 0 := by
    have h1 := hasDerivAt_integral_compact_p23 (fun s U => F1 s U * Real.exp (-S s U)) J1 0
      (fun s => (hC2.cont_F1 s).mul (hexp_cont s))
      (((hC2.cont_F2 0).sub ((hC2.cont_F1 0).mul (hs1_cont 0))).mul (hexp_cont 0))
      hJ1_bdd hJ1_deriv
    have h2 : HasDerivAt (fun s => ∫ U : GaugeConfig N L, F1 s U * Real.exp (-S s U) ∂(configHaar N L)) 0 0 := by
      have hfn : (fun s => ∫ U : GaugeConfig N L, F1 s U * Real.exp (-S s U) ∂(configHaar N L)) =
          fun _ => ∫ U : GaugeConfig N L, F1 0 U * boltzmannWeight β U ∂(configHaar N L) :=
        funext hJ_const
      rw [hfn]; exact hasDerivAt_const 0 _
    exact h1.unique h2
  -- Combine `∫ I2 0 = 0` and `∫ J1 0 = 0`: `I2 0 - 2 * J1 0 = (-F2 0 + g 0 * (S1 0 ^ 2 - S2 0)) * exp(-S 0)`
  have hUt0 : ∀ U : GaugeConfig N L, singleLinkMultiplier e₀ (sunExp B hBH hBtr 0) * U = U := by
    intro U; rw [sunExp_zero_p23, singleLinkMultiplier_one_p23, one_mul]
  have hbw0 : ∀ U, Real.exp (-S 0 U) = boltzmannWeight β U := fun U => by
    unfold S actCurve_p23 boltzmannWeight; rw [hUt0 U]
  have hg0 : ∀ U, g 0 U = F U - Q U := fun U => by dsimp only [g]; rw [hUt0 U]
  have hs10 : ∀ U, S1 0 U = actionFirstVar β e₀ B U := fun U => by
    unfold S1 actCurve1_p23 actionFirstVar; simp_rw [TruthMines.Core.unitaryExpCurve_zero]
  have hs20 : ∀ U, S2 0 U = actionSecondVar β e₀ B U := fun U => by
    unfold S2 actCurve2_p23 actionSecondVar; simp_rw [TruthMines.Core.unitaryExpCurve_zero]
  have hcomb_int :
      ∫ U : GaugeConfig N L,
        ((F U - Q U) * ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U) - F2 0 U) *
          boltzmannWeight β U ∂(configHaar N L) = 0 := by
    have hpt : (fun U : GaugeConfig N L =>
        ((F U - Q U) * ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U) - F2 0 U) *
          boltzmannWeight β U) =
        fun U => I2 0 U - 2 * J1 0 U := by
      funext U; dsimp only [I2, J1]; rw [hbw0 U, hg0 U, hs10 U, hs20 U]; ring
    have hI2_int : Integrable (fun U : GaugeConfig N L => I2 0 U) (configHaar N L) :=
      (((((hC2.cont_F2 0).sub ((continuous_const.mul (hC2.cont_F1 0)).mul (hs1_cont 0))).add
        ((hg_cont 0).mul (((hs1_cont 0).pow 2).sub hs2_cont0))).mul (hexp_cont 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hJ1_int : Integrable (fun U : GaugeConfig N L => 2 * J1 0 U) (configHaar N L) :=
      (continuous_const.mul (((hC2.cont_F2 0).sub ((hC2.cont_F1 0).mul (hs1_cont 0))).mul (hexp_cont 0))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_sub hI2_int hJ1_int, integral_const_mul, hI2_zero, hJ1_zero]
    ring
  unfold wilsonExpectation
  congr 1
  have hsub_eq :
      ∫ U : GaugeConfig N L,
        ((F U - Q U) * ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U)) *
          boltzmannWeight β U ∂(configHaar N L) -
      ∫ U : GaugeConfig N L, F2 0 U * boltzmannWeight β U ∂(configHaar N L) = 0 := by
    have hL_int : Integrable (fun U : GaugeConfig N L =>
        (F U - Q U) * ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U) *
          boltzmannWeight β U) (configHaar N L) :=
      ((((hC2.cont_F.sub hQ_cont).mul (((continuous_actionFirstVar_p23 β e₀ B).pow 2).sub
        (continuous_actionSecondVar_p23 β e₀ B))).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hR_int : Integrable (fun U : GaugeConfig N L => F2 0 U * boltzmannWeight β U) (configHaar N L) :=
      (((hC2.cont_F2 0).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    rw [← integral_sub hL_int hR_int]
    have hpt : (fun U : GaugeConfig N L =>
        (F U - Q U) * ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U) * boltzmannWeight β U -
          F2 0 U * boltzmannWeight β U) =
        fun U =>
          ((F U - Q U) * ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U) - F2 0 U) *
            boltzmannWeight β U := by
      funext U; ring
    rw [hpt]; exact hcomb_int
  linarith

/-- Any continuous observable `G` independent of `U e₀` is orthogonal in `L²(μ_β)` to the
single-generator Dyson–Schwinger second-variation kernel `(actionFirstVar β e₀ B)² - actionSecondVar β e₀ B`. -/
theorem wilsonExpectation_indep_mul_sq_firstVar_sub_secondVar_eq_zero
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0)
    {G : GaugeConfig N L → ℝ} (hG : Continuous G)
    (hG_indep : ∀ (U : GaugeConfig N L) (V : SUN N), G (Function.update U e₀ V) = G U) :
    wilsonExpectation N L β (fun U =>
        G U * ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U)) = 0 := by
  let S : ℝ → GaugeConfig N L → ℝ := actCurve_p23 β e₀ B hBH hBtr
  let S1 : ℝ → GaugeConfig N L → ℝ := actCurve1_p23 β e₀ B
  let S2 : ℝ → GaugeConfig N L → ℝ := actCurve2_p23 β e₀ B
  have hexp_cont : ∀ t : ℝ, Continuous (fun U : GaugeConfig N L => Real.exp (-S t U)) :=
    fun t => (continuous_boltzmannWeight β).comp (continuous_const.mul continuous_id)
  have hs1_cont : ∀ t : ℝ, Continuous (S1 t) := by
    intro t; unfold S1 actCurve1_p23
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  have hs2_cont0 : Continuous (S2 0) := by
    unfold S2 actCurve2_p23
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    have hc : Continuous (fun U : GaugeConfig N L =>
        B ^ 2 * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B 0) :=
      continuous_const.matrix_mul
        ((continuous_rootedIncidentHolonomy e₀ p).matrix_mul continuous_const)
    unfold Matrix.trace Matrix.diag
    refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
    have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
      exact (continuous_apply a).comp (continuous_apply a)
    exact he.comp hc
  have hG_bdd : ∃ BG : ℝ, 0 ≤ BG ∧ ∀ U, |G U| ≤ BG := by
    obtain ⟨CG, hCG⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
    refine ⟨max CG 0, le_max_right _ _, fun U => ?_⟩
    have h := hCG U (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hexp_bdd : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ t U, |Real.exp (-S t U)| ≤ B0 := by
    refine ⟨Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))),
      le_of_lt (Real.exp_pos _), fun t U => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    let Ut := singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U
    calc
      -S t U ≤ |S t U| := neg_le_abs _
      _ = |β| * |∑ p : Plaquette4D L,
            (1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))| := by
            unfold S actCurve_p23 wilsonAction; exact abs_mul _ _
      _ ≤ |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
            calc
              |∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))|
                  ≤ ∑ p : Plaquette4D L, |1 - ((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
                refine Finset.sum_le_sum fun p _ => ?_
                by_cases hN0 : N = 0
                · subst hN0; norm_num
                · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
                  have habs : |((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ)| ≤ 1 := by
                    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
                    exact abs_re_trace_le_dim_of_mem_unitaryGroup
                      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy Ut p).2).1)
                  have htri := abs_sub (1 : ℝ) (((plaquetteHolonomy Ut p).1.trace.re) / (N : ℝ))
                  rw [abs_one] at htri; linarith
              _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hs1_bdd : ∃ B1 : ℝ, 0 ≤ B1 ∧ ∀ t U, |S1 t U| ≤ B1 := by
    let M : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖
    refine ⟨(|β| / (N : ℝ)) * (6 * M), by positivity, fun t U => ?_⟩
    unfold S1 actCurve1_p23
    rw [abs_mul, abs_div, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          ((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, M := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hW : TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t ∈
            Matrix.unitaryGroup (Fin N) ℂ :=
          Submonoid.mul_mem _
            ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1)
            (TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t)
        calc
          |((B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).im|
              ≤ ‖(B * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace‖ :=
            Complex.abs_im_le_norm _
          _ ≤ ∑ i : Fin N, ∑ j : Fin N,
                ‖B i j * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t j i‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            change ‖∑ j : Fin N, B i j * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t j i‖ ≤ _
            exact norm_sum_le _ _
          _ ≤ M := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW j i)
      _ = ((incidentPlaquettes e₀).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * M := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_incidentPlaquettes_le_six e₀)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hs2_bdd : ∃ B2 : ℝ, 0 ≤ B2 ∧ ∀ t U, |S2 t U| ≤ B2 := by
    let M2 : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖(B ^ 2) i j‖
    refine ⟨(|β| / (N : ℝ)) * (6 * M2), by positivity, fun t U => ?_⟩
    unfold S2 actCurve2_p23
    rw [abs_mul, abs_div, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ p ∈ incidentPlaquettes e₀,
          ((B ^ 2 * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re|
          ≤ ∑ p ∈ incidentPlaquettes e₀,
              |((B ^ 2 * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ incidentPlaquettes e₀, M2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hW : TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t ∈
            Matrix.unitaryGroup (Fin N) ℂ :=
          Submonoid.mul_mem _
            ((Matrix.mem_specialUnitaryGroup_iff.mp (rootedIncidentHolonomy U e₀ p).2).1)
            (TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t)
        calc
          |((B ^ 2 * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace).re|
              ≤ ‖(B ^ 2 * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t).trace‖ :=
            Complex.abs_re_le_norm _
          _ ≤ ∑ i : Fin N, ∑ j : Fin N,
                ‖(B ^ 2) i j * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t j i‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            change ‖∑ j : Fin N, (B ^ 2) i j * TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p).1 B t j i‖ ≤ _
            exact norm_sum_le _ _
          _ ≤ M2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              (entry_norm_le_one_of_mem_unitaryGroup hW j i)
      _ = ((incidentPlaquettes e₀).card : ℝ) * M2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * M2 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_incidentPlaquettes_le_six e₀)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨BG, hBG_nn, hBG⟩ := hG_bdd
  obtain ⟨B0, hB0_nn, hB0⟩ := hexp_bdd
  obtain ⟨B1, hB1_nn, hB1⟩ := hs1_bdd
  obtain ⟨B2, hB2_nn, hB2⟩ := hs2_bdd
  let I0 : ℝ → GaugeConfig N L → ℝ := fun t U => G U * Real.exp (-S t U)
  let I1 : ℝ → GaugeConfig N L → ℝ := fun t U => -(G U * S1 t U) * Real.exp (-S t U)
  let I2 : ℝ → GaugeConfig N L → ℝ := fun t U =>
    G U * ((S1 t U) ^ 2 - S2 t U) * Real.exp (-S t U)
  have hG_inv : ∀ (t : ℝ) (U : GaugeConfig N L),
      G (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) = G U := by
    intro t U
    have hupd : singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U =
        Function.update U e₀ (sunExp B hBH hBtr t * U e₀) := by
      funext e
      by_cases he : e = e₀
      · subst he; simp [singleLinkMultiplier]
      · simp [singleLinkMultiplier, he]
    rw [hupd, hG_indep]
  have hI0_const : ∀ t : ℝ,
      ∫ U : GaugeConfig N L, I0 t U ∂(configHaar N L) =
        ∫ U : GaugeConfig N L, G U * boltzmannWeight β U ∂(configHaar N L) := by
    intro t
    let Φ_I : GaugeConfig N L → ℝ := fun W => G W * boltzmannWeight β W
    have hfn : (fun U : GaugeConfig N L => I0 t U) =
        fun U => Φ_I (singleLinkMultiplier e₀ (sunExp B hBH hBtr t) * U) := by
      funext U
      dsimp only [Φ_I, I0, S, actCurve_p23, boltzmannWeight]
      rw [hG_inv t U]
    rw [hfn]
    exact integral_mul_left_eq_self (μ := configHaar N L) Φ_I
      (singleLinkMultiplier e₀ (sunExp B hBH hBtr t))
  have hd_I0 : ∀ t : ℝ,
      HasDerivAt (fun s => ∫ U : GaugeConfig N L, I0 s U ∂(configHaar N L))
        (∫ U : GaugeConfig N L, I1 t U ∂(configHaar N L)) t := by
    intro t
    refine hasDerivAt_integral_compact_p23 I0 I1 t
      (fun s => hG.mul (hexp_cont s))
      (((hG.mul (hs1_cont t)).neg).mul (hexp_cont t))
      ⟨BG * B1 * B0, fun s U => ?_⟩
      (fun U s => ?_)
    · dsimp only [I1]
      rw [abs_mul, abs_neg, abs_mul]
      exact mul_le_mul (mul_le_mul (hBG U) (hB1 s U) (abs_nonneg _) hBG_nn)
        (hB0 s U) (abs_nonneg _) (by positivity)
    · have hS := hasDerivAt_actCurve_p23 hL β e₀ B hBH hBtr U s
      have he : HasDerivAt (fun r => Real.exp (-S r U)) (-(S1 s U) * Real.exp (-S s U)) s := by
        simpa [mul_comm] using (hS.neg.exp)
      have hm := he.const_mul (G U)
      convert hm using 1
      dsimp only [I1]; ring
  have hI1_zero : ∀ t : ℝ, ∫ U : GaugeConfig N L, I1 t U ∂(configHaar N L) = 0 := by
    intro t
    have hc : HasDerivAt (fun s => ∫ U : GaugeConfig N L, I0 s U ∂(configHaar N L)) 0 t := by
      have hfn : (fun s => ∫ U : GaugeConfig N L, I0 s U ∂(configHaar N L)) =
          fun _ => ∫ U : GaugeConfig N L, G U * boltzmannWeight β U ∂(configHaar N L) :=
        funext hI0_const
      rw [hfn]; exact hasDerivAt_const t _
    exact (hd_I0 t).unique hc
  have hd_I1 : HasDerivAt (fun s => ∫ U : GaugeConfig N L, I1 s U ∂(configHaar N L))
      (∫ U : GaugeConfig N L, I2 0 U ∂(configHaar N L)) 0 := by
    refine hasDerivAt_integral_compact_p23 I1 I2 0
      (fun s => ((hG.mul (hs1_cont s)).neg).mul (hexp_cont s))
      ((hG.mul (((hs1_cont 0).pow 2).sub hs2_cont0)).mul (hexp_cont 0))
      ⟨BG * (B1 ^ 2 + B2) * B0, fun s U => ?_⟩
      (fun U s => ?_)
    · dsimp only [I2]
      rw [abs_mul, abs_mul]
      have hsub : |(S1 s U) ^ 2 - S2 s U| ≤ B1 ^ 2 + B2 := by
        have htri := abs_sub ((S1 s U) ^ 2) (S2 s U)
        have hsq : |(S1 s U) ^ 2| ≤ B1 ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB1 s U) 2
        linarith [hB2 s U]
      exact mul_le_mul (mul_le_mul (hBG U) hsub (abs_nonneg _) hBG_nn)
        (hB0 s U) (abs_nonneg _) (by positivity)
    · have hS := hasDerivAt_actCurve_p23 hL β e₀ B hBH hBtr U s
      have hS1 := hasDerivAt_actCurve1_p23 β e₀ B U s
      have he : HasDerivAt (fun r => Real.exp (-S r U)) (-(S1 s U) * Real.exp (-S s U)) s := by
        simpa [mul_comm] using (hS.neg.exp)
      have hf : HasDerivAt (fun r => -(G U * S1 r U)) (-(G U * S2 s U)) s :=
        (hS1.const_mul (G U)).neg
      have hprod := hf.mul he
      convert hprod using 1
      dsimp only [I2]; ring
  have hI2_zero : ∫ U : GaugeConfig N L, I2 0 U ∂(configHaar N L) = 0 := by
    have hc : HasDerivAt (fun s => ∫ U : GaugeConfig N L, I1 s U ∂(configHaar N L)) 0 0 := by
      have hfn : (fun s => ∫ U : GaugeConfig N L, I1 s U ∂(configHaar N L)) = fun _ => 0 :=
        funext hI1_zero
      rw [hfn]; exact hasDerivAt_const 0 _
    exact hd_I1.unique hc
  unfold wilsonExpectation
  have hpt : (fun U : GaugeConfig N L =>
      G U * ((actionFirstVar β e₀ B U) ^ 2 - actionSecondVar β e₀ B U) * boltzmannWeight β U) =
      fun U => I2 0 U := by
    funext U
    dsimp only [I2, S, S1, S2, actCurve_p23, actCurve1_p23, actCurve2_p23, boltzmannWeight,
      actionFirstVar, actionSecondVar]
    rw [sunExp_zero_p23, singleLinkMultiplier_one_p23, one_mul]
    simp [TruthMines.Core.unitaryExpCurve_zero]
  rw [hpt, hI2_zero, zero_div]

/-- Any continuous observable `G` independent of `U e₀` is orthogonal in `L²(μ_β)` to the
universal `𝔰𝔲(N)` Dyson–Schwinger Casimir kernel `dsCasimirKernel β e₀`. -/
theorem wilsonExpectation_indep_mul_dsCasimirKernel_eq_zero
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (e₀ : Link4D L)
    {G : GaugeConfig N L → ℝ} (hG : Continuous G)
    (hG_indep : ∀ (U : GaugeConfig N L) (V : SUN N), G (Function.update U e₀ V) = G U) :
    wilsonExpectation N L β (fun U => G U * dsCasimirKernel β e₀ U) = 0 := by
  have hE_sum : ∀ (s : Finset (Fin N × Fin N)) (F : (Fin N × Fin N) → GaugeConfig N L → ℝ),
      (∀ i ∈ s, Continuous (F i)) →
      wilsonExpectation N L β (fun U => ∑ i ∈ s, F i U) =
        ∑ i ∈ s, wilsonExpectation N L β (F i) := by
    intro s F hFc
    classical
    induction s using Finset.induction_on with
    | empty => simp [wilsonExpectation]
    | insert a s ha ih =>
      have hsum_eq : (fun U => ∑ i ∈ insert a s, F i U) =
          fun U => F a U + ∑ i ∈ s, F i U := by
        funext U; exact Finset.sum_insert ha
      rw [hsum_eq, wilsonExpectation_add β (hFc a (Finset.mem_insert_self a s))
        (continuous_finsetSum _ fun i hi => hFc i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi))]
  have hsum_eq : (fun U : GaugeConfig N L => G U * dsCasimirKernel β e₀ U) =
      fun U => ∑ α : Fin N × Fin N,
        G U * ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
          actionSecondVar β e₀ (suGenerator N α) U) := by
    funext U; unfold dsCasimirKernel; rw [Finset.mul_sum]
  rw [hsum_eq, hE_sum Finset.univ
    (fun α U => G U * ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
      actionSecondVar β e₀ (suGenerator N α) U))
    (fun α _ => hG.mul (((continuous_actionFirstVar_p23 β e₀ (suGenerator N α)).pow 2).sub
      (continuous_actionSecondVar_p23 β e₀ (suGenerator N α))))]
  refine Finset.sum_eq_zero fun α _ => ?_
  exact wilsonExpectation_indep_mul_sq_firstVar_sub_secondVar_eq_zero hL β e₀
    (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN α) hG hG_indep

/-- **Universal General `C²` `Ω(β⁻²)` Conditional-Gibbs Coercivity Theorem (`e^{-12 β}`-Free,
`N`-Uniform, 4D-Volume-Uniform)**:
For EVERY `N ≥ 2`, `β > 0`, 4D torus `L` (`∀ μ, 2 ≤ L μ`), link `e₀ : Link4D L`, and ANY
observable `F : GaugeConfig N L → ℝ` admitting `C²` directional derivatives `F1 α, F2 α` along
every `𝔰𝔲(N)` generator `suGenerator N α`:
`⟨∑_α F2 α 0⟩_{N, L, β}² / (288 (N² - 1) β²) ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_{N, L, β}`. -/
theorem linkGibbsUpdate_fluct_general_C2_ge_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (e₀ : Link4D L)
    {F : GaugeConfig N L → ℝ}
    {F1 F2 : (Fin N × Fin N) → ℝ → GaugeConfig N L → ℝ}
    (hC2 : ∀ α : Fin N × Fin N,
      HasSingleLinkC2Deriv e₀ (suGenerator N α)
        (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero (by omega) α)
        F (F1 α) (F2 α)) :
    (wilsonExpectation N L β (fun U => ∑ α : Fin N × Fin N, F2 α 0 U)) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) ≤
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  have hF_cont : Continuous F := (hC2 (⟨0, by omega⟩, ⟨0, by omega⟩)).cont_F
  have hQ_cont : Continuous (linkGibbsUpdate e₀ β F) := continuous_linkGibbsUpdate e₀ β hF_cont
  have hcs := linkGibbsUpdate_fluct_ge_dsCasimirKernel_inner_sq_div hN hL hβ e₀ hF_cont
  have hinner :
      wilsonExpectation N L β
          (fun U => (F U - linkGibbsUpdate e₀ β F U) * dsCasimirKernel β e₀ U) =
        wilsonExpectation N L β (fun U => ∑ α : Fin N × Fin N, F2 α 0 U) := by
    have hLHS :
        wilsonExpectation N L β
            (fun U => (F U - linkGibbsUpdate e₀ β F U) * dsCasimirKernel β e₀ U) =
          ∑ α : Fin N × Fin N,
            wilsonExpectation N L β (fun U =>
              (F U - linkGibbsUpdate e₀ β F U) *
                ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
                  actionSecondVar β e₀ (suGenerator N α) U)) := by
      unfold wilsonExpectation dsCasimirKernel
      rw [← Finset.sum_div]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact integral_finsetSum
        (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) =>
          (F U - linkGibbsUpdate e₀ β F U) *
            ((actionFirstVar β e₀ (suGenerator N α) U) ^ 2 -
              actionSecondVar β e₀ (suGenerator N α) U) * boltzmannWeight β U)
        Finset.univ fun α _ =>
        (((hF_cont.sub hQ_cont).mul
          (((continuous_actionFirstVar_p23 β e₀ (suGenerator N α)).pow 2).sub
            (continuous_actionSecondVar_p23 β e₀ (suGenerator N α)))).mul
          (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hRHS :
        wilsonExpectation N L β (fun U => ∑ α : Fin N × Fin N, F2 α 0 U) =
          ∑ α : Fin N × Fin N, wilsonExpectation N L β (F2 α 0) := by
      unfold wilsonExpectation
      rw [← Finset.sum_div]
      congr 1
      simp_rw [Finset.sum_mul]
      exact integral_finsetSum
        (f := fun (α : Fin N × Fin N) (U : GaugeConfig N L) => F2 α 0 U * boltzmannWeight β U)
        Finset.univ fun α _ =>
        (((hC2 α).cont_F2 0).mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hLHS, hRHS]
    exact Finset.sum_congr rfl fun α _ =>
      (dysonSchwinger_general_C2_secondVar hL β e₀
        (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN1 α) (hC2 α)).symm
  rwa [hinner] at hcs

/-! ## Section 2: Commutation of `linkGibbsUpdate` with Plaquette-Disjoint Casimir Eigenfunctions -/

/-- `F` is a `C²` Casimir eigenfunction along link `e₀` with eigenvalue `c ∈ ℝ`:
`∑_{α : Fin N × Fin N} F2 α 0 U = c * F U` for every `U`. -/
def HasSingleLinkCasimirEigen {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (c : ℝ) (F : GaugeConfig N L → ℝ) : Prop :=
  ∃ F1 F2 : (Fin N × Fin N) → ℝ → GaugeConfig N L → ℝ,
    (∀ α : Fin N × Fin N,
      HasSingleLinkC2Deriv e₀ (suGenerator N α)
        (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN α)
        F (F1 α) (F2 α)) ∧
    (∀ U : GaugeConfig N L, (∑ α : Fin N × Fin N, F2 α 0 U) = c * F U)

private theorem continuous_update_self_p23 {N : ℕ} {L : Fin 4 → ℕ}
    (e₁ : Link4D L) (U : GaugeConfig N L) :
    Continuous (fun W : SUN N => Function.update U e₁ W) := by
  refine continuous_pi fun e => ?_
  by_cases h : e = e₁
  · subst h; simp only [Function.update_self]; exact continuous_id
  · simpa only [Function.update_of_ne h] using continuous_const

private theorem continuous_linkLocalKernel_self_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₁ : Link4D L) (β : ℝ) (U : GaugeConfig N L) :
    Continuous (fun W : SUN N => linkLocalKernel e₁ β U W) := by
  unfold linkLocalKernel linkLocalAction
  refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)))
  exact continuous_const.sub
    ((Complex.continuous_re.comp
      (((continuous_plaquetteHolonomy p).comp (continuous_update_self_p23 e₁ U)).subtype_val.matrix_trace)).div_const _)

private theorem linkLocalKernel_pos_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₁ : Link4D L) (β : ℝ) (U : GaugeConfig N L) (W : SUN N) :
    0 < linkLocalKernel e₁ β U W :=
  Real.exp_pos _

private theorem linkLocalKernel_singleLinkMultiplier_of_disjoint_p23
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₁ e₀ : Link4D L} (hne : e₁ ≠ e₀) (hdisj : sharedIncidentPlaquettes e₁ e₀ = ∅)
    (β : ℝ) (V : SUN N) (U : GaugeConfig N L) (W : SUN N) :
    linkLocalKernel e₁ β (singleLinkMultiplier e₀ V * U) W = linkLocalKernel e₁ β U W := by
  have hcomm : Function.update (singleLinkMultiplier e₀ V * U) e₁ W =
      singleLinkMultiplier e₀ V * Function.update U e₁ W := by
    funext e; unfold singleLinkMultiplier
    by_cases h1 : e = e₁
    · subst h1; simp [hne]
    · by_cases h0 : e = e₀
      · subst h0; simp [h1]
      · simp [h1, h0]
  unfold linkLocalKernel linkLocalAction
  apply congrArg Real.exp
  apply congrArg Neg.neg
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hnot : e₀ ∉ boundaryFinset p := by
    intro hmem
    have hsh : p ∈ sharedIncidentPlaquettes e₁ e₀ := Finset.mem_filter.mpr ⟨hp, hmem⟩
    rw [hdisj] at hsh
    exact Finset.notMem_empty p hsh
  have hne_bd : ∀ j : Fin 4, plaquetteBoundaryLinks p j ≠ e₀ := fun j heq =>
    hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
  have hhol : plaquetteHolonomy (singleLinkMultiplier e₀ V * Function.update U e₁ W) p =
      plaquetteHolonomy (Function.update U e₁ W) p := by
    have h0 : (p.1.1, p.1.2.1) ≠ e₀ := hne_bd 0
    have h1 : (shiftSite p.1.1 p.1.2.1, p.1.2.2) ≠ e₀ := hne_bd 1
    have h2 : (shiftSite p.1.1 p.1.2.2, p.1.2.1) ≠ e₀ := hne_bd 2
    have h3 : (p.1.1, p.1.2.2) ≠ e₀ := hne_bd 3
    unfold plaquetteHolonomy
    simp only [Pi.mul_apply, singleLinkMultiplier, h0, h1, h2, h3, ↓reduceIte, one_mul]
  rw [hcomm, hhol]

private theorem linkLocalDenom_singleLinkMultiplier_of_disjoint_p23
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₁ e₀ : Link4D L} (hne : e₁ ≠ e₀) (hdisj : sharedIncidentPlaquettes e₁ e₀ = ∅)
    (β : ℝ) (V : SUN N) (U : GaugeConfig N L) :
    linkLocalDenom e₁ β (singleLinkMultiplier e₀ V * U) = linkLocalDenom e₁ β U := by
  unfold linkLocalDenom
  exact integral_congr_ae (Filter.Eventually.of_forall fun W =>
    linkLocalKernel_singleLinkMultiplier_of_disjoint_p23 hne hdisj β V U W)

private theorem abs_linkGibbsUpdate_le_p23 {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₁ : Link4D L) (β : ℝ) {G : GaugeConfig N L → ℝ} (hG : Continuous G)
    {C : ℝ} (hC : ∀ U : GaugeConfig N L, |G U| ≤ C) (U : GaugeConfig N L) :
    |linkGibbsUpdate e₁ β G U| ≤ max C 0 := by
  unfold linkGibbsUpdate
  have hden_pos : 0 < linkLocalDenom e₁ β U := linkLocalDenom_pos e₁ β U
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc
    |∫ W : SUN N, G (Function.update U e₁ W) * linkLocalKernel e₁ β U W ∂(sunHaar N)|
        ≤ ∫ W : SUN N, |G (Function.update U e₁ W) * linkLocalKernel e₁ β U W| ∂(sunHaar N) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ W : SUN N, max C 0 * linkLocalKernel e₁ β U W ∂(sunHaar N) := by
      refine integral_mono
        ((((hG.comp (continuous_update_self_p23 e₁ U)).mul
          (continuous_linkLocalKernel_self_p23 e₁ β U)).abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (continuous_linkLocalKernel_self_p23 e₁ β U)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) fun W => ?_
      rw [abs_mul, abs_of_pos (linkLocalKernel_pos_p23 e₁ β U W)]
      exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _))
        (le_of_lt (linkLocalKernel_pos_p23 e₁ β U W))
    _ = max C 0 * linkLocalDenom e₁ β U := by
      rw [integral_const_mul]; rfl

private theorem hasDerivAt_linkGibbsUpdate_singleLinkMultiplier_p23
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₁ e₀ : Link4D L} (hne : e₁ ≠ e₀) (hdisj : sharedIncidentPlaquettes e₁ e₀ = ∅)
    (β : ℝ) {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0)
    {G : GaugeConfig N L → ℝ} {G' : ℝ → GaugeConfig N L → ℝ}
    (hG : Continuous G) (hG' : ∀ t : ℝ, Continuous (G' t))
    (hG'_bdd : ∃ C : ℝ, ∀ (t : ℝ) (U : GaugeConfig N L), |G' t U| ≤ C)
    (hderiv : ∀ (U : GaugeConfig N L) (t : ℝ),
      HasDerivAt (fun s => G (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * U)) (G' t U) t)
    (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt
      (fun s => linkGibbsUpdate e₁ β G (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * U))
      (linkGibbsUpdate e₁ β (G' t) U) t := by
  have hrewrite : (fun s => linkGibbsUpdate e₁ β G (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * U)) =
      fun s =>
        (∫ W : SUN N,
          G (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * Function.update U e₁ W) *
            linkLocalKernel e₁ β U W ∂(sunHaar N)) / linkLocalDenom e₁ β U := by
    funext s
    unfold linkGibbsUpdate
    rw [linkLocalDenom_singleLinkMultiplier_of_disjoint_p23 hne hdisj β _ U]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only
    rw [linkLocalKernel_singleLinkMultiplier_of_disjoint_p23 hne hdisj β _ U W]
    have hcomm : Function.update (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * U) e₁ W =
        singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * Function.update U e₁ W := by
      funext e; unfold singleLinkMultiplier
      by_cases h1 : e = e₁
      · subst h1; simp [hne]
      · by_cases h0 : e = e₀
        · subst h0; simp [h1]
        · simp [h1, h0]
    rw [hcomm]
  rw [hrewrite]
  unfold linkGibbsUpdate
  rcases hG'_bdd with ⟨C, hC⟩
  have hker_cont : Continuous (fun W : SUN N => linkLocalKernel e₁ β U W) :=
    continuous_linkLocalKernel_self_p23 e₁ β U
  obtain ⟨Mker, hMker⟩ := isCompact_univ.exists_bound_of_continuousOn hker_cont.continuousOn
  have hnum_deriv : HasDerivAt
      (fun s => ∫ W : SUN N,
        G (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * Function.update U e₁ W) *
          linkLocalKernel e₁ β U W ∂(sunHaar N))
      (∫ W : SUN N, G' t (Function.update U e₁ W) * linkLocalKernel e₁ β U W ∂(sunHaar N)) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (s : ℝ) (W : SUN N) =>
        G (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * Function.update U e₁ W) *
          linkLocalKernel e₁ β U W)
      (F' := fun (s : ℝ) (W : SUN N) =>
        G' s (Function.update U e₁ W) * linkLocalKernel e₁ β U W)
      (s := Set.univ) (bound := fun _ => max C 0 * max Mker 0)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun s =>
        ((hG.comp (continuous_const.mul (continuous_update_self_p23 e₁ U))).mul
          hker_cont).aestronglyMeasurable)
      (((hG.comp (continuous_const.mul (continuous_update_self_p23 e₁ U))).mul
        hker_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((hG' t).comp (continuous_update_self_p23 e₁ U)).mul hker_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun W s _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have hkm : |linkLocalKernel e₁ β U W| ≤ max Mker 0 := by
          have h := hMker W (Set.mem_univ _); rw [Real.norm_eq_abs] at h
          exact h.trans (le_max_left _ _)
        exact mul_le_mul ((hC s _).trans (le_max_left _ _)) hkm (abs_nonneg _) (le_max_right _ _))
      (integrable_const _)
      (Filter.Eventually.of_forall fun W s _ =>
        (hderiv (Function.update U e₁ W) s).mul_const (linkLocalKernel e₁ β U W))).2
  exact hnum_deriv.div_const (linkLocalDenom e₁ β U)

private theorem hasDerivAt_linkGibbsUpdate_curve_p23
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₁ : Link4D L) (β : ℝ)
    {H H' : ℝ → GaugeConfig N L → ℝ}
    (hH : ∀ t : ℝ, Continuous (H t)) (hH' : ∀ t : ℝ, Continuous (H' t))
    (hH'_bdd : ∃ C : ℝ, ∀ (t : ℝ) (U : GaugeConfig N L), |H' t U| ≤ C)
    (hderiv : ∀ (U : GaugeConfig N L) (t : ℝ), HasDerivAt (fun s => H s U) (H' t U) t)
    (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun s => linkGibbsUpdate e₁ β (H s) U) (linkGibbsUpdate e₁ β (H' t) U) t := by
  unfold linkGibbsUpdate
  rcases hH'_bdd with ⟨C, hC⟩
  have hker_cont : Continuous (fun W : SUN N => linkLocalKernel e₁ β U W) :=
    continuous_linkLocalKernel_self_p23 e₁ β U
  obtain ⟨Mker, hMker⟩ := isCompact_univ.exists_bound_of_continuousOn hker_cont.continuousOn
  have hnum_deriv : HasDerivAt
      (fun s => ∫ W : SUN N, H s (Function.update U e₁ W) * linkLocalKernel e₁ β U W ∂(sunHaar N))
      (∫ W : SUN N, H' t (Function.update U e₁ W) * linkLocalKernel e₁ β U W ∂(sunHaar N)) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (s : ℝ) (W : SUN N) => H s (Function.update U e₁ W) * linkLocalKernel e₁ β U W)
      (F' := fun (s : ℝ) (W : SUN N) => H' s (Function.update U e₁ W) * linkLocalKernel e₁ β U W)
      (s := Set.univ) (bound := fun _ => max C 0 * max Mker 0)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun s =>
        (((hH s).comp (continuous_update_self_p23 e₁ U)).mul hker_cont).aestronglyMeasurable)
      ((((hH t).comp (continuous_update_self_p23 e₁ U)).mul hker_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((hH' t).comp (continuous_update_self_p23 e₁ U)).mul hker_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun W s _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have hkm : |linkLocalKernel e₁ β U W| ≤ max Mker 0 := by
          have h := hMker W (Set.mem_univ _); rw [Real.norm_eq_abs] at h
          exact h.trans (le_max_left _ _)
        exact mul_le_mul ((hC s _).trans (le_max_left _ _)) hkm (abs_nonneg _) (le_max_right _ _))
      (integrable_const _)
      (Filter.Eventually.of_forall fun W s _ =>
        (hderiv (Function.update U e₁ W) s).mul_const (linkLocalKernel e₁ β U W))).2
  exact hnum_deriv.div_const (linkLocalDenom e₁ β U)

/-- **Preservation of `C²` Casimir Eigenfunctions under Plaquette-Disjoint `linkGibbsUpdate`**:
If `e₁ ≠ e₀` and `sharedIncidentPlaquettes e₁ e₀ = ∅`, then `linkGibbsUpdate e₁ β` commutes
with the `𝔰𝔲(N)` Casimir Laplacian at `e₀`, preserving `HasSingleLinkCasimirEigen hN e₀ c`. -/
theorem hasSingleLinkCasimirEigen_linkGibbsUpdate
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₁ e₀ : Link4D L} (hne : e₁ ≠ e₀) (hdisj : sharedIncidentPlaquettes e₁ e₀ = ∅)
    (β c : ℝ) {F : GaugeConfig N L → ℝ}
    (heig : HasSingleLinkCasimirEigen hN e₀ c F) :
    HasSingleLinkCasimirEigen hN e₀ c (linkGibbsUpdate e₁ β F) := by
  rcases heig with ⟨F1, F2, hC2, hsum⟩
  refine ⟨fun α t => linkGibbsUpdate e₁ β (F1 α t),
    fun α t => linkGibbsUpdate e₁ β (F2 α t), ?_, ?_⟩
  · intro α
    rcases (hC2 α).bdd_F1 with ⟨C1, hC1⟩
    rcases (hC2 α).bdd_F2 with ⟨C2, hC2b⟩
    exact
      { cont_F := continuous_linkGibbsUpdate e₁ β (hC2 α).cont_F
        cont_F1 := fun t => continuous_linkGibbsUpdate e₁ β ((hC2 α).cont_F1 t)
        cont_F2 := fun t => continuous_linkGibbsUpdate e₁ β ((hC2 α).cont_F2 t)
        bdd_F1 := ⟨max C1 0, fun t U =>
          abs_linkGibbsUpdate_le_p23 e₁ β ((hC2 α).cont_F1 t) (hC1 t) U⟩
        bdd_F2 := ⟨max C2 0, fun t U =>
          abs_linkGibbsUpdate_le_p23 e₁ β ((hC2 α).cont_F2 t) (hC2b t) U⟩
        deriv_F := fun U t =>
          hasDerivAt_linkGibbsUpdate_singleLinkMultiplier_p23 hne hdisj β
            (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN α)
            (hC2 α).cont_F (hC2 α).cont_F1 (hC2 α).bdd_F1 (hC2 α).deriv_F U t
        deriv_F1 := fun U t =>
          hasDerivAt_linkGibbsUpdate_curve_p23 e₁ β
            (hC2 α).cont_F1 (hC2 α).cont_F2 (hC2 α).bdd_F2 (hC2 α).deriv_F1 U t }
  · intro U
    unfold linkGibbsUpdate
    rw [← Finset.sum_div, ← mul_div_assoc]
    congr 1
    rw [← integral_finsetSum
      (f := fun (α : Fin N × Fin N) (W : SUN N) =>
        F2 α 0 (Function.update U e₁ W) * linkLocalKernel e₁ β U W)
      Finset.univ fun α _ =>
      ((((hC2 α).cont_F2 0).comp (continuous_update_self_p23 e₁ U)).mul
        (continuous_linkLocalKernel_self_p23 e₁ β U)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only
    rw [← Finset.sum_mul, hsum (Function.update U e₁ W)]
    ring

/-- **Multi-Link `pastLinkGibbsFluctSum` Linear Scaling for Simultaneous Casimir Eigenfunctions**:
If `es : List (Link4D L)` is pairwise plaquette-disjoint (`e₁ ≠ e₂ ∧ sharedIncidentPlaquettes e₁ e₂ = ∅`)
and `F` is a `C²` Casimir eigenfunction with eigenvalue `c` along EVERY link `e ∈ es`, then for
every `N ≥ 2`, `β > 0`, and `∀ μ, 2 ≤ L μ`:
`(es.length : ℝ) * (c ^ 2 * (wilsonExpectation N L β F) ^ 2 / (288 * (N² - 1) * β²))
  ≤ pastLinkGibbsFluctSum N L es β F`. -/
theorem pastLinkGibbsFluctSum_ge_length_mul_of_casimirEigen
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (c : ℝ)
    (es : List (Link4D L))
    (hpair : es.Pairwise (fun e₁ e₂ => e₁ ≠ e₂ ∧ sharedIncidentPlaquettes e₁ e₂ = ∅))
    {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (heig : ∀ e ∈ es, HasSingleLinkCasimirEigen (by omega) e c F) :
    (es.length : ℝ) *
        (c ^ 2 * (wilsonExpectation N L β F) ^ 2 / (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) ≤
      pastLinkGibbsFluctSum N L es β F := by
  have hN1 : 1 ≤ N := by omega
  induction es generalizing F with
  | nil =>
      simp [pastLinkGibbsFluctSum]
  | cons e rest ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hhead_disj, hrest_pair⟩
      have he_eig : HasSingleLinkCasimirEigen hN1 e c F := heig e List.mem_cons_self
      rcases he_eig with ⟨F1, F2, hC2, hsum⟩
      have hstep := linkGibbsUpdate_fluct_general_C2_ge_inv_beta_sq hN hL hβ e hC2
      have hsum_fn : (fun U : GaugeConfig N L => ∑ α : Fin N × Fin N, F2 α 0 U) =
          fun U => c * F U := funext hsum
      rw [hsum_fn, wilsonExpectation_const_mul, mul_pow] at hstep
      have hrest_eig : ∀ e' ∈ rest,
          HasSingleLinkCasimirEigen hN1 e' c (linkGibbsUpdate e β F) := fun e' he' =>
        hasSingleLinkCasimirEigen_linkGibbsUpdate hN1
          (hhead_disj e' he').1 (hhead_disj e' he').2 β c
          (heig e' (List.mem_cons_of_mem e he'))
      have hih := ih hrest_pair (continuous_linkGibbsUpdate e β hF) hrest_eig
      have hexp_eq : wilsonExpectation N L β (linkGibbsUpdate e β F) = wilsonExpectation N L β F := by
        have h := wilsonExpectation_linkGibbsUpdate_mul e β hF (G := fun _ => (1 : ℝ)) continuous_const (fun _ _ => rfl)
        simpa only [mul_one] using h
      rw [hexp_eq] at hih
      dsimp only [pastLinkGibbsFluctSum]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith


/-! ## Section 3: Rooted-Loop Casimir Eigenvalue Template & Nonlinear Plaquette Products -/

private theorem hasSingleLinkC2Deriv_rootedLoopRe_p23
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {F W G₀ : GaugeConfig N L → ℝ} {H : GaugeConfig N L → SUN N}
    (hF : Continuous F) (hW : Continuous W) (hH : Continuous H)
    (hW_indep : ∀ (U : GaugeConfig N L) (V : SUN N), W (singleLinkMultiplier e₀ V * U) = W U)
    (hF_repr : ∀ (U : GaugeConfig N L) (V : SUN N),
      F (singleLinkMultiplier e₀ V * U) = W U * ((((H U).1 * V.1).trace.re) / (N : ℝ)) + G₀ U) :
    let F1 : (Fin N × Fin N) → ℝ → GaugeConfig N L → ℝ := fun α t U =>
      W U * (-(((suGenerator N α) * TruthMines.Core.unitaryExpCurve (H U).1 (suGenerator N α) t).trace.im) /
        (N : ℝ))
    let F2 : (Fin N × Fin N) → ℝ → GaugeConfig N L → ℝ := fun α t U =>
      W U * (-((((suGenerator N α) ^ 2) * TruthMines.Core.unitaryExpCurve (H U).1 (suGenerator N α) t).trace.re) /
        (N : ℝ))
    (∀ α : Fin N × Fin N,
      HasSingleLinkC2Deriv e₀ (suGenerator N α)
        (suGenerator_isHermitian N α) (suGenerator_trace_eq_zero hN α)
        F (F1 α) (F2 α)) ∧
    (∀ U : GaugeConfig N L,
      (∑ α : Fin N × Fin N, F2 α 0 U) =
        -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * (W U * (((H U).1.trace.re) / (N : ℝ)))) := by
  intro F1 F2
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have _ := hW_indep
  obtain ⟨MW, hMW⟩ := isCompact_univ.exists_bound_of_continuousOn hW.continuousOn
  let MW' : ℝ := max MW 0
  have hMW_le : ∀ U : GaugeConfig N L, |W U| ≤ MW' := fun U => by
    have h := hMW U (Set.mem_univ _); rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hMW_nn : 0 ≤ MW' := le_max_right _ _
  refine ⟨fun α => ?_, fun U => ?_⟩
  · set B : Matrix (Fin N) (Fin N) ℂ := suGenerator N α
    have hBH : B.IsHermitian := suGenerator_isHermitian N α
    have hBtr : B.trace = 0 := suGenerator_trace_eq_zero hN α
    have hF1_cont : ∀ t : ℝ, Continuous (F1 α t) := by
      intro t; dsimp only [F1]
      refine hW.mul ((Continuous.neg ?_).div_const _)
      have hc : Continuous (fun U : GaugeConfig N L =>
          B * TruthMines.Core.unitaryExpCurve (H U).1 B t) :=
        continuous_const.matrix_mul (hH.subtype_val.matrix_mul continuous_const)
      unfold Matrix.trace Matrix.diag
      refine Complex.continuous_im.comp (continuous_finsetSum _ fun a _ => ?_)
      have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
        exact (continuous_apply a).comp (continuous_apply a)
      exact he.comp hc
    have hF2_cont : ∀ t : ℝ, Continuous (F2 α t) := by
      intro t; dsimp only [F2]
      refine hW.mul ((Continuous.neg ?_).div_const _)
      have hc : Continuous (fun U : GaugeConfig N L =>
          B ^ 2 * TruthMines.Core.unitaryExpCurve (H U).1 B t) :=
        continuous_const.matrix_mul (hH.subtype_val.matrix_mul continuous_const)
      unfold Matrix.trace Matrix.diag
      refine Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => ?_)
      have he : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a a) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M a a)
        exact (continuous_apply a).comp (continuous_apply a)
      exact he.comp hc
    have hF1_bdd : ∃ C1 : ℝ, ∀ t U, |F1 α t U| ≤ C1 := by
      let MB : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖B i j‖
      refine ⟨MW' * (MB / (N : ℝ)), fun t U => ?_⟩
      dsimp only [F1]
      rw [abs_mul, abs_div, abs_neg, Nat.abs_cast]
      refine mul_le_mul (hMW_le U) (div_le_div_of_nonneg_right ?_ (le_of_lt hNr_pos))
        (div_nonneg (abs_nonneg _) (le_of_lt hNr_pos)) hMW_nn
      have hU : TruthMines.Core.unitaryExpCurve (H U).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Submonoid.mul_mem _ ((Matrix.mem_specialUnitaryGroup_iff.mp (H U).2).1)
          (TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t)
      calc
        |((B * TruthMines.Core.unitaryExpCurve (H U).1 B t).trace).im|
            ≤ ‖(B * TruthMines.Core.unitaryExpCurve (H U).1 B t).trace‖ :=
          Complex.abs_im_le_norm _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N,
              ‖B i j * TruthMines.Core.unitaryExpCurve (H U).1 B t j i‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          change ‖∑ j : Fin N, B i j * TruthMines.Core.unitaryExpCurve (H U).1 B t j i‖ ≤ _
          exact norm_sum_le _ _
        _ ≤ MB := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (entry_norm_le_one_of_mem_unitaryGroup hU j i)
    have hF2_bdd : ∃ C2 : ℝ, ∀ t U, |F2 α t U| ≤ C2 := by
      let MB2 : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖(B ^ 2) i j‖
      refine ⟨MW' * (MB2 / (N : ℝ)), fun t U => ?_⟩
      dsimp only [F2]
      rw [abs_mul, abs_div, abs_neg, Nat.abs_cast]
      refine mul_le_mul (hMW_le U) (div_le_div_of_nonneg_right ?_ (le_of_lt hNr_pos))
        (div_nonneg (abs_nonneg _) (le_of_lt hNr_pos)) hMW_nn
      have hU : TruthMines.Core.unitaryExpCurve (H U).1 B t ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Submonoid.mul_mem _ ((Matrix.mem_specialUnitaryGroup_iff.mp (H U).2).1)
          (TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t)
      calc
        |(((B ^ 2) * TruthMines.Core.unitaryExpCurve (H U).1 B t).trace).re|
            ≤ ‖((B ^ 2) * TruthMines.Core.unitaryExpCurve (H U).1 B t).trace‖ :=
          Complex.abs_re_le_norm _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N,
              ‖(B ^ 2) i j * TruthMines.Core.unitaryExpCurve (H U).1 B t j i‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          change ‖∑ j : Fin N, (B ^ 2) i j * TruthMines.Core.unitaryExpCurve (H U).1 B t j i‖ ≤ _
          exact norm_sum_le _ _
        _ ≤ MB2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (entry_norm_le_one_of_mem_unitaryGroup hU j i)
    refine
      { cont_F := hF
        cont_F1 := hF1_cont
        cont_F2 := hF2_cont
        bdd_F1 := hF1_bdd
        bdd_F2 := hF2_bdd
        deriv_F := fun U t => ?_
        deriv_F1 := fun U t => ?_ }
    · have hfn : (fun s => F (singleLinkMultiplier e₀ (sunExp B hBH hBtr s) * U)) =
          fun s => W U * (((TruthMines.Core.unitaryExpCurve (H U).1 B s).trace.re) / (N : ℝ)) + G₀ U := by
        funext s; exact hF_repr U (sunExp B hBH hBtr s)
      rw [hfn]
      have hd := (((hasDerivAt_re_trace_unitaryExpCurve_p23 (H U).1 B t).div_const (N : ℝ)).const_mul
        (W U)).add_const (G₀ U)
      exact hd
    · dsimp only [F1, F2]
      have hd := (((hasDerivAt_im_trace_B_mul_unitaryExpCurve_p23 (H U).1 B t).neg).div_const (N : ℝ)).const_mul
        (W U)
      exact hd
  · dsimp only [F2]
    rw [← Finset.mul_sum]
    have hsum :
        (∑ α : Fin N × Fin N,
          -(((suGenerator N α ^ 2 * TruthMines.Core.unitaryExpCurve (H U).1 (suGenerator N α) 0).trace.re) /
            (N : ℝ))) =
          -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * (((H U).1.trace.re) / (N : ℝ)) := by
      simp_rw [TruthMines.Core.unitaryExpCurve_zero, Finset.sum_neg_distrib, ← Finset.sum_div]
      have hre : (∑ α : Fin N × Fin N, ((suGenerator N α ^ 2 * (H U).1).trace).re) =
          ((∑ α : Fin N × Fin N, suGenerator N α ^ 2 * (H U).1).trace).re := by
        rw [← Complex.re_sum, ← Matrix.trace_sum]
      rw [hre, ← Finset.sum_mul, sum_suGenerator_sq hN, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hNr]; ring
    simp_rw [neg_div]
    rw [hsum]; ring

/-- **Nonlinear / Bilinear Plaquette-Times-Arbitrary-Independent-Observable `Ω(β⁻²)` Coercivity**:
For EVERY `N ≥ 2`, `β > 0`, `∀ μ, 2 ≤ L μ`, plaquette `p₁`, boundary link `e₀ ∈ boundaryFinset p₁`,
scalar `c₁`, and ANY continuous observables `G₀, G₁ : GaugeConfig N L → ℝ` independent of `U e₀`
(e.g., another separated plaquette `P_{p₂}`, a product of separated plaquettes, or an arbitrary
nonlinear function of all other links on the lattice), let
`F(U) = (c₁ + G₁ U) * ((1 / N) Re Tr(U_{p₁})) + G₀ U`.
Then with **zero `e^{-12 β}` factor**:
`((N² - 1) / (288 N² β²)) * ⟨(c₁ + G₁) * P_{p₁}⟩_β² ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β`. -/
theorem nonlinear_plaquette_mul_indep_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β)
    (p₁ : Plaquette4D L) {e₀ : Link4D L} (he₀ : e₀ ∈ boundaryFinset p₁)
    (c₁ : ℝ) {G₀ G₁ : GaugeConfig N L → ℝ}
    (hG₀ : Continuous G₀) (hG₁ : Continuous G₁)
    (hG₀_indep : ∀ (U : GaugeConfig N L) (V : SUN N), G₀ (Function.update U e₀ V) = G₀ U)
    (hG₁_indep : ∀ (U : GaugeConfig N L) (V : SUN N), G₁ (Function.update U e₀ V) = G₁ U) :
    let P₁ : GaugeConfig N L → ℝ := fun U => ((plaquetteHolonomy U p₁).1.trace.re) / (N : ℝ)
    let F : GaugeConfig N L → ℝ := fun U => (c₁ + G₁ U) * P₁ U + G₀ U
    (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) *
        (wilsonExpectation N L β (fun U => (c₁ + G₁ U) * P₁ U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => (F U - linkGibbsUpdate e₀ β F U) ^ 2) := by
  intro P₁ F
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hP₁_cont : Continuous P₁ :=
    (Complex.continuous_re.comp ((continuous_plaquetteHolonomy p₁).subtype_val.matrix_trace)).div_const _
  have hF_cont : Continuous F := ((continuous_const.add hG₁).mul hP₁_cont).add hG₀
  have hupd_eq : ∀ (U : GaugeConfig N L) (V : SUN N),
      singleLinkMultiplier e₀ V * U = Function.update U e₀ (V * U e₀) := by
    intro U V; funext e; unfold singleLinkMultiplier
    by_cases h : e = e₀
    · subst h; simp
    · simp [h]
  have hW_indep : ∀ (U : GaugeConfig N L) (V : SUN N),
      (c₁ + G₁ (singleLinkMultiplier e₀ V * U)) = c₁ + G₁ U := fun U V => by
    rw [hupd_eq, hG₁_indep]
  have hF_repr : ∀ (U : GaugeConfig N L) (V : SUN N),
      F (singleLinkMultiplier e₀ V * U) =
        (c₁ + G₁ U) * ((((rootedIncidentHolonomy U e₀ p₁).1 * V.1).trace.re) / (N : ℝ)) + G₀ U := by
    intro U V
    dsimp only [F, P₁]
    rw [hupd_eq U V, hG₁_indep, hG₀_indep, ← hupd_eq U V]
    have hre := re_trace_plaquette_singleLinkMultiplier hL U e₀ V p₁
    simp only [he₀, ↓reduceIte] at hre
    rw [hre]
  rcases hasSingleLinkC2Deriv_rootedLoopRe_p23 hN1 e₀ (W := fun U => c₁ + G₁ U)
      hF_cont (continuous_const.add hG₁)
      (continuous_induced_rng.mpr (continuous_rootedIncidentHolonomy e₀ p₁)) hW_indep hF_repr with ⟨hC2, hsum⟩
  have hstep := linkGibbsUpdate_fluct_general_C2_ge_inv_beta_sq hN hL hβ e₀ hC2
  have hsum_fn : (fun U : GaugeConfig N L =>
      ∑ α : Fin N × Fin N,
        (c₁ + G₁ U) *
          (-(((suGenerator N α ^ 2 *
            TruthMines.Core.unitaryExpCurve (rootedIncidentHolonomy U e₀ p₁).1 (suGenerator N α) 0).trace.re)) /
            (N : ℝ))) =
      fun U => -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * ((c₁ + G₁ U) * P₁ U) := by
    funext U
    rw [hsum U, re_trace_rootedIncidentHolonomy U e₀ p₁]
  rw [hsum_fn, wilsonExpectation_const_mul, mul_pow] at hstep
  have hrat :
      (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 *
          (wilsonExpectation N L β (fun U => (c₁ + G₁ U) * P₁ U)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) =
        (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) *
          (wilsonExpectation N L β (fun U => (c₁ + G₁ U) * P₁ U)) ^ 2 := by
    have hN2_ne : ((N : ℝ) ^ 2 - 1) ≠ 0 := ne_of_gt hN2_sub_pos
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hNr, hN2_ne, hβ_ne]
  rwa [hrat] at hstep

/-- **Degree-`n` Separated Plaquette Monomial `Ω(n / β²)` Conditional-Gibbs Coercivity**:
For ANY `n`-fold product `M(U) = ∏_{i : Fin n} P_{ps i}(U)` of plaquettes with pairwise
plaquette-disjoint representative links `links : Fin n → Link4D L` (`links i ∈ boundaryFinset (ps i)`
and `links i ∉ boundaryFinset (ps j)` for `j ≠ i`), for every `N ≥ 2`, `β > 0`, `∀ μ, 2 ≤ L μ`:
`(n : ℝ) * (((N² - 1) / (288 N² β²)) * ⟨M⟩_β²) ≤ pastLinkGibbsFluctSum N L (List.ofFn links) β M`. -/
theorem separatedPlaquetteProduct_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (ps : Fin n → Plaquette4D L) (links : Fin n → Link4D L)
    (hmem : ∀ i : Fin n, links i ∈ boundaryFinset (ps i))
    (hnotmem : ∀ i j : Fin n, i ≠ j → links i ∉ boundaryFinset (ps j))
    (hdisj : ∀ i j : Fin n, i ≠ j →
      links i ≠ links j ∧ sharedIncidentPlaquettes (links i) (links j) = ∅) :
    let M : GaugeConfig N L → ℝ := fun U =>
      ∏ i : Fin n, (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))
    (n : ℝ) * ((((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) *
        (wilsonExpectation N L β M) ^ 2) ≤
      pastLinkGibbsFluctSum N L (List.ofFn links) β M := by
  intro M
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hP_cont : ∀ i : Fin n,
      Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ)) :=
    fun i => (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy (ps i)).subtype_val.matrix_trace)).div_const _
  have hM_cont : Continuous M := continuous_finsetProd Finset.univ fun i _ => hP_cont i
  have hpair : (List.ofFn links).Pairwise
      (fun e₁ e₂ => e₁ ≠ e₂ ∧ sharedIncidentPlaquettes e₁ e₂ = ∅) := by
    rw [List.pairwise_ofFn]
    exact fun i j hij => hdisj i j (ne_of_lt hij)
  have heig : ∀ e ∈ List.ofFn links,
      HasSingleLinkCasimirEigen hN1 e (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) M := by
    intro e he
    rcases List.mem_ofFn.mp he with ⟨i, rfl⟩
    let W_i : GaugeConfig N L → ℝ := fun U =>
      ∏ j ∈ Finset.univ.erase i, (((plaquetteHolonomy U (ps j)).1.trace.re) / (N : ℝ))
    have hW_cont : Continuous W_i :=
      continuous_finsetProd _ fun j _ => hP_cont j
    have hW_indep : ∀ (U : GaugeConfig N L) (V : SUN N),
        W_i (singleLinkMultiplier (links i) V * U) = W_i U := by
      intro U V; dsimp only [W_i]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hre := re_trace_plaquette_singleLinkMultiplier hL U (links i) V (ps j)
      simp only [hnotmem i j hne, ↓reduceIte] at hre
      rw [hre]
    have hM_repr : ∀ (U : GaugeConfig N L) (V : SUN N),
        M (singleLinkMultiplier (links i) V * U) =
          W_i U * ((((rootedIncidentHolonomy U (links i) (ps i)).1 * V.1).trace.re) / (N : ℝ)) + 0 := by
      intro U V
      rw [add_zero]
      dsimp only [M]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
      have hrest : (∏ j ∈ Finset.univ.erase i,
          ((plaquetteHolonomy (singleLinkMultiplier (links i) V * U) (ps j)).1.trace.re) / (N : ℝ)) =
          W_i U := hW_indep U V
      have hre := re_trace_plaquette_singleLinkMultiplier hL U (links i) V (ps i)
      simp only [hmem i, ↓reduceIte] at hre
      rw [hrest, hre]
    rcases hasSingleLinkC2Deriv_rootedLoopRe_p23 hN1 (links i) hM_cont hW_cont
        (continuous_induced_rng.mpr (continuous_rootedIncidentHolonomy (links i) (ps i))) hW_indep hM_repr with ⟨hC2, hsum⟩
    refine ⟨_, _, hC2, fun U => ?_⟩
    rw [hsum U]
    have hre0 := re_trace_rootedIncidentHolonomy U (links i) (ps i)
    rw [hre0]
    have hM_eq : W_i U * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ)) = M U := by
      dsimp only [M, W_i]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    rw [hM_eq]
  have hmain := pastLinkGibbsFluctSum_ge_length_mul_of_casimirEigen hN hL hβ
    (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (List.ofFn links) hpair hM_cont heig
  rw [List.length_ofFn] at hmain
  have hrat :
      (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 * (wilsonExpectation N L β M) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) =
        (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) * (wilsonExpectation N L β M) ^ 2 := by
    have hN2_ne : ((N : ℝ) ^ 2 - 1) ≠ 0 := ne_of_gt hN2_sub_pos
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hNr, hN2_ne, hβ_ne]
  rwa [hrat] at hmain

/-! ## Section 4: Arbitrary-Size Planar Rectangular Wilson Loops & Perimeter-Scaled Correlator Drops -/

/-- Oriented `R × T` rectangular holonomy in an arbitrary `(μ, ν)`-plane based at `x₀`. -/
def planarRectLoopHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) (U : GaugeConfig N L) : SUN N :=
  lineHolonomy x₀ μ R U *
    lineHolonomy (shiftSiteN x₀ μ R) ν T U *
    (lineHolonomy (shiftSiteN x₀ ν T) μ R U)⁻¹ *
    (lineHolonomy x₀ ν T U)⁻¹

/-- Real normalized planar rectangular Wilson loop
`W_{R × T}^{(μ, ν)}(U) = (1 / N) Re Tr(planarRectLoopHolonomy x₀ μ ν R T U)`. -/
noncomputable def planarRectWilsonLoopRe {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) (U : GaugeConfig N L) : ℝ :=
  ((planarRectLoopHolonomy x₀ μ ν R T U).1.trace.re) / (N : ℝ)

theorem continuous_lineHolonomy_p23 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (m : ℕ) :
    Continuous (fun U : GaugeConfig N L => lineHolonomy x μ m U) := by
  induction m with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply (shiftSiteN x μ n, μ))

theorem continuous_planarRectWilsonLoopRe {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) :
    Continuous (planarRectWilsonLoopRe (N := N) (L := L) x₀ μ ν R T) := by
  unfold planarRectWilsonLoopRe planarRectLoopHolonomy
  have hhol : Continuous (fun U : GaugeConfig N L =>
      lineHolonomy x₀ μ R U * lineHolonomy (shiftSiteN x₀ μ R) ν T U *
        (lineHolonomy (shiftSiteN x₀ ν T) μ R U)⁻¹ * (lineHolonomy x₀ ν T U)⁻¹) :=
    (((continuous_lineHolonomy_p23 x₀ μ R).mul
      (continuous_lineHolonomy_p23 (shiftSiteN x₀ μ R) ν T)).mul
      (continuous_lineHolonomy_p23 (shiftSiteN x₀ ν T) μ R).inv).mul
      (continuous_lineHolonomy_p23 x₀ ν T).inv
  exact (Complex.continuous_re.comp hhol.subtype_val.matrix_trace).div_const _

/-- Exact local `SU(N)` gauge invariance of `planarRectWilsonLoopRe` in any `(μ, ν)`-plane. -/
theorem planarRectWilsonLoopRe_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) (U : GaugeConfig N L) :
    planarRectWilsonLoopRe x₀ μ ν R T (gaugeTransform g U) =
      planarRectWilsonLoopRe x₀ μ ν R T U := by
  unfold planarRectWilsonLoopRe
  congr 1; congr 1
  have hconj : planarRectLoopHolonomy x₀ μ ν R T (gaugeTransform g U) =
      g x₀ * planarRectLoopHolonomy x₀ μ ν R T U * (g x₀)⁻¹ := by
    unfold planarRectLoopHolonomy
    rw [lineHolonomy_gaugeTransform, lineHolonomy_gaugeTransform,
      lineHolonomy_gaugeTransform, lineHolonomy_gaugeTransform,
      shiftSiteN_comm x₀ ν μ T R]
    group
  rw [hconj]
  change ((g x₀).1 * (planarRectLoopHolonomy x₀ μ ν R T U).1 * ((g x₀)⁻¹).1).trace = _
  rw [Matrix.trace_mul_cycle]
  have hinv : ((g x₀)⁻¹ * g x₀).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [inv_mul_cancel]; rfl
  change (((g x₀)⁻¹ * g x₀).1 * (planarRectLoopHolonomy x₀ μ ν R T U).1).trace = _
  rw [hinv, Matrix.one_mul]

private theorem shiftSiteN_add_p23 {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (a b : ℕ) :
    shiftSiteN (shiftSiteN x μ a) μ b = shiftSiteN x μ (a + b) := by
  induction b with
  | zero => rfl
  | succ n ih =>
    change shiftSite (shiftSiteN (shiftSiteN x μ a) μ n) μ = shiftSite (shiftSiteN x μ (a + n)) μ
    rw [ih]

private theorem lineHolonomy_add_p23 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (a b : ℕ) (U : GaugeConfig N L) :
    lineHolonomy x μ (a + b) U =
      lineHolonomy x μ a U * lineHolonomy (shiftSiteN x μ a) μ b U := by
  induction b with
  | zero => simp [lineHolonomy]
  | succ n ih =>
    change lineHolonomy x μ (a + n) U * U (shiftSiteN x μ (a + n), μ) =
      lineHolonomy x μ a U * (lineHolonomy (shiftSiteN x μ a) μ n U * U (shiftSiteN (shiftSiteN x μ a) μ n, μ))
    rw [ih, shiftSiteN_add_p23, mul_assoc]

private theorem lineHolonomy_split_at_p23 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) {m k : ℕ} (hk : k < m) (U : GaugeConfig N L) :
    lineHolonomy x μ m U =
      lineHolonomy x μ k U * U (shiftSiteN x μ k, μ) *
        lineHolonomy (shiftSiteN x μ (k + 1)) μ (m - k - 1) U := by
  have hm : m = (k + 1) + (m - k - 1) := by omega
  conv_lhs => rw [hm]
  rw [lineHolonomy_add_p23, lineHolonomy]

private theorem lineHolonomy_singleLinkMultiplier_of_ne_p23
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x : Site4D L) (μ : Fin 4) (m : ℕ) (e₀ : Link4D L) (V : SUN N) (U : GaugeConfig N L)
    (hne : ∀ j : ℕ, j < m → (shiftSiteN x μ j, μ) ≠ e₀) :
    lineHolonomy x μ m (singleLinkMultiplier e₀ V * U) = lineHolonomy x μ m U := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [lineHolonomy]
    rw [ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))]
    have hn : (shiftSiteN x μ n, μ) ≠ e₀ := hne n (Nat.lt_succ_self n)
    simp only [Pi.mul_apply, singleLinkMultiplier, hn, ↓reduceIte, one_mul]

private theorem zmod_natCast_ne_of_lt_p23 {n a b : ℕ} [NeZero n]
    (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  intro heq
  have h1 : a % n = b % n := (ZMod.natCast_eq_natCast_iff' a b n).mp heq
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact hne h1

private theorem planarRectWilsonLoopRe_hasCasimirEigen_bottom_p23
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hRL : R < L μ) (hT1 : 1 ≤ T) (hTL : T < L ν) {k : ℕ} (hk : k < R) :
    HasSingleLinkCasimirEigen hN (shiftSiteN x₀ μ k, μ) (-(((N : ℝ) ^ 2 - 1) / (N : ℝ)))
      (planarRectWilsonLoopRe x₀ μ ν R T) := by
  set e₀ : Link4D L := (shiftSiteN x₀ μ k, μ)
  let A : GaugeConfig N L → SUN N := fun U => lineHolonomy x₀ μ k U
  let C : GaugeConfig N L → SUN N := fun U =>
    lineHolonomy (shiftSiteN x₀ μ (k + 1)) μ (R - k - 1) U *
      lineHolonomy (shiftSiteN x₀ μ R) ν T U *
      (lineHolonomy (shiftSiteN x₀ ν T) μ R U)⁻¹ *
      (lineHolonomy x₀ ν T U)⁻¹
  let H : GaugeConfig N L → SUN N := fun U => U e₀ * C U * A U
  have hA_indep : ∀ (U : GaugeConfig N L) (V : SUN N), A (singleLinkMultiplier e₀ V * U) = A U := by
    intro U V; dsimp only [A]
    refine lineHolonomy_singleLinkMultiplier_of_ne_p23 x₀ μ k e₀ V U fun j hj heq => ?_
    have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
    simp only [e₀, shiftSiteN_coord_self, add_right_inj] at hcoord
    exact zmod_natCast_ne_of_lt_p23 (by omega) (by omega) (by omega) hcoord
  have hC_indep : ∀ (U : GaugeConfig N L) (V : SUN N), C (singleLinkMultiplier e₀ V * U) = C U := by
    intro U V; dsimp only [C]
    have h1 : lineHolonomy (shiftSiteN x₀ μ (k + 1)) μ (R - k - 1) (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ μ (k + 1)) μ (R - k - 1) U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_p23 _ μ _ e₀ V U fun j hj heq => ?_
      have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
      simp only [e₀, shiftSiteN_coord_self] at hcoord
      have hcoord' : ((k + 1 + j : ℕ) : ZMod (L μ)) = (k : ZMod (L μ)) := by
        have h1 : x₀ μ + ((k + 1 + j : ℕ) : ZMod (L μ)) = x₀ μ + (k : ZMod (L μ)) := by
          simpa [Nat.cast_add, add_assoc] using hcoord
        exact add_left_cancel h1
      exact zmod_natCast_ne_of_lt_p23 (n := L μ) (by omega) (by omega) (by omega) hcoord'
    have h2 : lineHolonomy (shiftSiteN x₀ μ R) ν T (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ μ R) ν T U :=
      lineHolonomy_singleLinkMultiplier_of_ne_p23 _ ν T e₀ V U fun j _ heq =>
        hμν.symm (congrArg Prod.snd heq)
    have h3 : lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ ν T) μ R U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_p23 _ μ R e₀ V U fun j _ heq => ?_
      have hcoord := congrArg (fun l : Link4D L => l.1 ν) heq
      simp only [e₀, shiftSiteN_coord_ne _ hμν.symm, shiftSiteN_coord_self] at hcoord
      have hT0 : (T : ZMod (L ν)) = 0 := by
        have := congrArg (fun z => z - x₀ ν) hcoord
        simpa using this
      exact zmod_natCast_ne_of_lt_p23 (n := L ν) (a := T) (b := 0) hTL (by omega) (by omega) (by simpa using hT0)
    have h4 : lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U) = lineHolonomy x₀ ν T U :=
      lineHolonomy_singleLinkMultiplier_of_ne_p23 _ ν T e₀ V U fun j _ heq =>
        hμν.symm (congrArg Prod.snd heq)
    rw [h1, h2, h3, h4]
  have hH_cont : Continuous H :=
    ((continuous_apply e₀).mul
      ((((continuous_lineHolonomy_p23 _ μ _).mul (continuous_lineHolonomy_p23 _ ν _)).mul
        (continuous_lineHolonomy_p23 _ μ _).inv).mul
        (continuous_lineHolonomy_p23 _ ν _).inv)).mul
      (continuous_lineHolonomy_p23 x₀ μ k)
  have hF_repr : ∀ (U : GaugeConfig N L) (V : SUN N),
      planarRectWilsonLoopRe x₀ μ ν R T (singleLinkMultiplier e₀ V * U) =
        (1 : ℝ) * ((((H U).1 * V.1).trace.re) / (N : ℝ)) + 0 := by
    intro U V
    rw [one_mul, add_zero]
    unfold planarRectWilsonLoopRe planarRectLoopHolonomy
    congr 1; congr 1
    rw [lineHolonomy_split_at_p23 x₀ μ hk]
    have hA' : lineHolonomy x₀ μ k (singleLinkMultiplier e₀ V * U) = A U := hA_indep U V
    have hC' : lineHolonomy (shiftSiteN x₀ μ (k + 1)) μ (R - k - 1) (singleLinkMultiplier e₀ V * U) *
        lineHolonomy (shiftSiteN x₀ μ R) ν T (singleLinkMultiplier e₀ V * U) *
        (lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U))⁻¹ *
        (lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U))⁻¹ = C U := hC_indep U V
    have he₀_val : (singleLinkMultiplier e₀ V * U) e₀ = V * U e₀ := by
      simp [Pi.mul_apply, singleLinkMultiplier]
    have hgrp :
        lineHolonomy x₀ μ k (singleLinkMultiplier e₀ V * U) *
          (singleLinkMultiplier e₀ V * U) e₀ *
          lineHolonomy (shiftSiteN x₀ μ (k + 1)) μ (R - k - 1) (singleLinkMultiplier e₀ V * U) *
          lineHolonomy (shiftSiteN x₀ μ R) ν T (singleLinkMultiplier e₀ V * U) *
          (lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U))⁻¹ *
          (lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U))⁻¹ =
        A U * (V * U e₀) * C U := by
      rw [← hA', ← he₀_val, ← hC']; group
    rw [hgrp]
    change ((A U).1 * (V.1 * (U e₀).1) * (C U).1).trace =
      (((U e₀).1 * (C U).1 * (A U).1) * V.1).trace
    calc
      ((A U).1 * (V.1 * (U e₀).1) * (C U).1).trace
          = ((A U).1 * V.1 * ((U e₀).1 * (C U).1)).trace := by simp only [Matrix.mul_assoc]
      _ = (((U e₀).1 * (C U).1) * ((A U).1 * V.1)).trace := Matrix.trace_mul_comm _ _
      _ = (((U e₀).1 * (C U).1 * (A U).1) * V.1).trace := by simp only [Matrix.mul_assoc]
  rcases hasSingleLinkC2Deriv_rootedLoopRe_p23 hN e₀
      (continuous_planarRectWilsonLoopRe x₀ μ ν R T) continuous_const hH_cont
      (fun _ _ => rfl) hF_repr with ⟨hC2, hsum⟩
  refine ⟨_, _, hC2, fun U => ?_⟩
  rw [hsum U]
  have h1 := hF_repr U 1
  rw [singleLinkMultiplier_one_p23, one_mul, one_mul, add_zero] at h1
  have h1' : (((H U).1 * (1 : SUN N).1).trace.re) / (N : ℝ) = (((H U).1.trace.re) / (N : ℝ)) := by
    change (((H U).1 * 1).trace.re) / (N : ℝ) = _
    rw [Matrix.mul_one]
  rw [h1'] at h1
  rw [one_mul, ← h1]

private theorem planarRectWilsonLoopRe_hasCasimirEigen_right_p23
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hR1 : 1 ≤ R) (hRL : R < L μ) (hTL : T < L ν) {l : ℕ} (hl : l < T) :
    HasSingleLinkCasimirEigen hN (shiftSiteN (shiftSiteN x₀ μ R) ν l, ν)
      (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectWilsonLoopRe x₀ μ ν R T) := by
  set e₀ : Link4D L := (shiftSiteN (shiftSiteN x₀ μ R) ν l, ν)
  let A : GaugeConfig N L → SUN N := fun U =>
    lineHolonomy x₀ μ R U * lineHolonomy (shiftSiteN x₀ μ R) ν l U
  let C : GaugeConfig N L → SUN N := fun U =>
    lineHolonomy (shiftSiteN (shiftSiteN x₀ μ R) ν (l + 1)) ν (T - l - 1) U *
      (lineHolonomy (shiftSiteN x₀ ν T) μ R U)⁻¹ *
      (lineHolonomy x₀ ν T U)⁻¹
  let H : GaugeConfig N L → SUN N := fun U => U e₀ * C U * A U
  have hA_indep : ∀ (U : GaugeConfig N L) (V : SUN N), A (singleLinkMultiplier e₀ V * U) = A U := by
    intro U V; dsimp only [A]
    have h1 : lineHolonomy x₀ μ R (singleLinkMultiplier e₀ V * U) = lineHolonomy x₀ μ R U :=
      lineHolonomy_singleLinkMultiplier_of_ne_p23 _ μ R e₀ V U fun j _ heq =>
        hμν (congrArg Prod.snd heq)
    have h2 : lineHolonomy (shiftSiteN x₀ μ R) ν l (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ μ R) ν l U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_p23 _ ν l e₀ V U fun j hj heq => ?_
      have hcoord := congrArg (fun l : Link4D L => l.1 ν) heq
      simp only [e₀, shiftSiteN_coord_self, add_right_inj] at hcoord
      exact zmod_natCast_ne_of_lt_p23 (by omega) (by omega) (by omega) hcoord
    rw [h1, h2]
  have hC_indep : ∀ (U : GaugeConfig N L) (V : SUN N), C (singleLinkMultiplier e₀ V * U) = C U := by
    intro U V; dsimp only [C]
    have h1 : lineHolonomy (shiftSiteN (shiftSiteN x₀ μ R) ν (l + 1)) ν (T - l - 1)
          (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN (shiftSiteN x₀ μ R) ν (l + 1)) ν (T - l - 1) U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_p23 _ ν _ e₀ V U fun j hj heq => ?_
      have hcoord := congrArg (fun l : Link4D L => l.1 ν) heq
      simp only [e₀, shiftSiteN_coord_self] at hcoord
      have hcoord' : ((l + 1 + j : ℕ) : ZMod (L ν)) = (l : ZMod (L ν)) := by
        have h1 : shiftSiteN x₀ μ R ν + ((l + 1 + j : ℕ) : ZMod (L ν)) =
            shiftSiteN x₀ μ R ν + (l : ZMod (L ν)) := by
          simpa [Nat.cast_add, add_assoc] using hcoord
        exact add_left_cancel h1
      exact zmod_natCast_ne_of_lt_p23 (n := L ν) (by omega) (by omega) (by omega) hcoord'
    have h2 : lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U) =
        lineHolonomy (shiftSiteN x₀ ν T) μ R U :=
      lineHolonomy_singleLinkMultiplier_of_ne_p23 _ μ R e₀ V U fun j _ heq =>
        hμν (congrArg Prod.snd heq)
    have h3 : lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U) = lineHolonomy x₀ ν T U := by
      refine lineHolonomy_singleLinkMultiplier_of_ne_p23 _ ν T e₀ V U fun j _ heq => ?_
      have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
      simp only [e₀, shiftSiteN_coord_ne _ hμν, shiftSiteN_coord_self] at hcoord
      have hR0 : (R : ZMod (L μ)) = 0 := by
        have := congrArg (fun z => z - x₀ μ) hcoord.symm
        simpa using this
      exact zmod_natCast_ne_of_lt_p23 (n := L μ) (a := R) (b := 0) hRL (by omega) (by omega) (by simpa using hR0)
    rw [h1, h2, h3]
  have hH_cont : Continuous H :=
    ((continuous_apply e₀).mul
      (((continuous_lineHolonomy_p23 _ ν _).mul
        (continuous_lineHolonomy_p23 _ μ _).inv).mul
        (continuous_lineHolonomy_p23 _ ν _).inv)).mul
      ((continuous_lineHolonomy_p23 x₀ μ R).mul (continuous_lineHolonomy_p23 _ ν l))
  have hF_repr : ∀ (U : GaugeConfig N L) (V : SUN N),
      planarRectWilsonLoopRe x₀ μ ν R T (singleLinkMultiplier e₀ V * U) =
        (1 : ℝ) * ((((H U).1 * V.1).trace.re) / (N : ℝ)) + 0 := by
    intro U V
    rw [one_mul, add_zero]
    unfold planarRectWilsonLoopRe planarRectLoopHolonomy
    congr 1; congr 1
    rw [lineHolonomy_split_at_p23 (shiftSiteN x₀ μ R) ν hl]
    have hA' := hA_indep U V
    have hC' := hC_indep U V
    have he₀_val : (singleLinkMultiplier e₀ V * U) e₀ = V * U e₀ := by
      simp [Pi.mul_apply, singleLinkMultiplier]
    have hgrp :
        lineHolonomy x₀ μ R (singleLinkMultiplier e₀ V * U) *
          (lineHolonomy (shiftSiteN x₀ μ R) ν l (singleLinkMultiplier e₀ V * U) *
            (singleLinkMultiplier e₀ V * U) e₀ *
            lineHolonomy (shiftSiteN (shiftSiteN x₀ μ R) ν (l + 1)) ν (T - l - 1)
              (singleLinkMultiplier e₀ V * U)) *
          (lineHolonomy (shiftSiteN x₀ ν T) μ R (singleLinkMultiplier e₀ V * U))⁻¹ *
          (lineHolonomy x₀ ν T (singleLinkMultiplier e₀ V * U))⁻¹ =
        A U * (V * U e₀) * C U := by
      rw [← hA', ← he₀_val, ← hC']; dsimp only [A, C]; group
    rw [hgrp]
    change ((A U).1 * (V.1 * (U e₀).1) * (C U).1).trace =
      (((U e₀).1 * (C U).1 * (A U).1) * V.1).trace
    calc
      ((A U).1 * (V.1 * (U e₀).1) * (C U).1).trace
          = ((A U).1 * V.1 * ((U e₀).1 * (C U).1)).trace := by simp only [Matrix.mul_assoc]
      _ = (((U e₀).1 * (C U).1) * ((A U).1 * V.1)).trace := Matrix.trace_mul_comm _ _
      _ = (((U e₀).1 * (C U).1 * (A U).1) * V.1).trace := by simp only [Matrix.mul_assoc]
  rcases hasSingleLinkC2Deriv_rootedLoopRe_p23 hN e₀
      (continuous_planarRectWilsonLoopRe x₀ μ ν R T) continuous_const hH_cont
      (fun _ _ => rfl) hF_repr with ⟨hC2, hsum⟩
  refine ⟨_, _, hC2, fun U => ?_⟩
  rw [hsum U]
  have h1 := hF_repr U 1
  rw [singleLinkMultiplier_one_p23, one_mul, one_mul, add_zero] at h1
  have h1' : (((H U).1 * (1 : SUN N).1).trace.re) / (N : ℝ) = (((H U).1.trace.re) / (N : ℝ)) := by
    change (((H U).1 * 1).trace.re) / (N : ℝ) = _
    rw [Matrix.mul_one]
  rw [h1'] at h1
  rw [one_mul, ← h1]

/-- Any link `(y, α)` lying in `boundaryFinset p` has `α`-coordinate equal to `p.1.1 α`. -/
private theorem mem_boundaryFinset_coord_dir_p23 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {p : Plaquette4D L} {e : Link4D L} (he : e ∈ boundaryFinset p) :
    e.1 e.2 = p.1.1 e.2 := by
  rcases Finset.mem_image.mp he with ⟨idx, _, hidx⟩
  rcases p with ⟨⟨z, σ, τ⟩, hlt⟩
  have hne : σ ≠ τ := ne_of_lt hlt
  fin_cases idx
  · dsimp only [plaquetteBoundaryLinks] at hidx; rw [← hidx]
  · dsimp only [plaquetteBoundaryLinks] at hidx; rw [← hidx]
    simp [shiftSite, hne.symm]
  · dsimp only [plaquetteBoundaryLinks] at hidx; rw [← hidx]
    simp [shiftSite, hne]
  · dsimp only [plaquetteBoundaryLinks] at hidx; rw [← hidx]

/-- Any link `e ∈ boundaryFinset p` satisfies `e.1 α = p.1.1 α` or `e.1 α = p.1.1 α + 1`
for EVERY axis `α : Fin 4`. -/
private theorem mem_boundaryFinset_coord_any_p23 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {p : Plaquette4D L} {e : Link4D L} (he : e ∈ boundaryFinset p) (α : Fin 4) :
    e.1 α = p.1.1 α ∨ e.1 α = p.1.1 α + 1 := by
  rcases Finset.mem_image.mp he with ⟨idx, _, hidx⟩
  rcases p with ⟨⟨z, σ, τ⟩, _⟩
  fin_cases idx
  · dsimp only [plaquetteBoundaryLinks] at hidx; rw [← hidx]; left; rfl
  · dsimp only [plaquetteBoundaryLinks] at hidx; rw [← hidx]
    by_cases h : α = σ
    · subst h; right; simp [shiftSite]
    · left; simp [shiftSite, h]
  · dsimp only [plaquetteBoundaryLinks] at hidx; rw [← hidx]
    by_cases h : α = τ
    · subst h; right; simp [shiftSite]
    · left; simp [shiftSite, h]
  · dsimp only [plaquetteBoundaryLinks] at hidx; rw [← hidx]; left; rfl

/-- Ordered list of `R + T - 1` pairwise plaquette-disjoint boundary links of the `R × T`
planar rectangular loop `planarRectLoopHolonomy x₀ μ ν R T`: all `R` bottom-edge links
plus the `T - 1` non-corner right-edge links. -/
def planarRectPerimeterDisjointLinks {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) : List (Link4D L) :=
  (List.ofFn fun k : Fin R => (shiftSiteN x₀ μ k.1, μ)) ++
    (List.ofFn fun l : Fin (T - 1) => (shiftSiteN (shiftSiteN x₀ μ R) ν (l.1 + 1), ν))

theorem planarRectPerimeterDisjointLinks_length {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) :
    (planarRectPerimeterDisjointLinks x₀ μ ν R T).length = R + (T - 1) := by
  simp [planarRectPerimeterDisjointLinks]

private theorem planarRectPerimeterDisjointLinks_pairwise_p23 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hRL : R < L μ) (hTL : T < L ν) :
    (planarRectPerimeterDisjointLinks x₀ μ ν R T).Pairwise
      (fun e₁ e₂ => e₁ ≠ e₂ ∧ sharedIncidentPlaquettes e₁ e₂ = ∅) := by
  unfold planarRectPerimeterDisjointLinks
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    have hcoord_ne : (shiftSiteN x₀ μ i.1) μ ≠ (shiftSiteN x₀ μ j.1) μ := by
      simp only [shiftSiteN_coord_self]
      intro h; apply zmod_natCast_ne_of_lt_p23 (n := L μ) (a := i.1) (b := j.1)
        (by omega) (by omega) (Fin.val_ne_of_ne (ne_of_lt hij))
      exact add_left_cancel h
    refine ⟨fun heq => hcoord_ne (congrArg (fun l : Link4D L => l.1 μ) heq), ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have h1 : (shiftSiteN x₀ μ i.1, μ) ∈ boundaryFinset p :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (shiftSiteN x₀ μ j.1, μ) ∈ boundaryFinset p := (Finset.mem_filter.mp hp).2
    have hc1 := mem_boundaryFinset_coord_dir_p23 h1
    have hc2 := mem_boundaryFinset_coord_dir_p23 h2
    exact hcoord_ne (hc1.trans hc2.symm)
  · rw [List.pairwise_ofFn]
    intro i j hij
    have hcoord_ne : (shiftSiteN (shiftSiteN x₀ μ R) ν (i.1 + 1)) ν ≠
        (shiftSiteN (shiftSiteN x₀ μ R) ν (j.1 + 1)) ν := by
      simp only [shiftSiteN_coord_self]
      intro h; apply zmod_natCast_ne_of_lt_p23 (n := L ν) (a := i.1 + 1) (b := j.1 + 1)
        (by omega) (by omega) (by have := Fin.val_ne_of_ne (ne_of_lt hij); omega)
      exact add_left_cancel h
    refine ⟨fun heq => hcoord_ne (congrArg (fun l : Link4D L => l.1 ν) heq), ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have h1 : (shiftSiteN (shiftSiteN x₀ μ R) ν (i.1 + 1), ν) ∈ boundaryFinset p :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (shiftSiteN (shiftSiteN x₀ μ R) ν (j.1 + 1), ν) ∈ boundaryFinset p :=
      (Finset.mem_filter.mp hp).2
    have hc1 := mem_boundaryFinset_coord_dir_p23 h1
    have hc2 := mem_boundaryFinset_coord_dir_p23 h2
    exact hcoord_ne (hc1.trans hc2.symm)
  · intro e₁ he₁ e₂ he₂
    rcases List.mem_ofFn.mp he₁ with ⟨k, rfl⟩
    rcases List.mem_ofFn.mp he₂ with ⟨l, rfl⟩
    refine ⟨fun heq => hμν (congrArg Prod.snd heq), ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have h1 : (shiftSiteN x₀ μ k.1, μ) ∈ boundaryFinset p :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h2 : (shiftSiteN (shiftSiteN x₀ μ R) ν (l.1 + 1), ν) ∈ boundaryFinset p :=
      (Finset.mem_filter.mp hp).2
    have hc2 := mem_boundaryFinset_coord_dir_p23 h2
    have hc1 := mem_boundaryFinset_coord_any_p23 h1 ν
    simp only [shiftSiteN_coord_ne _ hμν.symm] at hc1
    simp only [shiftSiteN_coord_self, shiftSiteN_coord_ne _ hμν.symm] at hc2
    rcases hc1 with hEq | hSucc
    · have h0 : ((l.1 + 1 : ℕ) : ZMod (L ν)) = 0 := by
        have h1' : x₀ ν + ((l.1 + 1 : ℕ) : ZMod (L ν)) = x₀ ν := hc2.trans hEq.symm
        have h' := congrArg (fun z => z - x₀ ν) h1'
        simpa using h'
      exact zmod_natCast_ne_of_lt_p23 (n := L ν) (a := l.1 + 1) (b := 0) (by omega) (by omega) (by omega) (by simpa using h0)
    · have hadd : ((l.1 + 2 : ℕ) : ZMod (L ν)) = 0 := by
        have h1' : x₀ ν + ((l.1 + 1 : ℕ) : ZMod (L ν)) + 1 = x₀ ν := by
          rw [hc2]; exact hSucc.symm
        have h2' := congrArg (fun z => z - x₀ ν) h1'
        have h3' : ((l.1 + 1 : ℕ) : ZMod (L ν)) + 1 = 0 := by
          simpa [add_assoc] using h2'
        have h4' : ((l.1 + 2 : ℕ) : ZMod (L ν)) = ((l.1 + 1 : ℕ) : ZMod (L ν)) + 1 := by
          push_cast; ring
        rw [h4']; exact h3'
      have hl2 : l.1 + 2 < L ν := by omega
      exact zmod_natCast_ne_of_lt_p23 (n := L ν) (a := l.1 + 2) (b := 0) hl2 (by omega) (by omega) (by simpa using hadd)

/-- **Perimeter-Scaled `Ω((R + T - 1) / β²)` Conditional-Gibbs Coercivity for Arbitrary-Size
Planar Rectangular Wilson Loops `W_{R × T}` (`e^{-12 β}`-Free, `N`-Uniform, 4D-Volume-Uniform)**:
For EVERY `N ≥ 2`, `β > 0`, 4D torus `L` (`∀ α, 2 ≤ L α`), plane `μ ≠ ν`, base site `x₀`,
and loop dimensions `1 ≤ R < L μ`, `1 ≤ T < L ν`:
`((R + (T - 1) : ℕ) : ℝ) * (((N² - 1) / (288 N² β²)) * ⟨W_{R × T}⟩_β²)
  ≤ pastLinkGibbsFluctSum N L (planarRectPerimeterDisjointLinks x₀ μ ν R T) β W_{R × T}`. -/
theorem planarRectWilsonLoopRe_perimeter_pastLinkGibbsFluctSum_ge_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ α, 2 ≤ L α) {β : ℝ} (hβ : 0 < β)
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hR1 : 1 ≤ R) (hRL : R < L μ) (hT1 : 1 ≤ T) (hTL : T < L ν) :
    ((R + (T - 1) : ℕ) : ℝ) *
        ((((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) *
          (wilsonExpectation N L β (planarRectWilsonLoopRe x₀ μ ν R T)) ^ 2) ≤
      pastLinkGibbsFluctSum N L (planarRectPerimeterDisjointLinks x₀ μ ν R T) β
        (planarRectWilsonLoopRe x₀ μ ν R T) := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_sub_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hpair := planarRectPerimeterDisjointLinks_pairwise_p23 x₀ hμν hRL hTL
  have heig : ∀ e ∈ planarRectPerimeterDisjointLinks x₀ μ ν R T,
      HasSingleLinkCasimirEigen hN1 e (-(((N : ℝ) ^ 2 - 1) / (N : ℝ)))
        (planarRectWilsonLoopRe x₀ μ ν R T) := by
    intro e he
    unfold planarRectPerimeterDisjointLinks at he
    rcases List.mem_append.mp he with hb | hr
    · rcases List.mem_ofFn.mp hb with ⟨k, rfl⟩
      exact planarRectWilsonLoopRe_hasCasimirEigen_bottom_p23 hN1 x₀ hμν hRL hT1 hTL k.2
    · rcases List.mem_ofFn.mp hr with ⟨l, rfl⟩
      exact planarRectWilsonLoopRe_hasCasimirEigen_right_p23 hN1 x₀ hμν hR1 hRL hTL (by omega)
  have hmain := pastLinkGibbsFluctSum_ge_length_mul_of_casimirEigen hN hL hβ
    (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) (planarRectPerimeterDisjointLinks x₀ μ ν R T)
    hpair (continuous_planarRectWilsonLoopRe x₀ μ ν R T) heig
  rw [planarRectPerimeterDisjointLinks_length] at hmain
  have hrat :
      (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) ^ 2 *
          (wilsonExpectation N L β (planarRectWilsonLoopRe x₀ μ ν R T)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) =
        (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) *
          (wilsonExpectation N L β (planarRectWilsonLoopRe x₀ μ ν R T)) ^ 2 := by
    have hN2_ne : ((N : ℝ) ^ 2 - 1) ≠ 0 := ne_of_gt hN2_sub_pos
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hNr, hN2_ne, hβ_ne]
  rwa [hrat] at hmain

private theorem lineHolonomy_congr_zeroSlice_p23 {N : ℕ} {L : Fin 4 → ℕ}
    {x : Site4D L} (hx0 : x 0 = 0) {μ : Fin 4} (hμ0 : μ ≠ 0) (m : ℕ)
    {U₁ U₂ : GaugeConfig N L}
    (hagree : ∀ e : Link4D L, e.2 ≠ 0 → e.1 0 = 0 → U₁ e = U₂ e) :
    lineHolonomy x μ m U₁ = lineHolonomy x μ m U₂ := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [lineHolonomy, ih]
    congr 1
    apply hagree
    · exact hμ0
    · dsimp only; rw [shiftSiteN_coord_ne _ hμ0.symm]; exact hx0

/-- **Perimeter-Scaled `Ω((R + T - 1) / β²)` Positive-Time Connected-Correlator Drop for
Arbitrary-Size Spatial Rectangular Wilson Loops `W_{R × T}`**:
For EVERY `N ≥ 2`, `β > 0`, even-time 4D torus `L 0 = 2 * M` (`M ≥ 2`, `∀ α, 2 ≤ L α`),
spatial plane `μ ≠ 0, ν ≠ 0, μ ≠ ν`, zero-slice base site `x₀` (`x₀ 0 = 0`), loop dimensions
`1 ≤ R < L μ`, `1 ≤ T < L ν`, and every positive Euclidean time separation `1 ≤ τ ≤ 2 * M - 1`:
1. `planarRectWilsonLoopRe x₀ μ ν R T` is a continuous, gauge-invariant zero-slice spatial
   observable (`IsZeroSliceSpatialObservable`).
2. `((R + (T - 1) : ℕ) : ℝ) * (((N² - 1) / (288 N² β²)) * ⟨W_{R × T}⟩_β²)
      ≤ ⟨(W_{R × T} - foldedTransfer M 0 β W_{R × T})²⟩_β`.
3. `((R + (T - 1) : ℕ) : ℝ) * (((N² - 1) / (576 N² β²)) * ⟨W_{R × T}⟩_β²)
      ≤ sliceConnectedCorrelator N L β W_{R × T} 0 - sliceConnectedCorrelator N L β W_{R × T} τ`. -/
theorem spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ α, 2 ≤ L α) {M : ℕ} (hM : 2 ≤ M) (heven : L 0 = 2 * M)
    {β : ℝ} (hβ : 0 < β) (x₀ : Site4D L) (hx₀ : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hμν : μ ≠ ν)
    {R T : ℕ} (hR1 : 1 ≤ R) (hRL : R < L μ) (hT1 : 1 ≤ T) (hTL : T < L ν) :
    let W : GaugeConfig N L → ℝ := planarRectWilsonLoopRe x₀ μ ν R T
    IsZeroSliceSpatialObservable W ∧
    ((R + (T - 1) : ℕ) : ℝ) *
        ((((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) * (wilsonExpectation N L β W) ^ 2) ≤
      wilsonExpectation N L β (fun U => (W U - foldedTransfer M 0 β W U) ^ 2) ∧
    (∀ τ : ℕ, 1 ≤ τ → τ ≤ 2 * M - 1 →
      ((R + (T - 1) : ℕ) : ℝ) *
          ((((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2 * β ^ 2)) * (wilsonExpectation N L β W) ^ 2) ≤
        sliceConnectedCorrelator N L β W 0 - sliceConnectedCorrelator N L β W τ) := by
  intro W
  have hW_cont : Continuous W := continuous_planarRectWilsonLoopRe x₀ μ ν R T
  have hW_zs : IsZeroSliceSpatialObservable W := by
    intro U₁ U₂ hagree
    unfold W planarRectWilsonLoopRe planarRectLoopHolonomy
    congr 1; congr 1; congr 1
    have h1 := lineHolonomy_congr_zeroSlice_p23 hx₀ hμ0 R hagree
    have h2 := lineHolonomy_congr_zeroSlice_p23 (x := shiftSiteN x₀ μ R)
      (by rw [shiftSiteN_coord_ne _ hμ0.symm]; exact hx₀) hν0 T hagree
    have h3 := lineHolonomy_congr_zeroSlice_p23 (x := shiftSiteN x₀ ν T)
      (by rw [shiftSiteN_coord_ne _ hν0.symm]; exact hx₀) hμ0 R hagree
    have h4 := lineHolonomy_congr_zeroSlice_p23 hx₀ hν0 T hagree
    rw [h1, h2, h3, h4]
  have hW_past : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink M 0 e → U₁ e = U₂ e) → W U₁ = W U₂ := by
    intro U₁ U₂ heq
    apply hW_zs
    intro e hdir he0
    apply heq e
    simp [IsPastFoldedLink, hdir, he0]
  have hes_past : ∀ e ∈ planarRectPerimeterDisjointLinks x₀ μ ν R T, IsPastFoldedLink M 0 e := by
    intro e he
    unfold planarRectPerimeterDisjointLinks at he
    rcases List.mem_append.mp he with hb | hr
    · rcases List.mem_ofFn.mp hb with ⟨k, rfl⟩
      have h0 : shiftSiteN x₀ μ k.1 0 = 0 := by rw [shiftSiteN_coord_ne _ hμ0.symm]; exact hx₀
      simp [IsPastFoldedLink, hμ0, h0]
    · rcases List.mem_ofFn.mp hr with ⟨l, rfl⟩
      have h0 : shiftSiteN (shiftSiteN x₀ μ R) ν (l.1 + 1) 0 = 0 := by
        rw [shiftSiteN_coord_ne _ hν0.symm, shiftSiteN_coord_ne _ hμ0.symm]; exact hx₀
      simp [IsPastFoldedLink, hν0, h0]
  have hfluct_le :
      pastLinkGibbsFluctSum N L (planarRectPerimeterDisjointLinks x₀ μ ν R T) β W ≤
        wilsonExpectation N L β (fun U => (W U - foldedTransfer M 0 β W U) ^ 2) := by
    have h := pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven (le_refl 1) (by omega)
      (planarRectPerimeterDisjointLinks x₀ μ ν R T)
      (by simpa using hes_past) β hW_cont hW_past
    simpa only [blockFoldedTransfer] using h
  have hperim := planarRectWilsonLoopRe_perimeter_pastLinkGibbsFluctSum_ge_inv_beta_sq
    hN hL hβ x₀ hμν hR1 hRL hT1 hTL
  have hfluct_ge :
      ((R + (T - 1) : ℕ) : ℝ) *
          ((((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) * (wilsonExpectation N L β W) ^ 2) ≤
        wilsonExpectation N L β (fun U => (W U - foldedTransfer M 0 β W U) ^ 2) :=
    hperim.trans hfluct_le
  refine ⟨hW_zs, hfluct_ge, fun τ hτ1 hτmax => ?_⟩
  -- Unit-rung fluctuation bridges directly to `C_W(0) - C_W(τ)` via Phase 22's `wilsonVariance_blockFoldedTransfer_ge_correlator_ratio`
  -- and `wilsonVariance_foldedTransfer_pythagoras`:
  -- `(1/2) ⟨(W - T_1 W)²⟩_β ≤ C_W(0) - C_W(1) ≤ C_W(0) - C_W(τ)`.
  have hvar0 : wilsonVariance N L β W = sliceConnectedCorrelator N L β W 0 := by
    unfold sliceConnectedCorrelator wilsonVariance
    have h0 : ∀ U : GaugeConfig N L, timeShiftConfig (0 : ZMod (L 0)) U = U := by
      intro U; funext ⟨x, α⟩
      rw [timeShiftConfig_apply]
      congr 1
      exact Prod.ext (by ext μ; by_cases h : μ = 0 <;> simp [timeShiftSite, h]) rfl
    simp_rw [Nat.cast_zero, h0, sq]
  have hpyth := wilsonVariance_foldedTransfer_pythagoras heven (by omega : 0 < M) β hW_cont hW_past
  have hratio := (wilsonVariance_blockFoldedTransfer_ge_correlator_ratio heven (le_refl 1) (by omega) β
    hW_zs hW_cont).2.2.2.1
  have hT1_eq : blockFoldedTransfer M 0 β 1 W = foldedTransfer M 0 β W := rfl
  rw [hT1_eq] at hratio
  have hW_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), W (gaugeTransform g U) = W U :=
    fun g U => planarRectWilsonLoopRe_gaugeTransform g x₀ μ ν R T U
  have hβ0 : 0 ≤ β := le_of_lt hβ
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β W 1 :=
    sliceConnectedCorrelator_nonneg_all_times heven hM hβ0 hW_zs hW_gauge hW_cont 1
  have hC2_le : sliceConnectedCorrelator N L β W 2 ≤ sliceConnectedCorrelator N L β W 0 :=
    sliceConnectedCorrelator_unit_antitone heven hM hβ0 hW_zs hW_gauge hW_cont (by omega : 0 ≤ 2) hM
  have hC_tau_le_C1 : sliceConnectedCorrelator N L β W τ ≤ sliceConnectedCorrelator N L β W 1 := by
    by_cases hleM : τ ≤ M
    · exact sliceConnectedCorrelator_unit_antitone heven hM hβ0 hW_zs hW_gauge hW_cont hτ1 hleM
    · rw [← sliceConnectedCorrelator_reflect_period heven β hW_zs (by omega : τ ≤ 2 * M)]
      exact sliceConnectedCorrelator_unit_antitone heven hM hβ0 hW_zs hW_gauge hW_cont
        (by omega : 1 ≤ 2 * M - τ) (by omega : 2 * M - τ ≤ M)
  have hhalf_le :
      (1 / 2 : ℝ) * wilsonExpectation N L β (fun U => (W U - foldedTransfer M 0 β W U) ^ 2) ≤
        sliceConnectedCorrelator N L β W 0 - sliceConnectedCorrelator N L β W 1 := by
    have hV1_nn : 0 ≤ wilsonVariance N L β (foldedTransfer M 0 β W) := by
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    have h2 : 2 * (sliceConnectedCorrelator N L β W 1) ^ 2 ≤
        (sliceConnectedCorrelator N L β W 0 + sliceConnectedCorrelator N L β W 2) *
          wilsonVariance N L β (foldedTransfer M 0 β W) := by
      simpa only [mul_one] using hratio
    have hle2C0 : 2 * (sliceConnectedCorrelator N L β W 1) ^ 2 ≤
        (2 * sliceConnectedCorrelator N L β W 0) * wilsonVariance N L β (foldedTransfer M 0 β W) :=
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) hV1_nn)
    have hC1_le_C0 : sliceConnectedCorrelator N L β W 1 ≤ sliceConnectedCorrelator N L β W 0 :=
      sliceConnectedCorrelator_unit_antitone heven hM hβ0 hW_zs hW_gauge hW_cont
        (by omega : 0 ≤ 1) (by omega : 1 ≤ M)
    nlinarith [sq_nonneg (sliceConnectedCorrelator N L β W 0 - sliceConnectedCorrelator N L β W 1)]
  have hstep_half := mul_le_mul_of_nonneg_left hfluct_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have halg :
      (1 / 2 : ℝ) * (((R + (T - 1) : ℕ) : ℝ) *
        ((((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) * (wilsonExpectation N L β W) ^ 2)) =
      ((R + (T - 1) : ℕ) : ℝ) *
        ((((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2 * β ^ 2)) * (wilsonExpectation N L β W) ^ 2) := by
    ring
  linarith

end TruthMines.YangMills4DMassGap
