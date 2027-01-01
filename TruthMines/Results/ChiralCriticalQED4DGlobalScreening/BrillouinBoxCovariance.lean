/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinPlaneCovariance

/-! # Exact half-factor for isotropic scalar plane tests -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Set MeasureTheory
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

def brillouinAxisRatio (μ : Fin 4) (q : Fin 4 → ℝ) : ℝ :=
  (1/brillouinMomentumSq q)*Complex.normSq (brillouinWavehat q μ)

theorem brillouinAxisRatio_nonneg (μ : Fin 4) (q : Fin 4 → ℝ) :
    0 ≤ brillouinAxisRatio μ q :=
  mul_nonneg (div_nonneg zero_le_one (brillouinMomentumSq_nonneg q)) (Complex.normSq_nonneg _)

theorem brillouinAxisRatio_le_one (μ : Fin 4) (q : Fin 4 → ℝ) :
    brillouinAxisRatio μ q ≤ 1 := by
  unfold brillouinAxisRatio
  by_cases hz : brillouinMomentumSq q=0
  · simp [hz]
  · have hp : 0 < brillouinMomentumSq q := lt_of_le_of_ne (brillouinMomentumSq_nonneg q) (Ne.symm hz)
    rw [one_div,← div_eq_inv_mul]
    apply (div_le_one hp).mpr
    rw [brillouinMomentumSq_eq_sum_normSq]
    exact Finset.single_le_sum (f := fun i => Complex.normSq (brillouinWavehat q i))
      (fun i _ => Complex.normSq_nonneg _) (mem_univ μ)

theorem measurable_brillouinAxisRatio (μ : Fin 4) : Measurable (brillouinAxisRatio μ) := by
  unfold brillouinAxisRatio brillouinMomentumSq brillouinWavehat
  fun_prop

theorem brillouinMomentumSq_ae_nonzero :
    ∀ᵐ q ∂volume.restrict brillouinZone4D, brillouinMomentumSq q ≠ 0 := by
  rw [← Measure.restrict_congr_set brillouinHalfOpen_ae_eq]
  have haz : ∀ᵐ q : Fin 4 → ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_brillouinHalfOpen,ae_restrict_of_ae haz] with q hq hn
  exact (brillouinMomentumSq_pos_halfOpen hq hn).ne'

theorem brillouinAxisRatio_sum_ae :
    ∀ᵐ q ∂volume.restrict brillouinZone4D, ∑ μ,brillouinAxisRatio μ q = 1 := by
  filter_upwards [brillouinMomentumSq_ae_nonzero] with q hq
  unfold brillouinAxisRatio
  rw [← Finset.mul_sum,← brillouinMomentumSq_eq_sum_normSq]
  field_simp

theorem brillouinZone_measure_pi : volume.restrict brillouinZone4D =
    Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) := by
  unfold brillouinZone4D
  exact Measure.restrict_pi_pi _ _

theorem brillouinMomentumSq_perm (σ : Equiv.Perm (Fin 4)) (q : Fin 4 → ℝ) :
    brillouinMomentumSq (fun i => q (σ i)) = brillouinMomentumSq q := by
  unfold brillouinMomentumSq
  exact Equiv.sum_comp σ (fun i : Fin 4 => 4*(Real.sin (q i/2))^2)

theorem brillouinAxisRatio_perm (σ : Equiv.Perm (Fin 4)) (q : Fin 4 → ℝ) (μ : Fin 4) :
    brillouinAxisRatio μ (fun i => q (σ i)) = brillouinAxisRatio (σ μ) q := by
  unfold brillouinAxisRatio brillouinWavehat
  rw [brillouinMomentumSq_perm]

theorem brillouinWeightedAxis_integrable (w : (Fin 4 → ℝ) → ℝ)
    (hw : IntegrableOn w brillouinZone4D) (hwm : Measurable w)
    (hwn : ∀ q, 0 ≤ w q) (μ : Fin 4) :
    IntegrableOn (fun q => brillouinAxisRatio μ q * w q) brillouinZone4D := by
  apply hw.mono' ((measurable_brillouinAxisRatio μ).mul hwm).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => by
    change |brillouinAxisRatio μ q*w q| ≤ _
    rw [abs_of_nonneg (mul_nonneg (brillouinAxisRatio_nonneg μ q) (hwn q))]
    exact mul_le_of_le_one_left (hwn q) (brillouinAxisRatio_le_one μ q)

theorem brillouinWeightedAxis_integral_eq (w : (Fin 4 → ℝ) → ℝ)
    (hw : ∀ σ : Equiv.Perm (Fin 4), ∀ q, w (fun i => q (σ i)) = w q)
    (μ ν : Fin 4) :
    ∫ q in brillouinZone4D, brillouinAxisRatio μ q*w q =
      ∫ q in brillouinZone4D, brillouinAxisRatio ν q*w q := by
  let σ := Equiv.swap μ ν
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ
  have he : MeasurePreserving e (volume.restrict brillouinZone4D) (volume.restrict brillouinZone4D) := by
    rw [brillouinZone_measure_pi]
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) σ
  have hE (q : Fin 4 → ℝ) : e q = fun i => q (σ i) := by
    funext i
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ) σ) q i = q (σ i)
    simpa [σ] using (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin 4 => ℝ) σ q (σ i))
  have hi := he.integral_comp' (fun q => brillouinAxisRatio μ q*w q)
  simp only [hE,brillouinAxisRatio_perm,hw,σ,Equiv.swap_apply_left] at hi
  exact hi.symm

/-- A nonnegative axis-symmetric weight allocates exactly one fourth
of its integrated mass to each of the four coordinate Laplacian
symbols. The zero-momentum singleton has measure zero. -/
theorem brillouinWeightedAxis_integral_quarter (w : (Fin 4 → ℝ) → ℝ)
    (hw : IntegrableOn w brillouinZone4D) (hwm : Measurable w) (hwn : ∀ q, 0 ≤ w q)
    (hsym : ∀ σ : Equiv.Perm (Fin 4), ∀ q, w (fun i => q (σ i)) = w q)
    (μ : Fin 4) :
    ∫ q in brillouinZone4D, brillouinAxisRatio μ q*w q =
      (1/4:ℝ)*(∫ q in brillouinZone4D,w q) := by
  have hs : (∑ i : Fin 4, ∫ q in brillouinZone4D,brillouinAxisRatio i q*w q) =
      ∫ q in brillouinZone4D,w q := by
    rw [← integral_finsetSum Finset.univ (fun i _ => brillouinWeightedAxis_integrable w hw hwm hwn i)]
    apply integral_congr_ae
    filter_upwards [brillouinAxisRatio_sum_ae] with q hq
    rw [← Finset.sum_mul,hq,one_mul]
  have he (i : Fin 4) : (∫ q in brillouinZone4D,brillouinAxisRatio i q*w q) =
        ∫ q in brillouinZone4D,brillouinAxisRatio μ q*w q :=
    brillouinWeightedAxis_integral_eq w hsym i μ
  simp_rw [he] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  linarith

theorem brillouinWeightedPlane_integral_half (w : (Fin 4 → ℝ) → ℝ)
    (hw : IntegrableOn w brillouinZone4D) (hwm : Measurable w) (hwn : ∀ q, 0 ≤ w q)
    (hsym : ∀ σ : Equiv.Perm (Fin 4), ∀ q, w (fun i => q (σ i)) = w q)
    (μ ν : Fin 4) :
    ∫ q in brillouinZone4D,brillouinPlaneRatio μ ν q*w q =
      (1/2:ℝ)*(∫ q in brillouinZone4D,w q) := by
  have he (q : Fin 4 → ℝ) : brillouinPlaneRatio μ ν q*w q =
      brillouinAxisRatio μ q*w q + brillouinAxisRatio ν q*w q := by
    unfold brillouinPlaneRatio brillouinAxisRatio
    ring
  simp_rw [he]
  rw [integral_add (brillouinWeightedAxis_integrable w hw hwm hwn μ)
      (brillouinWeightedAxis_integrable w hw hwm hwn ν),
    brillouinWeightedAxis_integral_quarter w hw hwm hwn hsym μ,
    brillouinWeightedAxis_integral_quarter w hw hwm hwn hsym ν]
  ring

/-- The scalar Fourier polynomial of a true lattice hypercube is a
product of one-dimensional symmetric Dirichlet sums. -/
theorem brillouinScalarFourier_box_product (R : ℕ) (q : Fin 4 → ℝ) :
    brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) q =
      ∏ μ : Fin 4,∑ j ∈ Finset.Icc (-(R:ℤ)) R,Complex.exp (-((j:ℂ)*(q μ:ℂ))*Complex.I) := by
  unfold brillouinScalarFourier hypercubeBoxZ4
  simp only [Complex.ofReal_one,one_mul]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold brillouinPhaseZ4
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_mul,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  ring

theorem brillouinScalarFourier_box_symm (R : ℕ) (σ : Equiv.Perm (Fin 4)) (q : Fin 4 → ℝ) :
    brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) (fun i => q (σ i)) =
      brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) q := by
  rw [brillouinScalarFourier_box_product,brillouinScalarFourier_box_product]
  exact Equiv.prod_comp σ (fun i : Fin 4 => ∑ j∈Finset.Icc (-(R:ℤ)) R,Complex.exp (-((j:ℂ)*(q i:ℂ))*Complex.I))

theorem freeMaxwellZ4QuadraticForm_box (R : ℕ) {μ ν : Fin 4} (hmn : μ≠ν) :
    freeMaxwellZ4QuadraticForm (hypercubeBoxZ4 R) (planePlaquetteTest μ ν (fun _ => 1)) =
      (1/2:ℝ)*(2*(R:ℝ)+1)^4 := by
  let w : (Fin 4 → ℝ) → ℝ := fun q => Complex.normSq
    (brillouinScalarFourier (hypercubeBoxZ4 R) (fun _ => 1) q)
  have hwc : Continuous w := Complex.continuous_normSq.comp (continuous_brillouinScalarFourier _ _)
  have hwi : IntegrableOn w brillouinZone4D := hwc.continuousOn.integrableOn_compact isCompact_brillouinZone4D
  have hwn (q : Fin 4 → ℝ) : 0 ≤ w q := Complex.normSq_nonneg _
  have hws (σ : Equiv.Perm (Fin 4)) (q : Fin 4 → ℝ) : w (fun i => q (σ i)) = w q := by
    dsimp [w]
    rw [brillouinScalarFourier_box_symm]
  unfold freeMaxwellZ4QuadraticForm
  change ((2*Real.pi)^4)⁻¹ * ∫ q in brillouinZone4D,
    brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 (hypercubeBoxZ4 R)
      (planePlaquetteTest μ ν (fun _ => 1)) q) = _
  simp_rw [brillouinProjectedQuadratic_plane _ _ hmn]
  change ((2*Real.pi)^4)⁻¹ * (∫ q in brillouinZone4D,brillouinPlaneRatio μ ν q*w q) = _
  rw [brillouinWeightedPlane_integral_half w hwi hwc.measurable hwn hws,
    show ((2*Real.pi)^4)⁻¹ * ((1/2:ℝ)*(∫ q in brillouinZone4D,w q)) =
      (1/2:ℝ)*(((2*Real.pi)^4)⁻¹ * ∫ q in brillouinZone4D,w q) by ring]
  dsimp [w]
  rw [brillouinScalarFourier_parseval]
  congr 1
  simp only [one_pow,Finset.sum_const,nsmul_eq_mul,mul_one]
  unfold hypercubeBoxZ4
  rw [Fintype.card_piFinset]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow]
  have hc : ((Finset.Icc (-(R:ℤ)) R).card:ℤ) = (R:ℤ)+1-(-(R:ℤ)) :=
    Int.card_Icc_of_le _ _ (by omega)
  have hc' : ((Finset.Icc (-(R:ℤ)) R).card:ℝ) = 2*(R:ℝ)+1 := by
    exact_mod_cast (by omega : (Finset.Icc (-(R:ℤ)) R).card = 2*R+1)
  rw [hc']

theorem hypercubeBoxZ4_zero : hypercubeBoxZ4 0 = {0} := by
  ext x
  simp [hypercubeBoxZ4,Finset.mem_singleton,funext_iff]

theorem freeMaxwellZ4QuadraticForm_singleton {μ ν : Fin 4} (hmn : μ≠ν) :
    freeMaxwellZ4QuadraticForm {0} (planePlaquetteTest μ ν (fun _ => 1)) = (1/2:ℝ) := by
  simpa [hypercubeBoxZ4_zero] using freeMaxwellZ4QuadraticForm_box 0 hmn

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
