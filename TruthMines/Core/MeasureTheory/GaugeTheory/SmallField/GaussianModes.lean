/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Gaussian mode integration with explicitly retained zero modes

The weight of a nonnegative diagonal quadratic form is exactly a product
of Lebesgue measures in flat coordinates and centered Gaussian measures in
positive coordinates, multiplied by the product of scalar normalizers.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal BigOperators NNReal

/-- Probability variance in a mode of positive quadratic coefficient. -/
noncomputable def positiveModeVariance (a : ℝ) (ha : 0 < a) : ℝ≥0 :=
  ⟨(2 * a)⁻¹, by positivity⟩

/-- The reference measure of a mode, normalized only if its quadratic
coefficient is positive. -/
noncomputable def normalModeMeasure (a : ℝ) : Measure ℝ :=
  if ha : 0 < a then gaussianReal 0 (positiveModeVariance a ha) else volume

/-- The exact mass factor for a positive Gaussian mode; a flat mode
keeps its entire Lebesgue factor rather than an infinite mass constant. -/
noncomputable def normalModeMass (a : ℝ) : ℝ :=
  if 0 < a then Real.sqrt (Real.pi / a) else 1

theorem normalModeMass_pos (a : ℝ) : 0 < normalModeMass a := by
  unfold normalModeMass
  split
  · exact Real.sqrt_pos.mpr (div_pos Real.pi_pos ‹0 < a›)
  · exact zero_lt_one

instance normalModeMeasure_sigmaFinite (a : ℝ) : SigmaFinite (normalModeMeasure a) := by
  unfold normalModeMeasure
  split <;> infer_instance

private theorem one_gaussian_mode {a : ℝ} (ha : 0 ≤ a) :
    (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (Real.exp (-a * x ^ 2))) =
      ENNReal.ofReal (normalModeMass a) • normalModeMeasure a := by
  by_cases hp : 0 < a
  · let v := positiveModeVariance a hp
    have hv0 : 0 < (v : ℝ) := inv_pos.mpr (mul_pos (by norm_num) hp)
    have hv : v ≠ 0 := by exact_mod_cast hv0.ne'
    have hv2 : 2 * (v : ℝ) = a⁻¹ := by
      change 2 * (2 * a)⁻¹ = a⁻¹
      field_simp
    have he (t : ℝ) : -(t - 0) ^ 2 / (2 * (v : ℝ)) = -a * t ^ 2 := by
      rw [hv2, div_eq_mul_inv, inv_inv, sub_zero]
      ring
    have hvc : 2 * Real.pi * (v : ℝ) = Real.pi / a := by
      rw [show 2 * Real.pi * (v : ℝ) = Real.pi * (2 * (v : ℝ)) by ring, hv2,
        div_eq_mul_inv]
    unfold normalModeMass normalModeMeasure
    rw [dite_eq_left hp, ite_eq_left hp, gaussianReal_of_var_ne_zero _ hv,
      ← withDensity_smul _ (measurable_gaussianPDF 0 v)]
    congr 1
    funext t
    simp only [gaussianPDF_def, gaussianPDFReal_def, Pi.smul_apply, smul_eq_mul, he, hvc]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    have hx : Real.sqrt (Real.pi / a) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos Real.pi_pos hp)).ne'
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  · have hz : a = 0 := le_antisymm (le_of_not_gt hp) ha
    subst a
    simp [normalModeMass, normalModeMeasure]

private theorem lintegral_product_weights_fin {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → X, (∏ i, f i (x i)) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fprod : Measurable (fun x : Fin (n + 1) → X => ∏ i, f i (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have hrest : Measurable (fun x : Fin n → X => ∏ i : Fin n, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    calc
      _ = ∫⁻ x : X × (Fin n → X), f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
        rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm).lintegral_comp fprod]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ x, f 0 x ∂μ) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ := by
        rw [lintegral_prod_mul (hf 0).aemeasurable hrest.aemeasurable, ih _ (fun i => hf i.succ)]
      _ = _ := by rw [Fin.prod_univ_succ]

private theorem diagonal_gaussian_measure {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (-∑ i, a i * (x i) ^ 2))) =
      ENNReal.ofReal (∏ i, normalModeMass (a i)) •
        Measure.pi (fun i => normalModeMeasure (a i)) := by
  classical
  let f (i : Fin n) (x : ℝ) := ENNReal.ofReal (Real.exp (-a i * x ^ 2))
  have hf (i : Fin n) : Measurable (f i) := by
    have h : Continuous (fun x : ℝ => Real.exp (-a i * x ^ 2)) := by fun_prop
    exact h.measurable.ennreal_ofReal
  have heq (i : Fin n) : (volume : Measure ℝ).withDensity (f i) =
      ENNReal.ofReal (normalModeMass (a i)) • normalModeMeasure (a i) := one_gaussian_mode (ha i)
  have hs (i : Fin n) : SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := by
    by_cases h : 0 < a i
    · rw [heq, normalModeMeasure, dite_eq_left h]
      let : IsFiniteMeasure (ENNReal.ofReal (normalModeMass (a i)) •
          gaussianReal 0 (positiveModeVariance (a i) h)) :=
        ⟨by rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
      infer_instance
    · have hz : a i = 0 := le_antisymm (le_of_not_gt h) (ha i)
      simpa [f, hz] using (inferInstance : SigmaFinite (volume : Measure ℝ))
  let : ∀ i : Fin n, SigmaFinite ((volume : Measure ℝ).withDensity (f i)) := hs
  have hπ : Measure.pi (fun i => (volume : Measure ℝ).withDensity (f i)) =
        (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i, f i (x i)) := by
    refine Measure.pi_eq fun s hs₁ => ?_
    rw [withDensity_apply _ (.univ_pi hs₁), ← lintegral_indicator (.univ_pi hs₁)]
    have hind (x : Fin n → ℝ) :
        (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x =
          ∏ i, (s i).indicator (f i) (x i) := by
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (Set.mem_univ_pi.mp hx i) _).symm
      · rw [Set.indicator_of_notMem hx]
        have hh : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi, not_forall] using hx
        obtain ⟨i, hi⟩ := hh
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
    simp_rw [hind]
    change (∫⁻ x, (∏ i, (s i).indicator (f i) (x i)) ∂Measure.pi
      (fun _ : Fin n => (volume : Measure ℝ))) = _
    rw [lintegral_product_weights_fin _ _ (fun i => (hf i).indicator (hs₁ i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [withDensity_apply _ (hs₁ i), lintegral_indicator (hs₁ i)]
  have hp (x : Fin n → ℝ) : ENNReal.ofReal (Real.exp (-∑ i, a i * (x i) ^ 2)) =
      ∏ i : Fin n, f i (x i) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    · simp [f]
    · exact fun i _ => (Real.exp_pos _).le
  simp_rw [hp]
  rw [← hπ]
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (normalModeMass_pos (a i)).le)]
  simp only [heq, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]


open scoped RealInnerProductSpace

/-- Spectral coordinates of a true finite-dimensional quadratic form
`x ↦ ‖d x‖²`. The zero modes are not dropped. -/
theorem exists_nonnegative_norm_sq_modes {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (d : E →L[ℝ] F) :
    ∃ (lam : Fin (Module.finrank ℝ E) → ℝ)
      (T : (Fin (Module.finrank ℝ E) → ℝ) ≃ᵐ E),
      (∀ i, 0 ≤ lam i) ∧ MeasurePreserving T ∧
      ∀ y, ‖d (T y)‖ ^ 2 = ∑ i, lam i * (y i) ^ 2 := by
  let A := d.adjoint ∘L d
  have hAs : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have h := hAs.isSymmetric
  let b := h.eigenvectorBasis rfl
  let lam := h.eigenvalues rfl
  let e := MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)
  let T := e.trans b.measurableEquiv.symm
  have hT : MeasurePreserving T := (PiLp.volume_preserving_toLp _).trans b.measurePreserving_repr_symm
  refine ⟨lam, T, ?_, hT, ?_⟩
  · intro i
    have hi : A (b i) = lam i • b i := h.apply_eigenvectorBasis rfl i
    have hh : ‖d (b i)‖ ^ 2 = ⟪b i, A (b i)⟫ := d.apply_norm_sq_eq_inner_adjoint_right _
    rw [hi, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one] at hh
    rw [← hh]
    exact sq_nonneg _
  · intro y
    let u := T y
    have huy (i : Fin (Module.finrank ℝ E)) : b.repr u i = y i := by
      change b.repr (b.repr.symm (WithLp.toLp 2 y)) i = y i
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hAu (i : Fin (Module.finrank ℝ E)) : b.repr (A u) i = lam i * b.repr u i :=
      h.eigenvectorBasis_apply_self_apply rfl u i
    calc
      ‖d u‖ ^ 2 = ⟪u, A u⟫ := d.apply_norm_sq_eq_inner_adjoint_right _
      _ = ⟪b.repr u, b.repr (A u)⟫ := (b.repr.inner_map_map _ _).symm
      _ = _ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hAu, huy, RCLike.inner_apply]
        simp
        ring

/-- Once the quadratic form is expressed in an orthogonal chart, the
Gaussian normalizer factors exactly, even for non-product cutoffs. -/
theorem gaussian_lintegral_from_modes {n : ℕ} {X : Type*} [MeasureSpace X]
    (T : (Fin n → ℝ) ≃ᵐ X) (hT : MeasurePreserving T)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (Q : X → ℝ)
    (hQ : ∀ y, Q (T y) = ∑ i, a i * (y i) ^ 2)
    (D : Set X) (hD : MeasurableSet D) (F : X → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in D, ENNReal.ofReal (Real.exp (-Q x)) * F x ∂volume) =
      ENNReal.ofReal (∏ i, normalModeMass (a i)) *
        ∫⁻ y in T ⁻¹' D, F (T y) ∂Measure.pi (fun i => normalModeMeasure (a i)) := by
  classical
  let g (y : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-∑ i, a i * (y i) ^ 2))
  have hg : Measurable g := by
    have hc : Continuous (fun y : Fin n → ℝ => Real.exp (-∑ i, a i * (y i) ^ 2)) := by fun_prop
    exact hc.measurable.ennreal_ofReal
  let f : (Fin n → ℝ) → ℝ≥0∞ := (T ⁻¹' D).indicator (F ∘ T)
  have hpre : MeasurableSet (T ⁻¹' D) := T.measurable hD
  have hf : Measurable f := (hF.comp T.measurable).indicator hpre
  rw [← lintegral_indicator hD,
    MeasurePreserving.lintegral_map_equiv (D.indicator fun x => ENNReal.ofReal (Real.exp (-Q x)) * F x) T hT]
  have heq (y : Fin n → ℝ) :
      D.indicator (fun x => ENNReal.ofReal (Real.exp (-Q x)) * F x) (T y) =
        (g * f) y := by
    by_cases hy : T y ∈ D
    · have hy' : y ∈ T ⁻¹' D := hy
      simp [f, g, hQ, Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : y ∉ T ⁻¹' D := hy
      simp [f, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  simp_rw [heq]
  rw [← lintegral_withDensity_eq_lintegral_mul _ hg hf, diagonal_gaussian_measure a ha,
    lintegral_smul_measure, ← lintegral_indicator hpre]
  rfl

end TruthMines.Core.MeasureTheory.GaugeTheory
