/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.PeriodicSmallFieldGaussian
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.GaussianModes

/-!
# Exact Gaussian reference for the small-field Wilson comparison

Diagonalize the actual periodic lattice coboundary, with its gauge and
harmonic zero modes, in the same coordinates used for Haar substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Finset Set WithLp
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped ENNReal BigOperators

private theorem measurePreserving_curry_volume (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) := by
  let e := MeasurableEquiv.curry ι κ ℝ
  have hs : MeasurePreserving e.symm := by
    refine ⟨e.symm.measurable, ?_⟩
    change (Measure.pi fun _ : ι => (volume : Measure (κ → ℝ))).map e.symm =
      Measure.pi (fun _ : ι × κ => (volume : Measure ℝ))
    refine (Measure.pi_eq ?_).symm
    intro s hs
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs)]
    have hh : e.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      exact Prod.forall
    rw [hh, Measure.pi_pi]
    simp_rw [show (volume : Measure (κ → ℝ)) = Measure.pi (fun _ : κ => volume) from rfl,
      Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun q : ι × κ => (volume : Measure ℝ) (s q))).symm
  exact hs.symm

abbrev PeriodicChartEuclidean (N : ℕ) (L : Fin 4 → ℕ) :=
  EuclideanSpace ℝ (Link4D L × Fin (N ^ 2 - 1))

abbrev PeriodicPlaquetteEuclidean (N : ℕ) (L : Fin 4 → ℕ) :=
  EuclideanSpace ℝ (Plaquette4D L × Fin (N ^ 2 - 1))

def chartUnflatten {N : ℕ} {L : Fin 4 → ℕ}
    (x : PeriodicChartEuclidean N L) : PeriodicChartField N L := fun e a => x (e, a)

/-- The actual oriented lattice coboundary, in Hilbert-space coordinates. -/
noncomputable def periodicCoboundaryCLM (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    PeriodicChartEuclidean N L →L[ℝ] PeriodicPlaquetteEuclidean N L :=
  (show PeriodicChartEuclidean N L →ₗ[ℝ] PeriodicPlaquetteEuclidean N L from
    { toFun := fun x => WithLp.toLp 2 fun q =>
        periodicCoordinateCoboundary (chartUnflatten x) q.1 q.2
      map_add' := by
        intro x y
        ext q
        change periodicCoordinateCoboundary (fun e a => (x + y) (e, a)) q.1 q.2 =
          periodicCoordinateCoboundary (chartUnflatten x) q.1 q.2 +
            periodicCoordinateCoboundary (chartUnflatten y) q.1 q.2
        simp only [periodicCoordinateCoboundary, chartUnflatten, Pi.add_apply, Pi.sub_apply,
          PiLp.add_apply]
        abel
      map_smul' := by
        intro r x
        ext q
        change periodicCoordinateCoboundary (fun e a => (r • x) (e, a)) q.1 q.2 =
          r * periodicCoordinateCoboundary (chartUnflatten x) q.1 q.2
        simp only [periodicCoordinateCoboundary, chartUnflatten, Pi.add_apply, Pi.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring }).toContinuousLinearMap

private theorem norm_sq_periodicCoboundaryCLM {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x : PeriodicChartEuclidean N L) :
    ‖periodicCoboundaryCLM N L x‖ ^ 2 =
      ∑ p : Plaquette4D L, chartSq (periodicCoordinateCoboundary (chartUnflatten x) p) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [chartSq]
  convert Fintype.sum_prod_type
    (fun q : Plaquette4D L × Fin (N ^ 2 - 1) =>
      periodicCoordinateCoboundary (chartUnflatten x) q.1 q.2 ^ 2) using 1
  rfl

/-- The global quadratic reference used in the Haar comparison has true
normal coordinates. Positive modes give the standard centered normal law,
whereas zero modes stay Lebesgue. The result applies to the same measurable
cutoff/observables as the small-field Wilson theorem. -/
theorem periodic_gaussian_reference_modes (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    ∃ (lam : Fin (Module.finrank ℝ (PeriodicChartEuclidean N L)) → ℝ)
      (T : (Fin (Module.finrank ℝ (PeriodicChartEuclidean N L)) → ℝ) ≃ᵐ PeriodicChartField N L),
      (∀ i, 0 ≤ lam i) ∧ MeasurePreserving T ∧
      ∀ β : ℝ, 0 ≤ β →
        ∀ (D : Set (PeriodicChartField N L)), MeasurableSet D →
        ∀ (F : PeriodicChartField N L → ℝ≥0∞), Measurable F →
        (∫⁻ x in D, periodicGaussianWeight β x * F x ∂volume) =
          ENNReal.ofReal (∏ i, normalModeMass (β / (2 * (N : ℝ)) * lam i)) *
            ∫⁻ y in T ⁻¹' D, F (T y) ∂Measure.pi
              (fun i => normalModeMeasure (β / (2 * (N : ℝ)) * lam i)) := by
  obtain ⟨lam, T₀, hlam, hT₀, hq⟩ := exists_nonnegative_norm_sq_modes (periodicCoboundaryCLM N L)
  let e : PeriodicChartEuclidean N L ≃ᵐ PeriodicChartField N L :=
    (MeasurableEquiv.toLp 2 (Link4D L × Fin (N ^ 2 - 1) → ℝ)).symm.trans
      (MeasurableEquiv.curry (Link4D L) (Fin (N ^ 2 - 1)) ℝ)
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_ofLp _).trans (measurePreserving_curry_volume _ _)
  let T := T₀.trans e
  have hT : MeasurePreserving T := hT₀.trans he
  refine ⟨lam, T, hlam, hT, ?_⟩
  intro β hβ D hD F hF
  have hva (i : Fin (Module.finrank ℝ (PeriodicChartEuclidean N L))) :
      0 ≤ β / (2 * (N : ℝ)) * lam i := mul_nonneg (div_nonneg hβ (by positivity)) (hlam i)
  have hQ (y : Fin (Module.finrank ℝ (PeriodicChartEuclidean N L)) → ℝ) :
      periodicQuadraticAction β (T y) = ∑ i, (β / (2 * (N : ℝ)) * lam i) * (y i) ^ 2 := by
    change β / (2 * (N : ℝ)) * (∑ p : Plaquette4D L,
      chartSq (periodicCoordinateCoboundary (chartUnflatten (T₀ y)) p)) = _
    rw [← norm_sq_periodicCoboundaryCLM (N := N) (L := L), hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  exact gaussian_lintegral_from_modes T hT _ hva (periodicQuadraticAction β) hQ D hD F hF

/-- Constant direction fields are actual zero modes on every periodic torus. -/
theorem periodic_quadratic_action_direction_constant {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (v : Fin 4 → SUNChartVector N) :
    periodicQuadraticAction (L := L) β (fun e => v e.2) = 0 := by
  unfold periodicQuadraticAction
  have h (p : Plaquette4D L) : periodicCoordinateCoboundary (fun e => v e.2) p = 0 := by
    unfold periodicCoordinateCoboundary
    abel
  simp [h, chartSq]


/-- The full downstream form: a cutoff integral of the actual Wilson
Boltzmann weight is sandwiched by one mixed Gaussian–Lebesgue integral
with the exact product normalizer, at an explicit multiplicative cost.
This statement allows a non-product window and a non-product observable. -/
theorem exists_periodic_wilson_mixed_gaussian_comparison {N : ℕ} (hN : 2 ≤ N) :
    ∃ (r c C : ℝ) (V : Set (SUN N)) (Φ : SUN N → SUNChartVector N),
      0 < r ∧ 0 < c ∧ 0 < C ∧ IsOpen V ∧ Continuous Φ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
        ∃ (lam : Fin (Module.finrank ℝ (PeriodicChartEuclidean N L)) → ℝ)
          (T : (Fin (Module.finrank ℝ (PeriodicChartEuclidean N L)) → ℝ) ≃ᵐ
            PeriodicChartField N L),
          (∀ i, 0 ≤ lam i) ∧ MeasurePreserving T ∧
          ∀ (β ρ : ℝ), 0 ≤ β → 0 ≤ ρ → ρ < r →
          ∀ (D : Set (PeriodicChartField N L)), MeasurableSet D →
          (∀ x ∈ D, ∀ e, chartSq (x e) ≤ ρ ^ 2) →
          ∀ (F : GaugeConfig N L → ℝ≥0∞), Measurable F →
          let Uset : Set (GaugeConfig N L) :=
            ((fun U e => Φ (U e)) ⁻¹' D) ∩ Set.univ.pi (fun _ => V)
          let W := ∫⁻ U in Uset, ENNReal.ofReal (boltzmannWeight β U) * F U ∂configHaar N L
          let a := fun i => β / (2 * (N : ℝ)) * lam i
          let G := ENNReal.ofReal (∏ i, normalModeMass (a i)) *
              ∫⁻ y in T ⁻¹' D, F (periodicExpChart (by omega : 1 ≤ N) (T y))
                ∂Measure.pi (fun i => normalModeMeasure (a i))
          let δ := periodicSmallFieldError (L := L) C β ρ
          let κ := c ^ Fintype.card (Link4D L)
          ENNReal.ofReal (κ * Real.exp (-δ)) * G ≤ W ∧
            W ≤ ENNReal.ofReal (κ * Real.exp δ) * G := by
  obtain ⟨r, c, C, V, Φ, hr, hc, hC, hV, hΦ, hw⟩ :=
    exists_periodic_wilson_smallField_integral hN
  refine ⟨r, c, C, V, Φ, hr, hc, hC, hV, hΦ, ?_⟩
  intro L _
  obtain ⟨lam, T, hlam, hT, hg⟩ := periodic_gaussian_reference_modes N L
  refine ⟨lam, T, hlam, hT, ?_⟩
  intro β ρ hβ hρ hrρ D hD hDR F hF
  have hψ : Measurable (periodicExpChart (by omega : 1 ≤ N) :
      PeriodicChartField N L → GaugeConfig N L) :=
    Measurable.of_eval fun e => (continuous_sunExpCoord (by omega : 1 ≤ N)).measurable.comp
      (measurable_pi_apply e)
  have hm : Measurable (fun x : PeriodicChartField N L =>
      F (periodicExpChart (by omega : 1 ≤ N) x)) := hF.comp hψ
  have H := hw L β ρ hρ hrρ D hD hDR F hF
  dsimp only at H ⊢
  rwa [hg β hβ D hD _ hm] at H


/-- With a bounded cutoff of positive Lebesgue volume, the quadratic
reference has a genuinely positive and finite restricted partition mass.
No positivity of the precision on the full periodic space is needed. -/
theorem periodic_gaussian_cutoff_mass {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (hβ : 0 ≤ β) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (D : Set (PeriodicChartField N L))
    (hV : 0 < volume D) (hDR : ∀ x ∈ D, ∀ e, chartSq (x e) ≤ ρ ^ 2) :
    0 < (∫⁻ x in D, periodicGaussianWeight β x ∂volume) ∧
      (∫⁻ x in D, periodicGaussianWeight β x ∂volume) < ∞ := by
  have hB : D ⊆ Metric.closedBall (0 : PeriodicChartField N L) ρ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hρ]
    intro e
    rw [pi_norm_le_iff_of_nonneg hρ]
    intro a
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hρ, sq_abs]
    exact (Finset.single_le_sum (fun b _ => sq_nonneg (x e b)) (Finset.mem_univ a)).trans
      (hDR x hx e)
  have hmass : volume D < ∞ := (measure_mono hB).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hupper (x : PeriodicChartField N L) : periodicGaussianWeight β x ≤ 1 := by
    rw [periodicGaussianWeight, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    unfold periodicQuadraticAction chartSq
    exact neg_nonpos.mpr (mul_nonneg (div_nonneg hβ (by positivity))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  constructor
  · apply pos_iff_ne_zero.mpr
    intro hz
    have hzero := (lintegral_eq_zero_iff (measurable_periodicGaussianWeight (N := N) (L := L) β)).mp hz
    have hfalse : ∀ᵐ _x ∂(volume : Measure (PeriodicChartField N L)).restrict D, False := by
      filter_upwards [hzero] with x hx
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))) hx
    have hv0 := (ae_iff.mp hfalse)
    exact hV.ne' (by simpa [Measure.restrict_apply_univ] using hv0)
  · exact (lintegral_mono hupper).trans_lt (by simpa using hmass)

end TruthMines.YangMills4DPlaquetteCorrelationLength
