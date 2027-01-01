/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PlaquetteLawLaplace

/-! # Uniform integrability of all finite cylinder polynomials -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Finite support that retains repeated coordinate tests via their summed coefficients. -/
def coordinateTestSupport {m : ℕ} (pts : Fin m→PlaquetteIndexZ4) : Finset SiteZ4 :=
  Finset.univ.image fun i ↦ (pts i).1

def coordinateTestCoeff {m : ℕ} (pts : Fin m→PlaquetteIndexZ4) (w : Fin m→ℝ)
    (x : SiteZ4) (μ ν : Fin 4) : ℝ :=
  ∑ i,if pts i=(x,μ,ν) then w i else 0

theorem plaquettePairingZ4_coordinateTest {m : ℕ} (pts : Fin m→PlaquetteIndexZ4) (w : Fin m→ℝ)
    (F : PlaquetteConfigZ4) :
    plaquettePairingZ4 (coordinateTestSupport pts) (coordinateTestCoeff pts w) F=
      ∑ i,w i*plaquetteCoordinate (pts i) F := by
  classical
  unfold plaquettePairingZ4 coordinateTestCoeff
  simp_rw [Finset.sum_mul]
  have h (x : SiteZ4) :
      (∑ μ : Fin 4,∑ ν : Fin 4,∑ i : Fin m,
        (if pts i=(x,μ,ν) then w i else 0)*F x μ ν)=
      ∑ i : Fin m,∑ μ : Fin 4,∑ ν : Fin 4,
        (if pts i=(x,μ,ν) then w i else 0)*F x μ ν := by
    simp_rw [Finset.sum_comm (f := fun ν i ↦ (if pts i=(x,_,ν) then w i else 0)*F x _ ν)]
    rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (pts i).1]
  · rw [Finset.sum_eq_single (pts i).2.1]
    · rw [Finset.sum_eq_single (pts i).2.2]
      · simp [plaquetteCoordinate]
      · intro ν _ hν
        have hn : pts i ≠ ((pts i).1,(pts i).2.1,ν) := fun he ↦
          hν (congrArg (fun p : PlaquetteIndexZ4 ↦ p.2.2) he).symm
        rw [ite_eq_right hn,zero_mul]
      · simp
    · intro μ _ hμ
      apply Finset.sum_eq_zero
      intro ν _
      have hn : pts i ≠ ((pts i).1,μ,ν) := fun he ↦
        hμ (congrArg (fun p : PlaquetteIndexZ4 ↦ p.2.1) he).symm
      rw [ite_eq_right hn,zero_mul]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro μ _
    apply Finset.sum_eq_zero
    intro ν _
    have hn : pts i ≠ (x,μ,ν) := fun he ↦
      hx (congrArg (fun p : PlaquetteIndexZ4 ↦ p.1) he).symm
    rw [ite_eq_right hn,zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem plaquettePairingZ4_scale (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ)
    (r : ℝ) (F : PlaquetteConfigZ4) :
    plaquettePairingZ4 supp (fun x μ ν ↦ r*c x μ ν) F=r*plaquettePairingZ4 supp c F := by
  unfold plaquettePairingZ4
  simp_rw [mul_assoc,← Finset.mul_sum]

/-- Uniform exponential integrability is established for every finitely
supported tensor test, not only for the individual plaquettes. -/
def UniformPlaquetteLaplace (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4) : Prop :=
  ∀ (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ),
    ∃ C : NNReal,∀ n,(∫⁻ F,ENNReal.ofReal (Real.exp (plaquettePairingZ4 supp c F))
      ∂(μn n : Measure PlaquetteConfigZ4))≤C

theorem uniformPlaquetteLaplace_of_covariance_limit (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (V : ℕ→Finset SiteZ4→(SiteZ4→Fin 4→Fin 4→ℝ)→ℝ)
    (hV : ∀ supp c,Tendsto (fun n ↦ V n supp c) atTop (𝓝 (freeMaxwellZ4QuadraticForm supp c)))
    (hi : ∀ n supp c,Integrable (fun F ↦ Real.exp (plaquettePairingZ4 supp c F))
      (μn n : Measure PlaquetteConfigZ4))
    (hdom : ∀ n supp c,(∫ F,Real.exp (plaquettePairingZ4 supp c F)
      ∂(μn n : Measure PlaquetteConfigZ4))≤Real.exp ((1/2:ℝ)*V n supp c)) :
    UniformPlaquetteLaplace μn := by
  intro supp c
  have hb := Metric.isBounded_range_of_tendsto _ (hV supp c)
  obtain ⟨B,hB⟩ := hb.bddAbove
  refine ⟨⟨Real.exp ((1/2:ℝ)*B),Real.exp_nonneg _⟩,fun n ↦ ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n supp c) (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
  calc
    _ ≤ ENNReal.ofReal (Real.exp ((1/2:ℝ)*B)) := ENNReal.ofReal_le_ofReal
      ((hdom n supp c).trans (Real.exp_le_exp.mpr (by have := hB (Set.mem_range_self n); linarith)))
    _ ≤ _ := (ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg ((1/2:ℝ)*B))).le

theorem uniformPlaquetteLaplace_coordinates (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (hU : UniformPlaquetteLaplace μn) {m : ℕ} (pts : Fin m→PlaquetteIndexZ4)
    (w : Fin m→ℝ) :
    ∃ C : NNReal,∀ n,(∫⁻ F,ENNReal.ofReal (Real.exp (∑ i,w i*plaquetteCoordinate (pts i) F))
      ∂(μn n : Measure PlaquetteConfigZ4))≤C := by
  obtain ⟨C,hC⟩ := hU (coordinateTestSupport pts) (coordinateTestCoeff pts w)
  simp_rw [plaquettePairingZ4_coordinateTest] at hC
  exact ⟨C,hC⟩

theorem uniformPlaquetteLaplace_signed (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (hU : UniformPlaquetteLaplace μn) {m : ℕ} (pts : Fin m→PlaquetteIndexZ4)
    (ε : Fin m→Bool) :
    ∃ C : NNReal,∀ n,(∫⁻ F,ENNReal.ofReal (Real.exp (∑ i,if ε i then
      2*plaquetteCoordinate (pts i) F else -2*plaquetteCoordinate (pts i) F))
        ∂(μn n : Measure PlaquetteConfigZ4))≤C := by
  obtain ⟨C,hC⟩ := uniformPlaquetteLaplace_coordinates μn hU pts (fun i ↦ if ε i then 2 else -2)
  refine ⟨C,fun n ↦ ?_⟩
  simpa only [ite_mul] using hC n

theorem uniformPlaquetteLaplace_exists_subseq (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (hU : UniformPlaquetteLaplace μn) :
    ∃ (μ : ProbabilityMeasure PlaquetteConfigZ4) (φ : ℕ→ℕ),
      StrictMono φ ∧ Tendsto (fun n ↦ μn (φ n)) atTop (𝓝 μ) := by
  have h (p : PlaquetteIndexZ4) : ∃ C : NNReal,∀ n,
      (∫⁻ F,ENNReal.ofReal ((plaquetteCoordinate p F)^2) ∂(μn n : Measure PlaquetteConfigZ4))≤C := by
    obtain ⟨C,hC⟩ := uniform_monomial_secondMoment_bound μn
      (fun _ : Fin 1 ↦ plaquetteCoordinate p) (fun _ ↦ (continuous_plaquetteCoordinate p).measurable)
      (uniformPlaquetteLaplace_signed μn hU (fun _ : Fin 1 ↦ p))
    exact ⟨C,fun n ↦ by simpa using hC n⟩
  choose C hC using h
  apply plaquetteMeasure_exists_subseq μn (fun p ↦ 1+C p)
  intro n p
  have h : ∀ F,|plaquetteCoordinate p F|≤1+(plaquetteCoordinate p F)^2 := by
    intro F
    nlinarith [sq_abs (plaquetteCoordinate p F),sq_nonneg (|plaquetteCoordinate p F|-1/2)]
  refine (lintegral_mono fun F ↦ ENNReal.ofReal_le_ofReal (h F)).trans ?_
  simp_rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _),ENNReal.ofReal_one]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one ]
  simpa using add_le_add_left (hC p n) (1:ENNReal)

theorem weakLimit_all_plaquette_monomials (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn) (m : ℕ) (pts : Fin m→PlaquetteIndexZ4) :
    Integrable (fun F ↦ ∏ i,plaquetteCoordinate (pts i) F) (μ : Measure PlaquetteConfigZ4) ∧
      Tendsto (fun n ↦ ∫ F,∏ i,plaquetteCoordinate (pts i) F ∂(μn n : Measure PlaquetteConfigZ4))
        atTop (𝓝 (∫ F,∏ i,plaquetteCoordinate (pts i) F ∂(μ : Measure PlaquetteConfigZ4))) :=
  weakLimit_monomial μn μ hμ _ (fun i ↦ continuous_plaquetteCoordinate (pts i))
    (uniformPlaquetteLaplace_signed μn hU pts)

theorem weakLimit_plaquette_laplace (μn : ℕ→ProbabilityMeasure PlaquetteConfigZ4)
    (μ : ProbabilityMeasure PlaquetteConfigZ4) (hμ : Tendsto μn atTop (𝓝 μ))
    (hU : UniformPlaquetteLaplace μn) (supp : Finset SiteZ4) (c : SiteZ4→Fin 4→Fin 4→ℝ) :
    Integrable (fun F ↦ Real.exp (plaquettePairingZ4 supp c F)) (μ : Measure PlaquetteConfigZ4) ∧
      Tendsto (fun n ↦ ∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(μn n : Measure PlaquetteConfigZ4))
        atTop (𝓝 (∫ F,Real.exp (plaquettePairingZ4 supp c F) ∂(μ : Measure PlaquetteConfigZ4))) := by
  obtain ⟨C,hC⟩ := hU supp (fun x μ ν ↦ 2*c x μ ν)
  simp_rw [plaquettePairingZ4_scale] at hC
  exact weakLimit_laplace μn μ hμ _ (continuous_plaquettePairingZ4 supp c) C hC

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
