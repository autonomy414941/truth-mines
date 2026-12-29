module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Haar
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.IncidentWeight
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeUniqueness

/-!
# Half-weights and crossing Wilson kernels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology ComplexOrder

section
variable {i : Fin 3} {G : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G]
  {μ : Measure (LinkField G)} {w : LinkField G → ℝ}

/-- Multiplying by a pair of reflected half-weights preserves positivity. -/
theorem PositiveWeight.halves (hw : PositiveWeight i μ w)
    {f : LinkField G → ℝ} (hc : Continuous f) (hd : DependsOn f (positive i)) :
    PositiveWeight i μ (fun u => w u * (f u * f (mirror i u))) := by
  intro F hF hFd
  have hp := hw (fun u => (f u : ℂ) * F u) ((Complex.continuous_ofReal.comp hc).mul hF)
    (by intro u v he; simp only [hd he, hFd he])
  convert hp using 1
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring
end

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open WilsonTransfer

variable {N : ℕ} {β : ℝ} {i : Fin 3} {μ : Measure (InfiniteGaugeConfig N)} [IsFiniteMeasure μ]

/-- A Wilson kinetic coupling of any finite list of paths to the reflected
list preserves positivity. Integrate the existing uniformly summable
square expansion against an arbitrary previous weight. -/
theorem PositiveWeight.paths {w : InfiniteGaugeConfig N → ℝ} (hw : PositiveWeight i μ w)
    (hc : Continuous w) {E : Type} [Fintype E] (hβ : 0 ≤ β)
    {A : InfiniteGaugeConfig N → E → SUN N} (hA : Continuous A)
    (hd : DependsOn A (positive i)) :
    PositiveWeight i μ (fun u => w u * Real.exp (-β * wilsonKernelEnergy (A u) (A (mirror i u)))) := by
  let := TopologicalSpace.metrizableSpaceMetric (InfiniteGaugeConfig N)
  intro F hF hFd
  obtain ⟨J, a, b, ha, hb, -, hk⟩ := wilsonKernelSquareExpansion hβ (1 : C(E → SUN N, ℂ))
  let B (j : J) : C(InfiniteGaugeConfig N, ℂ) := (b j).comp ⟨A,hA⟩
  let f (j : J) : C(InfiniteGaugeConfig N, ℂ) :=
    (a j : ℂ) • (B j * star ((B j).comp ⟨mirror i, continuous_mirror i⟩))
  let g : C(InfiniteGaugeConfig N, ℂ) :=
    ⟨fun u => (w u : ℂ) * (star (F (mirror i u)) * F u),
      (Complex.continuous_ofReal.comp hc).mul ((hF.comp (continuous_mirror i)).star.mul hF)⟩
  have hs : Summable f := by
    refine Summable.of_norm_bounded hb fun j => (ContinuousMap.norm_le _ ?_).2 ?_
    · exact mul_nonneg (ha j) (sq_nonneg _)
    intro u
    change ‖(a j : ℂ) * (b j (A u) * star (b j (A (mirror i u))))‖ ≤ _
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (ha j), sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((b j).norm_coe_le_norm _)
      ((b j).norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)) (ha j)
  have he (u : InfiniteGaugeConfig N) :
      (∑' j, f j) u = (Real.exp (-β * wilsonKernelEnergy (A u) (A (mirror i u))) : ℂ) := by
    rw [← ContinuousMap.tsum_apply hs]
    simpa [f, B] using (hk (A u) (A (mirror i u))).tsum_eq
  have hpos : 0 ≤ integralFunctional μ ((∑' j, f j) * g) := by
    refine ((integralFunctional μ).hasSum (hs.hasSum.mul_right g)).nonneg fun j => ?_
    have hj := hw (fun u => B j u * F u) ((B j).continuous.mul hF) (by
      intro u v huv
      simp only [B, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hd huv, hFd huv])
    have hp := smul_nonneg (ha j) hj
    rw [Complex.real_smul, ← integral_const_mul] at hp
    rw [integralFunctional_apply]
    convert hp using 1
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    simp only [f, g, ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.star_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul, star_mul]
    ring
  rw [integralFunctional_apply] at hpos
  convert hpos using 1
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [ContinuousMap.mul_apply, he, Complex.ofReal_mul, g, ContinuousMap.coe_mk]
  ring

end TruthMines.LatticeSpectralCondition.Wilson
