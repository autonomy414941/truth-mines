/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.SpinThree.DiracCurrent
public import TruthMines.Core.Geometry.Lorentzian.MetricIsometryNaturality
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The ordinary Witten boundary identity

This is the classical untwisted spinor energy and actual normal current,
in the canonical quaternionic three-dimensional model. See Chruściel,
*Lectures on Energy in General Relativity*, §3.2, (3.2.2), (3.2.13),
and (3.2.14), and Ginoux, *The Dirac Spectrum*, §8.8.
A smooth metric-preserving truncation carries the covariant
derivative by the genuine Koszul naturality theorem, so no
connection-intertwining or volume-flux identity is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.SpinThree

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "SmoothSpin" f => ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f

namespace FramedGeometry
variable (A : FramedGeometry E M)

/-- The true metric pairing of the ordinary Dirac current (twice
the usual Witten current) with any tangent vector. -/
theorem diracCurrent_pair (ψ : M → Spinor) (p : M) (n : TangentSpace I₀ p) :
    A.g.form p (A.diracCurrent ψ p) n =
      mvfderiv I₀ (spinNormSq ψ) p n +
        2 * ⟪symbol (A.component p n) * A.dirac ψ p,ψ p⟫ := by
  rw [A.metric_components]
  simp only [diracCurrent,A.component_fieldOf,currentComponent]
  have hd : (∑ i, dir (A.frame i) (spinNormSq ψ) p * A.component p n i) =
      mvfderiv I₀ (spinNormSq ψ) p n := by
    have h := congrArg (mvfderiv I₀ (spinNormSq ψ) p) (A.sum_component p n)
    simpa [dir,map_sum,map_smul,smul_eq_mul,mul_comm] using h
  have hb : (∑ i, ⟪cliff i * A.dirac ψ p,ψ p⟫ * A.component p n i) =
      ⟪symbol (A.component p n) * A.dirac ψ p,ψ p⟫ := by
    rw [symbol_component_sum,Finset.sum_mul,sum_inner]
    simp [smul_mul_assoc,real_inner_smul_left,mul_comm]
  rw [← hd,← hb]
  simp only [Fin.sum_univ_three]
  ring

/-- The ordinary Witten current is smooth for a smooth spinor. -/
theorem diracCurrent_smooth (ψ : M → Spinor) (hψ : SmoothSpin ψ) :
    CMDiff ∞ (T% (A.diracCurrent ψ)) :=
  A.fieldOf_smooth _ (A.currentComponent_smooth ψ hψ)

section CompactTruncation
open ManifoldDivergence
variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P]
  [IsManifold (𝓡∂ 3) ∞ P] [MeasurableSpace P] [BorelSpace P] [CompactSpace P] [T2Space P]
local notation "I∂" => 𝓡∂ 3
local notation "E∂" => EuclideanSpace ℝ (Fin 3)

/-- The classical integrated Witten identity on a compact smooth
metric-isometric truncation. The volume integrand is the full spinor
gradient norm minus the full Dirac norm plus the scalar-curvature
term. The boundary expression is the actual ambient Witten current
paired with the transported outward unit normal. The current's
smooth pullback and preservation of the Levi-Civita derivative are
proved, including for the source model with boundary.
The displayed factor 1/2 accounts for our doubled current. -/
theorem compact_witten_flux
    (g : PseudoRiemannianMetric I∂ P) (hR : IsRiemannian g)
    (cov : CovariantDerivative I∂ E∂ (TangentSpace I∂ : P → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0)
    (r : P → M) (hr : ContMDiff I∂ I₀ ∞ r)
    (hmetric : ∀ x v w, g.form x v w =
      A.g.form (r x) (mfderiv I∂ I₀ r x v) (mfderiv I∂ I₀ r x w))
    (ψ : M → Spinor) (hψ : SmoothSpin ψ) :
    (∫ x, A.gradientNormSq ψ (r x) - spinNormSq (A.dirac ψ) (r x) +
      A.scalarCurvature (r x) / 4 * spinNormSq ψ (r x) ∂(metricVolumeMeasure g)) =
      (1/2 : ℝ) * ∫ x, A.g.form (r x) (A.diracCurrent ψ (r x))
        (mfderiv I∂ I₀ r x (outwardUnitNormal g x)) ∂(boundaryMeasure g) := by
  let W := A.diracCurrent ψ
  let X := VectorField.mpullback I∂ I₀ r W
  have hW : CMDiff ∞ (T% W) := A.diracCurrent_smooth ψ hψ
  have hdim (x : P) : Module.finrank ℝ E∂ = Module.finrank ℝ E := by
    have h := Module.finrank_eq_card_basis (A.basis (r x))
    change Module.finrank ℝ E = Fintype.card (Fin 3) at h
    rw [h]
    simp
  have hinv (x : P) : (mfderiv I∂ I₀ r x).IsInvertible :=
    g.mfderiv_isInvertible_of_metric_isometry A.g r (hdim x) hmetric x
  have hW1 : CMDiff 1 (T% W) := hW.of_le (by simp)
  have hX : CMDiff 1 (T% X) :=
    hW1.mpullback_vectorField hr hinv (by simp)
  have hpush (x : P) : mfderiv I∂ I₀ r x (X x) = W (r x) :=
    (hinv x).self_apply_inverse _
  have hd (x : P) : NullOptics.expansion cov X x =
      2 * A.gradientNormSq ψ (r x) - 2 * spinNormSq (A.dirac ψ) (r x) +
        A.scalarCurvature (r x) / 2 * spinNormSq ψ (r x) := by
    have hWd : MDiffAt (T% W) (r x) := (hW (r x)).mdifferentiableAt (by simp)
    have he := g.divergence_mpullback_of_metric_isometry A.g r (hdim x) hmetric hr
      cov A.cov hc ht A.compatible A.torsionFree x W hWd
    change NullOptics.expansion cov X x = NullOptics.expansion A.cov W (r x) at he
    exact he.trans (A.unweighted_dirac_energy ψ hψ (r x))
  have hV : (∫ x, NullOptics.expansion cov X x ∂(metricVolumeMeasure g)) =
      ∫ x, 2 * A.gradientNormSq ψ (r x) - 2 * spinNormSq (A.dirac ψ) (r x) +
        A.scalarCurvature (r x) / 2 * spinNormSq ψ (r x) ∂(metricVolumeMeasure g) :=
    integral_congr_ae (Filter.Eventually.of_forall hd)
  have hb := global_divergence_theorem_of_leviCivita g
    (hasNonNullBoundary_of_isRiemannian g hR) cov hc ht hX
  have hbd : ∀ᵐ x ∂(boundaryMeasure g), I∂.IsBoundaryPoint x := by
    rw [ae_iff]
    exact boundaryMeasure_compl_boundary g
  have hnormal :
      (∫ x, boundarySign g x * g.form x (X x) (outwardUnitNormal g x) ∂(boundaryMeasure g)) =
        ∫ x, A.g.form (r x) (W (r x))
          (mfderiv I∂ I₀ r x (outwardUnitNormal g x)) ∂(boundaryMeasure g) := by
    apply integral_congr_ae
    filter_upwards [hbd] with x hx
    rw [boundarySign_eq_one_of_isRiemannian g hR hx,one_mul,hmetric,hpush]
  have h := hV.symm.trans (hb.trans hnormal)
  have he : (fun x : P => 2 * A.gradientNormSq ψ (r x) - 2 * spinNormSq (A.dirac ψ) (r x) +
        A.scalarCurvature (r x) / 2 * spinNormSq ψ (r x)) =
      fun x => 2 * (A.gradientNormSq ψ (r x) - spinNormSq (A.dirac ψ) (r x) +
        A.scalarCurvature (r x) / 4 * spinNormSq ψ (r x)) := by
    funext x
    ring
  rw [he,integral_const_mul] at h
  change _ = (1/2 : ℝ) * ∫ x, A.g.form (r x) (W (r x))
    (mfderiv I∂ I₀ r x (outwardUnitNormal g x)) ∂(boundaryMeasure g)
  linarith only [h]

end CompactTruncation
end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.SpinThree
end
