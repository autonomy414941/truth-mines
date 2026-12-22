module

public import TruthMines.Core.Geometry.Lorentzian.AtlasReference
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Smooth dependence of a connection expressed in a chart

In the chart centered at a point the actual chart differential is the tangent
bundle trivialization. In the Hom-bundle trivialization, a chart connection
therefore acts by the derivative of the field components plus its bilinear
coefficient field. Equality on a differentiable frame suffices to identify a
covariant derivative because its difference from another is tensorial.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle ContinuousLinearMap
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.AtlasConnection
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

theorem coordinateVelocity_smooth (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₀ M) (hY : ContMDiffAt I₀ (𝓘(ℝ,E)).tangent ∞ (fun q => TotalSpace.mk' E q (Y q)) p) :
    ContMDiffAt I₀ I₀ ∞ (coordinateVelocity c Y) p := by
  let X : TangentBundle I₀ M := TotalSpace.mk' E p (Y p)
  have hT : ContMDiffAt (𝓘(ℝ,E)).tangent (𝓘(ℝ,E)).tangent ∞ (tangentMap I₀ I₀ c) X :=
    (contMDiffAt_of_mem_maximalAtlas hc hp).contMDiffAt_tangentMap (by simp)
  have h2 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E I₀).contMDiffAt
    (x := tangentMap I₀ I₀ c X)
  let sec := fun q => TotalSpace.mk' E q (Y q)
  exact h2.comp (f := (tangentMap I₀ I₀ c) ∘ sec) p (hT.comp (f := sec) p hY)

/-- In the preferred chart the actual chart map on each tangent space is
precisely Mathlib's underlying tangent bundle trivialization. -/
theorem mvfderiv_chart_trivialization (p q : M) (hq : q ∈ (chartAt E p).source) :
    mvfderiv I₀ (chartAt E p) q = (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ q := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq]
  exact mfderiv_chartAt_eq_tangentCoordChange (I := I₀) hq

theorem derivative_in_preferred_coordinates (F : M → E) (p q : M) :
    inTangentCoordinates I₀ I₀ id F (mfderiv I₀ I₀ F) p q =
      (mvfderiv I₀ F q).comp ((trivializationAt E (TangentSpace I₀) p).symmL ℝ q) := by
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  rw [TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- In preferred coordinates the derivative terms carry exactly their
ordinary coordinates with no hidden Hessian or connection transformation. -/
theorem connection_in_preferred_coordinates (p q : M) (hq : q ∈ (chartAt E p).source)
    (Γ : M → E →L[ℝ] E →L[ℝ] E) (Y : PseudoRiemannianMetric.TangentField I₀ M) :
    inCoordinates E (TangentSpace I₀) E (TangentSpace I₀) p q p q
      (connectionFromCoefficients (chartAt E p) Γ Y q) =
    inTangentCoordinates I₀ I₀ id (coordinateVelocity (chartAt E p) Y)
      (mfderiv I₀ I₀ (coordinateVelocity (chartAt E p) Y)) p q +
    Γ q (coordinateVelocity (chartAt E p) Y q) := by
  let t := trivializationAt E (TangentSpace I₀) p
  have htq : q ∈ t.baseSet := hq
  let e := t.continuousLinearEquivAt ℝ q htq
  have hj : mvfderiv I₀ (chartAt E p) q = e.toContinuousLinearMap :=
    (mvfderiv_chart_trivialization p q hq).trans (t.coe_continuousLinearEquivAt_eq' htq).symm
  rw [inCoordinates_eq htq htq,derivative_in_preferred_coordinates]
  change e.toContinuousLinearMap.comp ((connectionFromCoefficients _ Γ Y q).comp e.symm.toContinuousLinearMap) = _
  have hv : t.symmL ℝ q = e.symm.toContinuousLinearMap := (t.symm_continuousLinearEquivAt_eq' htq).symm
  ext1 v
  unfold connectionFromCoefficients
  rw [hj,ContinuousLinearMap.inverse_equiv]
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [show (trivializationAt E (TangentSpace I₀) p).symmL ℝ q = e.symm.toContinuousLinearMap from hv]
  rfl

/-- A smooth coefficient field gives a smooth genuine endomorphism-valued
section when applied to a smooth tangent field, in the chart centered at p. -/
theorem connectionFromCoefficients_smooth_at (p : M) (Γ : M → E →L[ℝ] E →L[ℝ] E)
    (hΓ : ContMDiffAt I₀ 𝓘(ℝ,E →L[ℝ] E →L[ℝ] E) ∞ Γ p)
    (Y : PseudoRiemannianMetric.TangentField I₀ M) (hY : ContMDiffAt I₀ (𝓘(ℝ,E)).tangent ∞ (fun q => TotalSpace.mk' E q (Y q)) p) :
    ContMDiffAt I₀ ((𝓘(ℝ,E)).prod 𝓘(ℝ,E →L[ℝ] E)) ∞ (fun q =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun r : M => TangentSpace I₀ r →L[ℝ] TangentSpace I₀ r) q
        (connectionFromCoefficients (chartAt E p) Γ Y q)) p := by
  let c := chartAt E p
  have hV := coordinateVelocity_smooth c (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source E p) Y hY
  have hR := (hV.mfderiv_const (m := ∞) (by simp)).add (hΓ.clm_apply hV)
  apply (contMDiffAt_hom_bundle (IB := I₀) (IM := I₀) _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  apply hR.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds (mem_chart_source E p)] with q hq
  exact connection_in_preferred_coordinates p q hq Γ Y
end TruthMines.Core.Geometry.Lorentzian.AtlasConnection

open Bundle Set
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.AtlasConnection
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
theorem chartAction_frame (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (Γ : M → E →L[ℝ] E →L[ℝ] E) (p : M) (hp : p ∈ c.source) (u v : E) :
    mvfderiv I₀ c p (connectionFromCoefficients c Γ (AtlasChart.field c u) p (AtlasChart.field c v p)) = Γ p u v := by
  have h := coordinateVelocity_frame_derivative c hc p hp u
  have hu : coordinateVelocity c (AtlasChart.field c u) p = u := AtlasChart.push_field c hc u hp
  unfold connectionFromCoefficients
  rw [h,zero_add,hu]
  simp only [ContinuousLinearMap.comp_apply]
  rw [(mvfderiv_chart_isInvertible c hc hp).self_apply_inverse,
    show mvfderiv I₀ c p (AtlasChart.field c v p) = v from AtlasChart.push_field c hc v hp]

/-- The difference of two actual local covariant derivatives is tensorial:
at a point it suffices to compare their entries in a differentiable frame. -/
theorem operation_eq_of_frame {p : M} {U : Set M} (hp : p ∈ U)
    (A B : PseudoRiemannianMetric.TangentField I₀ M → (q : M) → TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q)
    (hA : IsCovariantDerivativeOn E A U) (hB : IsCovariantDerivativeOn E B U)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (s : ι → PseudoRiemannianMetric.TangentField I₀ M) (hb : ∀ i, b i = s i p)
    (hs : ∀ i, MDiffAt (T% (s i)) p) (h : ∀ i j, A (s j) p (s i p) = B (s j) p (s i p))
    (Y : PseudoRiemannianMetric.TangentField I₀ M) (hY : MDiffAt (T% Y) p) : A Y p = B Y p := by
  classical
  let δ := hA.difference hB p
  have onBasis (j i : ι) : δ (b j) (b i) = 0 := by
    rw [hb i,hb j]
    change (hA.difference hB p (s j p)) (s i p) = _
    rw [IsCovariantDerivativeOn.difference_apply hA hB hp (hs j)]
    exact sub_eq_zero.mpr (h i j)
  have row (j : ι) : (δ (b j)).toLinearMap = 0 := b.ext (onBasis j)
  have zero : δ.toLinearMap = 0 :=
    b.ext fun j => ContinuousLinearMap.ext fun v => DFunLike.congr_fun (row j) v
  have hd : δ (Y p) = 0 := DFunLike.congr_fun zero (Y p)
  apply sub_eq_zero.mp
  exact (IsCovariantDerivativeOn.difference_apply hA hB hp hY).symm.trans hd
end TruthMines.Core.Geometry.Lorentzian.AtlasConnection
