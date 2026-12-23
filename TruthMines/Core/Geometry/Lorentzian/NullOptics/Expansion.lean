module

public import TruthMines.Core.Geometry.Lorentzian.NullOptics.TraceRate

/-! # Optical expansion of an affine geodesic congruence -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics
open CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "Field" => PseudoRiemannianMetric.TangentField I M

/-- Expansion is the ordinary basis-independent trace of the actual
covariant derivative of the generator. -/
def expansion (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Field) (p : M) : ℝ := LinearMap.trace ℝ (TangentSpace I p) (D K p).toLinearMap

/-- For any smooth torsion-free connection and affine geodesic congruence
on an open set, the scalar derivative of its expansion is `-tr(B²)-Ric(K,K)`.
Both contractions and the scalar derivative here are the actual manifold
operations, not preassigned optical scalars from a comparison ODE. -/
theorem affine_expansion_rate (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (K : Field) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : CMDiff[U] ∞ (T% K)) (hg : ∀ q ∈ U, D K q (K q) = 0) :
    MDiffAt (expansion D K) p ∧
    mvfderiv I (expansion D K) p (K p) =
      -LinearMap.trace ℝ (TangentSpace I p) ((D K p).toLinearMap * (D K p).toLinearMap) -
      ricciTensor D hs ht p (K p) (K p) := by
  have hKn := (hK.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hA := covAction_mdifferentiable D hU (hs U hU) hp K hK
  have hacc : MDiffAt (T% (along D K K)) p := hA.clm_bundle_apply hKn
  have hz : D (along D K K) p = 0 := by
    have he : along D K K =ᶠ[𝓝 p] 0 := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hg q hq
    have eq := D.isCovariantDerivativeOn.congr_of_eventuallyEq hacc
      (mdifferentiableAt_zeroSection ..) Filter.univ_mem he
    exact eq.trans D.isCovariantDerivativeOnUniv.zero
  let B := (D K p).toLinearMap
  let R := (firstEndomorphism D p K K hA).toLinearMap
  let L : TangentSpace I p →ₗ[ℝ] TangentSpace I p := -(B * B) - R
  have gL (X : Field) (hX : MDiffAt (T% X) p) :
      L (X p) = D (fun q => D K q (X q)) p (K p) - D K p (D X p (K p)) := by
    have e := covariant_optical_riccati D ht X K p hX hKn
    have er := firstEndomorphism_apply D p X K K hA hX
    change -(D K p (D K p (X p))) - firstEndomorphism D p K K hA (X p) = _
    rw [er]
    change _ = D (along D X K) p (K p) - D K p (along D K X p)
    simpa only [hz, ContinuousLinearMap.zero_apply, zero_sub] using e.symm
  have smooth := (hs U hU).contMDiff (σ := K) hK
  have first := intrinsic_trace_rate D (K p) (fun q => D K q)
    ((smooth.contMDiffAt (hU.mem_nhds hp)).of_le (by simp)) L gL
  refine ⟨first.1, ?_⟩
  rw [ricciTensor_on_fields D hs ht hU hp K K hK hK]
  change mvfderiv I _ p (K p) = -LinearMap.trace ℝ _ (B * B) - LinearMap.trace ℝ _ R
  exact first.2.trans (by simp [L])

end TruthMines.Core.Geometry.Lorentzian.NullOptics
