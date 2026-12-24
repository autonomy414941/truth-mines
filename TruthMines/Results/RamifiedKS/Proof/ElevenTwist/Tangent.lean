module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DeRham
public import TruthMines.Core.Geometry.Hodge.Semiregularity.TorusComparison
public import TruthMines.Core.Geometry.Hodge.ChernWeil.HolomorphicBundleCharts
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.TorusGraph

/-!
# Invariant forms and tangent maps on period tori

Identify the differential of a lifted homomorphism in the
covering atlas. This makes the comparison with the global
de Rham functor independent of a chart choice.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open TruthMines.MixedRamification.Graph
open scoped TensorProduct



attribute [local instance] torusChartedSpace torus_isRealManifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] {L : Submodule ℤ E} {K : Submodule ℤ F}
  [DiscreteTopology L] [DiscreteTopology K]

theorem real_smooth {g : ComplexTorus L → ComplexTorus K}
    (h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ω g) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g :=
  (contMDiffOn_univ.mp (nativeRealSmoothOn_of_complex h.contMDiffOn)).of_le (by simp)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem tangent_lift {g : ComplexTorus L → ComplexTorus K}
    (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (u : E →L[ℝ] F)
    (e : ∀ z, g (QuotientAddGroup.mk z) = QuotientAddGroup.mk (u z)) (x : ComplexTorus L) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x = u := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  let p := QuotientAddGroup.mk' L.toAddSubgroup
  let q := QuotientAddGroup.mk' K.toAddSubgroup
  have ep : g ∘ p = q ∘ u := funext e
  let D (v : E → ComplexTorus K) : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) v z
  let dg : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g (p z)
  let dp : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p z
  let dq : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) q (u z)
  let du : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) u z
  have hp : dp = ContinuousLinearMap.id ℝ E := torus_mfderiv_projection L z
  have hq : dq = ContinuousLinearMap.id ℝ F := torus_mfderiv_projection K (u z)
  have hu : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,F) u z u := u.hasFDerivAt.hasMFDerivAt
  have ha : D (g ∘ p) = dg.comp dp :=
    mfderiv_comp z (h.mdifferentiableAt (by simp)) ((torus_projection_smooth L).mdifferentiableAt
      (by simp))
  have hb : D (q ∘ u) = dq.comp du :=
    mfderiv_comp z ((torus_projection_smooth K).mdifferentiableAt (by simp)) hu.mdifferentiableAt
  rw [hp,ContinuousLinearMap.comp_id,ep] at ha
  rw [hq,ContinuousLinearMap.id_comp,show du = u from hu.mfderiv] at hb
  exact ha.symm.trans hb

open Semiregularity.Torus

def constantClosed (L : Submodule ℤ E) [DiscreteTopology L] {k : ℕ}
    (a : E [⋀^Fin k]→L[ℝ] ℂ) : ClosedForm E (ComplexTorus L) k :=
  ⟨invariant L a, LinearMap.mem_ker.mpr (invariant_closed L a)⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem pull_constant [FiniteDimensional ℝ E] {g : ComplexTorus L → ComplexTorus K}
    (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g) (u : E →L[ℝ] F)
    (e : ∀ z, g (QuotientAddGroup.mk z) = QuotientAddGroup.mk (u z))
    {k : ℕ} (a : F [⋀^Fin k]→L[ℝ] ℂ) :
    closedPull h k (constantClosed K a) = constantClosed L (a.compContinuousLinearMap u) := by
  apply Subtype.ext
  apply SmoothForm.ext
  funext x
  change ((invariant K a).field (g x) : F [⋀^Fin k]→L[ℝ] ℂ).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x : E →L[ℝ] F) =
      ((invariant L (a.compContinuousLinearMap u)).field x : E [⋀^Fin k]→L[ℝ] ℂ)
  rw [invariant_field,invariant_field,tangent_lift h u e]
  rfl

end

end TruthMines.ElevenTwist
