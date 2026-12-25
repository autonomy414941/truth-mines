module

public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Frames and derivatives for every chart in the maximal smooth atlas
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Core.Geometry.Lorentzian.ChartFrame
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem constVector_mdifferentiable (v : E) (x : E) : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent
    (fun q : E => TotalSpace.mk' E (E := TangentSpace I₀) q v) x := by
  have co : ContDiffAt ℝ 1 (Function.const E v) x := contDiffAt_const
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr co).mdifferentiableAt one_ne_zero

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem constVector_bracket (v w : E) : VectorField.mlieBracket I₀ (Function.const E v) (Function.const E w) = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  ext x
  change (fderivWithin ℝ (fun _ : E => w) Set.univ x) v - (fderivWithin ℝ (fun _ : E => v) Set.univ x) w = 0
  simp

end TruthMines.Core.Geometry.Lorentzian.ChartFrame

open TruthMines.Core.Geometry.Lorentzian.ChartFrame
namespace TruthMines.Core.Geometry.Lorentzian.AtlasChart
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable (e : OpenPartialHomeomorph M E)

/-- Pull back a constant model vector through this actual atlas chart. -/
def field (v : E) : (q : M) → TangentSpace I₀ q :=
  VectorField.mpullback I₀ I₀ e (Function.const E v)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem deriv_invertible (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ e.source) :
    (mfderiv I₀ I₀ e p).IsInvertible := by
  have he1 : e ∈ IsManifold.maximalAtlas I₀ 1 M := IsManifold.maximalAtlas_subset_of_le (by simp) he
  exact isInvertible_mfderiv_extend he1 hp

theorem field_smooth (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) (u : E) {p : M} (hp : p ∈ e.source) :
    ContMDiffAt I₀ (𝓘(ℝ,E)).tangent ∞ (fun q => TotalSpace.mk' E q (field e u q)) p := by
  have hh : ContDiffAt ℝ ∞ (Function.const E u) (e p) := contDiffAt_const
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hh).mpullback_vectorField_preimage
    (contMDiffAt_of_mem_maximalAtlas he hp) (deriv_invertible e he hp) (by simp)

theorem field_mdifferentiable (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) (u : E) {p : M} (hp : p ∈ e.source) :
    MDiffAt (T% (field e u)) p := (field_smooth e he u hp).mdifferentiableAt (by simp)

theorem field_bracket (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) (v w : E) {p : M} (hp : p ∈ e.source) :
    VectorField.mlieBracket I₀ (field e v) (field e w) p = 0 := by
  let : IsManifold I₀ (minSmoothness ℝ 2) M := by simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₀ 2 M)
  have nat := VectorField.mpullback_mlieBracket (I := I₀) (I' := I₀) (f := e)
    (V := Function.const E v) (W := Function.const E w)
    (constVector_mdifferentiable v _) (constVector_mdifferentiable w _)
    (contMDiffAt_of_mem_maximalAtlas he hp) (by simp)
  unfold field
  rw [←nat,constVector_bracket]
  change (mfderiv I₀ I₀ e p).inverse 0 = 0
  exact map_zero _

theorem push_field (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) (u : E) {p : M} (hp : p ∈ e.source) :
    mfderiv I₀ I₀ e p (field e u p) = u := by
  exact (deriv_invertible e he hp).self_apply_inverse u

/-- Lowered Christoffels from the Koszul identity in any maximal-atlas chart. -/
theorem koszul (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) (g : PseudoRiemannianMetric I₀ M)
    (cov : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)) (hc : g.Compatible cov)
    (ht : cov.torsion = 0) {p : M} (hp : p ∈ e.source) (u v w : E) :
    2 * g.form p (cov (field e v) p (field e u p)) (field e w p) =
     g.metricRate (field e u) (field e v) (field e w) p +
     g.metricRate (field e v) (field e w) (field e u) p -
     g.metricRate (field e w) (field e u) (field e v) p := by
  simpa only [field_bracket e he _ _ hp,map_zero,zero_apply,sub_zero,add_zero] using
    g.koszul cov hc ht p _ _ _ (field_mdifferentiable e he u hp)
      (field_mdifferentiable e he v hp) (field_mdifferentiable e he w hp)

/-- A geometric vector-valued derivative equals the Fréchet derivative in this chart. -/
theorem rate (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ e.source)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : M → Z) (u : E) : mfderiv I₀ 𝓘(ℝ,Z) f p (field e u p) =
      fderiv ℝ (fun y => f (e.symm y)) (e p) u := by
  let F := fun y => f (e.symm y)
  have hE : MDifferentiableAt I₀ I₀ e p :=
    (contMDiffAt_of_mem_maximalAtlas he hp).mdifferentiableAt (by simp)
  have hInv : MDifferentiableAt I₀ I₀ e.symm (e p) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp)).mdifferentiableAt (by simp)
  have eq : F ∘ e =ᶠ[𝓝 p] f := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact congrArg f (e.left_inv hq)
  by_cases dF : DifferentiableAt ℝ F (e p)
  · have md : MDifferentiableAt I₀ 𝓘(ℝ,Z) F (e p) := dF.mdifferentiableAt
    have hEq : (mvfderiv I₀ (F ∘ e) p) (field e u p) =
        (mvfderiv I₀ f p) (field e u p) := by
      unfold mvfderiv
      rw [eq.mfderiv_eq (I := I₀) (I' := 𝓘(ℝ,Z))]
      rfl
    change (mvfderiv I₀ f p) (field e u p) = fderiv ℝ F (e p) u
    rw [←hEq,mvfderiv_comp p md hE,ContinuousLinearMap.comp_apply]
    change (mvfderiv I₀ F (e p)) (mfderiv I₀ I₀ e p (field e u p)) = _
    rw [push_field e he _ hp,mvfderiv_eq_fderiv]
    rfl
  · have nd : ¬ MDifferentiableAt I₀ 𝓘(ℝ,Z) f p := by
      intro df
      have df' : MDifferentiableAt I₀ 𝓘(ℝ,Z) f (e.symm (e p)) := (e.left_inv hp).symm ▸ df
      exact dF (df'.comp (e p) hInv).differentiableAt
    change mfderiv I₀ 𝓘(ℝ,Z) f p (field e u p) = fderiv ℝ F (e p) u
    rw [mfderiv_zero_of_not_mdifferentiableAt nd,fderiv_zero_of_not_differentiableAt dF]
    rfl

end TruthMines.Core.Geometry.Lorentzian.AtlasChart
