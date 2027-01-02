/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.Statement
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Linarith

/-! # Coordinate fields on the genuine manifold with boundary

Use the extended half-space chart and its real differential, not a
self-model cast. Its constant coordinate fields are smooth even at the
boundary. On the interior their directional derivatives are ordinary
Euclidean derivatives on an open chart germ. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

/-- Pull back a constant Euclidean field by the actual extended chart. -/
def staticChartField (e : OpenPartialHomeomorph M HalfSpace3) (u : Euc3) : Fld :=
  VectorField.mpullback I3 𝓘(ℝ, Euc3) (e.extend I3) (Function.const Euc3 u)

theorem staticChartField_smooth (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (u : Euc3) {p : M} (hp : p ∈ e.source) :
    ContMDiffAt I3 I3.tangent ∞ (T% (staticChartField e u)) p := by
  have hconst : ContMDiffAt 𝓘(ℝ, Euc3) (𝓘(ℝ, Euc3)).tangent ∞
      (fun z : Euc3 => TotalSpace.mk' Euc3 (E := TangentSpace 𝓘(ℝ, Euc3)) z u)
      (e.extend I3 p) := contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have he_cmd : ContMDiffAt I3 𝓘(ℝ, Euc3) ∞ (e.extend I3) p :=
    (e.contMDiffOn_extend he).contMDiffAt (e.open_source.mem_nhds hp)
  have he1 : e ∈ IsManifold.maximalAtlas I3 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  exact hconst.mpullback_vectorField_preimage he_cmd
    (isInvertible_mfderiv_extend he1 hp) (by simp)

omit [IsManifold I3 ∞ M] in
theorem staticChartField_push (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (u : Euc3) {p : M} (hp : p ∈ e.source) :
    mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p (staticChartField e u p) = u :=
  (isInvertible_mfderiv_extend (IsManifold.maximalAtlas_subset_of_le (by simp) he) hp).self_apply_inverse _

omit [IsManifold I3 ∞ M] in
theorem staticChartField_rev (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) {p : M} (hp : p ∈ e.source)
    (u : TangentSpace I3 p) :
    staticChartField e (mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p u) p = u :=
  (isInvertible_mfderiv_extend (IsManifold.maximalAtlas_subset_of_le (by simp) he) hp).inverse_apply_self _

omit [IsManifold I3 ∞ M] in
theorem staticChartField_basis (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) {p : M} (hp : p ∈ e.source) (i : Fin 3) :
    staticChartField e (EuclideanSpace.single i 1) p = chartBasis he hp i := by
  apply (chartCoordEquiv he hp).injective
  change mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p (staticChartField e _ p) = _
  rw [staticChartField_push e he _ hp]
  change EuclideanSpace.single i 1 = (chartCoordEquiv he hp)
    ((chartCoordEquiv he hp).symm ((EuclideanSpace.basisFun (Fin 3) ℝ) i))
  rw [(chartCoordEquiv he hp).apply_symm_apply, EuclideanSpace.basisFun_apply]

theorem staticChartField_bracket (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (u v : Euc3) {p : M} (hp : p ∈ e.source) :
    VectorField.mlieBracket I3 (staticChartField e u) (staticChartField e v) p = 0 := by
  have : IsManifold I3 (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : IsManifold I3 2 M)
  have he_cmd : ContMDiffAt I3 𝓘(ℝ, Euc3) ∞ (e.extend I3) p :=
    (e.contMDiffOn_extend he).contMDiffAt (e.open_source.mem_nhds hp)
  have hconst (a : Euc3) : ContMDiffAt 𝓘(ℝ, Euc3) (𝓘(ℝ, Euc3)).tangent ∞
      (fun z : Euc3 => TotalSpace.mk' Euc3 (E := TangentSpace 𝓘(ℝ, Euc3)) z a)
      (e.extend I3 p) := contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hnat := VectorField.mpullback_mlieBracket (I := I3) (I' := 𝓘(ℝ, Euc3))
    (f := e.extend I3) (n := ∞)
    (V := Function.const Euc3 u) (W := Function.const Euc3 v)
    ((hconst u).mdifferentiableAt (by simp))
    ((hconst v).mdifferentiableAt (by simp)) he_cmd (by simp)
  rw [ChartFrame.constVector_bracket u v] at hnat
  change VectorField.mlieBracket I3
    (VectorField.mpullback I3 𝓘(ℝ, Euc3) (e.extend I3) (Function.const Euc3 u))
    (VectorField.mpullback I3 𝓘(ℝ, Euc3) (e.extend I3) (Function.const Euc3 v)) p = 0
  rw [← hnat]
  exact map_zero _

omit [IsManifold I3 ∞ M] in
/-- Scalar differentiation in a coordinate field of a half-space chart. The
range-neighbourhood hypothesis is precisely the ordinary interior germ. -/
theorem staticChartField_rate (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (u : Euc3) {p : M} (hp : p ∈ e.source)
    (hrange : range I3 ∈ 𝓝 (e.extend I3 p)) (f : M → ℝ) :
    mvfderiv I3 f p (staticChartField e u p) =
      fderiv ℝ (f ∘ (e.extend I3).symm) (e.extend I3 p) u := by
  have hp_t : e.extend I3 p ∈ (e.extend I3).target :=
    (e.extend I3).map_source ((e.extend_source (I := I3)).symm ▸ hp)
  have hleft : (e.extend I3).symm (e.extend I3 p) = p :=
    (e.extend I3).left_inv ((e.extend_source (I := I3)).symm ▸ hp)
  have he_inv : MDifferentiableAt 𝓘(ℝ, Euc3) I3 (e.extend I3).symm (e.extend I3 p) :=
    ((contMDiffWithinAt_extend_symm_range he hp_t).contMDiffAt hrange).mdifferentiableAt (by simp)
  have he_md : MDifferentiableAt I3 𝓘(ℝ, Euc3) (e.extend I3) p :=
    ((e.contMDiffOn_extend he).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hcomp : f =ᶠ[𝓝 p] ((f ∘ (e.extend I3).symm) ∘ (e.extend I3)) := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    change f q = f ((e.extend I3).symm (e.extend I3 q))
    rw [(e.extend I3).left_inv ((e.extend_source (I := I3)).symm ▸ hq)]
  by_cases hf : MDifferentiableAt I3 𝓘(ℝ, ℝ) f p
  · have hF_md : MDifferentiableAt 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (f ∘ (e.extend I3).symm) (e.extend I3 p) :=
      (hleft.symm ▸ hf).comp (e.extend I3 p) he_inv
    change mfderiv I3 𝓘(ℝ, ℝ) f p (staticChartField e u p) = _
    rw [hcomp.mfderiv_eq, mfderiv_comp p hF_md he_md]
    change mfderiv 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (f ∘ (e.extend I3).symm) (e.extend I3 p)
      (mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p (staticChartField e u p)) = _
    rw [staticChartField_push e he u hp, mfderiv_eq_fderiv]
    rfl
  · have hF_nmd : ¬ DifferentiableAt ℝ (f ∘ (e.extend I3).symm) (e.extend I3 p) := by
      intro hd
      have hFd : MDifferentiableAt 𝓘(ℝ, Euc3) 𝓘(ℝ, ℝ) (f ∘ (e.extend I3).symm) (e.extend I3 p) :=
        mdifferentiableAt_iff_differentiableAt.mpr hd
      exact hf ((hFd.comp p he_md).congr_of_eventuallyEq hcomp)
    change mfderiv I3 𝓘(ℝ, ℝ) f p (staticChartField e u p) = _
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, fderiv_zero_of_not_differentiableAt hF_nmd]
    rfl

def staticChartRate (e : OpenPartialHomeomorph M HalfSpace3) (u : Euc3)
    (f : M → ℝ) : M → ℝ := fun p => mvfderiv I3 f p (staticChartField e u p)

omit [IsManifold I3 ∞ M] in
/-- Commutation of mixed scalar derivatives on a genuine open interior germ. -/
theorem staticChartRate_comm (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) {p : M} (hp : p ∈ e.source)
    (hrange : range I3 ∈ 𝓝 (e.extend I3 p))
    (f : M → ℝ) (hf : ContMDiffAt I3 𝓘(ℝ, ℝ) ∞ f p) (u v : Euc3) :
    staticChartRate e u (staticChartRate e v f) p =
      staticChartRate e v (staticChartRate e u f) p := by
  let F := f ∘ (e.extend I3).symm
  have hp_t : e.extend I3 p ∈ (e.extend I3).target :=
    (e.extend I3).map_source ((e.extend_source (I := I3)).symm ▸ hp)
  have hleft : (e.extend I3).symm (e.extend I3 p) = p :=
    (e.extend I3).left_inv ((e.extend_source (I := I3)).symm ▸ hp)
  have hF : ContDiffAt ℝ ∞ F (e.extend I3 p) := by
    have hsymm := (contMDiffWithinAt_extend_symm_range he hp_t).contMDiffAt hrange
    have h := (hleft.symm ▸ hf).comp (e.extend I3 p) hsymm
    exact h.contDiffAt
  have htarg : (e.extend I3).target ∈ 𝓝 (e.extend I3 p) := by
    have hh := extend_target_eventuallyEq_range (I := I3) e hp_t
    have hs : (range I3 : Set Euc3) ∈ 𝓝 (e.extend I3 p) := hrange
    filter_upwards [hh, hs] with y hy hyR
    exact hy.mpr hyR
  have heq (w : Euc3) : (fun y => staticChartRate e w f ((e.extend I3).symm y)) =ᶠ[𝓝 (e.extend I3 p)]
      (fun y => fderiv ℝ F y w) := by
    filter_upwards [htarg, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hrange)] with y hy hi
    have hq : (e.extend I3).symm y ∈ e.source := (e.extend_source (I := I3)) ▸ (e.extend I3).map_target hy
    have hR : range I3 ∈ 𝓝 (e.extend I3 ((e.extend I3).symm y)) := by
      rw [(e.extend I3).right_inv hy]
      exact mem_interior_iff_mem_nhds.mp hi
    unfold staticChartRate
    rw [staticChartField_rate e he w hq hR f, (e.extend I3).right_inv hy]
  unfold staticChartRate at ⊢
  rw [staticChartField_rate e he u hp hrange, staticChartField_rate e he v hp hrange]
  change fderiv ℝ (fun y => staticChartRate e v f ((e.extend I3).symm y)) _ u =
    fderiv ℝ (fun y => staticChartRate e u f ((e.extend I3).symm y)) _ v
  rw [(heq v).fderiv_eq, (heq u).fderiv_eq]
  have h := VectorField.fderiv_apply_lieBracket (V := Function.const Euc3 u)
    (W := Function.const Euc3 v) hF (by simp [minSmoothness_of_isRCLikeNormedField])
      (differentiableAt_const v) (differentiableAt_const u)
  have hbr : VectorField.lieBracket ℝ (Function.const Euc3 u) (Function.const Euc3 v) (e.extend I3 p) = 0 := by
    change fderiv ℝ (fun _ : Euc3 => v) (e.extend I3 p) u -
      fderiv ℝ (fun _ : Euc3 => u) (e.extend I3 p) v = 0
    rw [fderiv_const_apply, fderiv_const_apply]
    change (0 : Euc3) - 0 = 0
    exact sub_self _
  rw [hbr, map_zero] at h
  exact sub_eq_zero.mp h.symm

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
