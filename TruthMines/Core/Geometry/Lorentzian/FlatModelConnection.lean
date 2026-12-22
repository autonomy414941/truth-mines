module

public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor

/-!
# The affine model reference connection

On a finite-dimensional real vector-space manifold the existing atlas
reference is the ordinary derivative. A constant metric is parallel for
it, and the actual curvature and its Ricci contraction vanish.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.AtlasConnection

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

local notation "J" => 𝓘(ℝ,V)
local notation "D" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "Field" => PseudoRiemannianMetric.TangentField J V

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
private theorem model_derivative (p : V) :
    mvfderiv J (OpenPartialHomeomorph.refl V) p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap := by
  change mvfderiv J (@id V) p = _
  rw [mvfderiv_eq_fderiv (𝕜 := ℝ),fderiv_id]
  rfl

/-- In the affine atlas of a normed model vector space the chosen reference connection is the Fréchet derivative. -/
theorem chosenFlat_model_eq_fderiv (Y : Field) (p : V) : D Y p = fderiv ℝ Y p := by
  change AtlasConnection.connectionFromCoefficients (chartAt V p) 0 Y p = _
  rw [chartAt_self_eq]
  unfold AtlasConnection.connectionFromCoefficients
  have hV : AtlasConnection.coordinateVelocity (OpenPartialHomeomorph.refl V) Y = Y := by
    funext q
    unfold AtlasConnection.coordinateVelocity
    rw [model_derivative]
    rfl
  rw [hV,model_derivative,ContinuousLinearMap.inverse_equiv]
  simp only [Pi.zero_apply,_root_.zero_apply,ContinuousLinearMap.zero_comp,add_zero]
  rw [mvfderiv_eq_fderiv (𝕜 := ℝ)]
  rfl

/-- Smoothness of that same connection on every open subset of the affine model. -/
theorem chosenFlat_model_contMDiffOn (U : Set V) (hU : IsOpen U) :
    ContMDiffCovariantDerivativeOn V ∞ (D).toFun U := by
  constructor
  intro Y hY p hp
  have hy : ContMDiffAt J (𝓘(ℝ,V)).tangent ∞ (fun q => TotalSpace.mk' V q (Y q)) p :=
    ((hY p hp).contMDiffAt (hU.mem_nhds hp)).of_le (le_add_of_nonneg_right zero_le_one)
  have hc := AtlasConnection.connectionFromCoefficients_smooth_at (E := V)
    p (fun _ => 0) contMDiffAt_const Y hy
  have he : (fun q => AtlasConnection.connectionFromCoefficients (chartAt V p) (fun _ => 0) Y q) =
      fun q => D Y q := by
    funext q
    change AtlasConnection.connectionFromCoefficients (chartAt V p) (fun _ => 0) Y q =
      AtlasConnection.connectionFromCoefficients (chartAt V q) (fun _ => 0) Y q
    simp only [chartAt_self_eq]
  apply hc.contMDiffWithinAt.congr
  · intro q _
    exact congrArg (fun L => TotalSpace.mk' (V →L[ℝ] V) q L) (congrFun he q).symm
  · exact congrArg (fun L => TotalSpace.mk' (V →L[ℝ] V) p L) (congrFun he p).symm

/-- A constant model metric is parallel for the affine reference. -/
theorem chosenFlat_model_compatible_constant (g : PseudoRiemannianMetric J V)
    (h : ∀ p q : V, g.form p = g.form q) : g.Compatible D := by
  intro p Y Z hY hZ v
  have he : g.pairField Y Z = fun q => g.form p (Y q) (Z q) := by
    funext q
    unfold PseudoRiemannianMetric.pairField
    exact congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ => B (Y q) (Z q)) (h q p)
  have diff_section (T : Field) (hT : MDifferentiableAt J (𝓘(ℝ,V)).tangent (fun q => TotalSpace.mk' V q (T q)) p) :
      DifferentiableAt ℝ T p := by
    rw [mdifferentiableAt_section] at hT
    simpa only [trivializationAt_model_space_apply,mdifferentiableAt_iff_differentiableAt] using hT
  rw [he,mfderiv_eq_fderiv,chosenFlat_model_eq_fderiv,chosenFlat_model_eq_fderiv]
  let B : V →L[ℝ] V →L[ℝ] ℝ := g.form p
  have hA := B.hasFDerivAt.comp p (diff_section Y hY).hasFDerivAt
  have hB := (diff_section Z hZ).hasFDerivAt
  change (fderiv ℝ (fun q => (B ∘ Y) q (Z q)) p) (v : V) = _
  rw [(hA.clm_apply hB).fderiv]
  change g.form p (Y p) (fderiv ℝ Z p v) + g.form p (fderiv ℝ Y p v) (Z p) =
    g.form p (fderiv ℝ Y p v) (Z p) + g.form p (fderiv ℝ Z p v) (Y p)
  rw [g.symmetric p (Y p) (fderiv ℝ Z p v),add_comm]

/-- The affine model connection has genuinely zero intrinsic curvature. -/
theorem chosenFlat_model_curvature_zero (p : V) (u v w : V) :
    CurvatureOperator.curvatureTensor D chosenFlat_model_contMDiffOn AtlasConnection.chosenFlat_torsion p u v w = 0 := by
  let S (v : V) : Field := Function.const V v
  have hS (v : V) : ContMDiffOn J (𝓘(ℝ,V)).tangent ∞ (fun q => TotalSpace.mk' V q (S v q)) Set.univ := by
    intro q _
    have h : ContDiffAt ℝ ∞ (Function.const V v) q := contDiffAt_const
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr h).contMDiffWithinAt
  have ha (u v : V) : CurvatureOperator.along D (S u) (S v) = S 0 := by
    funext q
    unfold CurvatureOperator.along S
    rw [chosenFlat_model_eq_fderiv]
    change (fderiv ℝ (fun _ : V => v) q) u = (0 : V)
    simp
  change CurvatureOperator.curvatureTensor D chosenFlat_model_contMDiffOn AtlasConnection.chosenFlat_torsion
    p (S u p) (S v p) (S w p) = 0
  rw [CurvatureOperator.curvatureTensor_apply D chosenFlat_model_contMDiffOn AtlasConnection.chosenFlat_torsion
    isOpen_univ (Set.mem_univ p) (S u) (S v) (S w) (hS u) (hS v) (hS w)]
  unfold CurvatureOperator.curvature
  rw [ha v w,ha u w,ha u 0,ha v 0]
  have hbr : VectorField.mlieBracket J (S u) (S v) = S 0 :=
    ChartFrame.constVector_bracket u v
  rw [hbr,ha 0 w]
  simp [S]

theorem chosenFlat_model_ricci_zero (p : V) :
    CurvatureOperator.ricciTensor D chosenFlat_model_contMDiffOn AtlasConnection.chosenFlat_torsion p = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let R := CurvatureOperator.curvatureTensor D chosenFlat_model_contMDiffOn AtlasConnection.chosenFlat_torsion p
  let f := ((R.flip v).flip u).toLinearMap
  change LinearMap.trace ℝ (TangentSpace J p) f = 0
  have hf : f = 0 := by
    apply LinearMap.ext
    intro x
    exact chosenFlat_model_curvature_zero p x v u
  rw [hf,map_zero]

end TruthMines.Core.Geometry.Lorentzian.AtlasConnection
