module

public import TruthMines.Core.Geometry.Lorentzian.AtlasReference
public import TruthMines.Core.Geometry.Lorentzian.BelRobinson
public import TruthMines.Core.Geometry.Lorentzian.MetricAdjustment
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of the compatible torsion-free connection at the algebraic level

The existing algebraic musical isomorphism is carried to the continuous dual. The covariant
derivative of the actual metric is tensorial in the tested fields. Adding its
metric-dual three-term permutation to a reference connection gives a genuine
compatible torsion-free covariant derivative, without any sign assumption or
reference-connection smoothness axiom. Smooth dependence is an independent
regularity statement.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
omit [CompleteSpace E] in
/-- The existing algebraic musical isomorphism gives an inverse to the same
metric pairing on the continuous dual of a finite-dimensional tangent space. -/
theorem form_isInvertible (g : PseudoRiemannianMetric I M) (p : M) : (g.form p).IsInvertible := by
  let dual : Module.Dual ℝ (TangentSpace I p) ≃ₗ[ℝ] (TangentSpace I p →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
  refine ⟨((g.musical p).trans dual).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

end TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric

open Bundle Set
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (g : PseudoRiemannianMetric I M)
theorem pairField_mdifferentiableAt (Y Z : TangentField I M) (p : M)
    (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) : MDifferentiableAt I 𝓘(ℝ,ℝ) (g.pairField Y Z) p := by
  have hpair : MDifferentiableAt I (I.prod 𝓘(ℝ,ℝ)) (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (Y q) (Z q))) p :=
    ((g.smooth_form p).mdifferentiableAt (by simp)).clm_bundle_apply₂ hY hZ
  exact (mdifferentiableAt_section I (F := ℝ) (E := Bundle.Trivial M ℝ) (g.pairField Y Z) (b₀ := p)).mp hpair
end TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric

open Bundle Set FiberBundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (g : PseudoRiemannianMetric I M)
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Covariant derivative of the metric tested on vector fields. The direction
is the as-yet-unapplied argument of the displayed one-form. -/
def metricDefect (p : M) (Y Z : TangentField I M) : TangentSpace I p →L[ℝ] ℝ :=
  mvfderiv I (g.pairField Y Z) p - (g.form p (Z p)).comp (D Y p) -
    (g.form p (Y p)).comp (D Z p)

theorem metricDefect_symm (p : M) (Y Z : TangentField I M) :
    g.metricDefect D p Y Z = g.metricDefect D p Z Y := by
  have eq : g.pairField Y Z = g.pairField Z Y := funext fun q => g.symmetric q _ _
  unfold metricDefect
  rw [eq]
  abel

theorem metricDefect_tensorial_left (p : M) (Z : TangentField I M) (hZ : MDiffAt (T% Z) p) :
    TensorialAt I E (fun Y => g.metricDefect D p Y Z) p := by
  constructor
  · intro f Y hf hY
    have eq : g.pairField (f • Y) Z = f • g.pairField Y Z := by
      funext q
      change g.form q (f q • Y q) (Z q) = f q • (g.form q (Y q) (Z q))
      rw [map_smul]
      rfl
    ext1 v
    unfold metricDefect
    rw [eq,mvfderiv_smul hf (g.pairField_mdifferentiableAt Y Z p hY hZ),
      D.isCovariantDerivativeOnUniv.leibniz hY hf]
    simp only [sub_apply,ContinuousLinearMap.comp_apply,
      add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      Pi.smul_apply,map_smul,map_add,smul_eq_mul]
    change _ = f p * _
    rw [g.symmetric p (Z p) (Y p)]
    have hev : (f • Y) p = f p • Y p := rfl
    rw [hev,map_smul]
    change _ - f p * _ = _
    unfold pairField
    ring_nf <;> rfl
  · intro Y Y' hY hY'
    have eq : g.pairField (Y + Y') Z = g.pairField Y Z + g.pairField Y' Z := by
      funext q
      change g.form q (Y q + Y' q) (Z q) = g.form q (Y q) (Z q) + g.form q (Y' q) (Z q)
      rw [map_add]
      rfl
    ext1 v
    unfold metricDefect
    rw [eq,mvfderiv_add (g.pairField_mdifferentiableAt Y Z p hY hZ) (g.pairField_mdifferentiableAt Y' Z p hY' hZ),
      D.isCovariantDerivativeOnUniv.add hY hY']
    simp only [sub_apply,ContinuousLinearMap.comp_apply,add_apply,
      Pi.add_apply,map_add]
    abel

theorem metricDefect_tensorial_right (p : M) (Y : TangentField I M) (hY : MDiffAt (T% Y) p) :
    TensorialAt I E (fun Z => g.metricDefect D p Y Z) p := by
  have h := g.metricDefect_tensorial_left D p Y hY
  exact (show (fun Z => g.metricDefect D p Z Y) = (fun Z => g.metricDefect D p Y Z) from
    funext fun Z => g.metricDefect_symm D p Z Y) ▸ h

/-- The actual covariant derivative of a smooth, not necessarily positive
metric relative to an arbitrary algebraic reference connection. -/
def metricDerivative (p : M) : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  TensorialAt.mkHom₂ (g.metricDefect D p) p
    (g.metricDefect_tensorial_left D p) (g.metricDefect_tensorial_right D p)

theorem metricDerivative_apply (p : M) (v : TangentSpace I p) (Y Z : TangentField I M)
    (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p) :
    g.metricDerivative D p (Y p) (Z p) v = g.metricDefect D p Y Z v := by
  unfold metricDerivative
  rw [TensorialAt.mkHom₂_apply _ _ hY hZ]

theorem metricDerivative_symm (p : M) (u v w : TangentSpace I p) :
    g.metricDerivative D p u v w = g.metricDerivative D p v u w := by
  simpa only [metricDerivative, TensorialAt.mkHom₂_apply_eq_extend] using
    DFunLike.congr_fun (g.metricDefect_symm D p (extend E u) (extend E v)) w
end TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric

open Bundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (g : PseudoRiemannianMetric I M)
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Add the metric dual of the covariant derivative's three permutations.
No regularity or positivity of the reference connection is postulated. -/
def adjusted : CovariantDerivative I E (TangentSpace I : M → Type _) :=
  D.addOneForm fun p => MetricAdjustment.correction (g.form p) (g.metricDerivative D p)

theorem adjusted_compatible : g.Compatible (g.adjusted D) := by
  intro p Y Z hY hZ v
  let C := MetricAdjustment.correction (g.form p) (g.metricDerivative D p)
  have sym (a b : TangentSpace I p) : C a b = C b a :=
    MetricAdjustment.correction_symmetric _ (g.form_isInvertible p) _ (g.metricDerivative_symm D p) _ _
  have h : g.form p (C v (Y p)) (Z p) + g.form p (C v (Z p)) (Y p) =
      g.metricDerivative D p (Y p) (Z p) v :=
    MetricAdjustment.correction_metric_identity _ (g.form_isInvertible p) _ (g.metricDerivative_symm D p) _ _ _
  rw [sym v (Y p),sym v (Z p),g.metricDerivative_apply D p v Y Z hY hZ] at h
  change _ + _ = (mvfderiv I (g.pairField Y Z) p) v - g.form p (Z p) (D Y p v) - g.form p (Y p) (D Z p v) at h
  rw [g.symmetric p (Z p) (D Y p v),g.symmetric p (Y p) (D Z p v)] at h
  change (mvfderiv I (g.pairField Y Z) p) v =
    g.form p (D Y p v + C (Y p) v) (Z p) + g.form p (D Z p v + C (Z p) v) (Y p)
  simp only [map_add,add_apply]
  linarith

theorem adjusted_torsion_free (ht : D.torsion = 0) : (g.adjusted D).torsion = 0 := by
  apply (g.adjusted D).torsion_eq_zero_iff.mpr
  intro X Y p hX hY
  let C := MetricAdjustment.correction (g.form p) (g.metricDerivative D p)
  have sym : C (Y p) (X p) = C (X p) (Y p) :=
    MetricAdjustment.correction_symmetric _ (g.form_isInvertible p) _ (g.metricDerivative_symm D p) _ _
  change D Y p (X p) + C (Y p) (X p) - (D X p (Y p) + C (X p) (Y p)) = _
  rw [sym,add_sub_add_right_eq_sub]
  exact D.torsion_eq_zero_iff.mp ht hX hY
end TruthMines.Core.Geometry.Lorentzian.PseudoRiemannianMetric

namespace TruthMines.Core.Geometry.Lorentzian.AtlasConnection
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
/-- Unconditional existence at the level of genuine algebraic covariant
derivatives. Smoothness of the resulting connection is a separate assertion. -/
theorem existsCompatibleTorsionFree (g : PseudoRiemannianMetric I₀ M) :
    ∃ D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _), g.Compatible D ∧ D.torsion = 0 :=
  ⟨g.adjusted chosenFlat, g.adjusted_compatible chosenFlat, g.adjusted_torsion_free chosenFlat chosenFlat_torsion⟩
end TruthMines.Core.Geometry.Lorentzian.AtlasConnection
