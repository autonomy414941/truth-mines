module

public import TruthMines.Core.Geometry.Lorentzian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Tactic.Linarith

/-!
# The indefinite Koszul identity on the actual tangent bundle

The metric is the existing smooth nondegenerate bilinear section, not a
positive-definite inner product. Geometric connections here are Mathlib
covariant derivatives; the coefficient interpretation uses their true torsion.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Bundle
open scoped ContDiff Manifold
namespace TruthMines.Core.Geometry.Lorentzian
namespace PseudoRiemannianMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (g : PseudoRiemannianMetric I M)
abbrev TangentField (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  (p : M) → TangentSpace I p

/-- The scalar function obtained by pairing two tangent fields. -/
def pairField (Y Z : TangentField I M) (p : M) : ℝ := g.form p (Y p) (Z p)

/-- Directional derivative of the scalar field given by the indefinite metric
pairing. Direction is the first vector field. -/
def metricRate (X Y Z : TangentField I M) (p : M) : ℝ :=
  mfderiv I 𝓘(ℝ,ℝ) (g.pairField Y Z) p (X p)

/-- Metric preservation is the Leibniz identity for the actual directional
derivative. It does not assume the coordinate Christoffel formula. -/
def Compatible (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ (p : M) (Y Z : TangentField I M), MDiffAt (T% Y) p → MDiffAt (T% Z) p →
    ∀ v : TangentSpace I p, mfderiv I 𝓘(ℝ,ℝ) (g.pairField Y Z) p v =
      g.form p (cov Y p v) (Z p) + g.form p (cov Z p v) (Y p)

/-- Koszul's six-term formula on differentiable fields, with Mathlib's
`mlieBracket`. The connection is evaluated in the order `cov Y p (X p)`. -/
theorem koszul (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0) (p : M) (X Y Z : TangentField I M)
    (hx : MDiffAt (T% X) p) (hy : MDiffAt (T% Y) p) (hz : MDiffAt (T% Z) p) :
    2 * g.form p (cov Y p (X p)) (Z p) =
      g.metricRate X Y Z p + g.metricRate Y Z X p - g.metricRate Z X Y p
        - g.form p (VectorField.mlieBracket I Y Z p) (X p)
        - g.form p (VectorField.mlieBracket I X Z p) (Y p)
        + g.form p (VectorField.mlieBracket I X Y p) (Z p) := by
  have tor (A B C : TangentField I M) (hA : MDiffAt (T% A) p) (hB : MDiffAt (T% B) p) :
      g.form p (VectorField.mlieBracket I A B p) (C p) =
      g.form p (cov B p (A p)) (C p) - g.form p (cov A p (B p)) (C p) := by
    rw [← (cov.torsion_eq_zero_iff.mp ht hA hB), map_sub, sub_apply]
  unfold metricRate
  rw [hc p Y Z hy hz (X p),hc p Z X hz hx (Y p),hc p X Y hx hy (Z p),
    tor Y Z X hy hz,tor X Z Y hx hz,tor X Y Z hx hy]
  ring

/-- Intrinsic existence, with genuine smoothness and genuine Mathlib torsion.
The four-dimensional application proves this property, rather than postulating it. -/
def SmoothLeviCivitaExists : Prop :=
  ∃ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
    cov.ContMDiffCovariantDerivative ∞ ∧ g.Compatible cov ∧ cov.torsion = 0

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- To compare two candidate outputs at one point, test their lowered Koszul
pairings on local differentiable fields. No globally defined connection is needed. -/
theorem eq_of_local_koszul_tests (g : PseudoRiemannianMetric I M) (p : M) {a b : TangentSpace I p}
    (h : ∀ Z : TangentField I M, MDiffAt (T% Z) p →
        2 * g.form p a (Z p) = 2 * g.form p b (Z p)) : a = b := by
  apply g.eq_of_form_eq
  intro w
  have hh := h (FiberBundle.extend E w) (FiberBundle.mdifferentiableAt_extend I E w)
  simpa using hh

/-- Nondegeneracy makes the geometric connection unique on differentiable
fields. Values on pathological nondifferentiable sections are not asserted equal. -/
theorem compatible_torsionFree_unique (a b : CovariantDerivative I E (TangentSpace I : M → Type _))
    (ha : g.Compatible a) (hb : g.Compatible b) (ta : a.torsion = 0) (tb : b.torsion = 0)
    (p : M) (Y : TangentField I M) (hY : MDiffAt (T% Y) p) (v : TangentSpace I p) :
    a Y p v = b Y p v := by
  apply g.eq_of_local_koszul_tests p
  intro Z hZ
  let X := FiberBundle.extend E v
  have hX : MDiffAt (T% X) p := FiberBundle.mdifferentiableAt_extend I E v
  have ha' := g.koszul a ha ta p X Y Z hX hY hZ
  have hb' := g.koszul b hb tb p X Y Z hX hY hZ
  simpa [X] using ha'.trans hb'.symm

end PseudoRiemannianMetric
end TruthMines.Core.Geometry.Lorentzian
