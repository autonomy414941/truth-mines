module

public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-!
# Curvature as a commutator and trace

The first argument of the covariant curvature commutator is tensorial. Its evaluation on two fields defines a tangent-space endomorphism and the ordinary basis-independent trace. No chart formula defines the operator.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The tangent field obtained by differentiating `Y` along `X`. -/
def along (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y : PseudoRiemannianMetric.TangentField I M) : PseudoRiemannianMetric.TangentField I M :=
  fun p => D Y p (X p)

/-- R(X,Y)Z = ∇ₓ∇ᵧZ − ∇ᵧ∇ₓZ − ∇_[X,Y]Z. This uses genuine manifold fields
and an actual Lie bracket. It is not defined using any coordinate curvature. -/
def curvature (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Y Z : PseudoRiemannianMetric.TangentField I M) : PseudoRiemannianMetric.TangentField I M :=
  along D X (along D Y Z) - along D Y (along D X Z) - along D (VectorField.mlieBracket I X Y) Z

variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))

private theorem along_add_first (X X' Z : PseudoRiemannianMetric.TangentField I M) :
    along D (X + X') Z = along D X Z + along D X' Z := funext fun q => map_add _ _ _
private theorem along_smul_first (f : M → ℝ) (X Z : PseudoRiemannianMetric.TangentField I M) :
    along D (f • X) Z = f • along D X Z := funext fun q => map_smul _ _ _

/-- Tensoriality of the first curvature input only requires the endomorphism
field ∇Z to be differentiable at the evaluation point. This is a local
analytic hypothesis on the tested field, not an assumed curvature identity. -/
theorem first_tensorial (p : M) (Y Z : PseudoRiemannianMetric.TangentField I M)
    (had : MDifferentiableAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) (fun q =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun r : M => TangentSpace I r →L[ℝ] TangentSpace I r) q (D Z q)) p) :
    TensorialAt I E (fun X => curvature D X Y Z p) p := by
  constructor
  · intro f X hf hX
    have ha : MDiffAt (T% (along D X Z)) p := had.clm_bundle_apply hX
    change D (along D Y Z) p ((f • X) p) - D (along D (f • X) Z) p (Y p) -
      D Z p (VectorField.mlieBracket I (f • X) Y p) = f p •
        (D (along D Y Z) p (X p) - D (along D X Z) p (Y p) - D Z p (VectorField.mlieBracket I X Y p))
    rw [along_smul_first,D.isCovariantDerivativeOnUniv.leibniz ha hf,VectorField.mlieBracket_smul_left hf hX]
    change D (along D Y Z) p (f p • X p) - _ - _ = _
    simp only [map_smul,map_add,map_sub,ContinuousLinearMap.smulRight_apply,smul_apply,add_apply]
    unfold along
    module
  · intro X X' hX hX'
    have ha : MDiffAt (T% (along D X Z)) p := had.clm_bundle_apply hX
    have ha' : MDiffAt (T% (along D X' Z)) p := had.clm_bundle_apply hX'
    change D (along D Y Z) p ((X+X') p) - D (along D (X+X') Z) p (Y p) -
      D Z p (VectorField.mlieBracket I (X+X') Y p) = curvature D X Y Z p + curvature D X' Y Z p
    rw [along_add_first,D.isCovariantDerivativeOnUniv.add ha ha',VectorField.mlieBracket_add_left hX hX']
    change D (along D Y Z) p (X p + X' p) - _ - _ = _
    simp only [map_add,add_apply]
    change _ = (D (along D Y Z) p (X p) - D (along D X Z) p (Y p) - D Z p (VectorField.mlieBracket I X Y p)) +
      (D (along D Y Z) p (X' p) - D (along D X' Z) p (Y p) - D Z p (VectorField.mlieBracket I X' Y p))
    abel

/-- The first input of the true curvature commutator evaluated at p, as an
actual endomorphism of TₚM. -/
def firstEndomorphism (p : M) (Y Z : PseudoRiemannianMetric.TangentField I M)
    (had : MDifferentiableAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) (fun q =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun r : M => TangentSpace I r →L[ℝ] TangentSpace I r) q (D Z q)) p) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  TensorialAt.mkHom (fun X => curvature D X Y Z p) p (first_tensorial D p Y Z had)

theorem firstEndomorphism_apply (p : M) (X Y Z : PseudoRiemannianMetric.TangentField I M)
    (had : MDifferentiableAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) (fun q =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun r : M => TangentSpace I r →L[ℝ] TangentSpace I r) q (D Z q)) p)
    (hX : MDiffAt (T% X) p) :
    firstEndomorphism D p Y Z had (X p) = curvature D X Y Z p :=
  TensorialAt.mkHom_apply _ hX

/-- Basis-independent Ricci evaluation on smooth local fields: Z is the first
covariant Ricci slot, and Y the second. -/
def ricciTrace (p : M) (Z Y : PseudoRiemannianMetric.TangentField I M)
    (had : MDifferentiableAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) (fun q =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun r : M => TangentSpace I r →L[ℝ] TangentSpace I r) q (D Z q)) p) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I p) (firstEndomorphism D p Y Z had).toLinearMap

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
