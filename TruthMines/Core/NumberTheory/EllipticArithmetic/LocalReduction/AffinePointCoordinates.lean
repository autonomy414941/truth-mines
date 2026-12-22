module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Tactic.FunProp

/-!
# Actual affine Weierstrass coordinates

The full point group is identified set-theoretically with the one-point
compactification of the affine equation locus. This does not impose that
topology on the point group: the finite-place comparison proves agreement
with the compact metric constructed independently from the formal disc.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve
open scoped Classical

/-- The native coordinate pair on the affine chart, with a dummy value at
infinity. Use the compactification equivalence when distinguishing infinity. -/
def nativeAffineCoordinates {F : Type*} [Field F] (W : WeierstrassCurve F) :
    W.toAffine.Point → F × F
  | .zero => (0, 0)
  | .some x y _ => (x, y)

/-- The genuine affine zero locus of the Weierstrass equation. -/
abbrev NativeAffineLocus {F : Type*} [Field F] (W : WeierstrassCurve F) :=
  {P : F × F // W.toAffine.Equation P.1 P.2}

/-- The affine equation is a closed condition in the coordinate topology. -/
theorem nativeAffineLocus_isClosed {F : Type*} [NormedField F] (W : WeierstrassCurve F) :
    IsClosed {P : F × F | W.toAffine.Equation P.1 P.2} := by
  simp_rw [Affine.equation_iff']
  exact isClosed_eq (by fun_prop) continuous_const

/-- Identifies actual affine points with their equation coordinates and the
identity with the single point at infinity. No topology on the domain is used. -/
def nativePointAffineCompactificationEquiv {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] : W.toAffine.Point ≃ OnePoint (NativeAffineLocus W) where
  toFun
    | .zero => OnePoint.infty
    | .some x y h => ((⟨(x, y), h.1⟩ : NativeAffineLocus W) : OnePoint (NativeAffineLocus W))
  invFun P := P.elim .zero (fun Q ↦ .some Q.val.1 Q.val.2
    (W.toAffine.equation_iff_nonsingular.mp Q.property))
  left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
  right_inv := by intro P; cases P <;> rfl

/-- The topology pulled back from the one-point compactification of the
affine Weierstrass locus. Here this is just a construction on a normed
field; the finite-place comparison identifies it with the topology of
the native compact point metric at finite completions. -/
@[instance_reducible]
def nativePointAffineCompactificationTopology {F : Type*} [NormedField F]
    (W : WeierstrassCurve F) [W.IsElliptic] : TopologicalSpace W.toAffine.Point :=
  .induced (nativePointAffineCompactificationEquiv W) inferInstance

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
