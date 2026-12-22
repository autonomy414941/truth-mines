module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.Abel

/-!
# The genuine covariant Hessian of curvature and its Ricci commutator

The inputs are smooth only on the chosen open set. The inner differentiating
direction is a tensor argument: its own covariant derivative is subtracted.
The commutator is therefore the curvature action on the output and the three
inputs of the original tangent curvature, with no choice of frame.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U) (ht : D.torsion = 0)
local notation "Fld" => PseudoRiemannianMetric.TangentField I M

/-- The existing covariant curvature derivative applied to its direction field. -/
def firstOnFields (T X Y Z : Fld) : Fld := fun p => covariantCurvatureEndomorphism D hs ht X Y Z p (T p)
/-- The true second covariant derivative, with the inner direction and all three input corrections. -/
def secondOnFields (S T X Y Z : Fld) : Fld :=
  along D S (firstOnFields D hs ht T X Y Z) - firstOnFields D hs ht (along D S T) X Y Z -
  firstOnFields D hs ht T (along D S X) Y Z - firstOnFields D hs ht T X (along D S Y) Z -
  firstOnFields D hs ht T X Y (along D S Z)

/-- Product-rule expansion using curvature and ordinary differentiation of tangent fields. -/
theorem firstOnFields_eq (T X Y Z : Fld) :
    firstOnFields D hs ht T X Y Z =
      along D T (riemannOnFields D hs ht X Y Z) -
      riemannOnFields D hs ht (along D T X) Y Z -
      riemannOnFields D hs ht X (along D T Y) Z -
      riemannOnFields D hs ht X Y (along D T Z) := by
  funext p
  exact covariantCurvatureEndomorphism_apply D hs ht X Y Z p (T p)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
include hs in
/-- A smooth connection differentiates smooth tangent fields on an open set. -/
theorem along_contMDiffOn {U : Set M} (o : IsOpen U) (X Y : Fld)
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[U] ∞ (T% (along D X Y)) :=
  ((hs U o).contMDiff (σ := Y) hY).clm_bundle_apply hX

/-- The first covariant derivative takes smooth local inputs to a smooth section. -/
theorem firstOnFields_contMDiffOn {U : Set M} (o : IsOpen U) (T X Y Z : Fld)
    (hT : CMDiff[U] ∞ (T% T)) (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    CMDiff[U] ∞ (T% (firstOnFields D hs ht T X Y Z)) := by
  rw [firstOnFields_eq]
  have a := along_contMDiffOn D hs o T _ hT (riemannOnFields_contMDiffOn D hs ht o X Y Z hX hY hZ)
  have b := riemannOnFields_contMDiffOn D hs ht o _ Y Z (along_contMDiffOn D hs o T X hT hX) hY hZ
  have c := riemannOnFields_contMDiffOn D hs ht o X _ Z hX (along_contMDiffOn D hs o T Y hT hY) hZ
  have d := riemannOnFields_contMDiffOn D hs ht o X Y _ hX hY (along_contMDiffOn D hs o T Z hT hZ)
  exact ((a.sub_section b).sub_section c).sub_section d

/-- The same regularity holds for the fully corrected second derivative. -/
theorem secondOnFields_contMDiffOn {U : Set M} (o : IsOpen U) (S T X Y Z : Fld)
    (hS : CMDiff[U] ∞ (T% S)) (hT : CMDiff[U] ∞ (T% T)) (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    CMDiff[U] ∞ (T% (secondOnFields D hs ht S T X Y Z)) := by
  unfold secondOnFields
  have R := firstOnFields_contMDiffOn D hs ht o
  have A := along_contMDiffOn D hs o
  have a := A S _ hS (R T X Y Z hT hX hY hZ)
  have b := R _ X Y Z (A S T hS hT) hX hY hZ
  have c := R T _ Y Z hT (A S X hS hX) hY hZ
  have d := R T X _ Z hT hX (A S Y hS hY) hZ
  have e := R T X Y _ hT hX hY (A S Z hS hZ)
  exact (((a.sub_section b).sub_section c).sub_section d).sub_section e


omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem along_sub_at {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (A Y Z : Fld)
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    along D A (Y-Z) p = along D A Y p - along D A Z p := by
  have ds : MDiffAt (T% (Y-Z)) p :=
    (((hY.sub_section hZ) p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have dz : MDiffAt (T% Z) p := ((hZ p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have e := D.isCovariantDerivativeOnUniv.add ds dz
  rw [sub_add_cancel] at e
  have h := congrArg (fun L : TangentSpace I p →L[ℝ] TangentSpace I p => L (A p)) e
  change D Y p (A p) = D (Y-Z) p (A p) + D Z p (A p) at h
  change D (Y-Z) p (A p) = D Y p (A p) - D Z p (A p)
  rw [h,add_sub_cancel_right]

private theorem along_rate_at {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (S T X Y Z : Fld)
    (hT : CMDiff[U] ∞ (T% T)) (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    let R := riemannOnFields D hs ht
    along D S (firstOnFields D hs ht T X Y Z) p =
      along D S (along D T (R X Y Z)) p - along D S (R (along D T X) Y Z) p -
      along D S (R X (along D T Y) Z) p - along D S (R X Y (along D T Z)) p := by
  have a := along_contMDiffOn D hs o T _ hT (riemannOnFields_contMDiffOn D hs ht o X Y Z hX hY hZ)
  have b := riemannOnFields_contMDiffOn D hs ht o _ Y Z (along_contMDiffOn D hs o T X hT hX) hY hZ
  have c := riemannOnFields_contMDiffOn D hs ht o X _ Z hX (along_contMDiffOn D hs o T Y hT hY) hZ
  have d := riemannOnFields_contMDiffOn D hs ht o X Y _ hX hY (along_contMDiffOn D hs o T Z hT hZ)
  dsimp only
  rw [firstOnFields_eq,along_sub_at D o hp S _ _ ((a.sub_section b).sub_section c) d,
    along_sub_at D o hp S _ _ (a.sub_section b) c,along_sub_at D o hp S _ _ a b]

private theorem curvature_combo {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (S T W : Fld)
    (hS : CMDiff[U] ∞ (T% S)) (hT : CMDiff[U] ∞ (T% T))
    (hW : CMDiff[U] ∞ (T% W)) :
    riemannOnFields D hs ht S T W p =
      along D S (along D T W) p - along D T (along D S W) p -
      along D (along D S T) W p + along D (along D T S) W p := by
  have dS := ((hS p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have dT := ((hT p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have tor := D.torsion_eq_zero_iff.mp ht dS dT
  change along D S T p - along D T S p = VectorField.mlieBracket I S T p at tor
  rw [show riemannOnFields D hs ht S T W p = curvature D S T W p from
    curvatureTensor_apply D hs ht o hp S T W hS hT hW]
  change along D S (along D T W) p - along D T (along D S W) p -
    D W p (VectorField.mlieBracket I S T p) = _
  rw [← tor,map_sub]
  unfold along
  abel

/-- Ricci's commutation identity on the actual `(1,3)` curvature of the given connection. -/
theorem ricci_commutation {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (S T X Y Z : Fld)
    (hS : CMDiff[U] ∞ (T% S)) (hT : CMDiff[U] ∞ (T% T)) (hX : CMDiff[U] ∞ (T% X))
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    let R := riemannOnFields D hs ht
    secondOnFields D hs ht S T X Y Z p - secondOnFields D hs ht T S X Y Z p =
      R S T (R X Y Z) p - R (R S T X) Y Z p - R X (R S T Y) Z p -
      R X Y (R S T Z) p := by
  dsimp only
  have k0 := curvature_combo D hs ht o hp S T _ hS hT (riemannOnFields_contMDiffOn D hs ht o X Y Z hX hY hZ)
  have kx := curvature_combo D hs ht o hp S T X hS hT hX
  have ky := curvature_combo D hs ht o hp S T Y hS hT hY
  have kz := curvature_combo D hs ht o hp S T Z hS hT hZ
  have da := along_rate_at D hs ht o hp S T X Y Z hT hX hY hZ
  have db := along_rate_at D hs ht o hp T S X Y Z hS hX hY hZ
  simp only [secondOnFields,Pi.sub_apply]
  rw [da,db]
  simp only [firstOnFields_eq,Pi.sub_apply]
  rw [k0]
  change _ = _ - curvatureTensor D hs ht p (riemannOnFields D hs ht S T X p) (Y p) (Z p) -
    curvatureTensor D hs ht p (X p) (riemannOnFields D hs ht S T Y p) (Z p) -
    curvatureTensor D hs ht p (X p) (Y p) (riemannOnFields D hs ht S T Z p)
  rw [kx,ky,kz]
  simp only [riemannOnFields, map_add, map_sub, add_apply, sub_apply]
  abel

end TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
