module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.LocallyConstant.Basic
public import TruthMines.Core.NumberTheory.Arith.Relative

/-!
# Discrete Galois modules of Weierstrass points

Use the existing Core number-field embedding into the algebraic numbers
and Mathlib's nonsingular affine points, including the point at infinity.
The geometric Galois action is locally constant on each point; its
fixed points are exactly the image of the base-field points.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open Filter
open scoped Topology WeierstrassCurve.Affine
open WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable (W : WeierstrassCurve K)

attribute [local instance] qbAlg

/-- The nonsingular geometric point group of the given Weierstrass equation. -/
abbrev GeometricPoints := (W.toAffine⁄qbar).Point

/-- The nonsingular points over the coefficient field. -/
abbrev BasePoints := (W.toAffine⁄K).Point

/-- The action on geometric points comes from Mathlib's point map. -/
def pointGaloisMap (g : GK K) : GeometricPoints W →+ GeometricPoints W :=
  Point.map (W' := W.toAffine) (GKEquiv K g).toAlgHom

theorem pointGaloisMap_one (P : GeometricPoints W) :
    pointGaloisMap W 1 P = P := by
  rw [pointGaloisMap, map_one]
  exact Point.map_id P

theorem pointGaloisMap_mul (g h : GK K) (P : GeometricPoints W) :
    pointGaloisMap W (g*h) P = pointGaloisMap W g (pointGaloisMap W h P) := by
  simp only [pointGaloisMap, map_mul]
  exact (Point.map_map (GKEquiv K h).toAlgHom (GKEquiv K g).toAlgHom P).symm

/-- The integral representation on the actual group of geometric points. -/
def pointRep : Rep ℤ (GK K) :=
  Rep.of {
    toFun g := (pointGaloisMap W g).toIntLinearMap
    map_one' := LinearMap.ext (pointGaloisMap_one W)
    map_mul' g h := LinearMap.ext (pointGaloisMap_mul W g h)
  }

/-- Discreteness of the point module for the Krull topology. -/
theorem locallyConstant_pointOrbit (P : GeometricPoints W) :
    IsLocallyConstant (fun g : GK K => (pointRep W).ρ g P) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  cases P with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | some x y h =>
      have hx : ∀ᶠ u : GK K in 𝓝 g, (u : GQ) x = (g : GQ) x :=
        (continuous_subtype_val.tendsto g).eventually
          (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) (g : GQ))
      have hy : ∀ᶠ u : GK K in 𝓝 g, (u : GQ) y = (g : GQ) y :=
        (continuous_subtype_val.tendsto g).eventually
          (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic y) (g : GQ))
      filter_upwards [hx,hy] with u ex ey
      change pointGaloisMap W u (.some x y h) = pointGaloisMap W g (.some x y h)
      simp only [pointGaloisMap, Point.map_some, AlgEquiv.coe_toAlgHom, GKEquiv_apply, ex, ey]

/-- Base change along the shared embedding of the coefficient field. -/
abbrev basePointMap : BasePoints W →+ GeometricPoints W :=
  Point.baseChange (W' := W.toAffine) K qbar

theorem basePointMap_fixed (P : BasePoints W) (g : GK K) :
    pointGaloisMap W g (basePointMap W P) = basePointMap W P :=
  Point.map_baseChange (W' := W.toAffine) (GKEquiv K g).toAlgHom P

private theorem exists_basePoint_of_fixed (P : GeometricPoints W)
    (hP : ∀ g : GK K, pointGaloisMap W g P = P) :
    ∃ Q : BasePoints W, basePointMap W Q = P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
      have hxy (g : GK K) : (g : GQ) x = x ∧ (g : GQ) y = y := by
        have e := hP g
        simp only [pointGaloisMap, Point.map_some, Point.some.injEq] at e
        exact e
      let a : K := ⟨x, (forall_GK_apply_eq_iff K).1 (fun g hg => (hxy ⟨g,hg⟩).1)⟩
      let b : K := ⟨y, (forall_GK_apply_eq_iff K).1 (fun g hg => (hxy ⟨g,hg⟩).2)⟩
      have ha : Algebra.ofId K qbar a = x := Subtype.ext rfl
      have hb : Algebra.ofId K qbar b = y := Subtype.ext rfl
      have hn : (W.toAffine⁄K).Nonsingular a b := by
        apply (W.toAffine.baseChange_nonsingular (Algebra.ofId K qbar).injective a b).1
        simpa only [ha,hb] using h
      refine ⟨Point.some a b hn, ?_⟩
      simp only [basePointMap, Point.baseChange, Point.map_some, Point.some.injEq]
      exact ⟨ha,hb⟩

/-- Galois descent for nonsingular points of a Weierstrass curve over a number field. -/
def basePointsEquivInvariants : BasePoints W ≃+ (pointRep W).ρ.invariants :=
  AddEquiv.ofBijective
    ((basePointMap W).codRestrict ((pointRep W).ρ.invariants).toAddSubgroup
      (fun P g => basePointMap_fixed W P g))
    (by
      constructor
      · intro P Q h
        exact Point.map_injective (Algebra.ofId K qbar) (congrArg Subtype.val h)
      · intro P
        obtain ⟨Q,hQ⟩ := exists_basePoint_of_fixed W P.val (fun g => P.prop g)
        exact ⟨Q,Subtype.ext hQ⟩)

end TruthMines.Core.NumberTheory.EllipticArithmetic
