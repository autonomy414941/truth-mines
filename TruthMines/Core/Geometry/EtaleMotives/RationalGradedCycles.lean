/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.FiniteResidueRelationTransfer
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Flat.Basic

/-! # Rational dimension-graded cycles

The coefficient extension is the actual tensor product over the integers.
Point generators retain their degree; the image of a contracted component
vanishes and all finite residue extensions retain their full degree.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct Classical
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}} [CompactSpace X] [CompactSpace Y]

/-- Rationalization of an integer-linear map. -/
abbrev ratMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    ℚ ⊗[ℤ] A →ₗ[ℚ] ℚ ⊗[ℤ] B := g.toIntLinearMap.baseChange ℚ

/-- One copy of the reduced closure of a point in its intrinsic graded cycle group. -/
def ratPoint (δ : CycleDimensionFunction X) (k : ℤ) (x : X) (hx : δ.dim x = k) :
    ℚ ⊗[ℤ] degreeCycles δ k :=
  (1 : ℚ) ⊗ₜ[ℤ] (⟨pointBasisOne X x,pointBasisOne_mem_degree δ k x hx⟩ : degreeCycles δ k)

/-- A point contributes only in its intrinsic degree. -/
def ratPointInDegree (δ : CycleDimensionFunction X) (k : ℤ) (x : X) :
    ℚ ⊗[ℤ] degreeCycles δ k :=
  if h : δ.dim x = k then ratPoint δ k x h else 0

theorem ratPointInDegree_eq (δ : CycleDimensionFunction X) (k : ℤ) (x : X) (hx : δ.dim x = k) :
    ratPointInDegree δ k x = ratPoint δ k x hx := dite_eq_left hx

/-- Finite-support rational linear extension from the point cycles of a fixed dimension. -/
def ratPointLift {V : Type*} [AddCommGroup V] [Module ℚ V] (δ : CycleDimensionFunction X) (k : ℤ)
    (v : ∀ x : X, δ.dim x = k → V) : ℚ ⊗[ℤ] degreeCycles δ k →ₗ[ℚ] V :=
  (((extendPointCycles (T := X) (fun x ↦ if h : δ.dim x = k then v x h else 0)).comp
    (degreeCycles δ k).subtype).toIntLinearMap).liftBaseChange ℚ

@[simp] theorem ratPointLift_point {V : Type*} [AddCommGroup V] [Module ℚ V] (δ : CycleDimensionFunction X) (k : ℤ)
    (v : ∀ x : X, δ.dim x = k → V) (x : X) (hx : δ.dim x = k) :
    ratPointLift δ k v (ratPoint δ k x hx) = v x hx := by
  simp [ratPoint,ratPointLift,extendPointCycles,pointBasisOne,hx]

/-- Maps out of the rational dimension-graded cycle group are determined by point generators. -/
theorem ratCycleHom_ext {V : Type*} [AddCommGroup V] [Module ℚ V] (δ : CycleDimensionFunction X) (k : ℤ)
    (a b : ℚ ⊗[ℤ] degreeCycles δ k →ₗ[ℚ] V)
    (h : ∀ (x : X) (hx : δ.dim x = k), a (ratPoint δ k x hx) = b (ratPoint δ k x hx)) : a = b := by
  let j := (TensorProduct.mk ℤ ℚ (degreeCycles δ k) 1).toAddMonoidHom
  let α := a.toAddMonoidHom.comp j
  let β := b.toAddMonoidHom.comp j
  have he (c : degreeCycles δ k) : α c = β c := by
    let H := (α-β).ker.map (degreeCycles δ k).subtype
    have hc : c.val ∈ H := cycle_mem_of_pointBasisOne H c.val (by
      intro x hx
      have hd := (mem_degreeCycles _ _ _).mp c.property x hx
      refine ⟨⟨pointBasisOne X x,pointBasisOne_mem_degree δ k x hd⟩,?_,rfl⟩
      exact sub_eq_zero.mpr (h x hd))
    obtain ⟨v,hv,eq⟩ := hc
    have ev : v = c := Subtype.ext eq
    exact sub_eq_zero.mp (show α c - β c = 0 from ev ▸ hv)
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add,map_add,ih,jh]
  | tmul q c =>
    rw [TensorProduct.tmul_eq_smul_one_tmul q c,map_smul,map_smul]
    exact congrArg (q • ·) (he c)

set_option backward.isDefEq.respectTransparency false in
/-- On a geometric generator, the rationalized proper push is the point of
the image times the residue degree, or zero when the dimension drops. -/
theorem ratGradedPush_point {K : Type u} [Field K] (f : Y ⟶ X) [IsProper f]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ) (y : Y)
    (hy : (CycleDimensionFunction.ofField (f ≫ s)).dim y = k) :
    ratMap (gradedPush f (.ofField (f ≫ s)) (.ofField s) k) (ratPoint _ k y hy) =
      if h : (CycleDimensionFunction.ofField s).dim (f y) = k then
        (f.residueDegree y : ℚ) • ratPoint _ k (f y) h else 0 := by
  let δ := CycleDimensionFunction.ofField (f ≫ s)
  let ε := CycleDimensionFunction.ofField s
  let a : degreeCycles δ k := ⟨pointBasisOne Y y,pointBasisOne_mem_degree δ k y hy⟩
  have hpush : nativePushHom f δ.dim ε.dim (pointBasisOne Y y) =
      f.residueDegree y • pointBasisOne X (f y) := by
    rw [nativePushHom_single,one_mul,field_mapCoeff_eq_residueDegree]
    change (cycleFiniteEquiv X).symm _ = _ • (cycleFiniteEquiv X).symm _
    rw [← map_nsmul]; simp [Finsupp.smul_single]
  change (1 : ℚ) ⊗ₜ[ℤ] gradedPush f δ ε k a = _
  split_ifs with h
  · let b : degreeCycles ε k := ⟨pointBasisOne X (f y),pointBasisOne_mem_degree ε k _ h⟩
    have e : gradedPush f δ ε k a = f.residueDegree y • b := Subtype.ext hpush
    rw [e]
    change (TensorProduct.mk ℤ ℚ (degreeCycles ε k) 1) (f.residueDegree y • b) = _
    rw [map_nsmul]
    change _ = (f.residueDegree y : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] b)
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  · have hz : f.residueDegree y = 0 := by
      by_contra hn
      exact h ((fieldDimension_eq_of_residueDegree_pos f s y (Nat.pos_of_ne_zero hn)).symm.trans hy)
    have e : gradedPush f δ ε k a = 0 := Subtype.ext (hpush.trans (by rw [hz,zero_smul]; rfl))
    rw [e,TensorProduct.tmul_zero]

/-- Coefficient and image point without a change-of-proof cast. -/
theorem ratGradedPush_point_over {K : Type u} [Field K] (f : Y ⟶ X) [IsProper f]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (t : Y ⟶ Spec (.of K)) [LocallyOfFiniteType t]
    (ht : f ≫ s = t) (k : ℤ) (y : Y) (hy : (CycleDimensionFunction.ofField t).dim y = k) :
    ratMap (gradedPush f (.ofField t) (.ofField s) k) (ratPoint _ k y hy) =
      (f.residueDegree y : ℚ) • ratPointInDegree (.ofField s) k (f y) := by
  subst t
  rw [ratGradedPush_point]
  by_cases h : (CycleDimensionFunction.ofField s).dim (f y) = k <;> simp [ratPointInDegree,h]

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
