/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteResidueCechLift
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalGradedCycles
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowEnvelopeDescent

/-! # A transfer on rational point cycles for a proper surjection

A closed point in the fibre over each generator determines a rational
linear section, with its full residue degree in the denominator. This
section is constructed on cycles and is not assumed to descend to Chow.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
variable (f : Y ⟶ X) [IsProper f] [_root_.AlgebraicGeometry.Surjective f]
variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)

omit [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y] in
theorem finiteResidueLift_grade (x : X) (hx : (CycleDimensionFunction.ofField s).dim x = k) :
    (CycleDimensionFunction.ofField (f ≫ s)).dim (finiteResidueLift f x) = k := by
  obtain ⟨hm,hd⟩ := finiteResidueLift_spec f x
  rw [fieldDimension_eq_of_residueDegree_pos f s _ hd,hm,hx]

/-- A rational linear section on cycles, not a putative section on Chow. -/
def ratCycleSection :
    ℚ ⊗[ℤ] degreeCycles (.ofField s) k →ₗ[ℚ] ℚ ⊗[ℤ] degreeCycles (.ofField (f ≫ s)) k :=
  ratPointLift _ k fun x hx ↦ ((f.residueDegree (finiteResidueLift f x) : ℚ)⁻¹) •
    ratPoint _ k (finiteResidueLift f x) (finiteResidueLift_grade f s k x hx)

theorem ratCycleSection_rightInverse :
    (ratMap (gradedPush f (.ofField (f ≫ s)) (.ofField s) k)).comp (ratCycleSection f s k) = LinearMap.id := by
  apply ratCycleHom_ext; intro x hx
  change ratMap _ (ratPointLift _ k _ (ratPoint _ k x hx)) = _
  rw [ratPointLift_point,map_smul,ratGradedPush_point_over f s _ rfl]
  obtain ⟨hm,hd⟩ := finiteResidueLift_spec f x
  rw [hm,ratPointInDegree_eq _ k x hx,smul_smul,inv_mul_cancel₀ (by exact_mod_cast hd.ne'),one_smul]
  rfl

theorem ratCycleSection_inDegree (x : X) :
    ratCycleSection f s k (ratPointInDegree (.ofField s) k x) =
      (f.residueDegree (finiteResidueLift f x) : ℚ)⁻¹ •
        ratPointInDegree (.ofField (f ≫ s)) k (finiteResidueLift f x) := by
  have hdim := fieldDimension_eq_of_residueDegree_pos f s _ (finiteResidueLift_spec f x).2
  rw [(finiteResidueLift_spec f x).1] at hdim
  by_cases h : (CycleDimensionFunction.ofField s).dim x = k
  · rw [ratPointInDegree_eq _ _ _ h,ratPointInDegree_eq _ _ _ (hdim.trans h)]
    exact ratPointLift_point _ _ _ _ h
  · have h' : (CycleDimensionFunction.ofField (f ≫ s)).dim (finiteResidueLift f x) ≠ k := fun he ↦ h (hdim.symm.trans he)
    simp [ratPointInDegree,h,h']

attribute [local instance] envelopeSquareNoetherian

/-- The degree-zero homotopy identity on the ordinary Čech square, on a
geometric generator. Both coefficients are computed from its residue fields. -/
theorem exists_rat_boundary_point (y : Y)
    (hy : (CycleDimensionFunction.ofField (f ≫ s)).dim y = k) :
    ∃ z : ℚ ⊗[ℤ] degreeCycles (.ofField (pullback.fst f f ≫ f ≫ s)) k,
      ratMap (gradedPush (pullback.fst f f) _ (.ofField (f ≫ s)) k) z -
        ratMap (gradedPush (pullback.snd f f) _ (.ofField (f ≫ s)) k) z =
        ratPoint _ k y hy - ratCycleSection f s k
          (ratMap (gradedPush f _ (.ofField s) k) (ratPoint _ k y hy)) := by
  classical
  let p := pullback.fst f f
  let q := pullback.snd f f
  let t := p ≫ f ≫ s
  have eqt : q ≫ f ≫ s = t := by
    change pullback.snd f f ≫ f ≫ s = pullback.fst f f ≫ f ≫ s
    rw [← Category.assoc,← pullback.condition,Category.assoc]
  obtain ⟨z,hp,hd,hq,hm⟩ := exists_finite_cechPoint f y
  have hz : (CycleDimensionFunction.ofField t).dim z = k := by
    rw [fieldDimension_eq_of_residueDegree_pos p (f ≫ s) z hd,hp,hy]
  let e : ℚ := p.residueDegree z
  let d : ℚ := f.residueDegree (finiteResidueLift f (f y))
  have he : e ≠ 0 := by dsimp [e,p]; exact_mod_cast hd.ne'
  have hd' : d ≠ 0 := by dsimp [d]; exact_mod_cast (finiteResidueLift_spec f (f y)).2.ne'
  have coeff : e⁻¹ * (q.residueDegree z : ℚ) = (f.residueDegree y : ℚ) * d⁻¹ := by
    have h : e * (f.residueDegree y : ℚ) = (q.residueDegree z : ℚ) * d := by dsimp [e,d,p,q]; exact_mod_cast hm
    field_simp
    linear_combination -h
  refine ⟨e⁻¹ • ratPoint (.ofField t) k z hz,?_⟩
  rw [map_smul,map_smul,ratGradedPush_point_over p (f ≫ s) t rfl,
    ratGradedPush_point_over q (f ≫ s) t eqt,ratGradedPush_point_over f s _ rfl,hp,hq,
    ratPointInDegree_eq _ _ _ hy,map_smul,ratCycleSection_inDegree,smul_smul,smul_smul,smul_smul,
    inv_mul_cancel₀ he,one_smul,coeff]

/-- Every difference from the chosen section lies in the range of the
difference of the two rationalized integral pushes. -/
theorem ratCycle_difference_mem (a : ℚ ⊗[ℤ] degreeCycles (.ofField (f ≫ s)) k) :
    a - ratCycleSection f s k (ratMap (gradedPush f _ (.ofField s) k) a) ∈
      LinearMap.range (ratMap (gradedPush (pullback.fst f f) (.ofField (pullback.fst f f ≫ f ≫ s)) (.ofField (f ≫ s)) k) -
        ratMap (gradedPush (pullback.snd f f) _ (.ofField (f ≫ s)) k)) := by
  let B := ratMap (gradedPush (pullback.fst f f) (.ofField (pullback.fst f f ≫ f ≫ s)) (.ofField (f ≫ s)) k) -
    ratMap (gradedPush (pullback.snd f f) (.ofField (pullback.fst f f ≫ f ≫ s)) (.ofField (f ≫ s)) k)
  let C := ((LinearMap.id : _ →ₗ[ℚ] _) - (ratCycleSection f s k).comp (ratMap (gradedPush f _ (.ofField s) k)))
  have e : B.range.mkQ.comp C = 0 := by
    apply ratCycleHom_ext
    intro y hy
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact exists_rat_boundary_point f s k y hy
  exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun e a)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
