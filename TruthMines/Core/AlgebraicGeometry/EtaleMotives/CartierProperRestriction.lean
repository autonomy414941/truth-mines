/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CartierAssociatedCycle

/-! # Specializing a regular meromorphic unit to an integral subscheme
A rational function need not restrict along a nondominant morphism.
When it is a genuine unit at the image of the generic point its unique
local representative does restrict, producing a nonzero rational function. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual local units, identified with their image in the function field. -/
def stalkUnitRangeEquiv (x : X) : (X.presheaf.stalk x)ˣ ≃* stalkRationalUnits X x :=
  MonoidHom.ofInjective (f := Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom)
    (fun a b h ↦ Units.ext (IsFractionRing.injective _ _ (congrArg Units.val h)))

/-- Restrict a meromorphic function which is a unit at the generic image;
no dominance assumption on the morphism is made. -/
def restrictRationalUnit (f : Y ⟶ X) : stalkRationalUnits X (f (genericPoint Y)) →* Y.functionFieldˣ :=
  (Units.map (f.stalkMap (genericPoint Y)).hom.toMonoidHom).comp
    (stalkUnitRangeEquiv (f (genericPoint Y))).symm.toMonoidHom

theorem stalkRationalUnits_generize {x y : X} (h : x ⤳ y) :
    stalkRationalUnits X y ≤ stalkRationalUnits X x := by
  rintro q ⟨a,rfl⟩
  refine ⟨Units.map (X.presheaf.stalkSpecializes h).hom.toMonoidHom a,?_⟩
  apply Units.ext
  change X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x))
    (X.presheaf.stalkSpecializes h a.val) =
    X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ y)) a.val
  exact congr($(CommRingCat.hom_ext_iff.mp (X.presheaf.stalkSpecializes_comp _ h)) a.val)

/-- If the ambient function is a unit at the image of a point then its
restriction is a unit at the point, with the actual pulled-back local unit. -/
theorem restrictRationalUnit_of_stalk (f : Y ⟶ X) (y : Y) (a : (X.presheaf.stalk (f y))ˣ) :
    restrictRationalUnit f
      ⟨Units.map (algebraMap _ X.functionField).toMonoidHom a,
        stalkRationalUnits_generize (f.base.hom.map_specializes ((genericPoint_spec Y).specializes
          (Set.mem_univ y))) ⟨a,rfl⟩⟩ =
      Units.map (algebraMap (Y.presheaf.stalk y) Y.functionField).toMonoidHom
        (Units.map (f.stalkMap y).hom.toMonoidHom a) := by
  let η := genericPoint Y
  let h := (genericPoint_spec Y).specializes (Set.mem_univ y)
  let hX := f.base.hom.map_specializes h
  let a' := Units.map (X.presheaf.stalkSpecializes hX).hom.toMonoidHom a
  have ha : stalkUnitRangeEquiv (f η) a' =
      ⟨Units.map (algebraMap _ X.functionField).toMonoidHom a,
        stalkRationalUnits_generize hX ⟨a,rfl⟩⟩ := by
    apply Subtype.ext
    apply Units.ext
    change X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ (f η)))
      (X.presheaf.stalkSpecializes hX a.val) =
      X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ (f y))) a.val
    exact congr($(CommRingCat.hom_ext_iff.mp (X.presheaf.stalkSpecializes_comp _ hX)) a.val)
  rw [← ha]
  change Units.map _ ((stalkUnitRangeEquiv (f η)).symm ((stalkUnitRangeEquiv (f η)) a')) = _
  rw [MulEquiv.symm_apply_apply]
  apply Units.ext
  exact f.stalkSpecializes_stalkMap_apply η y h a.val

theorem restrictRationalUnit_mem_stalk (f : Y ⟶ X) (y : Y)
    (q : stalkRationalUnits X (f (genericPoint Y))) (hq : q.val ∈ stalkRationalUnits X (f y)) :
    restrictRationalUnit f q ∈ stalkRationalUnits Y y := by
  obtain ⟨a,ha⟩ := hq
  use Units.map (f.stalkMap y).hom.toMonoidHom a
  have hh : q = ⟨Units.map (algebraMap _ X.functionField).toMonoidHom a,
      stalkRationalUnits_generize (f.base.hom.map_specializes ((genericPoint_spec Y).specializes
        (Set.mem_univ y))) ⟨a,rfl⟩⟩ := Subtype.ext ha.symm
  rw [hh,restrictRationalUnit_of_stalk]

private theorem restrict_equation_congr (f : Y ⟶ X) (y : Y)
    (q r : stalkRationalUnits X (f (genericPoint Y)))
    (h : principalCartierGerm X (f y) q.val = principalCartierGerm X (f y) r.val) :
    principalCartierGerm Y y (restrictRationalUnit f q) =
      principalCartierGerm Y y (restrictRationalUnit f r) := by
  have ha : (q/r).val ∈ stalkRationalUnits X (f y) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change principalCartierGerm X (f y) (q.val/r.val) = 1
    rw [map_div]
    exact div_eq_one.mpr h
  have hb : principalCartierGerm Y y (restrictRationalUnit f (q/r)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (restrictRationalUnit_mem_stalk f y (q/r) ha)
  rw [map_div,map_div,div_eq_one] at hb
  exact hb

private theorem regularCartierEquationNear (f : Y ⟶ X) (D : cartierDivisors X)
    (hD : D.val (f (genericPoint Y)) = 1) (y : Y) :
    ∃ U : X.Opens, f y ∈ U ∧ ∃ q : stalkRationalUnits X (f (genericPoint Y)),
      ∀ x ∈ U, D.val x = principalCartierGerm X x q.val := by
  obtain ⟨U,hU,q,hq⟩ := D.prop (f y)
  have hη : f (genericPoint Y) ∈ U := (f.base.hom.map_specializes
    ((genericPoint_spec Y).specializes (Set.mem_univ y))).mem_open U.isOpen hU
  have hu : q ∈ stalkRationalUnits X (f (genericPoint Y)) :=
    (QuotientGroup.eq_one_iff _).mp ((hq _ hη).symm.trans hD)
  exact ⟨U,hU,⟨q,hu⟩,hq⟩

/-- Existence and uniqueness of actual Cartier pullback provided the generic
image avoids the Cartier support. The characterization uses the honest
specialization of every local rational equation, even for closed immersions. -/
theorem existsUnique_cartierProperRestriction (f : Y ⟶ X) (D : cartierDivisors X)
    (hD : D.val (f (genericPoint Y)) = 1) :
    ∃! T : cartierDivisors Y, ∀ (y : Y) (q : stalkRationalUnits X (f (genericPoint Y))),
      D.val (f y) = principalCartierGerm X (f y) q.val →
        T.val y = principalCartierGerm Y y (restrictRationalUnit f q) := by
  choose U hy q hq using regularCartierEquationNear f D hD
  let t (y : Y) := principalCartierGerm Y y (restrictRationalUnit f (q y))
  have he (y : Y) (r : stalkRationalUnits X (f (genericPoint Y)))
      (hr : D.val (f y) = principalCartierGerm X (f y) r.val) :
      t y = principalCartierGerm Y y (restrictRationalUnit f r) :=
    restrict_equation_congr f y _ _ ((hq y _ (hy y)).symm.trans hr)
  let T : cartierDivisors Y := ⟨t,fun y ↦
    ⟨f ⁻¹ᵁ (U y),hy y,restrictRationalUnit f (q y),fun z hz ↦ he z (q y) (hq y (f z) hz)⟩⟩
  refine ⟨T,he,fun S hS ↦ ?_⟩
  apply Subtype.ext
  funext y
  exact hS y (q y) (hq y (f y) (hy y))

/-- Cartier divisor restricted along a morphism of integral schemes when no
generic point of the source maps into its support. -/
def cartierProperRestriction (f : Y ⟶ X) (D : cartierDivisors X)
    (hD : D.val (f (genericPoint Y)) = 1) : cartierDivisors Y :=
  (existsUnique_cartierProperRestriction f D hD).exists.choose

theorem cartierProperRestriction_eq (f : Y ⟶ X) (D : cartierDivisors X)
    (hD : D.val (f (genericPoint Y)) = 1) (y : Y) (q : stalkRationalUnits X (f (genericPoint Y)))
    (h : D.val (f y) = principalCartierGerm X (f y) q.val) :
    (cartierProperRestriction f D hD).val y = principalCartierGerm Y y (restrictRationalUnit f q) :=
  (existsUnique_cartierProperRestriction f D hD).exists.choose_spec y q h

theorem cartierProperRestriction_mul (f : Y ⟶ X) (D E : cartierDivisors X)
    (hD : D.val (f (genericPoint Y)) = 1) (hE : E.val (f (genericPoint Y)) = 1) :
    cartierProperRestriction f (D*E) (by change D.val _ * E.val _ = 1; rw [hD,hE]; exact one_mul (1 : X.functionFieldˣ ⧸ stalkRationalUnits X (f (genericPoint Y)))) =
      cartierProperRestriction f D hD * cartierProperRestriction f E hE := by
  apply Subtype.ext
  funext y
  obtain ⟨U,hy,q,hq⟩ := regularCartierEquationNear f D hD y
  obtain ⟨V,hz,r,hr⟩ := regularCartierEquationNear f E hE y
  have hqr : (D*E).val (f y) = principalCartierGerm X (f y) (q*r).val := by
    change D.val _ * E.val _ = principalCartierGerm X _ (q.val*r.val)
    rw [hq _ hy,hr _ hz,map_mul]
  change (cartierProperRestriction f (D*E) _).val y =
    (cartierProperRestriction f D hD).val y * (cartierProperRestriction f E hE).val y
  rw [cartierProperRestriction_eq f (D*E) _ y (q*r) hqr,
    cartierProperRestriction_eq f D hD y q (hq _ hy),cartierProperRestriction_eq f E hE y r (hr _ hz),
    map_mul,map_mul]

theorem cartierProperRestriction_principal (f : Y ⟶ X) (q : stalkRationalUnits X (f (genericPoint Y))) :
    cartierProperRestriction f (principalCartier X q.val) ((QuotientGroup.eq_one_iff _).mpr q.prop) =
      principalCartier Y (restrictRationalUnit f q) := by
  apply Subtype.ext
  funext y
  exact cartierProperRestriction_eq f _ _ y q rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
