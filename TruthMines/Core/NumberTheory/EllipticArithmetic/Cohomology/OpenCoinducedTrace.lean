/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousShapiro
public import Mathlib.GroupTheory.Index

@[expose] public noncomputable section

open CategoryTheory

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (S : OpenSubgroup G) (A : Rep.{u} k G)

abbrev openSubgroupRestricted := Rep.res S.toSubgroup.subtype A

/-- The adjunction unit into the actual coinduced module. -/
abbrev openCoinducedUnit :
    A ⟶ openCoinduced S (openSubgroupRestricted S A) :=
  (Rep.resCoindAdjunction.{u,u,u,u} k S.toSubgroup.subtype).unit.app A

omit [IsTopologicalGroup G] in
@[simp] theorem openCoinducedUnit_apply (a : A) (x : G) :
    ((openCoinducedUnit S A).hom a).val x = A.ρ x a := rfl

/-- The canonical contribution of one right coset to the trace. -/
def openCoinducedTraceTerm (a : openCoinduced S (openSubgroupRestricted S A)) (x : G) : A :=
  A.ρ x⁻¹ (a.val x)

omit [IsTopologicalGroup G] in
theorem openCoinducedTraceTerm_left_mul
    (a : openCoinduced S (openSubgroupRestricted S A)) (s : S) (x : G) :
    openCoinducedTraceTerm S A a ((s : G)*x) = openCoinducedTraceTerm S A a x := by
  unfold openCoinducedTraceTerm
  have h : a.val ((s : G)*x) = A.ρ (s : G) (a.val x) := a.prop s x
  rw [h, mul_inv_rev, map_mul]
  change A.ρ x⁻¹ ((A.ρ (s : G)⁻¹ * A.ρ (s : G)) (a.val x)) = _
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

omit [IsTopologicalGroup G] in
/-- A contribution is independent of the chosen representative of its coset. -/
theorem openCoinducedTraceTerm_decompose
    (a : openCoinduced S (openSubgroupRestricted S A)) (x : G) :
    openCoinducedTraceTerm S A a x =
      openCoinducedTraceTerm S A a (rightCosetSection S (rightCosetProjection S x)) :=
  (congrArg (openCoinducedTraceTerm S A a) (openSubgroupRetract_decompose S x)).symm.trans
    (openCoinducedTraceTerm_left_mul S A a _ _)

omit [IsTopologicalGroup G] in
theorem rightCosetProjection_mul_right (x g : G) :
    rightCosetProjection S (x*g) = g⁻¹ • rightCosetProjection S x := by
  change QuotientGroup.mk (x*g)⁻¹ = QuotientGroup.mk (g⁻¹*x⁻¹)
  rw [mul_inv_rev]

omit [IsTopologicalGroup G] in
theorem openCoinducedTraceTerm_translate
    (a : openCoinduced S (openSubgroupRestricted S A)) (g x : G) :
    openCoinducedTraceTerm S A ((openCoinduced S (openSubgroupRestricted S A)).ρ g a) x =
      A.ρ g (openCoinducedTraceTerm S A a (x*g)) := by
  change A.ρ x⁻¹ (a.val (x*g)) = (A.ρ g * A.ρ (x*g)⁻¹) (a.val (x*g))
  rw [← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

variable [CompactSpace G]

set_option backward.isDefEq.respectTransparency false in
/-- The finite trace of the actual coinduced coefficient module. -/
def openCoinducedTrace :
    openCoinduced S (openSubgroupRestricted S A) ⟶ A := by
  classical
  letI := Fintype.ofFinite (G ⧸ S.toSubgroup)
  refine Rep.ofHom {
    toLinearMap := {
      toFun := fun a => ∑ q : G ⧸ S.toSubgroup,
        openCoinducedTraceTerm S A a (rightCosetSection S q)
      map_add' := fun a b => by
        simp [openCoinducedTraceTerm, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp [openCoinducedTraceTerm, Finset.smul_sum] }
    isIntertwining' := fun g => by
      ext a
      change (∑ q : G ⧸ S.toSubgroup,
        openCoinducedTraceTerm S A ((openCoinduced S (openSubgroupRestricted S A)).ρ g a)
          (rightCosetSection S q)) =
        A.ρ g (∑ q : G ⧸ S.toSubgroup, openCoinducedTraceTerm S A a (rightCosetSection S q))
      have ht : (∑ q : G ⧸ S.toSubgroup,
          openCoinducedTraceTerm S A a (rightCosetSection S q*g)) =
          ∑ q : G ⧸ S.toSubgroup, openCoinducedTraceTerm S A a (rightCosetSection S q) := by
        calc
          _ = ∑ q : G ⧸ S.toSubgroup, openCoinducedTraceTerm S A a
              (rightCosetSection S (g⁻¹ • q)) := by
            apply Finset.sum_congr rfl
            intro q _
            rw [openCoinducedTraceTerm_decompose S A a (rightCosetSection S q*g),
              rightCosetProjection_mul_right, rightCosetProjection_section]
          _ = _ := Equiv.sum_comp (MulAction.toPerm (β := G ⧸ S.toSubgroup) g⁻¹)
            (fun q => openCoinducedTraceTerm S A a (rightCosetSection S q))
      calc
        _ = ∑ q : G ⧸ S.toSubgroup, A.ρ g
            (openCoinducedTraceTerm S A a (rightCosetSection S q*g)) :=
          Finset.sum_congr rfl (fun q _ => openCoinducedTraceTerm_translate S A a g _)
        _ = A.ρ g (∑ q : G ⧸ S.toSubgroup, openCoinducedTraceTerm S A a
              (rightCosetSection S q*g)) := (map_sum _ _ _).symm
        _ = _ := congrArg (A.ρ g) ht }

set_option backward.isDefEq.respectTransparency false in
/-- The trace sums the index times a coefficient on the adjunction unit. -/
theorem openCoinducedTrace_unit (a : A) :
    (openCoinducedTrace S A).hom ((openCoinducedUnit S A).hom a) =
      S.toSubgroup.index • a := by
  classical
  let := Fintype.ofFinite (G ⧸ S.toSubgroup)
  change (∑ q : G ⧸ S.toSubgroup,
    A.ρ (rightCosetSection S q)⁻¹ (A.ρ (rightCosetSection S q) a)) = _
  have h (q : G ⧸ S.toSubgroup) :
      A.ρ (rightCosetSection S q)⁻¹ (A.ρ (rightCosetSection S q) a) = a := by
    change (A.ρ (rightCosetSection S q)⁻¹ * A.ρ (rightCosetSection S q)) a = a
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  simp only [h, Finset.sum_const, Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

set_option backward.isDefEq.respectTransparency false in
/-- Finite trace is natural for arbitrary intertwining maps. -/
theorem openCoinducedTrace_natural {B : Rep.{u} k G} (f : A ⟶ B)
    (a : openCoinduced S (openSubgroupRestricted S A)) :
    (openCoinducedTrace S B).hom
      ((Rep.coindMap S.toSubgroup.subtype ((Rep.resFunctor S.toSubgroup.subtype).map f)).hom a) =
      f.hom ((openCoinducedTrace S A).hom a) := by
  classical
  let := Fintype.ofFinite (G ⧸ S.toSubgroup)
  change (∑ q : G ⧸ S.toSubgroup,
    B.ρ (rightCosetSection S q)⁻¹ (f.hom (a.val (rightCosetSection S q)))) =
      f.hom (∑ q : G ⧸ S.toSubgroup,
        A.ρ (rightCosetSection S q)⁻¹ (a.val (rightCosetSection S q)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact (Rep.hom_comm_apply f _ _).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
