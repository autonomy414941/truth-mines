/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteCohomologyDirectLimit

/-! Positive continuous cohomology with discrete rational constant
coefficients vanishes. Each finite quotient stage is annihilated by
its order, and division by that nonzero integer is a coefficient map. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

/-- The ordinary positive cohomology of a finite group is killed by
the group's actual order, by restriction and corestriction. -/
theorem finiteGroup_cohomology_card_nsmul {k G : Type u} [CommRing k] [Group G] [Finite G]
    (A : Rep.{u} k G) (n : ℕ) (x : groupCohomology A (n+1)) :
    Nat.card G • x = 0 := by
  have h := isZero_groupCohomology_succ_of_subsingleton
    (Rep.res (⊥ : Subgroup G).subtype A) n
  letI := ModuleCat.isZero_iff_subsingleton.mp h
  rw [← Subgroup.index_bot]
  exact index_nsmul_eq_zero_of_finiteRestriction ⊥ A (n+1) x (Subsingleton.elim _ _)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
local instance : TopologicalSpace (ULift.{0} ℤ) := ⊥
local instance : DiscreteTopology (ULift.{0} ℤ) := ⟨rfl⟩

local notation "QRep" => (Rep.trivial (ULift ℤ) G ℚ)

private def rationalStageDivide (N : OpenNormalSubgroup G) (d : ℕ) :
    finiteQuotientRep QRep N ⟶ finiteQuotientRep QRep N :=
  Rep.ofHom {
    toLinearMap := {
      toFun a := ⟨a.val / d, fun _ => rfl⟩
      map_add' a b := Subtype.ext (add_div _ _ _)
      map_smul' z a := Subtype.ext (by
        change (z.down : ℚ) * a.val / d = (z.down : ℚ) * (a.val / d)
        ring) }
    isIntertwining' := fun g => QuotientGroup.induction_on g fun h => by
      ext a
      rfl }

private theorem rationalStageDivide_nsmul (N : OpenNormalSubgroup G) (d : ℕ) (hd : d ≠ 0) :
    d • rationalStageDivide N d = 𝟙 _ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  change d • ((a.val : ℚ) / d) = a.val
  rw [nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast hd

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Every positive native continuous cohomology group with discrete
trivial rational coefficients is zero. -/
theorem continuousRationalCohomology_vanish (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep (QRep : Rep.{0} (ULift.{0} ℤ) G))) := by
  classical
  let A := (QRep : Rep.{0} (ULift.{0} ℤ) G)
  have zero (i : FiniteQuotientIndex G) (x : finiteQuotientCohomologyStage A (n+1) i) : x = 0 := by
    let N := OrderDual.ofDual i
    let H := G ⧸ N.toSubgroup
    letI : Finite H := openNormalQuotient_finite N
    let d := Nat.card H
    have hd : d ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩
    have hx : d • x = 0 := finiteGroup_cohomology_card_nsmul _ n x
    let F := groupCohomology.cochainsFunctor (ULift.{0} ℤ) H ⋙
      homologyFunctor (ModuleCat.{0} (ULift.{0} ℤ)) (ComplexShape.up ℕ) (n+1)
    let f := rationalStageDivide N d
    have hf : d • f = 𝟙 _ := rationalStageDivide_nsmul N d hd
    have hF := congrArg F.map hf
    rw [F.map_nsmul, F.map_id] at hF
    have hh := congrArg (fun g : F.obj (finiteQuotientRep A N) ⟶
      F.obj (finiteQuotientRep A N) => g x) hF
    change d • (F.map f x) = x at hh
    rw [← map_nsmul, hx, map_zero] at hh
    exact hh.symm
  have hz (y : continuousCohomology (n+1) (discreteTopRep A)) : y = 0 := by
    let e := finiteQuotientCohomologyEquiv A (n+1)
    obtain ⟨i,x,hx⟩ := Module.DirectLimit.exists_of (e.symm y)
    rw [zero i x,map_zero] at hx
    apply e.symm.injective
    rw [map_zero,hx]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
