/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Conjugation and restriction on continuous first cohomology

The canonical conjugation maps for a normal subgroup, their multiplication
law and triviality on subgroup elements, and the restriction into the
invariant subgroup. These definitions and proofs are extracted from the
finite-layer Selmer control theorem. Six conjugation declarations were
already public in its former namespace; existing consumers migrate directly
to the canonical cohomology home.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter CategoryTheory groupCohomology
open scoped Classical Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NormalConjugation

open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def conjGroupHom (N : Subgroup G) [N.Normal] (g₀ : G) : N →ₜ* N where
  toMonoidHom := (MulAut.conjNormal (H := N) g₀⁻¹).toMonoidHom
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem conjGroupHom_coe (N : Subgroup G) [N.Normal] (g₀ : G) (n : N) :
    (conjGroupHom N g₀ n : G) = g₀⁻¹ * n.val * g₀ := by
  change (MulAut.conjNormal g₀⁻¹ n : G) = _
  rw [MulAut.conjNormal_apply, inv_inv]

@[simp] theorem conjGroupHom_one (N : Subgroup G) [N.Normal] (n : N) :
    conjGroupHom N (1 : G) n = n := by
  ext; simp [conjGroupHom_coe]

theorem conjGroupHom_mul (N : Subgroup G) [N.Normal] (g₁ g₂ : G) (n : N) :
    conjGroupHom N g₂ (conjGroupHom N g₁ n) = conjGroupHom N (g₁ * g₂) n := by
  ext; simp [conjGroupHom_coe, mul_assoc]

def conjCoeffHom (A : Rep ℤ G) (N : Subgroup G) [N.Normal] (g₀ : G) :
    Rep.res (conjGroupHom N g₀ : N →* N) (Rep.res N.subtype A) ⟶ Rep.res N.subtype A :=
  Rep.ofHom ⟨A.ρ g₀, fun n => LinearMap.ext fun a => by
    change A.ρ g₀ (A.ρ (conjGroupHom N g₀ n).val a) = A.ρ n.val (A.ρ g₀ a)
    rw [conjGroupHom_coe, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      ← mul_assoc, mul_inv_cancel_left]⟩

def nativeConjMap (A : Rep ℤ G) (N : Subgroup G) [N.Normal] (g₀ : G) :
    nativeH1 (Rep.res N.subtype A) ⟶ nativeH1 (Rep.res N.subtype A) :=
  _root_.ContinuousCohomology.map (conjGroupHom N g₀) (discreteTopHom (conjCoeffHom A N g₀)) 1

theorem nativeConjMap_mul (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (g₁ g₂ : G) (x : nativeH1 (Rep.res N.subtype A)) :
    nativeConjMap A N g₁ (nativeConjMap A N g₂ x) = nativeConjMap A N (g₁ * g₂) x := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN x).prop
  have hm₂ : discreteH1Comparison _ hAN (nativeConjMap A N g₂ x) =
      mapContinuous (conjGroupHom N g₂ : N →* N) (conjGroupHom N g₂).continuous_toFun
        (conjCoeffHom A N g₂) (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjGroupHom N g₂) (conjCoeffHom A N g₂) hAN hAN x
  have hm₁ : discreteH1Comparison _ hAN (nativeConjMap A N g₁ (nativeConjMap A N g₂ x)) =
      mapContinuous (conjGroupHom N g₁ : N →* N) (conjGroupHom N g₁).continuous_toFun
        (conjCoeffHom A N g₁) (discreteH1Comparison _ hAN (nativeConjMap A N g₂ x)) :=
    discreteH1Comparison_map (conjGroupHom N g₁) (conjCoeffHom A N g₁) hAN hAN
      (nativeConjMap A N g₂ x)
  have hm₁₂ : discreteH1Comparison _ hAN (nativeConjMap A N (g₁ * g₂) x) =
      mapContinuous (conjGroupHom N (g₁ * g₂) : N →* N)
        (conjGroupHom N (g₁ * g₂)).continuous_toFun (conjCoeffHom A N (g₁ * g₂))
        (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjGroupHom N (g₁ * g₂))
      (conjCoeffHom A N (g₁ * g₂)) hAN hAN x
  rw [hm₁, hm₂, hm₁₂]
  change (groupCohomology.map (conjGroupHom N g₁ : N →* N) (conjCoeffHom A N g₁) 1)
      ((groupCohomology.map (conjGroupHom N g₂ : N →* N) (conjCoeffHom A N g₂) 1)
        (discreteH1Comparison _ hAN x).val) =
    (groupCohomology.map (conjGroupHom N (g₁ * g₂) : N →* N) (conjCoeffHom A N (g₁ * g₂)) 1)
      (discreteH1Comparison _ hAN x).val
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_comp_map_apply]
  congr 1
  ext n
  change A.ρ g₁ (A.ρ g₂ (z (conjGroupHom N g₂ (conjGroupHom N g₁ n)))) =
    A.ρ (g₁ * g₂) (z (conjGroupHom N (g₁ * g₂) n))
  rw [conjGroupHom_mul, map_mul, Module.End.mul_apply]

theorem nativeConjMap_mem_eq_self (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] {n₀ : G} (hn₀ : n₀ ∈ N)
    (x : nativeH1 (Rep.res N.subtype A)) :
    nativeConjMap A N n₀ x = x := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp
    (discreteH1Comparison (Rep.res N.subtype A) hAN x).prop
  have hm : discreteH1Comparison _ hAN (nativeConjMap A N n₀ x) =
      mapContinuous (conjGroupHom N n₀ : N →* N) (conjGroupHom N n₀).continuous_toFun
        (conjCoeffHom A N n₀) (discreteH1Comparison _ hAN x) :=
    discreteH1Comparison_map (conjGroupHom N n₀) (conjCoeffHom A N n₀) hAN hAN x
  rw [hm]
  change (groupCohomology.map (conjGroupHom N n₀ : N →* N) (conjCoeffHom A N n₀) 1)
    (discreteH1Comparison _ hAN x).val = (discreteH1Comparison _ hAN x).val
  rw [← hz, H1π_comp_map_apply, H1π_eq_iff]
  let m : N := ⟨n₀, hn₀⟩
  refine ⟨z m, funext fun n => ?_⟩
  let n' : N := conjGroupHom N n₀ n
  have hcomm : m * n' = n * m := by
    ext
    change n₀ * (conjGroupHom N n₀ n).val = n.val * n₀
    rw [conjGroupHom_coe, ← mul_assoc, mul_inv_cancel_left]
  have e₁ := (mem_cocycles₁_iff z).mp z.prop m n'
  have e₂ := (mem_cocycles₁_iff z).mp z.prop n m
  rw [hcomm] at e₁
  have heq : (Rep.res N.subtype A).ρ m (z n') + z m =
      (Rep.res N.subtype A).ρ n (z m) + z n := e₁.symm.trans e₂
  change (Rep.res N.subtype A).ρ n (z m) - z m = A.ρ n₀ (z n') - z n
  have hρm : (Rep.res N.subtype A).ρ m (z n') = A.ρ n₀ (z n') := rfl
  rw [hρm] at heq
  calc (Rep.res N.subtype A).ρ n (z m) - z m
      = ((Rep.res N.subtype A).ρ n (z m) + z n) - z n - z m := by abel
    _ = (A.ρ n₀ (z n') + z m) - z n - z m := by rw [← heq]
    _ = A.ρ n₀ (z n') - z n := by abel

/-- The conjugation map on the genuine subgroup cohomology only depends
on the quotient coset, since conjugation by an element of the subgroup
acts trivially. Thus fixed vectors of all representatives are precisely
the fixed vectors under the quotient action. -/
theorem nativeConjMap_eq_of_quotient_eq (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (g h : G)
    (he : (QuotientGroup.mk g : G ⧸ N) = QuotientGroup.mk h)
    (x : nativeH1 (Rep.res N.subtype A)) :
    nativeConjMap A N g x = nativeConjMap A N h x := by
  have hh : g⁻¹*h ∈ N := QuotientGroup.eq.mp he
  calc
    nativeConjMap A N g x =
        nativeConjMap A N g (nativeConjMap A N (g⁻¹*h) x) := by
      rw [nativeConjMap_mem_eq_self A hA N hh x]
    _ = nativeConjMap A N (g*(g⁻¹*h)) x :=
      nativeConjMap_mul A hA N g (g⁻¹*h) x
    _ = nativeConjMap A N h x := by rw [mul_inv_cancel_left]

theorem nativeConjMap_restriction (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] (g₀ : G) (y : nativeH1 A) :
    nativeConjMap A N g₀ (nativeRestriction A N y) = nativeRestriction A N y := by
  let hAN := restricted_orbit_locallyConstant A N hA
  apply (discreteH1Comparison (Rep.res N.subtype A) hAN).injective
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison A hA y).prop
  have hres : discreteH1Comparison _ hAN (nativeRestriction A N y) =
      mapContinuous N.subtype continuous_subtype_val (𝟙 (Rep.res N.subtype A))
        (discreteH1Comparison A hA y) :=
    discreteH1Comparison_map ⟨N.subtype, continuous_subtype_val⟩
      (𝟙 (Rep.res N.subtype A)) hA hAN y
  have hm : discreteH1Comparison _ hAN (nativeConjMap A N g₀ (nativeRestriction A N y)) =
      mapContinuous (conjGroupHom N g₀ : N →* N) (conjGroupHom N g₀).continuous_toFun
        (conjCoeffHom A N g₀) (discreteH1Comparison _ hAN (nativeRestriction A N y)) :=
    discreteH1Comparison_map (conjGroupHom N g₀) (conjCoeffHom A N g₀) hAN hAN
      (nativeRestriction A N y)
  rw [hm]
  change (groupCohomology.map (conjGroupHom N g₀ : N →* N) (conjCoeffHom A N g₀) 1)
    (discreteH1Comparison _ hAN (nativeRestriction A N y)).val =
    (discreteH1Comparison _ hAN (nativeRestriction A N y)).val
  rw [congrArg Subtype.val hres]
  change (groupCohomology.map (conjGroupHom N g₀ : N →* N) (conjCoeffHom A N g₀) 1)
      ((groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1)
        (discreteH1Comparison A hA y).val) =
    (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1) (discreteH1Comparison A hA y).val
  rw [← hz, H1π_comp_map_apply, H1π_comp_map_apply, H1π_eq_iff]
  refine ⟨z g₀, funext fun n => ?_⟩
  let ng : G := (conjGroupHom N g₀ n).val
  have hcomm : g₀ * ng = n.val * g₀ := by
    dsimp [ng]
    rw [conjGroupHom_coe, ← mul_assoc, mul_inv_cancel_left]
  have e₁ := (mem_cocycles₁_iff z).mp z.prop g₀ ng
  have e₂ := (mem_cocycles₁_iff z).mp z.prop n.val g₀
  rw [hcomm] at e₁
  have heq : A.ρ g₀ (z ng) + z g₀ = A.ρ n.val (z g₀) + z n.val :=
    e₁.symm.trans e₂
  change A.ρ n.val (z g₀) - z g₀ = A.ρ g₀ (z ng) - z n.val
  calc A.ρ n.val (z g₀) - z g₀
      = (A.ρ n.val (z g₀) + z n.val) - z n.val - z g₀ := by abel
    _ = (A.ρ g₀ (z ng) + z g₀) - z n.val - z g₀ := by rw [← heq]
    _ = A.ρ g₀ (z ng) - z n.val := by abel

def nativeRestrictionInvariants (A : Rep ℤ G) (N : Subgroup G) [N.Normal] :
    AddSubgroup (nativeH1 (Rep.res N.subtype A)) where
  carrier := {x | ∀ g : G, nativeConjMap A N g x = x}
  zero_mem' g := map_zero _
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  neg_mem' {a} ha g := by rw [map_neg, ha g]

def nativeRestrictionToInvariants (A : Rep ℤ G)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (N : Subgroup G) [N.Normal] :
    nativeH1 A →+ nativeRestrictionInvariants A N :=
  ((nativeRestriction A N).hom.toLinearMap.toAddMonoidHom).codRestrict
    (nativeRestrictionInvariants A N)
    (fun y g => nativeConjMap_restriction A hA N g y)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NormalConjugation
