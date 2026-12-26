/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousMackeyCosets

/-! Transitivity of finite coefficient traces in a tower of open
subgroups; the representatives come from the native quotient tower. -/

@[expose] public noncomputable section

open CategoryTheory

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T S : OpenSubgroup G)

abbrev relativeOpenSubgroup : OpenSubgroup S :=
  T.comap S.toSubgroup.subtype continuous_subtype_val

/-- The actual inclusion into the subgroup T. -/
def relativeOpenSubgroupInto : relativeOpenSubgroup T S →ₜ* T where
  toMonoidHom := (S.toSubgroup.subtype.comp (relativeOpenSubgroup T S).toSubgroup.subtype).codRestrict
    T.toSubgroup (fun j => j.prop)
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp] theorem relativeOpenSubgroupInto_val (j : relativeOpenSubgroup T S) :
    (relativeOpenSubgroupInto T S j : G) = (j.val : G) := rfl

/-- For T ≤ S, the subgroup cut out inside S is canonically
homeomorphic and isomorphic as a group to T. -/
def relativeOpenSubgroupEquiv (h : T ≤ S) : relativeOpenSubgroup T S ≃ₜ* T where
  toFun := relativeOpenSubgroupInto T S
  invFun t := ⟨⟨t.val, h t.prop⟩, t.prop⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' := map_mul (relativeOpenSubgroupInto T S)
  continuous_toFun := (relativeOpenSubgroupInto T S).continuous_toFun
  continuous_invFun := (continuous_subtype_val.subtype_mk (fun t : T => h t.prop)).subtype_mk _


variable (A : Rep.{u} k G)
local notation "AT" => openSubgroupRestricted T A
local notation "AS" => openSubgroupRestricted S A
local notation "J" => relativeOpenSubgroup T S
local notation "AJ" => openSubgroupRestricted J AS
local notation "C" => openCoinduced T AT
local notation "B" => openCoinduced J AJ

set_option backward.isDefEq.respectTransparency false in
/-- Transitivity map of genuine coinduced modules: f is sent to
x ↦ (s ↦ f(sx)). -/
def coinducedTowerMap : C ⟶ openCoinduced S B := by
  refine Rep.ofHom {
    toLinearMap := {
      toFun := fun a => ⟨fun x => ⟨fun s : S => a.val ((s : G)*x), ?_⟩, ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
    isIntertwining' := ?_ }
  · intro j s
    change a.val (((j.val : G)*(s : G))*x) = A.ρ (j.val : G) (a.val ((s : G)*x))
    rw [mul_assoc]
    exact a.prop (relativeOpenSubgroupInto T S j) ((s : G)*x)
  · intro s x
    apply Subtype.ext
    funext z
    change a.val ((z : G)*((s : G)*x)) = a.val (((z : G)*(s : G))*x)
    rw [mul_assoc]
  · intro a b
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rfl
  · intro r a
    apply Subtype.ext
    funext x
    apply Subtype.ext
    rfl
  · intro g
    ext a x s
    change a.val (((s : G)*x)*g) = a.val ((s : G)*(x*g))
    rw [mul_assoc]

omit [IsTopologicalGroup G] in
@[simp] theorem coinducedTowerMap_apply (a : C) (x : G) (s : S) :
    (((coinducedTowerMap T S A).hom a).val x).val s = a.val ((s : G)*x) := rfl

variable (h : T ≤ S)

/-- Actual quotient tower G/T ≃ G/S × S/(T∩S), using the existing
normalized representatives of the right cosets (with inversion). -/
def transferTowerCosetEquiv :
    (G ⧸ T.toSubgroup) ≃ (G ⧸ S.toSubgroup) × (S ⧸ (relativeOpenSubgroup T S).toSubgroup) :=
  Subgroup.quotientEquivProdOfLE' h (fun q => (rightCosetSection S q)⁻¹)
    (rightCosetProjection_section S)

omit [IsTopologicalGroup G] in
theorem transferTowerCosetEquiv_symm_apply
    (q : G ⧸ S.toSubgroup) (s : S) :
    (transferTowerCosetEquiv T S h).symm ⟨q, rightCosetProjection J s⟩ =
      rightCosetProjection T ((s : G)*rightCosetSection S q) := by
  change QuotientGroup.mk ((rightCosetSection S q)⁻¹ * (s : G)⁻¹) =
    QuotientGroup.mk ((s : G)*rightCosetSection S q)⁻¹
  rw [mul_inv_rev]

variable [CompactSpace G]

set_option backward.isDefEq.respectTransparency false in
/-- The trace on the actual coinduced module for T equals the two
successive trace maps, along S and then G. -/
theorem coinducedTowerTrace (h : T ≤ S) (a : C) :
    (openCoinducedTrace T A).hom a =
      (openCoinducedTrace S A).hom
        ((Rep.coindMap S.toSubgroup.subtype (openCoinducedTrace J AS)).hom
          ((coinducedTowerMap T S A).hom a)) := by
  classical
  let := Fintype.ofFinite (G ⧸ T.toSubgroup)
  let := Fintype.ofFinite (G ⧸ S.toSubgroup)
  let := Fintype.ofFinite (S ⧸ (relativeOpenSubgroup T S).toSubgroup)
  let F : G ⧸ T.toSubgroup → A := fun q =>
    openCoinducedTraceTerm T A a (rightCosetSection T q)
  change (∑ q, F q) = _
  calc
    _ = ∑ p : (G ⧸ S.toSubgroup) × (S ⧸ (relativeOpenSubgroup T S).toSubgroup),
        F ((transferTowerCosetEquiv T S h).symm p) :=
      (Equiv.sum_comp (transferTowerCosetEquiv T S h).symm F).symm
    _ = ∑ q : G ⧸ S.toSubgroup, ∑ r : S ⧸ (relativeOpenSubgroup T S).toSubgroup,
        F ((transferTowerCosetEquiv T S h).symm (q,r)) := Fintype.sum_prod_type _
    _ = _ := by
      change _ = ∑ q : G ⧸ S.toSubgroup,
        A.ρ (rightCosetSection S q)⁻¹
          (∑ r : S ⧸ (relativeOpenSubgroup T S).toSubgroup,
            A.ρ ((rightCosetSection J r : S) : G)⁻¹
              (a.val (((rightCosetSection J r : S) : G)*rightCosetSection S q)))
      apply Finset.sum_congr rfl
      intro q _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro r _
      let s := rightCosetSection J r
      have hr : rightCosetProjection J s = r := rightCosetProjection_section J r
      change F ((transferTowerCosetEquiv T S h).symm (q,r)) =
        (A.ρ (rightCosetSection S q)⁻¹ * A.ρ (s : G)⁻¹)
          (a.val ((s : G)*rightCosetSection S q))
      rw [← map_mul, ← mul_inv_rev, ← hr, transferTowerCosetEquiv_symm_apply]
      exact (openCoinducedTraceTerm_decompose T A a ((s : G)*rightCosetSection S q)).symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
