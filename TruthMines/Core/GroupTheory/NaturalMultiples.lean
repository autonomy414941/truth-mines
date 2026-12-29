/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! Images and quotients of natural multiplication on additive commutative
groups. The subgroup is the range of the native additive homomorphism. -/

@[expose] public section
noncomputable section
namespace TruthMines.Core.GroupTheory.NaturalMultiples

/-- The native image of multiplication by a natural number. -/
abbrev Multiple (m : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom m : A →+ A).range

/-- The quotient by the native subgroup of multiples. -/
abbrev ModMultiple (m : ℕ) (A : Type*) [AddCommGroup A] := A ⧸ Multiple m A

def modMultipleCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (e : A ≃+ B) : ModMultiple m A ≃+ ModMultiple m B :=
  QuotientAddGroup.congr _ _ e (e.map_range_nsmulAddMonoidHom m)

def multipleCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (m : ℕ) (e : A ≃+ B) : Multiple m A ≃+ Multiple m B :=
  (e.addSubgroupMap (Multiple m A)).trans
    (AddEquiv.addSubgroupCongr (e.map_range_nsmulAddMonoidHom m))

/-- Natural multiplication on a product has the product of the two native ranges. -/
theorem multiple_prod (m : ℕ) (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    Multiple m (A × B) = (Multiple m A).prod (Multiple m B) := by
  have h : (nsmulAddMonoidHom m : A × B →+ A × B) =
      (nsmulAddMonoidHom m : A →+ A).prodMap (nsmulAddMonoidHom m : B →+ B) := by
    apply AddMonoidHom.ext
    intro x
    rfl
  change (nsmulAddMonoidHom m : A × B →+ A × B).range = _
  rw [h, AddMonoidHom.range_prodMap]

/-- Natural multiplication on a family of groups has pointwise image. -/
theorem multiple_pi {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] (m : ℕ) :
    Multiple m (∀ i, G i) = AddSubgroup.pi Set.univ (fun i => Multiple m (G i)) := by
  apply SetLike.coe_injective
  change Set.range (Pi.map fun i => (fun x : G i => m • x)) =
    Set.pi Set.univ (fun i => Set.range (fun x : G i => m • x))
  exact Set.range_piMap _

end TruthMines.Core.GroupTheory.NaturalMultiples
