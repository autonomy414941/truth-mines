/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.GroupLayer
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.IsCommutative

/-!
Generator independence of the ordered norm on a commuting family.
-/

@[expose] public section
set_option autoImplicit false

open scoped Classical IsMulCommutative
open Set Function
open TruthMines.Core.NumberTheory.Automorphic.Shintani
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.GeneratorNorm

variable {D G : Type*} [Group D] [Finite D] [Group G]

/-- A cyclic generator gives the usual product over the entire finite
Galois group whenever the actual conjugates commute. -/
theorem orderedNorm_eq_of_generators (α : D →* MulAut G) (x : G)
    (hc : ∀ s t : D, Commute (α s x) (α t x))
    (s t : D) (hs : Subgroup.zpowers s=⊤) (ht : Subgroup.zpowers t=⊤) :
    twistedNorm (α s) (orderOf s) x = twistedNorm (α t) (orderOf t) x := by
  let : Fintype D := Fintype.ofFinite _
  let H := Subgroup.closure (Set.range (fun d : D => α d x))
  have hh : (Set.range (fun d : D => α d x)).Pairwise Commute := by
    rintro _ ⟨d,rfl⟩ _ ⟨e,rfl⟩ _
    exact hc d e
  let : IsMulCommutative H := Subgroup.isMulCommutative_closure hh
  let y (d : D) : H := ⟨α d x,Subgroup.subset_closure (mem_range_self d)⟩
  have hprod (a : D) (k : ℕ) : twistedNorm (α a) k x =
      ((∏ i ∈ Finset.range k, y (a^i) : H) : G) := by
    induction k with
    | zero => simp [twistedNorm]
    | succ k ih =>
      rw [twistedNorm,Finset.prod_range_succ,Subgroup.coe_mul,←ih]
      change _ = twistedNorm (α a) k x * α (a^k) x
      rw [map_pow]
  have hbij (a : D) (ha : Subgroup.zpowers a=⊤) :
      Function.Bijective (fun i : Fin (orderOf a) => a^i.val) := by
    refine ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h),?_⟩
    intro d
    have hd : d ∈ Subgroup.zpowers a := ha.symm ▸ Subgroup.mem_top d
    obtain ⟨i,hi,h⟩ := Finset.mem_image.mp
      ((isOfFinOrder_of_finite a).mem_zpowers_iff_mem_range_orderOf.mp hd)
    exact ⟨⟨i,Finset.mem_range.mp hi⟩,h⟩
  have hN (a : D) (ha : Subgroup.zpowers a=⊤) :
      twistedNorm (α a) (orderOf a) x = ((∏ d : D,y d : H) : G) := by
    let e := Equiv.ofBijective _ (hbij a ha)
    have h := Fintype.prod_equiv e (fun i : Fin (orderOf a) => y (a^i.val)) y (fun _ => rfl)
    rw [hprod,← Fin.prod_univ_eq_prod_range (fun i : ℕ => y (a^i)) (orderOf a),h]
  exact (hN s hs).trans (hN t ht).symm
end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.GeneratorNorm
