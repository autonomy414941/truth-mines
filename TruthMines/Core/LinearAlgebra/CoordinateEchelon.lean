-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Finset.Max

/-!
# Field-level coordinate echelon projection

Restrict a finite coordinate embedding to its possible leading nonzero
coordinates, and reconstruct vectors by triangular interpolation. The
arithmetic height bounds for this same projection are separate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.Echelon

open Function Module
open scoped Classical

variable {K V J S : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder S]
variable (key : J → S) (f : V →ₗ[K] J → K)

def poles : Set J :=
  {j | ∃ x : V, f x j ≠ 0 ∧ ∀ i, key i < key j → f x i = 0}

def select : V →ₗ[K] poles key f → K where
  toFun x j := f x j
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {key f} [Fintype J]

theorem vanishes {x : V} {Z : Set J}
    (h : ∀ j ∈ Z, ∀ i, key i < key j → i ∈ Z)
    (hp : ∀ j ∈ poles key f, j ∈ Z → f x j = 0) :
    ∀ j ∈ Z, f x j = 0 := by
  by_contra! hn
  let bad := Finset.univ.filter fun j => j ∈ Z ∧ f x j ≠ 0
  obtain ⟨j,hj,hmin⟩ := bad.exists_min_image key (by simpa [bad,Finset.Nonempty])
  obtain ⟨_,hz,hne⟩ := Finset.mem_filter.mp hj
  refine hne (hp j ⟨x,hne,fun i hi => ?_⟩ hz)
  exact of_not_not fun he => hi.not_ge
    (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h j hz i hi,he⟩))

theorem bijective (hk : Injective key) (hf : Injective f) :
    Bijective (select key f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hf
    rw [map_zero]
    exact funext fun j => vanishes (key := key) (Z := Set.univ) (by simp)
      (fun i hi _ => congrFun hx ⟨i,hi⟩) j trivial
  intro v
  suffices ∀ Z : Finset (poles key f), ∃ x, ∀ i ∈ Z, f x i = v i by
    obtain ⟨x,hx⟩ := this Finset.univ
    exact ⟨x, funext fun i => hx i (Finset.mem_univ _)⟩
  intro Z
  induction Z using Finset.induction_on_max_value (fun (j : poles key f) => key j.val) with
  | empty => exact ⟨0, by simp⟩
  | insert j Z hj le ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,hy'⟩ := j.property
    refine ⟨x + ((v j - f x j) / f y j) • y, fun i hi => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [div_mul_cancel₀ _ hy, add_sub_cancel]
    · have ne : key i ≠ key j := fun he => hj (Subtype.ext (hk he) ▸ hi)
      rw [hy' i (lt_of_le_of_ne (le i hi) ne), mul_zero, add_zero, hx i hi]

variable (hk : Injective key) (hf : Injective f)

def eqv : V ≃ₗ[K] poles key f → K :=
  LinearEquiv.ofBijective (select key f) (bijective hk hf)

def interpolate : (J → K) →ₗ[K] V :=
  (eqv hk hf).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => LinearMap.proj i.val)

theorem interp_at (w : J → K) (i : poles key f) :
    f (interpolate hk hf w) i = w i :=
  congrFun ((eqv hk hf).apply_symm_apply (fun j => w j)) i

theorem interp_eq (x : V) : interpolate hk hf (f x) = x :=
  (eqv hk hf).symm_apply_apply x

include hk hf in
theorem card : Fintype.card (poles key f) = finrank K V :=
  (finrank_eq_card_basis (Basis.ofEquivFun (eqv hk hf))).symm

end TruthMines.Core.NumberTheory.Arith.Echelon
