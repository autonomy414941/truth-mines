/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistingModule
public import TruthMines.Core.Algebra.SymmetricGrading
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.Localization

/-! # A unimodular linear form cuts a genuine relative hyperplane

Over an arbitrary coefficient ring, including a nonreduced one, a unit
coordinate makes a vector a member of a basis. Its degree-one polynomial
is consequently a non-zero-divisor, and is regular as a section of the
twisting module on every open of the actual projective spectrum. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite Module Submodule SymmetricAlgebra
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSection
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem span_update_sum_unit {n : ℕ} (c : Fin n → R) (b : Fin n → M) (j : Fin n) (hu : IsUnit (c j)) :
    span R (Set.range (Function.update b j (∑ i, c i • b i))) = span R (Set.range b) := by
  classical
  let a := ∑ i, c i • b i
  let v := Function.update b j a
  let J := span R (Set.range v)
  have hm (i : Fin n) (h : i ≠ j) : b i ∈ J := subset_span ⟨i,Function.update_of_ne h ..⟩
  have ha : a ∈ J := subset_span ⟨j,Function.update_self ..⟩
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i=j
    · subst i
      rw [Function.update_self]
      exact sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k,rfl⟩)
    · rw [Function.update_of_ne h]
      exact subset_span ⟨i,rfl⟩
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i=j
    · subst i
      have hrest : (∑ k ∈ Finset.univ.erase j,c k • b k) ∈ J :=
        sum_mem fun k hk ↦ J.smul_mem _ (hm k (Finset.ne_of_mem_erase hk))
      have hsum := J.sub_mem ha hrest
      have he : a - (∑ k ∈ Finset.univ.erase j,c k • b k) = c j • b j := by
        dsimp only [a]; rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j)]; abel
      rw [he] at hsum
      obtain ⟨u,eu⟩ := hu
      rw [←eu] at hsum
      change b j ∈ J
      simpa only [←mul_smul,Units.inv_mul,one_smul] using J.smul_mem (↑u⁻¹:R) hsum
    · exact hm i h

set_option maxHeartbeats 500000 in
theorem ι_regular_of_unit_coordinate [Nontrivial R] {n : ℕ} (b : Basis (Fin n) R M)
    (v : M) (j : Fin n) (hj : IsUnit (b.repr v j)) :
    ι R M v ∈ nonZeroDivisors (SymmetricAlgebra R M) := by
  classical
  let w := Function.update (⇑b) j v
  have hs : ⊤ ≤ span R (Set.range w) := by
    have e := span_update_sum_unit (fun k ↦ b.repr v k) b j hj
    rw [b.sum_repr,b.span_eq] at e
    exact e.ge
  let z := basisOfTopLeSpanOfCardEqFinrank w hs (finrank_eq_card_basis b).symm
  have hz : z j = v := (congrFun (coe_basisOfTopLeSpanOfCardEqFinrank w hs _) j).trans (Function.update_self ..)
  let F := equivMvPolynomial z
  have he : F (ι R M v) = MvPolynomial.X j := hz ▸ equivMvPolynomial_ι_apply z j
  apply mem_nonZeroDivisors_iff_right.mpr
  intro a ha
  apply F.injective
  rw [map_zero]
  have h : F a * MvPolynomial.X j = 0 := by rw [←he,←map_mul,ha,map_zero]
  have hX : (MvPolynomial.X j : MvPolynomial (Fin n) R) ∈ nonZeroDivisors _ :=
    isRegular_iff_mem_nonZeroDivisors.mp MvPolynomial.isRegular_X
  exact mem_nonZeroDivisors_iff_right.mp hX (F a) h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSection

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B : Type u} {σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℕ)

/-- Multiplication by a regular homogeneous form on genuine structure-sheaf
sections is injective even if the homogeneous coordinate ring is nonreduced. -/
theorem polynomialSection_smul_eq_zero {a : 𝒜 n} (ha : a.val ∈ nonZeroDivisors B)
    (U : (Proj 𝒜).Opens) (r : Γ(Proj 𝒜,U))
    (hz : r • polynomialSection 𝒜 n (op U) a=0) : r=0 := by
  apply Subtype.ext
  funext x
  apply HomogeneousLocalization.val_injective
  have eq := congrArg (fun z : sections 𝒜 n (op U) ↦ z.val x) hz
  change (r.val x).val * algebraMap B (fiber 𝒜 x.val) a.val = 0 at eq
  let : Module.Flat B (fiber 𝒜 x.val) := IsLocalization.flat _ (compl 𝒜 x.val)
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=fiber 𝒜 x.val) ha
  change (r.val x).val = (0 : HomogeneousLocalization.AtPrime 𝒜 x.val.asHomogeneousIdeal.toIdeal).val
  rw [HomogeneousLocalization.val_zero]
  apply h
  change a.val • (r.val x).val = a.val • (0 : fiber 𝒜 x.val)
  rw [smul_zero,Algebra.smul_def,mul_comm,eq]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
