module

public import TruthMines.Results.BorderStrength.Translation
public import Mathlib.Tactic.LinearCombination

/-! Equality in the first orthogonality bound is impossible if the
all-ones specialization gives a nonsingular diagonal quadric. -/

@[expose] public section

open Finset Module TruthMines.Core.Algebra.PolynomialStrength

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {I J B K V : Type} [Fintype I] [Fintype J] [Fintype B] [Field K]
  [AddCommGroup V] [Module K V]

theorem odd (F : Map₂ K V B) (hs : ∀ x y, F x y = F y x) (x y : V) :
    norm F (x+y) - norm F (x-y) =
      8 * (pair B K (F x x) (F x y) + pair B K (F y y) (F x y)) := by
  simp only [norm,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
    hs y x,pair_symm (F x y) (F x x),pair_symm (F x y) (F y y)]
  ring

theorem odd_zero [CharZero K] (F : Map₂ K V B) (hs : ∀ x y, F x y = F y x) (x y : V)
    (h : ∀ c : K, norm F (c • x + y) = norm F (c • x - y)) :
    pair B K (F x x) (F x y) = 0 := by
  have he (c : K) := odd F hs (c • x) y
  have hh (c : K) : 0 = 8 * (c * (c * (c * pair B K (F x x) (F x y))) +
      c * pair B K (F y y) (F x y)) := by
    have H := he c
    rw [h,sub_self] at H
    simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul] using H
  apply mul_left_cancel₀ (show (48 : K) ≠ 0 by norm_num)
  linear_combination 2 * hh 1 - hh 2

theorem saturated (U W : Submodule K (Hyper B K))
    (h : ∀ a ∈ U, ∀ b ∈ W, pair B K a b = 0)
    (hf : finrank K U + finrank K W = 2 * Fintype.card B)
    {z : Hyper B K} (hz : ∀ b ∈ W, pair B K b z = 0) : z ∈ U := by
  have he : U ≤ (pair B K).orthogonal W :=
    fun a ha => LinearMap.BilinForm.mem_orthogonal_iff.mpr fun b hb =>
      (pair_symm _ _).trans (h a ha b hb)
  have heq : U = (pair B K).orthogonal W := by
    apply Submodule.eq_of_le_of_finrank_le he
    rw [LinearMap.BilinForm.finrank_orthogonal (nondegenerate B K),dimension]
    omega
  rw [heq]
  exact LinearMap.BilinForm.mem_orthogonal_iff.mpr hz

theorem no_flat {D : Type} [AddCommGroup D] [Module K D] (w : I → J → K)
    (hw : ∀ j, ∑ i, w i j ≠ 0) (T : (J → K) →ₗ[K] D)
    (hd : 2 * finrank K T.range < Fintype.card J)
    (h : ∀ u, T u = 0 → ∀ y, T y = 0 → four w 1 1 u y = 0) : False := by
  obtain ⟨u,s,hu,hs,hf⟩ := tests T.rangeRestrict
  have hz (v) : T.rangeRestrict v = 0 ↔ T v = 0 := Subtype.ext_iff
  simp only [hz] at hu hf
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
  exact hw j (hf (fun j => ∑ i, w i j) (fun y hy => by
    simpa [four] using h u hu y hy) j hj)

end
end TruthMines.Results.BorderStrength
