module

public import TruthMines.OddRotation.Diagonal
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The two places identify the real base change with the product
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

variable {E : Type*} [Field E] [CharZero E]
variable {σ τ : E →ₐ[ℚ] ℝ} {a : Quad E}

theorem separate_places (hne : σ ≠ τ) : ∃ z, σ z ≠ τ z := by
  by_contra! h
  exact hne (DFunLike.ext _ _ h)

theorem atPlace_mul (σ : E →ₐ[ℚ] ℝ) (a x : Quad E) (z : E) :
    atPlace σ a (z • x) = σ z • atPlace σ a x := by
  ext i
  simp [atPlace]
  ring

theorem place_span (σ : E →ₐ[ℚ] ℝ) (ha : ∀ i, a i ≠ 0)
    (S : Submodule ℝ Slots) (f : V →ₗ[ℝ] Slots)
    (h : ∀ x, f (atPlace σ a x) ∈ S) (u : V) : f u ∈ S := by
  have he : u = ∑ i, (Pi.single i (u i) : V) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum]
  refine S.sum_mem fun i _ => ?_
  let r := Real.sqrt |σ (a i)|
  have hn : r ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr ((map_ne_zero_iff σ σ.injective).mpr (ha i)))).ne'
  have hx : (Pi.single i (u i) : V) = (u i / r) • atPlace σ a (Pi.single i 1) := by
    ext j
    by_cases hji : j = i
    · subst j
      change _ = u i / r * (r * σ ((Pi.single i 1 : Quad E) i))
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one, mul_one, div_mul_cancel₀ _ hn]
    · simp [Pi.single_apply, hji, atPlace]
  rw [hx, map_smul]
  exact S.smul_mem _ (h _)

theorem both_places (hne : σ ≠ τ) (ha : ∀ i, a i ≠ 0)
    (S : Submodule ℝ Slots) (h : ∀ x, realPoint σ τ a x ∈ S) : S = ⊤ := by
  obtain ⟨z, hz⟩ := separate_places hne
  have sub (x : Quad E) (c : ℝ) :
      ((σ z - c) • atPlace σ a x, (τ z - c) • atPlace τ a x) ∈ S := by
    have hs := S.sub_mem (h (z • x)) (S.smul_mem c (h x))
    simp only [realPoint, LinearMap.prod_apply, Function.prod, atPlace_mul, Prod.smul_mk,
      Prod.mk_sub_mk, ← sub_smul] at hs
    exact hs
  have left (x : Quad E) : LinearMap.inl ℝ V V (atPlace σ a x) ∈ S := by
    have hs := S.smul_mem (σ z - τ z)⁻¹ (sub x (τ z))
    simpa [inv_smul_smul₀ (sub_ne_zero.mpr hz)] using hs
  have right (x : Quad E) : LinearMap.inr ℝ V V (atPlace τ a x) ∈ S := by
    have hs := S.smul_mem (τ z - σ z)⁻¹ (sub x (σ z))
    simpa [inv_smul_smul₀ (sub_ne_zero.mpr hz.symm)] using hs
  apply top_unique
  rintro ⟨x, y⟩ _
  simpa using S.add_mem (place_span σ ha S _ left x) (place_span τ ha S _ right y)

theorem real_bijective [FiniteDimensional ℚ E] (hd : finrank ℚ E = 2)
    (hne : σ ≠ τ) (hs : signature σ τ a) :
    Function.Bijective ((realPoint σ τ a).liftBaseChange ℝ) := by
  have hr : ((realPoint σ τ a).liftBaseChange ℝ).range = ⊤ := by
    rw [LinearMap.range_liftBaseChange]
    exact both_places hne (coeff_ne hs) _ fun x => Submodule.subset_span ⟨x, rfl⟩
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_),
    LinearMap.range_eq_top.mp hr⟩
  have hh := ((realPoint σ τ a).liftBaseChange ℝ).finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_prod, finrank_pi, finrank_baseChange,
    ← finrank_mul_finrank ℚ E (Quad E), hd, finrank_pi, Fintype.card_fin] at hh
  omega

end

end TruthMines.OddRotation
