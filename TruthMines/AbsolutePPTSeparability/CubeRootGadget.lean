import TruthMines.AbsolutePPTSeparability.Defs
import Mathlib.Analysis.Real.Sqrt

/-!
# Cube-Root-of-Unity Three-Product-Projector Averaging Gadget

Proves that averaging three pure product rank-one operators phased by the complex cube roots of
unity `ω ∈ {1, (-1 ± i√3)/2}` cancels all cross terms and constructively places every operator of
the form
`|α₀ β₁ u₀ ⊗ v₁ - α₁ β₀ u₁ ⊗ v₀⟩⟨...| + (α₀ β₀)^2 |u₀ ⊗ v₀⟩⟨...| + (α₁ β₁)^2 |u₁ ⊗ v₁⟩⟨...|`
inside `IsSeparableCone`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- The three complex cube roots of unity `1, (-1 + i√3)/2, (-1 - i√3)/2`. -/
noncomputable def cubeRootUnity : Fin 3 → ℂ
  | 0 => 1
  | 1 => (-((2 : ℂ)⁻¹)) + (((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) * Complex.I
  | _ => (-((2 : ℂ)⁻¹)) - (((Real.sqrt 3 : ℝ) : ℂ) * (2 : ℂ)⁻¹) * Complex.I

private theorem cubeRootUnity_norm (k : Fin 3) :
    cubeRootUnity k * star (cubeRootUnity k) = 1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases k
  · simp [cubeRootUnity]
  · apply Complex.ext <;>
      simp [cubeRootUnity] <;>
      nlinarith [hs3]
  · apply Complex.ext <;>
      simp [cubeRootUnity] <;>
      nlinarith [hs3]

private theorem cubeRootUnity_moments :
    (∑ _k : Fin 3, (1 : ℂ)) = 3 ∧
    (∑ k : Fin 3, cubeRootUnity k * star (cubeRootUnity k)) = 3 ∧
    (∑ k : Fin 3, cubeRootUnity k) = 0 ∧
    (∑ k : Fin 3, star (cubeRootUnity k)) = 0 ∧
    (∑ k : Fin 3, cubeRootUnity k * cubeRootUnity k) = 0 ∧
    (∑ k : Fin 3, star (cubeRootUnity k) * star (cubeRootUnity k)) = 0 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [cubeRootUnity_norm]; simp
  · apply Complex.ext <;> (simp [Fin.sum_univ_three, cubeRootUnity]; try norm_num)
  · apply Complex.ext <;> (simp [Fin.sum_univ_three, cubeRootUnity]; try norm_num)
  · apply Complex.ext <;> (simp [Fin.sum_univ_three, cubeRootUnity]; try nlinarith [hs3])
  · apply Complex.ext <;> (simp [Fin.sum_univ_three, cubeRootUnity]; try nlinarith [hs3])

/-- **Cube-Root-of-Unity 3-Product-Projector Averaging Theorem**:
for any local vectors `u₀ u₁ : α → ℂ`, `v₀ v₁ : β → ℂ` and real amplitudes `α₀ α₁ β₀ β₁ : ℝ`,
`|α₀ β₁ u₀ ⊗ v₁ - α₁ β₀ u₁ ⊗ v₀⟩⟨...| + (α₀ β₀)^2 |u₀ ⊗ v₀⟩⟨...| + (α₁ β₁)^2 |u₁ ⊗ v₁⟩⟨...|`
belongs to `IsSeparableCone`. -/
theorem cubeRootPair_isSeparableCone {α β : Type*}
    (u₀ u₁ : α → ℂ) (v₀ v₁ : β → ℂ) (α₀ α₁ β₀ β₁ : ℝ) :
    IsSeparableCone
      (projVec (fun p : α × β =>
          ((α₀ * β₁ : ℝ) : ℂ) * tensorVec u₀ v₁ p - ((α₁ * β₀ : ℝ) : ℂ) * tensorVec u₁ v₀ p) +
        (((α₀ * β₀) ^ 2 : ℝ) : ℂ) • productProj u₀ v₀ +
        (((α₁ * β₁) ^ 2 : ℝ) : ℂ) • productProj u₁ v₁) := by
  let a : Fin 3 → α → ℂ := fun k i =>
    (α₀ : ℂ) * u₀ i - cubeRootUnity k * (α₁ : ℂ) * u₁ i
  let b : Fin 3 → β → ℂ := fun k j =>
    (β₁ : ℂ) * v₁ j + star (cubeRootUnity k) * (β₀ : ℂ) * v₀ j
  have hcone : IsSeparableCone
      ((((3 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin 3, productProj (a k) (b k)) :=
    (IsSeparableCone.sum Finset.univ _ fun k _ => IsSeparableCone.productProj (a k) (b k)).smul
      (by norm_num)
  suffices heq :
      ((((3 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin 3, productProj (a k) (b k)) =
        projVec (fun p : α × β =>
          ((α₀ * β₁ : ℝ) : ℂ) * tensorVec u₀ v₁ p - ((α₁ * β₀ : ℝ) : ℂ) * tensorVec u₁ v₀ p) +
        (((α₀ * β₀) ^ 2 : ℝ) : ℂ) • productProj u₀ v₀ +
        (((α₁ * β₁) ^ 2 : ℝ) : ℂ) • productProj u₁ v₁ by
    rwa [← heq]
  rcases cubeRootUnity_moments with ⟨hm0, hmnorm, hm1, hm1s, hm2, hm2s⟩
  ext p q
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul,
    productProj, projVec_apply, tensorVec_apply]
  have hvec : ∀ k : Fin 3, ∀ r : α × β,
      a k r.1 * b k r.2 =
        ((α₀ : ℂ) * (β₁ : ℂ) * (u₀ r.1 * v₁ r.2) - (α₁ : ℂ) * (β₀ : ℂ) * (u₁ r.1 * v₀ r.2)) +
        star (cubeRootUnity k) * ((α₀ : ℂ) * (β₀ : ℂ) * (u₀ r.1 * v₀ r.2)) -
        cubeRootUnity k * ((α₁ : ℂ) * (β₁ : ℂ) * (u₁ r.1 * v₁ r.2)) := by
    intro k r
    have hk : cubeRootUnity k * star (cubeRootUnity k) = 1 := cubeRootUnity_norm k
    calc a k r.1 * b k r.2
        = ((α₀ : ℂ) * u₀ r.1 - cubeRootUnity k * (α₁ : ℂ) * u₁ r.1) *
            ((β₁ : ℂ) * v₁ r.2 + star (cubeRootUnity k) * (β₀ : ℂ) * v₀ r.2) := rfl
      _ = ((α₀ : ℂ) * (β₁ : ℂ) * (u₀ r.1 * v₁ r.2) -
            (cubeRootUnity k * star (cubeRootUnity k)) *
              ((α₁ : ℂ) * (β₀ : ℂ) * (u₁ r.1 * v₀ r.2))) +
          star (cubeRootUnity k) * ((α₀ : ℂ) * (β₀ : ℂ) * (u₀ r.1 * v₀ r.2)) -
          cubeRootUnity k * ((α₁ : ℂ) * (β₁ : ℂ) * (u₁ r.1 * v₁ r.2)) := by ring
      _ = _ := by rw [hk, one_mul]
  simp_rw [hvec]
  let X : α × β → ℂ := fun r =>
    (α₀ : ℂ) * (β₁ : ℂ) * (u₀ r.1 * v₁ r.2) - (α₁ : ℂ) * (β₀ : ℂ) * (u₁ r.1 * v₀ r.2)
  let Y : α × β → ℂ := fun r => (α₀ : ℂ) * (β₀ : ℂ) * (u₀ r.1 * v₀ r.2)
  let W : α × β → ℂ := fun r => (α₁ : ℂ) * (β₁ : ℂ) * (u₁ r.1 * v₁ r.2)
  change (((3 : ℝ)⁻¹ : ℝ) : ℂ) *
      (∑ k : Fin 3,
        (X p + star (cubeRootUnity k) * Y p - cubeRootUnity k * W p) *
        star (X q + star (cubeRootUnity k) * Y q - cubeRootUnity k * W q)) = _
  have hexp :
      (∑ k : Fin 3,
        (X p + star (cubeRootUnity k) * Y p - cubeRootUnity k * W p) *
        star (X q + star (cubeRootUnity k) * Y q - cubeRootUnity k * W q)) =
      (∑ _k : Fin 3, (1 : ℂ)) * (X p * star (X q)) +
      (∑ k : Fin 3, cubeRootUnity k * star (cubeRootUnity k)) *
        (Y p * star (Y q) + W p * star (W q)) +
      (∑ k : Fin 3, cubeRootUnity k) * (X p * star (Y q) - W p * star (X q)) +
      (∑ k : Fin 3, star (cubeRootUnity k)) * (Y p * star (X q) - X p * star (W q)) -
      (∑ k : Fin 3, cubeRootUnity k * cubeRootUnity k) * (W p * star (Y q)) -
      (∑ k : Fin 3, star (cubeRootUnity k) * star (cubeRootUnity k)) * (Y p * star (W q)) := by
    simp only [star_sub, star_add, star_mul, star_star, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, hm0, hmnorm, hm1, hm1s, hm2, hm2s]
  dsimp [X, Y, W]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat,
    map_sub, map_mul, Complex.conj_ofReal]
  ring

end TruthMines.AbsolutePPTSeparability
