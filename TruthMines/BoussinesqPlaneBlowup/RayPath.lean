import TruthMines.BoussinesqPlaneBlowup.RayModel
import TruthMines.BoussinesqPlaneBlowup.RayTune

/-!
# One stage of the cascade along the centre

The background is a path `E` of matrices with `E 0 = 1` whose first derivative at time zero has the
entry `Ω = E' 0 1 0 > 0`. A layer with direction `p̂ = (δ, √(1-δ²))` and size `G` is carried by it. We put
the data in the rescaled time `γ = δ √G s`, with `κ = Ω / (δ² √G)`.
-/

set_option autoImplicit false

open Set

namespace TruthMines.BoussinesqPlaneBlowup.Ray

/-- Paths of `2 × 2` matrices, given by their entries. -/
abbrev MatPath : Type := ℝ → Fin 2 → Fin 2 → ℝ

/-- A path of matrices with two derivatives on `[0, L]` which starts at the identity. -/
structure IsPath (L : ℝ) (E E' E'' : MatPath) : Prop where
  d1 : ∀ s ∈ Icc 0 L, ∀ i j, HasDerivWithinAt (fun s => E s i j) (E' s i j) (Icc 0 L) s
  d2 : ∀ s ∈ Icc 0 L, ∀ i j, HasDerivWithinAt (fun s => E' s i j) (E'' s i j) (Icc 0 L) s
  zero : ∀ i j, E 0 i j = if i = j then 1 else 0

/-- First component of the covector `cof(E) p̂` of the layer, `p̂ = (δ, √(1-δ²))`. -/
noncomputable def cov₁ (δ : ℝ) (E : Fin 2 → Fin 2 → ℝ) : ℝ := E 1 1 * δ - E 1 0 * √(1 - δ ^ 2)

/-- Second component of the covector `cof(E) p̂` of the layer. -/
noncomputable def cov₂ (δ : ℝ) (E : Fin 2 → Fin 2 → ℝ) : ℝ := E 0 0 * √(1 - δ ^ 2) - E 0 1 * δ

/-- The data of one stage: background, tilt `δ`, rotation `Ω`, feedback `σ₀` of the layer, and the
part `β₀` of the buoyancy which does not come from the layer. -/
structure Stage (Λ δ Ω σ₀ β₀ L : ℝ) (E E' E'' : MatPath) : Prop where
  path : IsPath L E E' E''
  b1 : ∀ s ∈ Icc 0 L, ∀ i j, |E' s i j| ≤ Λ
  b2 : ∀ s ∈ Icc 0 L, ∀ i j, |E'' s i j| ≤ Λ
  rot : E' 0 1 0 = Ω
  hΛ : 2 ≤ Λ
  hΩ : 1 / Λ ≤ Ω
  hδ : 0 < δ
  small : Λ ^ 100 * δ ≤ 1
  hL : 23 / 20 * (δ / Ω) ≤ L
  hσ : |σ₀| ≤ Λ
  hβ : |β₀| ≤ Λ

/-- Change to the rescaled time. -/
theorem rescale {f : ℝ → ℝ} {f' τ L γ : ℝ} (hτ : 0 ≤ τ) (hL : τ * (23 / 5) ≤ L)
    (h : HasDerivWithinAt f f' (Icc 0 L) (τ * γ)) :
    HasDerivWithinAt (fun γ => f (τ * γ)) (τ * f') J γ := by
  have h1 : HasDerivWithinAt (fun γ => τ * γ) τ J γ :=
    ((hasDerivAt_id γ).const_mul τ).hasDerivWithinAt.congr_deriv (mul_one τ)
  have h2 := HasDerivWithinAt.comp γ h h1
    (fun x hx => ⟨mul_nonneg hτ hx.1, (mul_le_mul_of_nonneg_left hx.2 hτ).trans hL⟩)
  exact h2.congr_deriv (mul_comm _ _)

theorem one_sub_sqrt {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    |√(1 - δ ^ 2) - 1| ≤ δ ^ 2 := by
  have h2 : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have h3 : 1 - δ ^ 2 ≤ √(1 - δ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg δ])
  have h4 : √(1 - δ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg δ])
  rw [abs_le]; constructor <;> linarith [sq_nonneg δ]

namespace Stage

variable {Λ δ Ω σ₀ β₀ L : ℝ} {E E' E'' : MatPath} (h : Stage Λ δ Ω σ₀ β₀ L E E' E'') {κ : ℝ}
include h

theorem Λ0 : 0 < Λ := by linarith [h.hΛ]

theorem Ω0 : 0 < Ω := lt_of_lt_of_le (by have := h.Λ0; positivity) h.hΩ

/-- Powers of `Λ` do not matter against `δ`. -/
theorem small3 : Λ ^ 3 * δ ≤ 1 / 10 ^ 29 := by
  have h1 : (2 : ℝ) ^ 97 ≤ Λ ^ 97 := pow_le_pow_left₀ (by norm_num) h.hΛ 97
  have h2 : 0 ≤ Λ ^ 3 * δ := mul_nonneg (pow_nonneg h.Λ0.le 3) h.hδ.le
  have h3 : Λ ^ 97 * (Λ ^ 3 * δ) ≤ 1 := by
    have : Λ ^ 97 * (Λ ^ 3 * δ) = Λ ^ 100 * δ := by ring
    rw [this]; exact h.small
  have h4 := (mul_le_mul_of_nonneg_right h1 h2).trans h3
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans ?_ h4
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) h2

theorem Λδ : Λ * δ ≤ Λ ^ 3 * δ / 4 := by
  have h1 : (2 : ℝ) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by norm_num) h.hΛ 2
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg h.Λ0.le h.hδ.le)
  linarith

theorem Λ2δ : Λ ^ 2 * δ ≤ Λ ^ 3 * δ / 2 := by
  have h2 := mul_le_mul_of_nonneg_right h.hΛ (mul_nonneg (sq_nonneg Λ) h.hδ.le)
  linarith

theorem δ_le : δ ≤ Λ ^ 3 * δ / 8 := by
  have h2 := mul_le_mul_of_nonneg_right h.hΛ h.hδ.le
  linarith [h.Λδ]

theorem δ_small : δ ≤ 1 / 10 ^ 20 := by
  have h1 := h.δ_le
  have h2 := h.small3
  norm_num at h2 ⊢
  linarith

variable (hκ : κ ∈ Icc (19 / 100 : ℝ) (23 / 100))
include hκ

/-- The unit of time `τ = κ δ / Ω = 1 / (δ √G)`. -/
theorem tick_pos : 0 < κ * δ / Ω :=
  div_pos (mul_pos (by linarith [hκ.1]) h.hδ) h.Ω0

theorem tick_le : κ * δ / Ω ≤ 23 / 100 * (Λ * δ) := by
  have h1 : 1 / Ω ≤ Λ := by
    rw [div_le_iff₀ h.Ω0]
    have := h.hΩ
    rwa [div_le_iff₀ h.Λ0, mul_comm] at this
  calc κ * δ / Ω = κ * δ * (1 / Ω) := by ring
    _ ≤ 23 / 100 * δ * Λ := mul_le_mul (mul_le_mul_of_nonneg_right hκ.2 h.hδ.le) h1
        (one_div_nonneg.mpr h.Ω0.le) (by have := h.hδ; positivity)
    _ = _ := by ring

theorem tick_le_one : κ * δ / Ω ≤ 1 := by
  have h1 := h.tick_le hκ
  have h2 := h.Λδ
  have h3 := h.small3
  norm_num at h3
  linarith

theorem tick_end : κ * δ / Ω * (23 / 5) ≤ L := by
  refine le_trans ?_ h.hL
  have h1 : 0 ≤ δ / Ω := (div_pos h.hδ h.Ω0).le
  have h2 := mul_le_mul_of_nonneg_right hκ.2 h1
  calc κ * δ / Ω * (23 / 5) = κ * (δ / Ω) * (23 / 5) := by ring
    _ ≤ _ := by linarith

theorem tick_mem {γ : ℝ} (hγ : γ ∈ J) : κ * δ / Ω * γ ∈ Icc 0 L :=
  ⟨mul_nonneg (h.tick_pos hκ).le hγ.1,
    (mul_le_mul_of_nonneg_left hγ.2 (h.tick_pos hκ).le).trans (h.tick_end hκ)⟩

theorem d1' {γ : ℝ} (hγ : γ ∈ J) (i j : Fin 2) :
    HasDerivWithinAt (fun γ => E (κ * δ / Ω * γ) i j) (κ * δ / Ω * E' (κ * δ / Ω * γ) i j) J γ :=
  rescale (h.tick_pos hκ).le (h.tick_end hκ) (h.path.d1 _ (h.tick_mem hκ hγ) i j)

theorem d2' {γ : ℝ} (hγ : γ ∈ J) (i j : Fin 2) :
    HasDerivWithinAt (fun γ => κ * δ / Ω * E' (κ * δ / Ω * γ) i j)
      (κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) i j)) J γ :=
  (rescale (h.tick_pos hκ).le (h.tick_end hκ)
    (h.path.d2 _ (h.tick_mem hκ hγ) i j)).const_mul (κ * δ / Ω)

theorem bd1 (i j : Fin 2) : |κ * δ / Ω * E' (κ * δ / Ω * 0) i j| ≤ 3 / 20 * (Λ ^ 3 * δ) := by
  have ht : |κ * δ / Ω| ≤ 23 / 100 * (Λ * δ) := by
    rw [abs_of_pos (h.tick_pos hκ)]; exact h.tick_le hκ
  refine (abs_mul_le ht (h.b1 _ (h.tick_mem hκ ⟨le_rfl, by norm_num⟩) i j)).trans ?_
  have h2 := h.Λ2δ
  have h3 := mul_nonneg (pow_nonneg h.Λ0.le 3) h.hδ.le
  nlinarith

theorem bd2 {γ : ℝ} (hγ : γ ∈ J) (i j : Fin 2) :
    |κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) i j)| ≤ 1 / 10 * (Λ ^ 3 * δ) * δ := by
  have ht : |κ * δ / Ω| ≤ 23 / 100 * (Λ * δ) := by
    rw [abs_of_pos (h.tick_pos hκ)]; exact h.tick_le hκ
  have h1 := abs_mul_le ht (abs_mul_le ht (h.b2 _ (h.tick_mem hκ hγ) i j))
  refine h1.trans ?_
  have h3 := mul_nonneg (mul_nonneg (pow_nonneg h.Λ0.le 3) h.hδ.le) h.hδ.le
  nlinarith

/-- The background of the stage in rescaled time. -/
noncomputable def frame : Frame κ δ (30 * (Λ ^ 3 * δ)) where
  A γ := E (κ * δ / Ω * γ) 1 1
  A' γ := κ * δ / Ω * E' (κ * δ / Ω * γ) 1 1
  A'' γ := κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) 1 1)
  L γ := -E (κ * δ / Ω * γ) 0 1
  L' γ := -(κ * δ / Ω * E' (κ * δ / Ω * γ) 0 1)
  L'' γ := -(κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) 0 1))
  f γ := E (κ * δ / Ω * γ) 1 1 - √(1 - δ ^ 2) / δ * E (κ * δ / Ω * γ) 1 0
  f' γ := κ * δ / Ω * E' (κ * δ / Ω * γ) 1 1 -
    √(1 - δ ^ 2) / δ * (κ * δ / Ω * E' (κ * δ / Ω * γ) 1 0)
  f'' γ := κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) 1 1) -
    √(1 - δ ^ 2) / δ * (κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) 1 0))
  q γ := √(1 - δ ^ 2) * E (κ * δ / Ω * γ) 0 0 - δ * E (κ * δ / Ω * γ) 0 1
  q' γ := √(1 - δ ^ 2) * (κ * δ / Ω * E' (κ * δ / Ω * γ) 0 0) -
    δ * (κ * δ / Ω * E' (κ * δ / Ω * γ) 0 1)
  q'' γ := √(1 - δ ^ 2) * (κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) 0 0)) -
    δ * (κ * δ / Ω * (κ * δ / Ω * E'' (κ * δ / Ω * γ) 0 1))
  ρ := √(1 - δ ^ 2)
  σ := σ₀ * κ ^ 2 * δ ^ 3 / Ω ^ 2
  κl := hκ.1
  κu := hκ.2
  δ0 := h.hδ
  δ1 := h.δ_small
  δe := by linarith [h.δ_le, h.hδ]
  e1 := by have := h.small3; norm_num at this ⊢; linarith
  hA := by
    have h3 := mul_nonneg (pow_nonneg h.Λ0.le 3) h.hδ.le
    have h4 := h.δ_small
    refine near_of_bounds (fun γ hγ => h.d1' hκ hγ 1 1) (fun γ hγ => h.d2' hκ hγ 1 1) ?_ ?_
      fun γ hγ => (h.bd2 hκ hγ 1 1).trans ?_
    · simpa [h.path.zero] using h3
    · rw [sub_zero]; exact (h.bd1 hκ 1 1).trans (by linarith)
    · norm_num at h4; nlinarith [h.hδ]
  hL := by
    have h3 := mul_nonneg (pow_nonneg h.Λ0.le 3) h.hδ.le
    have h4 := h.δ_small
    refine near_of_bounds (fun γ hγ => (h.d1' hκ hγ 0 1).neg) (fun γ hγ => (h.d2' hκ hγ 0 1).neg)
      ?_ ?_ fun γ hγ => ?_
    · simpa [h.path.zero] using h3
    · rw [sub_zero, abs_neg]; exact (h.bd1 hκ 0 1).trans (by linarith)
    · rw [abs_neg]
      refine (h.bd2 hκ hγ 0 1).trans ?_
      norm_num at h4; nlinarith [h.hδ]
  hf := by
    have h3 := mul_nonneg (pow_nonneg h.Λ0.le 3) h.hδ.le
    have h4 := h.δ_small
    have hδ := h.hδ
    have hρ1 : √(1 - δ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg δ])
    have hρ0 := Real.sqrt_nonneg (1 - δ ^ 2)
    refine near_of_bounds (fun γ hγ => (h.d1' hκ hγ 1 1).sub ((h.d1' hκ hγ 1 0).const_mul _))
      (fun γ hγ => (h.d2' hκ hγ 1 1).sub ((h.d2' hκ hγ 1 0).const_mul _)) ?_ ?_ fun γ hγ => ?_
    · simpa [h.path.zero] using h3
    · have e1 : √(1 - δ ^ 2) / δ * (κ * δ / Ω * E' (κ * δ / Ω * 0) 1 0) = √(1 - δ ^ 2) * κ := by
        have := h.Ω0.ne'
        rw [mul_zero, h.rot]; field_simp
      rw [e1, show κ * δ / Ω * E' (κ * δ / Ω * 0) 1 1 - √(1 - δ ^ 2) * κ - -κ =
        κ * δ / Ω * E' (κ * δ / Ω * 0) 1 1 - (√(1 - δ ^ 2) - 1) * κ by ring]
      have h5 := abs_mul_le (one_sub_sqrt hδ (h4.trans (by norm_num)))
        (show |κ| ≤ 1 by rw [abs_of_nonneg (by linarith [hκ.1])]; linarith [hκ.2])
      refine (abs_sub _ _).trans ((add_le_add (h.bd1 hκ 1 1) h5).trans ?_)
      have h6 := h.δ_le
      norm_num at h4; nlinarith
    · have h5 : |√(1 - δ ^ 2) / δ| ≤ 1 / δ := by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right hρ1 hδ.le
      refine (abs_sub _ _).trans ((add_le_add (h.bd2 hκ hγ 1 1)
        (abs_mul_le h5 (h.bd2 hκ hγ 1 0))).trans ?_)
      have e1 : 1 / δ * (1 / 10 * (Λ ^ 3 * δ) * δ) = 1 / 10 * (Λ ^ 3 * δ) := by field_simp
      rw [e1]
      norm_num at h4; nlinarith
  hq := by
    have h3 := mul_nonneg (pow_nonneg h.Λ0.le 3) h.hδ.le
    have h4 := h.δ_small
    have hδ := h.hδ
    have hδ1 : |δ| ≤ 1 := by rw [abs_of_pos hδ]; exact h4.trans (by norm_num)
    have hρ1 : |√(1 - δ ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg δ])
    refine near_of_bounds (fun γ hγ => ((h.d1' hκ hγ 0 0).const_mul _).sub
      ((h.d1' hκ hγ 0 1).const_mul _)) (fun γ hγ => ((h.d2' hκ hγ 0 0).const_mul _).sub
        ((h.d2' hκ hγ 0 1).const_mul _)) ?_ ?_ fun γ hγ => ?_
    · have h5 := one_sub_sqrt hδ (h4.trans (by norm_num))
      have h6 := h.δ_le
      simp only [mul_zero, h.path.zero, ite_true, mul_one, Fin.isValue, zero_ne_one, ite_false,
        sub_zero]
      norm_num at h4; nlinarith
    · rw [sub_zero]
      refine (abs_sub _ _).trans ((add_le_add (abs_mul_le hρ1 (h.bd1 hκ 0 0))
        (abs_mul_le hδ1 (h.bd1 hκ 0 1))).trans ?_)
      linarith
    · refine (abs_sub _ _).trans ((add_le_add (abs_mul_le hρ1 (h.bd2 hκ hγ 0 0))
        (abs_mul_le hδ1 (h.bd2 hκ hγ 0 1))).trans ?_)
      norm_num at h4; nlinarith
  hρ := by
    have h4 := h.δ_small
    have h6 := h.δ_le
    refine (one_sub_sqrt h.hδ (h4.trans (by norm_num))).trans ?_
    norm_num at h4; nlinarith [h.hδ]
  hσ := by
    have ht : |κ * δ / Ω| ≤ 23 / 100 * (Λ * δ) := by
      rw [abs_of_pos (h.tick_pos hκ)]; exact h.tick_le hκ
    have hδ1 : |δ| ≤ 1 := by rw [abs_of_pos h.hδ]; exact h.δ_small.trans (by norm_num)
    have ht1 : |κ * δ / Ω| ≤ 1 := by rw [abs_of_pos (h.tick_pos hκ)]; exact h.tick_le_one hκ
    have e1 : σ₀ * κ ^ 2 * δ ^ 3 / Ω ^ 2 = σ₀ * (κ * δ / Ω * (κ * δ / Ω * δ)) := by
      field_simp
    rw [e1]
    refine (abs_mul_le h.hσ (abs_mul_le ht (abs_mul_le ht1 hδ1))).trans ?_
    have h2 := h.Λ2δ
    have h3 := mul_nonneg (pow_nonneg h.Λ0.le 3) h.hδ.le
    nlinarith

end Stage

end TruthMines.BoussinesqPlaneBlowup.Ray
