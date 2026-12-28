module

public import TruthMines.Results.OptimalMatrixOrbitDimension.OrbitGreatCircle

/-! # Orbit-metric tests at any radius in a field-orthonormal plane -/

@[expose] public section

open Real
open scoped InnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {e : ℝ}
    {F : RowSpace 𝕜 n → Coordinates m}

theorem RowBounds.rescale (h : RowBounds F e) {s : ℝ} (hs : 0<s) :
    RowBounds (fun x : RowSpace 𝕜 n => s⁻¹ • F ((s : 𝕜) • x)) e := by
  have hnorm (v : Coordinates m) : ‖s⁻¹ • v‖ = ‖v‖/s := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),div_eq_inv_mul]
  have hrownorm (x : RowSpace 𝕜 n) : ‖(s:𝕜) • x‖ = s * ‖x‖ := by
    rw [norm_smul,RCLike.norm_ofReal,abs_of_pos hs]
  constructor
  · intro x y; rw [← smul_sub, hnorm, div_le_iff₀ hs]
    have h' := h.upper ((s:𝕜) • x) ((s:𝕜) • y)
    rw [← smul_sub, hrownorm, mul_comm] at h'
    exact h'
  · intro c hc x; rw [smul_comm (s:𝕜) c, h.phase c hc]
  · intro x y ho
    have hor : ⟪(s:𝕜) • x,(s:𝕜) • y⟫_𝕜 = 0 := by simp only [inner_smul_left,inner_smul_right,ho,mul_zero]
    have h' := h.orthogonal _ _ hor
    rw [hrownorm,hrownorm,show (s*‖x‖)^2+(s*‖y‖)^2 = s^2*(‖x‖^2+‖y‖^2) by ring,
      Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le] at h'
    rw [← smul_sub,hnorm]
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      s * √(‖x‖^2+‖y‖^2) ≤ _ := h'
      _ = _ := by field_simp

theorem RowBounds.plane (h : RowBounds F e) (he : 0 ≤ e)
    (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : ⟪x,y⟫_𝕜 = 0) :
    PlaneBounds (F ∘ circleRow x y) e := by
  constructor
  · intro t
    simp only [Function.comp_apply,circleRow_add_pi]
    have h' := h.phase (-1 : 𝕜) (by simp) (circleRow x y t)
    simpa using h'
  · intro t d hd
    refine (h.upper _ _).trans ?_
    apply (sq_le_sq₀ (norm_nonneg _) hd).mp
    rw [circleRow_step_sq x y hx hy hxy]
    have hl := Real.sin_sq_le_sq (x := d/2)
    nlinarith
  · intro t
    have ho := circleRow_quarter_orthogonal x y hx hy hxy t
    have h' := h.orthogonal _ _ ho
    rw [circleRow_norm x y hx hy hxy, circleRow_norm x y hx hy hxy] at h'
    norm_num only [one_pow, Nat.reduceAdd] at h'
    change 1/(1+e) ≤ ‖F (circleRow x y (t+π/2)) - F (circleRow x y t)‖
    rw [norm_sub_rev,div_le_iff₀ (by positivity)]
    have hs : 0 < sqrt 2 := by positivity
    apply (mul_le_mul_iff_right₀ hs).mp
    nlinarith only [h']

end TruthMines.Results.OptimalMatrixOrbitDimension
