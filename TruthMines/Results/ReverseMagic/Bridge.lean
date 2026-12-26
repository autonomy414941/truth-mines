module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Retaining a number penalty on a private two-body bridge

Use the underlying real Hilbert space, also for complex amplitudes. If
the pair cost is (I - σ P_i P_j)/2, take F = (P_i + σ P_j)/2. The two
amplitudes on the bridge are u,v. The positive square left over after
the effective F²/L interaction can pay for an extra penalty on v.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ReverseMagic.Bridge

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem square (u v : E) (F : E → E) (L : ℝ) (hL : 0 < L) :
    L * ‖v‖ ^ 2 - 2 * inner ℝ v (F u) + (‖F u‖ ^ 2 + ‖F v‖ ^ 2) / L =
    L * ‖v - L⁻¹ • F u‖ ^ 2 + ‖F v‖ ^ 2 / L := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL)]
  field_simp
  ring

theorem number_penalty (u v : E) (F : E → E) (hc : ∀ w, ‖F w‖ ≤ ‖w‖)
    (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M) (hLM : 2 * M ≤ L) :
    M * ‖v‖ ^ 2 - 2 * M / L ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      L * ‖v‖ ^ 2 - 2 * inner ℝ v (F u) + (‖F u‖ ^ 2 + ‖F v‖ ^ 2) / L := by
  rw [square u v F L hL]
  have hu : ‖L⁻¹ • F u‖ ≤ ‖u‖ / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hc u) hL.le
  let a := ‖v - L⁻¹ • F u‖
  have hp : ‖v‖ ≤ a + ‖u‖ / L := by
    calc
      ‖v‖ = ‖(v - L⁻¹ • F u) + L⁻¹ • F u‖ := by rw [sub_add_cancel]
      _ ≤ a + ‖L⁻¹ • F u‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl hu
  have hs : ‖v‖ ^ 2 ≤ 2 * a ^ 2 + 2 * (‖u‖ / L) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg v) hp 2
    nlinarith only [h, sq_nonneg (a - ‖u‖ / L)]
  rw [div_pow] at hs
  have h₁ := mul_le_mul_of_nonneg_left hs hM
  have h₂ := mul_le_mul_of_nonneg_right hLM (sq_nonneg a)
  have h₃ := div_nonneg (sq_nonneg ‖F v‖) hL.le
  have h₄ := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM)
      (sq_nonneg L)) (sq_nonneg ‖v‖)
  change M * ‖v‖ ^ 2 - 2 * M / L ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
    L * a ^ 2 + ‖F v‖ ^ 2 / L
  simp only [div_eq_mul_inv] at h₁ h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄]

/-- Identity on a joint eigenspace of the two endpoint Paulis. -/
theorem effective_pair (x y σ : ℝ) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hs : σ ^ 2 = 1) :
    1 - ((x + σ * y) / 2) ^ 2 = (1 - σ * x * y) / 2 := by
  have h : (σ * y) ^ 2 = 1 := by rw [mul_pow, hs, hy, one_mul]
  rw [div_pow, add_sq, h, hx]
  ring

omit [InnerProductSpace ℝ E] in
/-- The distance to the fresh-zero inclusion is the relevant quantity
in the later-block commutator, even if the two full unitaries are far. -/
theorem fresh_intertwiner {F : Type} [NormedAddCommGroup F]
    (J Z : E → F) (A : E → E) (B : F → F) (δ r : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hJ : ∀ x, ‖J x - Z x‖ ≤ δ * ‖x‖)
    (hA : ∀ x, ‖A x‖ ≤ r * ‖x‖)
    (hB : ∀ x y, ‖B x - B y‖ ≤ r * ‖x - y‖)
    (hZ : ∀ x, B (Z x) = Z (A x)) (x : E) :
    ‖B (J x) - J (A x)‖ ≤ 2 * r * δ * ‖x‖ := by
  calc
    _ ≤ ‖B (J x) - B (Z x)‖ + ‖B (Z x) - J (A x)‖ :=
      by simpa only [dist_eq_norm] using dist_triangle (B (J x)) (B (Z x)) (J (A x))
    _ ≤ r * (δ * ‖x‖) + δ * (r * ‖x‖) := by
      apply add_le_add
      · exact (hB _ _).trans (mul_le_mul_of_nonneg_left (hJ x) hr)
      · rw [hZ, norm_sub_rev]
        exact (hJ _).trans (mul_le_mul_of_nonneg_left (hA x) hd)
    _ = _ := by ring

end TruthMines.Results.ReverseMagic.Bridge
