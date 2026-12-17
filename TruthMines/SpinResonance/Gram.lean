module

public import TruthMines.SpinResonance.Barrier

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A symmetric contractive pairing conserved by the dynamics. It includes
arbitrary signed masks on a full eigenbasis, with arbitrary multiplicities. -/
structure Probe (H : F →ₗ[ℝ] F) where
  B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ
  bound : ∀ u v, |B u v| ≤ ‖u‖ * ‖v‖
  symm : ∀ u v, B u v = B v u
  commute : ∀ u v, B (H u) v = B u (H v)

variable {H : F →ₗ[ℝ] F} {x y u v : F} {E : ℝ}

/-- After a small change of the source vector, applying the shifted
operator reproduces a positive multiple of the target up to relative error. -/
def Transport (H : F →ₗ[ℝ] F) (E : ℝ) (x y u : F) : Prop :=
  ‖u - x‖ ≤ 1/32 ∧ ∃ a : ℝ, 0 < a ∧
    ‖(E • LinearMap.id - H : F →ₗ[ℝ] F) u - a • y‖ ≤ a/32

/-- Transfer the diagonal pairing to a common off-diagonal pairing,
accounting separately for the change of frame and the residual. -/
theorem Probe.transfer (P : Probe H) (hy : ‖y‖ ≤ 1)
    (hu : Transport H E x y u) (hv : ‖v - y‖ ≤ 1/32) :
    ∃ a : ℝ, 0 < a ∧
      |P.B ((E • LinearMap.id - H : F →ₗ[ℝ] F) u) v - a * P.B y y| ≤ a/8 := by
  obtain ⟨_, a, ha, hr⟩ := hu
  let L : F →ₗ[ℝ] F := E • LinearMap.id - H
  have hv' : ‖v‖ ≤ 2 := by
    linarith [norm_sub_norm_le v y]
  refine ⟨a, ha, ?_⟩
  have h : P.B (L u) v - a * P.B y y =
      P.B (L u - a • y) v + a * P.B y (v-y) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_pos ha]
  have h₁ := (P.bound (L u - a • y) v).trans
    (mul_le_mul hr hv' (norm_nonneg _) (by positivity))
  have h₂ := (P.bound y (v-y)).trans
    (mul_le_mul hy hv (norm_nonneg _) (by norm_num))
  linarith [mul_le_mul_of_nonneg_left h₂ ha.le]

theorem Probe.no_separation (P : Probe H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hu : Transport H E x y u) (hv : Transport H E y x v)
    (h₁ : 1/4 ≤ P.B x x) (h₂ : P.B y y ≤ -(1/4)) : False := by
  obtain ⟨a, ha, ha'⟩ := P.transfer hy hu hv.1
  obtain ⟨b, hb, hb'⟩ := P.transfer hx hv hu.1
  have hc : P.B ((E • LinearMap.id - H : F →ₗ[ℝ] F) u) v =
      P.B ((E • LinearMap.id - H : F →ₗ[ℝ] F) v) u := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, smul_eq_mul]
    rw [P.symm u v, P.commute u v, P.symm u (H v)]
  rw [hc] at ha'
  linarith [(abs_le.mp ha').2, (abs_le.mp hb').1,
    mul_le_mul_of_nonneg_left h₂ ha.le, mul_le_mul_of_nonneg_left h₁ hb.le]

end TruthMines.SpinResonance
