import TruthMines.BoussinesqPlaneBlowup.NewtonStep

/-!
# The Newton iteration

Starting from a state with small errors, the Newton step can be repeated forever. The radius of
analyticity decreases by a factor of at most two in total and the errors decrease geometrically.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ} {hτ : 0 < τ} {d : Fin 2 → Shifts}

/-- The geometric factor of the iteration. -/
noncomputable def hf (k : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k

theorem hf_pos (k : ℕ) : 0 < hf k := pow_pos (by norm_num) k

theorem hf_le_one (k : ℕ) : hf k ≤ 1 := pow_le_one₀ zero_le (by norm_num)

theorem hf_succ (k : ℕ) : hf (k + 1) = hf k / 2 := by rw [hf, pow_succ, div_eq_mul_inv]; rfl

/-- The radii of the iteration. -/
noncomputable def rad (ρ : ℝ≥0) (k : ℕ) : ℝ≥0 := ρ / 2 + ρ / 2 * hf k

theorem rad_zero (ρ : ℝ≥0) : rad ρ 0 = ρ := by
  rw [rad, hf, pow_zero, mul_one, add_halves]

theorem half_le_rad (ρ : ℝ≥0) (k : ℕ) : ρ / 2 ≤ rad ρ k := le_self_add

theorem rad_succ (ρ : ℝ≥0) (k : ℕ) : rad ρ (k + 1) + 4 * (ρ / 16 * hf k) = rad ρ k := by
  rw [rad, rad, hf_succ]
  apply NNReal.coe_injective
  push_cast
  ring

/-- The invariant of the iteration at step `k`. -/
structure Inv (hτ : 0 < τ) (d : Fin 2 → Shifts) (ϑ : Fin 2 → TF τ) (ξ₀ : Fin 2 → Jet τ) (ρ ε δ : ℝ≥0)
    (k : ℕ) (s : NState τ) : Prop where
  valid : s.Valid hτ d ϑ
  err_le : s.err (rad ρ k) ≤ ((ε * hf k ^ 8 : ℝ≥0) : ℝ≥0∞)
  near_grad : ∀ i j, near (rad ρ k) (grad d s.ξ i j) (grad d ξ₀ i j) +
    ((δ / 2 * hf k : ℝ≥0) : ℝ≥0∞) ≤ δ
  near_force : ∀ i j, near (rad ρ k) (dir (d i) (force ϑ s.ξ j)) (dir (d i) (force ϑ ξ₀ j)) +
    ((δ / 2 * hf k : ℝ≥0) : ℝ≥0∞) ≤ δ

/-- What one step of the iteration provides. -/
structure StepOf (hτ : 0 < τ) (d : Fin 2 → Shifts) (ρ C₁ C₂ : ℝ≥0) (k : ℕ) (s s' : NState τ)
    (Y : Fin 2 → Jet τ) : Prop where
  eq : s'.ξ = s.ξ + Y
  smooth : ∀ i, IsSmooth (Y i)
  null : ∀ i, Y i ∈ nullJets hτ
  bound : ∀ i, anorm (ρ / 2) (Y i) ≤ ((C₁ * hf k : ℝ≥0) : ℝ≥0∞)
  bound_grad : ∀ i j, anorm (ρ / 2) (grad d Y i j) ≤ ((C₂ * hf k : ℝ≥0) : ℝ≥0∞)

theorem near_step {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B] {x y x₀ : B}
    (hx : IsSmooth x) (hy : IsSmooth y) {ρ ρ' δ : ℝ≥0} (hρ : ρ' ≤ ρ) {k : ℕ}
    (h : near ρ x x₀ + ((δ / 2 * hf k : ℝ≥0) : ℝ≥0∞) ≤ δ)
    (hb : anorm ρ' y ≤ ((δ / 2 * hf (k + 1) : ℝ≥0) : ℝ≥0∞)) :
    near ρ' (x + y) x₀ + ((δ / 2 * hf (k + 1) : ℝ≥0) : ℝ≥0∞) ≤ δ := by
  refine le_trans ?_ h
  calc _ ≤ (near ρ x x₀ + ((δ / 2 * hf (k + 1) : ℝ≥0) : ℝ≥0∞)) +
        ((δ / 2 * hf (k + 1) : ℝ≥0) : ℝ≥0∞) := by
        gcongr
        exact (near_add_right_le ρ' hx hy x₀).trans (add_le_add (near_mono hρ _ _) hb)
    _ = near ρ x x₀ + ((δ / 2 * hf k : ℝ≥0) : ℝ≥0∞) := by
        rw [add_assoc, ← ENNReal.coe_add, ← mul_add, hf_succ, add_halves]

/-- One step of the iteration preserves the invariant. -/
theorem inv_step (h1 : τ ≤ 1) {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ₀ : Fin 2 → Jet τ}
    (e : TH τ ≃L[ℝ] TH τ) (he : (e : TH τ →L[ℝ] TH τ) = opOf hτ d (coef d ϑ ξ₀)) {K p δ : ℝ≥0}
    (hK : ‖(e.symm : TH τ →L[ℝ] TH τ)‖₊ ≤ K) (hK1 : 1 ≤ K) (hp : 1 ≤ p) (hδ : δ ≤ 1)
    (hsmall : 1344 * K * p * δ ≤ 1) (h₀ : ∀ i j, ‖grad d ξ₀ i j‖₊ ≤ p)
    (h₀' : ∀ i j, ‖dir (d i) (force ϑ ξ₀ j)‖₊ ≤ p) {ρ ε N : ℝ≥0} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hN : ∀ i, ‖d i‖₊ ≤ N)
    (hε : 256 * (28 * N * stepConst K p ^ 2 * (16 / ρ) ^ 7) * ε ≤ 1)
    (hεδ : 4 * (N * stepConst K p * (16 / ρ) ^ 4) * ε ≤ δ) {k : ℕ} {s : NState τ}
    (hs : Inv hτ d ϑ ξ₀ ρ ε δ k s) :
    ∃ (s' : NState τ) (Y : Fin 2 → Jet τ), Inv hτ d ϑ ξ₀ ρ ε δ (k + 1) s' ∧
      StepOf hτ d ρ (stepConst K p * (16 / ρ) ^ 3 * ε) (N * stepConst K p * (16 / ρ) ^ 4 * ε) k
        s s' Y := by
  have hy := hf_pos k
  have hy1 := hf_le_one k
  have hσ : 0 < ρ / 16 * hf k := by positivity
  have hσ1 : ρ / 16 * hf k ≤ 1 := by
    refine mul_le_one' ?_ hy1
    rw [div_le_iff₀ (by norm_num)]
    exact hρ1.trans (by norm_num)
  have hσi : (ρ / 16 * hf k)⁻¹ = 16 / ρ * (hf k)⁻¹ := by
    rw [mul_inv, inv_div]
  obtain ⟨Y, s', hv, hξ, sY, nY, bY, bdY, berr⟩ := newton_step h1 hϑ e he hK hK1 hp hδ hsmall h₀
    h₀' hs.valid hσ hσ1 (rad_succ ρ k).le hN (fun i j => le_self_add.trans (hs.near_grad i j))
    (fun i j => le_self_add.trans (hs.near_force i j))
  have hrad : rad ρ (k + 1) ≤ rad ρ k := by rw [← rad_succ ρ k]; exact le_self_add
  -- the bound for the gradient of the correction
  have hc : (N * stepConst K p * (ρ / 16 * hf k)⁻¹ ^ 4) * (ε * hf k ^ 8) =
      N * stepConst K p * (16 / ρ) ^ 4 * ε * hf k ^ 4 := by
    rw [hσi, mul_pow]
    have : (hf k)⁻¹ ^ 4 * hf k ^ 8 = hf k ^ 4 := by
      rw [inv_pow, show (8 : ℕ) = 4 + 4 by norm_num, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hy.ne'), one_mul]
    calc _ = N * stepConst K p * (16 / ρ) ^ 4 * ε * ((hf k)⁻¹ ^ 4 * hf k ^ 8) := by ring
      _ = _ := by rw [this]
  have bg : ∀ i j, anorm (rad ρ (k + 1)) (grad d Y i j) ≤
      ((N * stepConst K p * (16 / ρ) ^ 4 * ε * hf k ^ 4 : ℝ≥0) : ℝ≥0∞) := fun i j => by
    refine (bdY i j).trans ((mul_le_mul' le_rfl hs.err_le).trans (le_of_eq ?_))
    rw [← ENNReal.coe_mul, hc]
  have hy4 : hf k ^ 4 ≤ hf k := pow_le_of_le_one zero_le hy1 (by norm_num)
  have bgδ : ∀ i j, anorm (rad ρ (k + 1)) (grad d Y i j) ≤
      ((δ / 2 * hf (k + 1) : ℝ≥0) : ℝ≥0∞) := fun i j => by
    refine (bg i j).trans (ENNReal.coe_le_coe.mpr ?_)
    calc _ ≤ N * stepConst K p * (16 / ρ) ^ 4 * ε * hf k := by gcongr
      _ = 4 * (N * stepConst K p * (16 / ρ) ^ 4) * ε * (hf k / 4) := by
          apply NNReal.coe_injective; push_cast; ring
      _ ≤ δ * (hf k / 4) := by gcongr
      _ = _ := by rw [hf_succ]; apply NNReal.coe_injective; push_cast; ring
  refine ⟨s', Y, ⟨hv, ?_, fun i j => ?_, fun i j => ?_⟩, ⟨hξ, sY, nY, fun i => ?_, fun i j => ?_⟩⟩
  · refine berr.trans ((mul_le_mul' le_rfl (pow_le_pow_left' hs.err_le 2)).trans ?_)
    rw [← ENNReal.coe_pow, ← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.mpr ?_
    have h7 : (hf k)⁻¹ ^ 7 * (hf k ^ 8) ^ 2 = hf k ^ 9 := by
      rw [inv_pow, ← pow_mul, show 8 * 2 = 7 + 9 by norm_num, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hy.ne'), one_mul]
    calc _ = 256 * (28 * N * stepConst K p ^ 2 * (16 / ρ) ^ 7) * ε * ε *
          ((hf k)⁻¹ ^ 7 * (hf k ^ 8) ^ 2) / 256 := by
          rw [hσi]; apply NNReal.coe_injective; push_cast; ring
      _ ≤ 1 * ε * (hf k ^ 8 * 1) / 256 := by
          rw [h7, pow_succ (hf k) 8]; gcongr
      _ = _ := by rw [hf_succ]; apply NNReal.coe_injective; push_cast; ring
  · rw [hξ, grad_add hs.valid.smooth_ξ sY]
    exact near_step (isSmooth_grad hs.valid.smooth_ξ i j) (isSmooth_grad sY i j) hrad
      (hs.near_grad i j) (bgδ i j)
  · have h2 : dir (d i) (force ϑ s'.ξ j) = dir (d i) (force ϑ s.ξ j) + -d2 (grad d Y j i) := by
      rw [hξ, force_add, dir_sub (isSmooth_force hϑ hs.valid.smooth_ξ j) (sY j).d2,
        dir_d2 (sY j), sub_eq_add_neg]; rfl
    rw [h2]
    refine near_step ((isSmooth_force hϑ hs.valid.smooth_ξ j).dir _) (isSmooth_grad sY j i).d2.neg
      hrad (hs.near_force i j) ?_
    rw [anorm_neg]
    exact (anorm_d2_le _ (isSmooth_grad sY j i)).trans (bgδ j i)
  · refine (anorm_mono (half_le_rad ρ (k + 1)) _).trans ((bY i).trans
      ((mul_le_mul' le_rfl hs.err_le).trans ?_))
    rw [← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.mpr ?_
    have h3 : (hf k)⁻¹ ^ 3 * hf k ^ 8 = hf k ^ 5 := by
      rw [inv_pow, show (8 : ℕ) = 3 + 5 by norm_num, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hy.ne'), one_mul]
    calc _ = stepConst K p * (16 / ρ) ^ 3 * ε * ((hf k)⁻¹ ^ 3 * hf k ^ 8) := by
          rw [hσi]; ring
      _ ≤ _ := by
          rw [h3]; gcongr; exact pow_le_of_le_one zero_le hy1 (by norm_num)
  · refine (anorm_mono (half_le_rad ρ (k + 1)) _).trans ((bg i j).trans
      (ENNReal.coe_le_coe.mpr ?_))
    gcongr

end TruthMines.BoussinesqPlaneBlowup
