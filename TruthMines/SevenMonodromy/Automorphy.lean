module

public import TruthMines.SevenMonodromy.Mobius

/-!
# The action on the conic and its automorphy factor

The binary quadratic parametrization converts each Lorentzian half-turn
to a Möbius transformation. The scalar on the holomorphic line and the
complex derivative multiply to the central sign of the lift.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

def toC (x : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => x i

def polar (x y : Fin 3 → ℂ) : ℂ := x 0*y 0 - x 1*y 1 - x 2*y 2

theorem null_action {x : Fin 3 → ℝ} (hx : 0 < discriminant x)
    {z : ℂ} (hz : 0 < z.im) :
    den x z ^ 2 • nullVec (half x z) =
      (2 * polar (toC x) (nullVec z)) • toC x - (discriminant x : ℂ) • nullVec z := by
  have hd := den_nonzero hx hz
  funext i
  fin_cases i <;> simp [half, nullVec, toC, polar, discriminant] <;>
    field_simp <;> unfold den num <;> ring

theorem frame_onto (v : Fin 3 → ℝ) :
    ∃ x, frame α s r x = v := by
  let y := v 2 / (2 * (α-1))
  have hy : 2 * (α-1) * y = v 2 :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (sub_pos.mpr alpha_gt).ne')
  refine ⟨![(v 0 + (α-1)*y)/s, (v 1 + y)/r, y], ?_⟩
  funext i
  fin_cases i <;> simp [frame, hy, mul_div_cancel₀ _ s_pos.ne', mul_div_cancel₀ _ r_pos.ne']

theorem frame_real (x : Fin 3 → ℝ) :
    frame (α : ℂ) s r (toC x) = toC (frame α s r x) := by
  funext i
  fin_cases i <;> simp [frame, toC]

def weight : ℝ := (α+1)*(α-1)

theorem weight_pos : 0 < weight := mul_pos (add_pos alpha_pos zero_lt_one) (sub_pos.mpr alpha_gt)

theorem norm_real (x : Fin 3 → ℝ) :
    ternary α (frame α s r x) (frame α s r x) = 2 * (weight * discriminant x) := by
  unfold s r
  rw [lorentz alpha_relation (Real.sq_sqrt (sub_nonneg.mpr alpha_gt.le))
    (Real.sq_sqrt (add_nonneg alpha_pos.le zero_le_one))]
  unfold weight discriminant
  ring

theorem mixed_real (x : Fin 3 → ℝ) (z : ℂ) :
    ternary (α : ℂ) (toC (frame α s r x)) (frame (α : ℂ) s r (nullVec z)) =
      (weight : ℂ) * (2 * polar (toC x) (nullVec z)) := by
  rw [← frame_real, lorentz alpha_C s_C r_C]
  unfold weight polar
  push_cast
  ring

theorem transport {x : Fin 3 → ℝ} (hx : 0 < discriminant x)
    {a : Sq 6} {ε : ℂ} (h : Turn (α : ℂ) a ε ((weight * discriminant x : ℝ) : ℂ)
      (toC (frame α s r x))) {z : ℂ} (hz : 0 < z.im) :
    (discriminant x : ℂ) • (scalar ℂ a *ᵥ line z) =
      ε • den x z ^ 2 • line (half x z) := by
  have hw : (weight : ℂ) ≠ 0 := by exact_mod_cast weight_pos.ne'
  have he := h.2 (frame (α : ℂ) s r (nullVec z))
  rw [mixed_real, Complex.ofReal_mul, ← frame_real, mul_smul (weight : ℂ), mul_smul (weight : ℂ),
    mul_smul (weight : ℂ),
    ← smul_sub, ← map_smul (frame (α : ℂ) s r), ← map_smul (frame (α : ℂ) s r),
    ← map_sub, ← null_action hx hz,
    map_smul, map_smul, map_smul, smul_comm ε (weight : ℂ)] at he
  exact smul_right_injective _ hw he

theorem equivariant {x : Fin 3 → ℝ} (hx : 0 < discriminant x)
    {a : Sq 6} {ε : ℂ} (h : Turn (α : ℂ) a ε ((weight * discriminant x : ℝ) : ℂ)
      (toC (frame α s r x))) {z : ℂ} (hz : 0 < z.im) :
    deriv (half x) z • (scalar ℂ a *ᵥ line z) = ε • line (half x z) := by
  rw [(automorphy hx hz).deriv, div_eq_inv_mul, mul_smul, transport hx h hz,
    smul_comm ε, inv_smul_smul₀ (pow_ne_zero _ (den_nonzero hx hz))]

end Period

end

end TruthMines.SevenMonodromy
