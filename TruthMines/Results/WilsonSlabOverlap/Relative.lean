module

public import TruthMines.Results.WilsonSlabOverlap.ScoreTest
public import TruthMines.Results.WilsonSlabOverlap.DirectionTest

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace
variable {N n : ℕ}

def conjugate (g : G) : ℍ →ₗ[ℝ] ℍ where
  toFun := rot g
  map_add' := rot_add g
  map_smul' r x := by
    simp [rot]

def delta (s u : G) := conjugate s⁻¹ - conjugate u⁻¹

theorem delta_apply (s u : G) (x : ℍ) : delta s u x = rot s⁻¹ x - rot u⁻¹ x := rfl

theorem bracket_im (w x : ℍ) : bracket w.im x = bracket w x := by
  have he : w.im = w - (w.re : ℍ) := by
    rw [eq_sub_iff_add_eq, add_comm, Quaternion.re_add_im]
  rw [bracket,he,sub_mul,mul_sub,Quaternion.coe_mul_eq_smul,Quaternion.mul_coe_eq_smul,bracket]
  abel

theorem norm_delta (s u : G) (x : ℍ) :
    ‖delta s u x‖ = ‖bracket (quat (u * s⁻¹)).im x‖ := by
  rw [delta_apply, ← rot_norm u (_ - _),rot_sub,← rot_mul,← rot_mul,mul_inv_cancel,rot_one]
  let g := u * s⁻¹
  have h : bracket (quat g) x = (rot g x - x) * quat g := by
    rw [bracket,rot,sub_mul,mul_assoc,quat_star_mul,mul_one]
  rw [bracket_im,h,norm_mul,quat_norm,mul_one]

theorem scaled_bracket (v x : ℍ) (c : ℝ) :
    bracket (c • v) x = c • bracket v x := by
  rw [bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,bracket]

theorem reduced_rotation (s u : G) :
    ∃ w : ℍ, w.re = 0 ∧ ‖w‖ = 1 ∧ ∀ x,
      ‖delta s u x‖ ^ 2 = (1 - (quat (s * u⁻¹)).re ^ 2) * ‖bracket w x‖ ^ 2 := by
  let q := quat (u * s⁻¹)
  have he : (quat (s * u⁻¹)).re = q.re := by
    rw [← re_ginv (s * u⁻¹),show (s * u⁻¹)⁻¹ = u * s⁻¹ by group]
  have hn : 1 - (quat (s * u⁻¹)).re ^ 2 = ‖q.im‖ ^ 2 := by
    rw [he]
    nlinarith [real_im q,show ‖q‖ = 1 from quat_norm _]
  obtain ⟨w,hw,hw',h⟩ : ∃ w : ℍ, w.re = 0 ∧ ‖w‖ = 1 ∧ q.im = ‖q.im‖ • w := by
    by_cases hq : q.im = 0
    · exact ⟨axis 0,axis_re _,axis_norm _,by simp [hq]⟩
    have hq' := norm_pos_iff.mpr hq
    exact ⟨‖q.im‖⁻¹ • q.im, by simp,
      by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hq').le,inv_mul_cancel₀ hq'.ne'],
      (smul_inv_smul₀ hq'.ne' _).symm⟩
  refine ⟨w,hw,hw',fun x => ?_⟩
  rw [norm_delta,hn]
  change ‖bracket q.im x‖ ^ 2 = _
  conv_lhs => rw [h,scaled_bracket,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow]

theorem relative_floor {X : Field n → Tests N → ℍ} {a : ℝ} {U : Field n}
    (h : U ∉ directionEvent X a) (s u : G) :
    (1-(quat (s*u⁻¹)).re ^ 2) * ((N : ℝ) / 2 * a ^ 2) ≤
      ‖signals (X U) (delta s u)‖ ^ 2 := by
  obtain ⟨w,hw,hn,h'⟩ := reduced_rotation s u
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [signal_get,h',← Finset.mul_sum]
  have hre : |(quat (s*u⁻¹)).re| ≤ 1 := (abs_re_le _).trans_eq (quat_norm _)
  exact mul_le_mul_of_nonneg_left (direction_floor h hw hn)
    (by nlinarith [sq_abs (quat (s*u⁻¹)).re,abs_nonneg (quat (s*u⁻¹)).re])

end TruthMines.Results.WilsonSlabOverlap
