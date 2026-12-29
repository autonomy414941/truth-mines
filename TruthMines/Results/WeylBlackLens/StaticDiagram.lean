module

public import TruthMines.Results.WeylBlackLens.SphericalPattern
public import TruthMines.Results.WeylBlackLens.StaticVacuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard projectors at static rods
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Tangherlini

def basis (i : Fin 3) : Vec := Pi.single i 1

def selector (i : Fin 3) : Mat := vecMulVec (basis i) (basis i)

theorem select₀ : selector 0 = tri 1 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [selector,basis,tri,vecMulVec_apply,Pi.single_apply]

theorem select₁ : selector 1 = tri 0 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [selector,basis,tri,vecMulVec_apply,Pi.single_apply]

theorem select₂ : selector 2 = tri 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [selector,basis,tri,vecMulVec_apply,Pi.single_apply]

end Tangherlini

/-! ## The three open rods of the Tangherlini metric -/

namespace Tangherlini

variable {x : ℝ}

theorem lower_g (hx : x < 0) : field.g (0,x) = tri (x/(1-x)) (1-x) 0 := by
  have hh : x < 1 := hx.trans zero_lt_one
  simp only [field,gram,stationary,onAxis,leftNorm,rightNorm,rad_axis,sub_zero,
    abs_of_neg hx,abs_of_neg (sub_neg.mpr hh),ite_true,ite_eq_left hx]
  congr 1 <;> ring

theorem upper_g (hx : 1 < x) : field.g (0,x) = tri (-(x-1)/x) 0 x := by
  have hh : 0 < x := zero_lt_one.trans hx
  simp only [field,gram,stationary,onAxis,leftNorm,rightNorm,rad_axis,sub_zero,
    abs_of_pos hh,abs_of_pos (sub_pos.mpr hx),ite_true,ite_eq_right hh.not_gt,ite_eq_left hx]
  congr 1 <;> ring

theorem centre_g (hx : 0 ≤ x) (hh : x ≤ 1) : field.g (0,x) = tri 0 (1-x) x := by
  simp only [field,gram,stationary,onAxis,leftNorm,rightNorm,rad_axis,sub_zero,
    abs_of_nonneg hx,abs_of_nonpos (sub_nonpos.mpr hh),ite_true,ite_eq_right hx.not_gt,
    ite_eq_right hh.not_gt]
  congr 1 <;> ring

end Tangherlini

/-! ## Continuity at the static horizon and causality near the axes -/

namespace Tangherlini

theorem axis_time_value (x : ℝ) :
    onAxis x = -(rad 0 (0,x) + rad 1 (0,x) - 1) / H (0,x) := by
  rw [onAxis,H,rad_axis,rad_axis,sub_zero]
  split_ifs with h h'
  · have hh := h.trans zero_lt_one
    have ht := sub_pos.mpr hh
    rw [abs_of_neg h,abs_of_neg (sub_neg.mpr hh)]
    have hL : 0 < 1 + (-x + -(x-1)) := by linarith
    field_simp
    ring
  · have hh := zero_lt_one.trans h'
    rw [abs_of_pos hh,abs_of_pos (sub_pos.mpr h')]
    have hL : 0 < 1 + (x + (x-1)) := by linarith
    field_simp
    ring
  · rw [abs_of_nonneg (not_lt.mp h),abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h'))]
    ring

theorem stationary_value (p : Plane) :
    stationary p = -(rad 0 p + rad 1 p - 1) / H p := by
  rcases p with ⟨y,x⟩
  by_cases hy : y = 0
  · subst y
    simpa [stationary] using! axis_time_value x
  let p : Plane := (y,x)
  have hr : p.1^2 ≠ 0 := pow_ne_zero 2 hy
  have hl : leftNorm p ≠ 0 := left_ne_zero_of_mul (by rw [left_product]; exact hr)
  have hh : rightNorm p ≠ 0 := left_ne_zero_of_mul (by rw [right_product]; exact hr)
  have hn : H p ≠ 0 := by unfold H rad; positivity
  have he : (rad 0 p + rad 1 p - 1) * rightNorm p =
      p.1^2 + (rad 1 p + (p.2-1))*rightNorm p := by
    rw [← right_product p]
    unfold rightNorm
    ring
  have hf : (rad 0 p + rad 1 p - 1) * (leftNorm p * rightNorm p) = p.1^2 * H p := by
    rw [mul_comm (leftNorm p),← mul_assoc,he,add_mul,mul_right_comm _ (rightNorm p),
      mul_comm (rad 1 p + (p.2-1)) (leftNorm p),left_product,← mul_add]
    unfold leftNorm rightNorm H
    ring
  change stationary p = _
  rw [stationary,ite_eq_right (show p.1 ≠ 0 from hy),div_eq_div_iff (mul_ne_zero hl hh) hn,
    neg_mul,neg_mul,hf]

theorem gram_continuous : Continuous field.g := by
  have ha : Continuous stationary := by
    rw [funext stationary_value]
    apply Continuous.div
    · fun_prop
    · unfold H
      fun_prop
    · intro p
      unfold H rad
      positivity
  exact continuous_iff_continuousAt.mpr fun p =>
    tri_limit (ha.tendsto _) ((left_cont.tendsto _).div_const 2)
      ((right_cont.tendsto _).div_const 2)

end Tangherlini

/-! ## The metric kernel, continuity and signs on the Tangherlini diagram -/

namespace Tangherlini

def rods := sphericalPattern 1 time

theorem endpoints : rods.endpoints = {0,1} := by
  ext x
  simp [Pattern.endpoints,rods,sphericalPattern,polarAxis,or_comm]

theorem shape : rods.diagram = ([(0,1)],[(1,0)],1) := spherical_shape 1 time

variable {z : ℝ}

theorem cover (hz : z ∉ ({0,1} : Finset ℝ)) : z < 0 ∨ 1 < z ∨ 0 < z ∧ z < 1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  rcases lt_or_gt_of_ne hz.1 with h|h
  · exact Or.inl h
  rcases lt_or_gt_of_ne hz.2 with g|g
  · exact Or.inr (Or.inr ⟨h,g⟩)
  · exact Or.inr (Or.inl g)

theorem low (hz : z < 0) : rods.n z = basis 2 := spherical_low 1 time hz

theorem high (hz : 1 < z) : rods.n z = basis 1 := spherical_high time zero_le_one hz

theorem middle (hz : 0 < z) (hh : z < 1) : rods.n z = basis 0 := by
  ext i
  fin_cases i <;> simp [Pattern.n,hz.not_gt,hh.not_gt,rods,sphericalPattern,time,basis]

theorem simple (hz : z ∉ rods.endpoints) : SimpleKernel field (rods.n z) z := by
  rw [endpoints] at hz
  have hd (i) : dualVector (basis i) = basis i := by simp [dualVector,basis]
  have hn (i) : basis i ≠ 0 := by simp [basis]
  rcases cover hz with h|h|⟨h,hh⟩
  · rw [low h]
    refine ⟨hn _,gram_continuous.continuousAt,?_,?_⟩
    · simp [lower_g h,tri,basis]
    rw [hd,show vecMulVec (basis 2) (basis 2) = tri 0 0 1 from select₂,lower_g h,tri_sum]
    have hh : 0 < 1-z := by linarith
    simp [tri,det_diagonal,Fin.prod_univ_succ,h.ne,hh.ne']
  · rw [high h]
    refine ⟨hn _,gram_continuous.continuousAt,?_,?_⟩
    · simp [upper_g h,tri,basis]
    rw [hd,show vecMulVec (basis 1) (basis 1) = tri 0 1 0 from select₁,upper_g h,tri_sum]
    simp [tri,det_diagonal,Fin.prod_univ_succ,(sub_neg.mpr h).ne,(zero_lt_one.trans h).ne']
  · rw [middle h hh]
    refine ⟨hn _,gram_continuous.continuousAt,?_,?_⟩
    · simp [centre_g h.le hh.le,tri,basis]
    rw [hd,show vecMulVec (basis 0) (basis 0) = tri 1 0 0 from select₀,centre_g h.le hh.le,tri_sum]
    simp [tri,det_diagonal,Fin.prod_univ_succ,h.ne',(sub_pos.mpr hh).ne']

end Tangherlini

end

end TruthMines.Results.WeylBlackLens
