module

public import TruthMines.Results.PolynomialPegs.Phase

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Polynomial
open scoped ComplexConjugate
variable {d : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Nodes.Chart
variable {s : Nodes d ι} {a : ι} (H : s.Chart a)

def phase (y : ι → ℝ) (i : ι) := (sample (s.z i) (H.pick y)).arg

theorem phase_cont : Continuous H.phase := by
  refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun y => ?_
  have h := Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (H.slit y i)))
  exact (h.comp (sample_cont (s.z i)).continuousAt).comp H.cont.continuousAt

theorem phase_bd (y : ι → ℝ) (i : ι) : |H.phase y i| ≤ Real.pi := Complex.abs_arg_le_pi _

def out (y : ι → ℝ) (t R : ℝ) : ℂ[X] :=
  C ((Real.sqrt R : ℂ) * rot t) * low (H.pick y)

theorem exact_degree (y : ι → ℝ) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    (H.out y t R).natDegree = d := by
  have hn : rot t ≠ 0 := norm_ne_zero_iff.mp (by rw [rot_norm]; exact one_ne_zero)
  have he : (Real.sqrt R : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hR).ne'
  rw [out, natDegree_C_mul_of_isUnit (mul_ne_zero he hn).isUnit]
  refine natDegree_eq_of_le_of_coeff_ne_zero (low_bound _) ?_
  rw [low_top]
  exact_mod_cast (H.leading y).ne'

theorem read (y : ι → ℝ) (hclose : ∀ i, |y i - 1| ≤ H.δ) (hs : s.defect a y = 0)
    (i : ι) (t c : ℝ) (hc : rot c = (s.z i)^d)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hy : y i = r^2/R) :
    (H.out y t R).eval (s.z i) = (r : ℂ) * rot (t + c + H.phase y i) := by
  have ha := H.exact_fit y hclose hs i
  rw [hy] at ha
  have hh : Real.sqrt R * ‖sample (s.z i) (H.pick y)‖ = r := by
    have hsq : (Real.sqrt R * ‖sample (s.z i) (H.pick y)‖)^2 = r^2 := by
      rw [mul_pow,Real.sq_sqrt hR.le,ha,mul_div_cancel₀ _ hR.ne']
    exact (sq_eq_sq₀ (by positivity) hr.le).mp hsq
  rw [out,eval_mul,eval_C,low_eval _ (s.unit i), rot_add,rot_add,hc]
  unfold phase
  conv_lhs =>
    arg 2
    arg 2
    rw [← rot_abs (sample (s.z i) (H.pick y))]
  have hh' : (Real.sqrt R : ℂ) * (‖sample (s.z i) (H.pick y)‖ : ℂ) = r := by
    exact_mod_cast hh
  rw [← hh']
  ring

end Nodes.Chart

end TruthMines.PolynomialPegs
