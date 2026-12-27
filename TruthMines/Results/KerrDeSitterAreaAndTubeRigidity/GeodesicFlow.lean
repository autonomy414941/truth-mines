module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.GeodesicKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! # The hyperbolic evolution in a squared-speed coordinate

The real parameter `k` is the squared hyperbolic speed. Both functions
are regular at k = 0, so the same expression works when the endpoints
coalesce inside the comparison domain. -/
@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial

def evenFlow (k t : ℝ) := evolution 0 (t^2*k)
def oddFlow (k t : ℝ) := t*evolution 1 (t^2*k)

theorem evenFlow_square (z t : ℝ) : evenFlow (z^2) t = cosh (t*z) := by
  rw [evenFlow,← mul_pow,evolution_cosh]

theorem oddFlow_square (z t : ℝ) : z * oddFlow (z^2) t = sinh (t*z) := by
  rw [oddFlow,← mul_pow,← evolution_sinh]
  ring

@[simp] theorem evenFlow_at_zero (k : ℝ) : evenFlow k 0 = 1 := by
  norm_num [evenFlow,ec]

@[simp] theorem oddFlow_at_zero (k : ℝ) : oddFlow k 0 = 0 := by simp [oddFlow]

@[simp] theorem evenFlow_zero (t : ℝ) : evenFlow 0 t = 1 := by norm_num [evenFlow,ec]

@[simp] theorem oddFlow_zero (t : ℝ) : oddFlow 0 t = t := by norm_num [oddFlow,ec]

theorem flow_derivatives {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    HasDerivAt (evenFlow k) (k * oddFlow k t) t ∧
    HasDerivAt (oddFlow k) (evenFlow k t) t := by
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ k = z^2 := ⟨√k,sqrt_nonneg k,(sq_sqrt hk).symm⟩
  rcases eq_or_lt_of_le hz with h|h
  · subst z
    norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,evenFlow_zero,zero_mul]
    rw [show evenFlow 0 = fun _ => 1 from funext evenFlow_zero,
      show oddFlow 0 = id from funext oddFlow_zero]
    exact ⟨hasDerivAt_const t 1,hasDerivAt_id t⟩
  · have h0 : z ≠ 0 := h.ne'
    have ev : evenFlow (z^2) = fun t => cosh (t*z) := funext (evenFlow_square z)
    have od : oddFlow (z^2) = fun t => sinh (t*z)/z := by
      funext t
      apply (eq_div_iff h0).2
      simpa [mul_comm] using oddFlow_square z t
    have hd : HasDerivAt (fun y : ℝ => y*z) z t := by simpa using (hasDerivAt_id t).mul_const z
    rw [ev,od]
    constructor
    · rw [show z^2 * (sinh (t*z)/z) = sinh (t*z)*z by field_simp]
      exact (hasDerivAt_cosh (t*z)).comp t hd
    · change HasDerivAt _ (cosh (t*z)) t
      rw [show cosh (t*z) = (cosh (t*z)*z)/z by field_simp]
      exact ((hasDerivAt_sinh (t*z)).comp t hd).div_const z

theorem flow_norm {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    0 < evenFlow k t ∧ evenFlow k t ^ 2 - k * oddFlow k t ^ 2 = 1 := by
  have h := oddFlow_square (√k) t
  rw [sq_sqrt hk] at h
  have he := evenFlow_square (√k) t
  rw [sq_sqrt hk] at he
  refine ⟨he ▸ cosh_pos _,?_⟩
  have id := cosh_sq_sub_sinh_sq (t*√k)
  rw [← he,← h,mul_pow,sq_sqrt hk] at id
  exact id

theorem evenFlow_smooth : ContDiff ℝ ⊤ (fun x : ℝ × ℝ => evenFlow x.1 x.2) := by
  unfold evenFlow
  have h : ContDiff ℝ ⊤ (evolution 0) := contDiff_iff_contDiffAt.mpr fun x =>
    (evolution_analytic 0 x).contDiffAt
  exact h.comp ((contDiff_snd.pow 2).mul contDiff_fst)

theorem oddFlow_smooth : ContDiff ℝ ⊤ (fun x : ℝ × ℝ => oddFlow x.1 x.2) := by
  unfold oddFlow
  have h : ContDiff ℝ ⊤ (evolution 1) := contDiff_iff_contDiffAt.mpr fun x =>
    (evolution_analytic 1 x).contDiffAt
  exact contDiff_snd.mul (h.comp ((contDiff_snd.pow 2).mul contDiff_fst))

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian.Radial
