module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Peak
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ExpSeries

/-!
# Holomorphic lifts of the peak sections
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

def gauge (n : ℕ) (z : V) := Complex.exp ((n : ℂ)*size H z)

theorem gauge_ne (n : ℕ) (z : V) : gauge H n z ≠ 0 := Complex.exp_ne_zero _

theorem gauge_norm (n : ℕ) (z : V) :
    ‖gauge H n z‖ = Real.exp ((n:ℝ) * size H z) := by
  rw [gauge,Complex.norm_exp]
  simp

theorem gauge_add (m n : ℕ) (z : V) :
    gauge H (m+n) z = gauge H m z * gauge H n z := by
  rw [gauge,Nat.cast_add,add_mul,Complex.exp_add]
  rfl

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

theorem analytic_peak {n : ℕ} (hn : 0 < n) (a x : V) :
    AnalyticAt ℂ (fun z => gauge H n z * peak H n a z) x := by
  let c (v : L) := factor H n a v * Complex.exp (-(n:ℂ)*size H (a-v.val))
  let u (v : L) := ((n:ℂ)*2) • functional H (a-v.val)
  have h : (fun z => gauge H n z * peak H n a z) =
      fun z => ∑' v : L, c v * Complex.exp (u v z) := by
    funext z
    rw [peak,← tsum_mul_left]
    apply tsum_congr
    intro v
    unfold c u
    rw [piece,wave,gauge,smul_apply,smul_eq_mul,functional_apply,
      mul_left_comm,← Complex.exp_add,mul_assoc (factor H n a v),← Complex.exp_add]
    congr 2
    ring
  rw [h]
  apply analytic_expSum
  intro r hr
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (gaussian_linear H h₀ (C := (n:ℝ)*2*‖functionalMap H‖*r) (by positivity) a)
  intro v
  unfold c u
  rw [norm_mul,factor_norm,one_mul,Complex.norm_exp,← Real.exp_add,norm_smul,norm_mul,
    Complex.norm_natCast,Complex.norm_ofNat]
  apply Real.exp_monotone
  simp only [mul_re,neg_re,natCast_re,ofReal_re,neg_im,natCast_im,ofReal_im,mul_zero,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_right (functional_bound H (a-v.val))
    (show 0 ≤ (n:ℝ)*2*r by positivity)]

theorem continuous_peak {n : ℕ} (hn : 0 < n) (a : V) :
    Continuous (peak H n a) := by
  have h : Continuous (fun z => gauge H n z * peak H n a z) :=
    continuous_iff_continuousAt.2 fun x => (analytic_peak H hn a x).continuousAt
  have e : Continuous (gauge H n) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_size H)))
  refine (h.div e (gauge_ne H n)).congr ?_
  intro x
  exact mul_div_cancel_left₀ _ (gauge_ne H n x)

theorem continuous_peak_left {n : ℕ} (hn : 0 < n) (z : V) :
    Continuous (fun a => peak H n a z) := by
  simpa only [Function.comp_def,peak_conj] using Complex.continuous_conj.comp
    (continuous_peak H hn z)

end Theta

end

end TruthMines.MixedRamification
