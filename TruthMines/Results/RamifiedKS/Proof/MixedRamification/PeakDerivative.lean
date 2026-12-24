module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.PeakSpan
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.GaussianLimit

/-!
# A nonzero derivative in each direction using a uniform tail estimate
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

open Metric

def Sharp (n : ℕ) : Prop :=
  0 < n ∧ tail H ((n:ℝ)/2) * Real.exp 5 < Real.exp (-1)

variable {n : ℕ}

theorem peak_reflect (n : ℕ) (a z : V) : peak H n (-a) z = peak H n a (-z) := by
  unfold peak
  rw [← (Equiv.neg L).tsum_eq (piece H n (-a) z)]
  apply tsum_congr
  intro v
  change piece H n (-a) z (-v) = _
  rw [piece,piece,Submodule.coe_neg,show -a- -v.val = -(a-v.val) by abel]
  simp [wave,factor,phase,size,herm]
  congr 1
  ring

theorem exp_along {w : V} (hw : (n:ℝ) * size H w = 1) (t : ℂ) :
    gauge H n (t • w) * wave H n w (t • w) = Complex.exp (2*t-1) := by
  have e : (n:ℂ) * size H w = 1 := by exact_mod_cast hw
  rw [gauge,wave,← exp_add,herm_smul_right,herm_self]
  congr 1
  calc
    _ = (2*t-1) * ((n:ℂ)*size H w) := by ring
    _ = _ := by rw [e,mul_one]

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

theorem eventually_sharp : ∀ᶠ n in atTop, Sharp H n := by
  have e : Tendsto (fun n : ℕ => tail H ((n:ℝ)/2) * Real.exp 5) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using
      ((tail_limit H).comp (tendsto_natCast_atTop_atTop.atTop_div_const
        (by norm_num : (0:ℝ) < 2))).mul_const (Real.exp 5)
  exact (eventually_gt_atTop 0).and (e.eventually (gt_mem_nhds (Real.exp_pos (-1))))

theorem approx_line (hn : Sharp H n) {w : V} (hw : (n:ℝ) * size H w = 1)
    (t : ℂ) (ht : ‖t‖ < 1) :
    ‖gauge H n (t • w) * peak H n w (t • w) - Complex.exp (2*t-1)‖ < Real.exp (-1) := by
  have h₀ := hn.1
  let z := t • w
  have h₁ : (n:ℝ)*size H z ≤ 1 := by
    unfold z
    rw [size_smul,mul_left_comm,hw,mul_one]
    nlinarith [norm_nonneg t]
  have h₂ : (n:ℝ)*size H (w-z) ≤ 4 := by
    rw [show w-z = ((1:ℂ)-t) • w by rw [sub_smul,one_smul],size_smul,
      mul_left_comm,hw,mul_one]
    have ht' := norm_sub_le (1:ℂ) t
    rw [norm_one] at ht'
    nlinarith [norm_nonneg (1-t)]
  let f := fun v : L => gauge H n z * piece H n w z v
  have h (v : L) : ‖f v‖ ≤ Real.exp (-((n:ℝ)/2)*size H v) * Real.exp 5 := by
    unfold f
    rw [norm_mul,piece_norm,gauge_norm,← Real.exp_add,← Real.exp_add,
      size_switch H (w-z) v.val]
    apply Real.exp_monotone
    linarith [mul_le_mul_of_nonneg_left (size_shift H v (w-z)) (Nat.cast_nonneg (α := ℝ) n)]
  have e := (central_estimate H (by positivity : (0:ℝ) < n/2) h).trans_lt hn.2
  have e₀ : piece H n w z 0 = wave H n w z := by simp [piece,factor]
  unfold f at e
  rw [tsum_mul_left,e₀,exp_along H hw] at e
  exact e

theorem slope_ne (hn : Sharp H n) {w : V} (hw : (n:ℝ) * size H w = 1) :
    deriv (fun t : ℂ => gauge H n (t • w) * peak H n w (t • w)) 0 ≠ 0 := by
  let f := fun t : ℂ => gauge H n (t • w) * peak H n w (t • w)
  let g := fun t : ℂ => Complex.exp (2*t-1)
  let a := f-g
  have hf : Differentiable ℂ f :=
    (show Differentiable ℂ (fun z => gauge H n z * peak H n w z)
      from fun z => (analytic_peak H hn.1 w z).differentiableAt).comp
      (show Differentiable ℂ (fun t : ℂ => t • w) by fun_prop)
  have hg : Differentiable ℂ g := by unfold g;fun_prop
  have dg : deriv g 0 = Complex.exp (-1) * 2 := by
    have e := (((hasDerivAt_id' (0:ℂ)).const_mul (2:ℂ)).sub_const 1).cexp
    simpa only [g,mul_zero,zero_sub,mul_one] using e.deriv
  have ha : ∀ t, ‖t‖ < 1 → ‖a t‖ < Real.exp (-1) := approx_line H hn hw
  intro h
  change deriv f 0 = 0 at h
  have e := ha 0 (by simp)
  have hmap' : Set.MapsTo a (ball 0 1) (closedBall (a 0) (Real.exp (-1)+‖a 0‖)) := by
    intro t ht
    rw [mem_ball,dist_zero_right] at ht
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [ha t ht])
  have hs' := Complex.norm_deriv_le_div_of_mapsTo_ball (hf.sub hg).differentiableOn hmap' one_pos
  rw [deriv_sub (hf 0) (hg 0),h,dg,zero_sub,norm_neg,norm_mul,Complex.norm_exp,
    Complex.norm_ofNat,neg_re,one_re,div_one] at hs'
  linarith

end Theta

end

end TruthMines.MixedRamification
