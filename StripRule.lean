module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Periodic quadrature in a strip

Shift each nonzero Fourier coefficient towards a bounded edge of
a holomorphic strip. Average the translates of the integrand to
multiply the effective strip width by the number of nodes.
-/

@[expose] public section
namespace StripRule
noncomputable section
open Complex Set Filter Topology MeasureTheory
open scoped Real


/-- The two edges suffice for the norm hypothesis. -/
structure Strip (f : ℂ → ℂ) (a M : ℝ) : Prop where
  pos : 0 < a
  nn : 0 ≤ M
  per : Function.Periodic f 1
  diff : ∀ z : ℂ, |z.im| ≤ a → DifferentiableAt ℂ f z
  edge : ∀ z : ℂ, |z.im| = a → ‖f z‖ ≤ M

variable {f : ℂ → ℂ} {a M : ℝ}

theorem Strip.cont (h : Strip f a M) : Continuous (fun x : ℝ => f x) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    (h.diff x ?_).continuousAt.comp continuous_ofReal.continuousAt
  simpa using h.pos.le

def Strip.circle (h : Strip f a M) : C(AddCircle (1:ℝ), ℂ) :=
  let hp : Function.Periodic (fun x : ℝ => f x) 1 :=
    fun x => by simpa using h.per x
  ⟨hp.lift,continuous_coinduced_dom.mpr h.cont⟩

theorem Strip.circle_apply (h : Strip f a M) (x : ℝ) :
    h.circle x = f x := rfl

def mode (f : ℂ → ℂ) (n : ℤ) (z : ℂ) :=
  exp (2*π*I*(-(n:ℂ))*z) * f z

theorem Strip.coeff (h : Strip f a M) (n : ℤ) :
    fourierCoeff h.circle n = ∫ x in (0:ℝ)..1, mode f n x := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [div_one,one_smul,zero_add,fourier_coe_apply,ofReal_one,Int.cast_neg,
    smul_eq_mul,mode,h.circle_apply]

theorem Strip.mode_per (h : Strip f a M) (n : ℤ) : Function.Periodic (mode f n) 1 := by
  intro z
  unfold mode
  rw [h.per, mul_add, exp_add, mul_one, mul_comm _ (-(n:ℂ)), ← Int.cast_neg,
    exp_int_mul_two_pi_mul_I,mul_one]

theorem Strip.shift (h : Strip f a M) (n : ℤ) (y : ℝ) (hy : |y|=a) :
    fourierCoeff h.circle n = ∫ x in (0:ℝ)..1, mode f n (x + y*I) := by
  have hd : DifferentiableOn ℂ (mode f n)
      (uIcc (re 0) (re (1+y*I)) ×ℂ uIcc (im 0) (im (1+y*I))) := by
    intro z hz
    have hv := (mem_reProdIm.mp hz).2
    simp at hv
    have ha : |z.im| ≤ a := by
      rcases mem_uIcc.mp hv with w|w
      · rw [abs_of_nonneg w.1]
        exact w.2.trans ((le_abs_self _).trans_eq hy)
      · rw [abs_of_nonpos w.2]
        exact (neg_le_neg w.1).trans ((neg_le_abs _).trans_eq hy)
    exact DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul
      (by fun_prop) (h.diff z ha))
  have hb := integral_boundary_rect_eq_zero_of_differentiableOn (mode f n) 0 (1+y*I) hd
  simp only [zero_re, add_re, one_re, mul_re, mul_im, ofReal_im, ofReal_re,
    I_re, I_im, mul_zero,add_zero,zero_im,add_im,one_im,mul_one,zero_add,ofReal_zero,
    ofReal_one,zero_mul,sub_zero] at hb
  have e (t : ℝ) : mode f n (1+t*I) = mode f n (t*I) := by
    rw [add_comm]
    exact h.mode_per n _
  simp_rw [e] at hb
  rw [add_sub_cancel_right] at hb
  rw [h.coeff]
  exact sub_eq_zero.mp hb

theorem Strip.edge_est (h : Strip f a M) (n : ℤ) (y : ℝ) (hy : |y|=a) :
    ‖fourierCoeff h.circle n‖ ≤ M * Real.exp (2*π*n*y) := by
  rw [h.shift n y hy]
  have e (x : ℝ) : ‖mode f n (x+y*I)‖ ≤ M * Real.exp (2*π*n*y) := by
    rw [mode,norm_mul,Complex.norm_exp,mul_comm]
    apply mul_le_mul (h.edge _ (by simpa using hy)) _ (Real.exp_pos _).le h.nn
    apply le_of_eq
    congr 1
    simp [mul_re,mul_im]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (fun x _ => e x)

private theorem geo {b M : ℝ} (hb : 0 < b) (v : ℕ → ℂ)
    (hv : ∀ n, ‖v n‖ ≤ M * Real.exp (-b)^n) :
    Summable v ∧ ‖∑' n : ℕ, v (n+1)‖ ≤ M/(Real.exp b-1) := by
  have hq : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos _).le hq
  refine ⟨Summable.of_norm_bounded (hs.summable.mul_left M) hv,?_⟩
  have ht := hs.mul_left (M*Real.exp (-b))
  have he : (M*Real.exp (-b))*(1-Real.exp (-b))⁻¹ = M/(Real.exp b-1) := by
    rw [Real.exp_neg]
    have h := Real.exp_pos b
    have he : 1 < Real.exp b := by simpa using Real.exp_lt_exp.mpr hb
    field_simp
  have hc (n : ℕ) : ‖v (n+1)‖ ≤ M * Real.exp (-b) * Real.exp (-b) ^ n := by
    rw [mul_assoc,← pow_succ']
    exact hv (n+1)
  have hi := (Summable.of_norm_bounded ht.summable hc).norm
  refine (norm_tsum_le_tsum_norm hi).trans ?_
  rw [← he,← ht.tsum_eq]
  exact hi.tsum_le_tsum hc ht.summable

theorem Strip.point (h : Strip f a M) :
    ‖f 0 - (∫ x in (0:ℝ)..1, f x)‖ ≤ 2*M/(Real.exp (2*π*a)-1) := by
  let c := fourierCoeff h.circle
  have he : 0 < 2*π*a := mul_pos (by positivity) h.pos
  have hp := geo (M := M) he (fun n => c n) fun n => by
    have hv := h.edge_est n (-a) (by rw [abs_neg, abs_of_pos h.pos])
    rw [← Real.exp_nat_mul]
    convert! hv using 3
    push_cast
    ring
  have hn := geo (M := M) he (fun n => c (-n)) fun n => by
    have hv := h.edge_est (-n) a (abs_of_pos h.pos)
    rw [← Real.exp_nat_mul]
    convert! hv using 3
    push_cast
    ring
  have htot : Summable c := Summable.of_nat_of_neg hp.1 hn.1
  have ht : ∑' n, c n = f 0 := by
    have hh := has_pointwise_sum_fourier_series_of_summable (f := h.circle) htot 0
    have h0 : h.circle 0 = f 0 := by simpa using h.circle_apply 0
    simpa only [fourier_eval_zero, smul_eq_mul, mul_one, h0] using hh.tsum_eq
  have hzero : c 0 = ∫ x in (0:ℝ)..1, f x := by
    dsimp [c]
    rw [h.coeff]
    simp [mode]
  rw [← hzero, ← ht, Summable.tsum_of_nat_of_neg hp.1 hn.1,
    hp.1.tsum_eq_zero_add,hn.1.tsum_eq_zero_add]
  simp only [Nat.cast_zero,neg_zero]
  have heq (v x y : ℂ) : v+x+(v+y)-v-v = x+y := by abel
  rw [heq, two_mul, add_div]
  exact (norm_add_le _ _).trans (add_le_add hp.2 hn.2)

def averaged (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :=
  (N:ℂ)⁻¹ * ∑ j ∈ Finset.range N, f ((z+j)/N)

theorem Strip.avg (h : Strip f a M) {N : ℕ} (hN : 0 < N) :
    Strip (averaged f N) (N*a) M := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  have hw (z : ℂ) (j : ℕ) : |((z+j)/N).im|=|z.im|/N := by
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by simp]
    simp [abs_div,abs_of_pos hp]
  refine ⟨mul_pos hp h.pos,h.nn,?_,?_,?_⟩
  · intro z
    let u := fun j : ℕ => f ((z+j)/N)
    have e (j : ℕ) : f ((z+1+j)/N) = u (j+1) := by
      dsimp [u]
      push_cast
      ring_nf
    have h0 : u N = u 0 := by
      unfold u
      rw [add_div,div_self (Nat.cast_ne_zero.mpr hN.ne'),h.per]
      simp
    have he := Finset.sum_range_succ u N
    rw [Finset.sum_range_succ',h0,add_left_inj] at he
    unfold averaged
    simp_rw [e]
    exact congrArg ((N:ℂ)⁻¹ * ·) he
  · intro z hz
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro j _
    apply (h.diff _ ?_).comp z (by fun_prop)
    rw [hw, div_le_iff₀ hp, mul_comm]
    exact hz
  · intro z hz
    rw [averaged,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hp]
    have he (j : ℕ) (_ : j ∈ Finset.range N) : ‖f ((z+j)/N)‖ ≤ M := by
      refine h.edge _ ?_
      rw [hw,hz,mul_div_cancel_left₀ _ hp.ne']
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum he).trans ?_)
    simp

theorem Strip.integral_avg (h : Strip f a M) {N : ℕ} (hN : 0 < N) :
    (∫ t in (0:ℝ)..1, averaged f N t) = ∫ t in (0:ℝ)..1, f t := by
  let F := fun x : ℝ => f x
  have hc : Continuous F := h.cont
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  have he (j : ℕ) (t : ℝ) : f ((t+j)/N) = F ((t+j)/N) := by simp [F]
  have h1 (j : ℕ) : (∫ t in (0:ℝ)..1, F ((t+j)/N)) =
      (N:ℝ) • (∫ x in (j:ℝ)/N..((j+1:ℕ):ℝ)/N,F x) := by
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => F (t/N)) (j:ℝ),
      intervalIntegral.integral_comp_div F hp.ne']
    simp [add_comm]
  unfold averaged
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum]
  · simp_rw [h1]
    rw [← Finset.smul_sum, intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j => (j:ℝ)/N) (f := F) (fun i _ => hc.intervalIntegrable _ _)]
    simp only [Nat.cast_zero,zero_div,div_self hp.ne',Complex.real_smul,ofReal_natCast,
      inv_mul_cancel_left₀ (show (N:ℂ)≠0 from Nat.cast_ne_zero.mpr hN.ne')]
    rfl
  · exact fun i _ => Continuous.intervalIntegrable (hc.comp (by fun_prop)) _ _

/-- A tensor product can be treated one coordinate at a time. -/
theorem quadrature (h : Strip f a M) {N : ℕ} (hN : 0 < N) :
    ‖(N:ℂ)⁻¹ * (∑ j ∈ Finset.range N, f ((j:ℂ)/N)) - (∫ x in (0:ℝ)..1, f x)‖ ≤
      2*M/(Real.exp (2*π*(N*a))-1) := by
  have H := (h.avg hN).point
  rw [h.integral_avg hN] at H
  simpa only [averaged,zero_add] using H

/-- Parameters of one component of the magnetic Gram trace.
Coordinates in this file have period one, so a corresponds to
a displacement of 2 log(8/3) in ordinary momentum. -/
theorem rule80 (h : Strip f (Real.log (8/3) / π) (2*10^58)) :
    ‖(80:ℂ)⁻¹ * (∑ j ∈ Finset.range 80, f ((j:ℂ)/80)) -
      (∫ x in (0:ℝ)..1, f x)‖ < 3/10^10 := by
  have ht := quadrature h (N := 80) (by decide)
  have he : (2:ℝ)*π*(↑(80:ℕ)*(Real.log (8/3)/π)) =
      ↑(160:ℕ)*Real.log (8/3) := by
    have := Real.pi_pos
    push_cast
    field_simp
    ring
  rw [he,Real.exp_nat_mul,Real.exp_log (by norm_num)] at ht
  simp only [Nat.cast_ofNat] at ht
  exact lt_of_le_of_lt ht (by norm_num)

end
end StripRule

