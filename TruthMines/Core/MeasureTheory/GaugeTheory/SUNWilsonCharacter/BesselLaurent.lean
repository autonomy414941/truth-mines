module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Analytic
public import TruthMines.Core.Analysis.ModifiedBessel
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The classical Laurent generating series for modified Bessel I

The angular-integral Bessel function already used by the SU(2)
Wilson theory is identified with the absolutely convergent regrouping
of the two ordinary exponential series. This is the ingredient for
the determinant-one Toeplitz calculation at arbitrary N.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Finset MeasureTheory Complex
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter

open SU2WilsonBessel

private def a (t : ℝ) (n : ℕ) : ℝ := (t/2)^n / (n.factorial:ℝ)

private theorem summable_a_norm (t : ℝ) : Summable (fun n => ‖a t n‖) :=
  NormedSpace.norm_expSeries_div_summable (t/2)

-- Index the difference of the two Taylor powers and their common part.
private def differenceEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2,(-p.1).toNat+p.2)
  invFun p := ((p.1:ℤ)-(p.2:ℤ),min p.1 p.2)
  left_inv p := by
    rcases p with ⟨m,r⟩
    apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    rcases p with ⟨p,r⟩
    apply Prod.ext <;> dsimp <;> omega

private def bTerm (t : ℝ) (m : ℤ) (r : ℕ) : ℝ :=
  a t (m.toNat+r) * a t ((-m).toNat+r)

private def b (t : ℝ) (m : ℤ) : ℝ := ∑' r, bTerm t m r

private theorem bTerm_norm_summable (t : ℝ) :
    Summable (fun p : ℤ × ℕ => ‖bTerm t p.1 p.2‖) :=
  differenceEquiv.summable_iff.mpr ((summable_a_norm t).mul_norm (summable_a_norm t))

private theorem bTerm_fiber_norm_summable (t : ℝ) (m : ℤ) :
    Summable (fun r => ‖bTerm t m r‖) :=
  ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp (bTerm_norm_summable t)).1 m

private theorem b_norm_summable (t : ℝ) : Summable (fun m => ‖b t m‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m =>
    norm_tsum_le_tsum_norm (bTerm_fiber_norm_summable t m))
    (((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp (bTerm_norm_summable t)).2)

private theorem b_neg (t : ℝ) (m : ℤ) : b t (-m) = b t m := by
  unfold b
  apply tsum_congr
  intro r
  simp [bTerm,mul_comm]

private theorem a_complex_hasSum (t : ℝ) (z : ℂ) :
    HasSum (fun n => (a t n : ℂ)*z^n) (Complex.exp ((t/2:ℝ)*z)) := by
  rw [Complex.exp_eq_exp_ℂ]
  convert NormedSpace.expSeries_div_hasSum_exp ((t/2:ℝ)*z : ℂ) using 1
  funext n
  unfold a
  push_cast
  simp only [mul_pow,div_eq_mul_inv]
  norm_num
  ring

private theorem a_complex_norm_summable (t : ℝ) {z : ℂ} (hz : ‖z‖=1) :
    Summable (fun n => ‖(a t n : ℂ)*z^n‖) := by
  simpa only [norm_mul,Complex.norm_real,norm_pow,hz,one_pow,mul_one] using summable_a_norm t

private theorem bTerm_complex_eq (t : ℝ) {z : ℂ} (hz : z ≠ 0) (p : ℤ × ℕ) :
    (bTerm t p.1 p.2:ℂ)*z^p.1 =
      ((a t (differenceEquiv p).1 : ℂ)*z^(differenceEquiv p).1) *
        ((a t (differenceEquiv p).2 : ℂ)*(z⁻¹)^(differenceEquiv p).2) := by
  have he : ((differenceEquiv p).1:ℤ)-((differenceEquiv p).2:ℤ)=p.1 := by
    rcases p with ⟨m,r⟩
    dsimp [differenceEquiv]
    omega
  have hzpow : z^p.1 = z^(differenceEquiv p).1 * (z⁻¹)^(differenceEquiv p).2 := by
    rw [← zpow_natCast,← zpow_natCast,inv_zpow,← div_eq_mul_inv,← zpow_sub₀ hz,he]
  rw [hzpow]
  simp only [bTerm,Complex.ofReal_mul,differenceEquiv,Equiv.coe_fn_mk]
  ring

private theorem b_hasSum (t : ℝ) {z : ℂ} (hz : ‖z‖=1) :
    HasSum (fun m : ℤ => (b t m:ℂ)*z^m)
      (Complex.exp ((t/2:ℝ)*(z+z⁻¹))) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hi : ‖z⁻¹‖=1 := by rw [norm_inv,hz,inv_one]
  have h := (a_complex_hasSum t z).mul (a_complex_hasSum t z⁻¹)
    (summable_mul_of_summable_norm (a_complex_norm_summable t hz) (a_complex_norm_summable t hi))
  have hp : HasSum (fun p : ℤ × ℕ => (bTerm t p.1 p.2:ℂ)*z^p.1)
      (Complex.exp ((t/2:ℝ)*(z+z⁻¹))) := by
    rw [mul_add,Complex.exp_add]
    convert differenceEquiv.hasSum_iff.mpr h using 1
    funext p
    exact bTerm_complex_eq t hz0 p
  apply hp.prod_fiberwise
  intro m
  have hs := (bTerm_fiber_norm_summable t m).of_norm.hasSum
  exact ((Complex.ofRealCLM.hasSum hs).mul_right (z^m))

private theorem b_cos_hasSum (t θ : ℝ) :
    HasSum (fun m : ℤ => b t m * Real.cos ((m:ℝ)*θ)) (Real.exp (t*Real.cos θ)) := by
  let z := Complex.exp ((θ:ℂ)*Complex.I)
  have hz : ‖z‖=1 := by simp [z,Complex.norm_exp]
  have h := b_hasSum t hz
  have he : z+z⁻¹ = 2*(Real.cos θ:ℂ) := by
    change Complex.exp ((θ:ℂ)*Complex.I)+(Complex.exp ((θ:ℂ)*Complex.I))⁻¹ = _
    rw [← Complex.exp_neg,show -((θ:ℂ)*Complex.I) = ((-θ:ℝ):ℂ)*Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I,Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos,← Complex.ofReal_sin]
    rw [Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    ring
  rw [he,show ((t/2:ℝ):ℂ)*(2*(Real.cos θ:ℂ)) = ((t*Real.cos θ:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_exp] at h
  have hh := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply,Complex.ofReal_re] at hh
  convert hh using 1
  funext m
  symm
  change ((b t m:ℂ)*(Complex.exp ((θ:ℂ)*Complex.I))^m).re = _
  rw [← Complex.exp_int_mul,show (m:ℂ)*((θ:ℂ)*Complex.I) = (((m:ℝ)*θ:ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,sub_zero,add_zero]

private theorem integral_cos_int (m : ℤ) :
    (∫ θ in (0:ℝ)..Real.pi, Real.cos ((m:ℝ)*θ)) = if m=0 then Real.pi else 0 := by
  by_cases hm : m=0
  · simp [hm]
  · have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    rw [intervalIntegral.integral_comp_mul_left Real.cos hn,integral_cos,mul_zero,Real.sin_zero,
      Real.sin_int_mul_pi,sub_zero,smul_zero,ite_eq_right hm]

private theorem integral_cos_pair (m n : ℤ) :
    (∫ θ in (0:ℝ)..Real.pi, Real.cos ((m:ℝ)*θ)*Real.cos ((n:ℝ)*θ)) =
      (Real.pi/2)*((if m=n then 1 else 0)+(if m=-n then 1 else 0)) := by
  have h (θ : ℝ) :
      2*(Real.cos ((m:ℝ)*θ)*Real.cos ((n:ℝ)*θ)) =
        Real.cos (((m-n:ℤ):ℝ)*θ)+Real.cos (((m+n:ℤ):ℝ)*θ) := by
    rw [← mul_assoc,Real.two_mul_cos_mul_cos]
    push_cast
    rw [sub_mul,add_mul]
  have he := congrArg (fun f : ℝ→ℝ => ∫ θ in (0:ℝ)..Real.pi, f θ) (funext h)
  change (∫ θ in (0:ℝ)..Real.pi, 2*(Real.cos ((m:ℝ)*θ)*Real.cos ((n:ℝ)*θ))) =
    (∫ θ in (0:ℝ)..Real.pi, Real.cos (((m-n:ℤ):ℝ)*θ)+Real.cos (((m+n:ℤ):ℝ)*θ)) at he
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add,integral_cos_int,integral_cos_int] at he
  · have hsub : m-n=0 ↔ m=n := sub_eq_zero
    have hadd : m+n=0 ↔ m=-n := eq_neg_iff_add_eq_zero.symm
    simp only [hsub,hadd] at he
    split_ifs at he ⊢ <;> linarith
  · exact (by fun_prop : Continuous (fun θ : ℝ => Real.cos (((m-n:ℤ):ℝ)*θ))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun θ : ℝ => Real.cos (((m+n:ℤ):ℝ)*θ))).intervalIntegrable _ _

private theorem b_eq_angular (t : ℝ) (n : ℤ) :
    (∫ θ in (0:ℝ)..Real.pi, Real.exp (t*Real.cos θ)*Real.cos ((n:ℝ)*θ)) =
      Real.pi*b t n := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  let F (m : ℤ) (θ : ℝ) := b t m * (Real.cos ((m:ℝ)*θ)*Real.cos ((n:ℝ)*θ))
  have hcont (m : ℤ) : Continuous (F m) := by dsimp [F]; fun_prop
  have hi (m : ℤ) : Integrable (F m) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
      ((hcont m).intervalIntegrable _ _)
  have hb (m : ℤ) (θ : ℝ) : ‖F m θ‖ ≤ ‖b t m‖ := by
    simp only [F,norm_mul,Real.norm_eq_abs]
    calc
      _ ≤ |b t m| * (1*1) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = _ := by ring
  have hs : Summable (fun m => ∫ θ, ‖F m θ‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((b_norm_summable t).mul_left Real.pi)
    intro m
    change (∫ θ in Set.Ioc (0:ℝ) Real.pi, ‖F m θ‖) ≤ _
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    calc
      _ ≤ ∫ θ in (0:ℝ)..Real.pi, ‖b t m‖ := intervalIntegral.integral_mono_on Real.pi_pos.le
        ((hcont m).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun θ _ => hb m θ)
      _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hpart (θ : ℝ) :
      (∑' m, F m θ) = Real.exp (t*Real.cos θ)*Real.cos ((n:ℝ)*θ) := by
    simpa only [F,mul_assoc] using ((b_cos_hasSum t θ).mul_right (Real.cos ((n:ℝ)*θ))).tsum_eq
  simp_rw [hpart] at h
  have hterm (m : ℤ) :
      (∫ θ, F m θ ∂μ) = (if m=n then Real.pi/2*b t n else 0) +
        (if m=-n then Real.pi/2*b t n else 0) := by
    change (∫ θ in Set.Ioc (0:ℝ) Real.pi, F m θ) = _
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    simp only [F,intervalIntegral.integral_const_mul,integral_cos_pair]
    have h1 : b t m * (if m=n then 1 else 0) = if m=n then b t n else 0 := by
      split_ifs with h
      · rw [h,mul_one]
      · rw [mul_zero]
    have h2 : b t m * (if m=-n then 1 else 0) = if m=-n then b t n else 0 := by
      split_ifs with h
      · rw [h,b_neg,mul_one]
      · rw [mul_zero]
    calc
      _ = Real.pi/2*(b t m*(if m=n then 1 else 0)) +
          Real.pi/2*(b t m*(if m=-n then 1 else 0)) := by ring
      _ = _ := by rw [h1,h2]; split_ifs <;> ring
  have h2 := (hasSum_ite_eq n (Real.pi/2*b t n)).add
    (hasSum_ite_eq (-n) (Real.pi/2*b t n))
  have h3 := h.unique (by simpa only [hterm] using h2)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  change _ = _ at h3
  linarith

private theorem b_eq_modifiedBessel (t : ℝ) (m : ℤ) : b t m = modifiedBesselI m.natAbs t := by
  have he (θ : ℝ) : Real.cos ((m:ℝ)*θ) = Real.cos ((m.natAbs:ℝ)*θ) := by
    rcases le_or_gt 0 m with h|h
    · have hi : (m.natAbs:ℤ) = m := by omega
      have hm : (m:ℝ) = (m.natAbs:ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hi.symm
      conv_lhs => rw [hm]
    · have hm : (m:ℝ) = -(m.natAbs:ℝ) := by exact_mod_cast Int.eq_neg_natAbs_of_nonpos h.le
      rw [hm,neg_mul,Real.cos_neg]
  have h := b_eq_angular t m
  simp_rw [he] at h
  rw [modifiedBesselI,h]
  field_simp [Real.pi_ne_zero]

/-- Ordinary modified Bessel Taylor expansion, with absolute convergence,
for every nonnegative integral order and every real argument. -/
theorem hasSum_modifiedBesselI_taylor (t : ℝ) (n : ℕ) :
    HasSum (fun r : ℕ => (t/2)^(n+2*r)/((r.factorial:ℝ)*((n+r).factorial:ℝ)))
      (modifiedBesselI n t) ∧
    Summable (fun r : ℕ => ‖(t/2)^(n+2*r)/((r.factorial:ℝ)*((n+r).factorial:ℝ))‖) := by
  have he (r : ℕ) : bTerm t (n:ℤ) r =
      (t/2)^(n+2*r)/((r.factorial:ℝ)*((n+r).factorial:ℝ)) := by
    simp only [bTerm,a,Int.toNat_natCast,Int.toNat_of_nonpos (by omega : -(n:ℤ)≤0),zero_add]
    rw [div_mul_div_comm,← pow_add]
    have h : n+r+r=n+2*r := by omega
    rw [mul_comm (↑(n+r).factorial:ℝ),h]
  have hs := bTerm_fiber_norm_summable t (n:ℤ)
  have hh := hs.of_norm.hasSum
  change HasSum (bTerm t (n:ℤ)) (b t (n:ℤ)) at hh
  rw [b_eq_modifiedBessel,Int.natAbs_natCast] at hh
  have heF : bTerm t (n:ℤ) = fun r : ℕ =>
      (t/2)^(n+2*r)/((r.factorial:ℝ)*((n+r).factorial:ℝ)) := funext he
  rw [heF] at hh hs
  exact ⟨hh,hs⟩

/-- The real-order power series agrees with the established angular
convention at every natural order and every real argument. -/
theorem modifiedBesselIReal_nat (n : ℕ) (t : ℝ) :
    TruthMines.Core.Analysis.ModifiedBessel.modifiedBesselIReal n t = modifiedBesselI n t := by
  rw [TruthMines.Core.Analysis.ModifiedBessel.modifiedBesselIReal, Real.rpow_natCast,
    ← tsum_mul_left, ← (hasSum_modifiedBesselI_taylor t n).1.tsum_eq]
  apply tsum_congr
  intro k
  rw [← Nat.cast_add, Real.Gamma_nat_eq_factorial, pow_add, pow_mul,
    show t^2/4 = (t/2)^2 by ring]
  ring

/-- The standard angular-integral modified Bessel coefficients form
an absolutely summable sequence over all integer Laurent modes. -/
theorem summable_modifiedBesselI_norm (t : ℝ) :
    Summable (fun m : ℤ => ‖modifiedBesselI m.natAbs t‖) := by
  simpa only [← b_eq_modifiedBessel] using b_norm_summable t

/-- Laurent generating function of the standard modified Bessel I_n,
on every complex unit circle point, including all real arguments. -/
theorem hasSum_modifiedBesselI_laurent (t : ℝ) {z : ℂ} (hz : ‖z‖=1) :
    HasSum (fun m : ℤ => (modifiedBesselI m.natAbs t:ℂ)*z^m)
      (Complex.exp ((t/2:ℝ)*(z+z⁻¹))) := by
  simpa only [← b_eq_modifiedBessel] using b_hasSum t hz

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter
