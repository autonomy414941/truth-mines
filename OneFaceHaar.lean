module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Wilson
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# The SU(2) Haar cost of a specified Wilson face

Compare the half-trace density to an elementary Gamma integral on the
positive axis. A global quadratic support for the last square root keeps
the order 1 / β term, with an explicit order 1 / β² error.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OneFaceHaar
open Real MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

def g (β x : ℝ) := Real.sqrt x * Real.exp (-(β*x)) * Real.sqrt (1-x/2)

theorem g_cont (β : ℝ) : Continuous (g β) := by unfold g; fun_prop

theorem angle (β : ℝ) :
    wilsonCharacterCoeff 0 β = 2/Real.pi * Real.sqrt 2 * ∫ x in (0:ℝ)..2, g β x := by
  let f (x : ℝ) := exp (-β * (1-x))
  have he : wilsonCharacterCoeff 0 β = ∫ U, f (halfTrace U) ∂sunHaar 2 := by
    simp [wilsonCharacterCoeff, wilsonPlaquetteKernel, spinCharacter,f]
  rw [he,integral_halfTrace_sunHaar f (by unfold f; fun_prop)]
  have hc := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
    (f := fun x => 1-Real.cos x) (f' := Real.sin) (g := g β)
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).const_sub 1)
    Real.continuous_sin.continuousOn (g_cont β)
  simp only [Real.cos_zero,Real.cos_pi,sub_self,sub_neg_eq_add,one_add_one_eq_two] at hc
  rw [mul_assoc,← hc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only [Function.comp_apply, g, f]
  have h₁ : 0 ≤ 1-Real.cos x := sub_nonneg.mpr (Real.cos_le_one x)
  have h₂ : Real.sqrt 2 * Real.sqrt (1-Real.cos x) * Real.sqrt (1-(1-Real.cos x)/2)
      = Real.sin x := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2*(1-Real.cos x))]
    have h : 2*(1-Real.cos x)*(1-(1-Real.cos x)/2) = Real.sin x ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq x]
    rw [h, Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc (by
      simpa only [Set.uIcc_of_le Real.pi_pos.le] using hx))]
  rw [neg_mul]
  linear_combination - Real.sin x * Real.exp (-(β*(1-Real.cos x))) * h₂

theorem g_zero (β : ℝ) : g β = (Set.Iic (2:ℝ)).indicator (g β) := by
  funext x
  by_cases hx : x ≤ 2
  · exact (Set.indicator_of_mem (show x ∈ Set.Iic (2:ℝ) from hx) (g β)).symm
  rw [Set.indicator_of_notMem (show x ∉ Set.Iic (2:ℝ) from hx)]
  simp [g,Real.sqrt_eq_zero_of_nonpos (show 1-x/2 ≤ 0 by linarith)]

theorem angle_full (β : ℝ) :
    wilsonCharacterCoeff 0 β = 2/Real.pi * Real.sqrt 2 * ∫ x in Set.Ioi 0, g β x := by
  rw [angle,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  have h := g_zero β
  conv => rhs; rw [h,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,Set.inter_comm,Set.Ioi_inter_Iic]

def mon (β : ℝ) (k : ℕ) (x : ℝ) := Real.sqrt x * Real.exp (-(β*x)) * x^k

theorem mon_eq (β : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    mon β k x = x ^ ((3/2 + (k:ℝ))-1) * exp (-(β*x)) := by
  rw [show (3/2 + (k:ℝ))-1 = 1/2+(k:ℝ) by ring, rpow_add hx, rpow_natCast,
    ← Real.sqrt_eq_rpow,mon]
  ring

theorem int_mon {β : ℝ} (hb : 0 < β) (k : ℕ) :
    Integrable (mon β k) (volume.restrict (Set.Ioi 0)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1:ℝ) < 3/2+(k:ℝ)-1 by linarith [(Nat.cast_nonneg (α := ℝ) k)]) one_pos hb
  simp only [Real.rpow_one,neg_mul] at h
  exact h.congr_fun (fun _ hx => (mon_eq β k hx).symm) measurableSet_Ioi

theorem val_mon {β : ℝ} (hb : 0 < β) (k : ℕ) :
    ∫ x in Set.Ioi 0, mon β k x =
      (1/β)^(3/2+(k:ℝ)) * Real.Gamma (3/2+(k:ℝ)) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < 3/2+(k:ℝ)) hb]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hx => mon_eq β k hx)

theorem sqrt_bounds {x : ℝ} (hx : 0 ≤ x) :
    |Real.sqrt (1-x/2) - (1-x/4)| ≤ x^2/8 := by
  rcases le_total x 2 with hl | hl
  · let y := Real.sqrt (1-x/2)
    have hn : 0 ≤ y := Real.sqrt_nonneg _
    have he : y^2 = 1-x/2 := Real.sq_sqrt (by linarith)
    have hy : y ≤ 1 := by nlinarith
    have hu : 1-y ≤ x/2 := by nlinarith
    change |y-(1-x/4)| ≤ _
    have : y-(1-x/4) = -(1-y)^2/2 := by nlinarith
    rw [this,abs_of_nonpos (by have := sq_nonneg (1-y); linarith)]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 1-y by linarith) hu 2]
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (x-1)]⟩

theorem int_g (β : ℝ) : Integrable (g β) (volume.restrict (Set.Ioi 0)) := by
  rw [g_zero,integrable_indicator_iff measurableSet_Iic]
  unfold IntegrableOn
  rw [Measure.restrict_restrict measurableSet_Iic,Set.inter_comm,Set.Ioi_inter_Iic]
  exact (g_cont β).integrableOn_Ioc

theorem quadrature {β : ℝ} (hb : 0 < β) :
    |(∫ x in Set.Ioi 0, g β x) -
      ((∫ x in Set.Ioi 0, mon β 0 x) - (1/4) * ∫ x in Set.Ioi 0, mon β 1 x)| ≤
      (1/8) * ∫ x in Set.Ioi 0, mon β 2 x := by
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (int_mon hb 0) ((int_mon hb 1).const_mul (1/4)),
    ← integral_sub (int_g _) ((int_mon hb 0).sub' ((int_mon hb 1).const_mul (1/4))),
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((int_mon hb 2).const_mul (1/8))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 := (show (0:ℝ) < x from hx).le
  rw [Real.norm_eq_abs]
  dsimp only [mon,g,Pi.sub_apply]
  have ht := mul_le_mul_of_nonneg_left (sqrt_bounds hx0)
      (show 0 ≤ Real.sqrt x * exp (-(β*x)) by positivity)
  conv at ht => lhs; lhs; rw [← abs_of_nonneg (show 0 ≤ Real.sqrt x * exp (-(β*x)) by positivity)]
  rw [← abs_mul] at ht
  convert ht using 1
  · congr 1
    ring
  · ring

def lead (β : ℝ) := Real.sqrt (2/Real.pi) * (1/β)^(3/2:ℝ)

theorem factor : 2/Real.pi * Real.sqrt 2 * Real.sqrt Real.pi / 2 =
    Real.sqrt (2/Real.pi) := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

theorem main_error {β : ℝ} (hb : 0 < β) :
    |wilsonCharacterCoeff 0 β - lead β * (1-3/(8*β))| ≤
      lead β * (15/(32*β^2)) := by
  have h := mul_le_mul_of_nonneg_left (quadrature hb)
    (show 0 ≤ 2/Real.pi * Real.sqrt 2 by positivity)
  simp only [val_mon hb,Nat.cast_zero,add_zero,Nat.cast_one,Nat.cast_ofNat] at h
  rw [show (3/2:ℝ) + 2 = (3/2 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num : (3/2:ℝ)+1 ≠ 0),
    Real.Gamma_add_one (by norm_num : (3/2:ℝ) ≠ 0),
    rpow_add (by positivity : 0 < 1/β) (3/2+1) 1, rpow_add (by positivity : 0 < 1/β) (3/2) 1,
    Real.rpow_one] at h
  have hG : Real.Gamma (3/2) = 1/2 * Real.sqrt Real.pi := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  rw [hG] at h
  rw [angle_full,lead,← factor]
  have he (x : ℝ) : 2/Real.pi * Real.sqrt 2 * |x| = |2/Real.pi * Real.sqrt 2 * x| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2/Real.pi * Real.sqrt 2)]
  rw [he] at h
  convert h using 1
  · congr 1
    ring
  · ring

end OneFaceHaar

