/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.FejerJets
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.FejerModes
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.CosineHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! # Actual even-periodic Fejér polynomials and bounded jet approximation -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Set Filter MeasureTheory Polynomial
open scoped ContDiff NNReal Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ

variable {m : ℕ} {α : ℝ≥0}

private theorem cosine_mode_pair_mem (k l : ℤ) :
    IsCosinePolynomial (fun z : Plane=>Real.cos ((k:ℝ)*z.1)*Real.cos ((l:ℝ)*z.2)) := by
  let p := Polynomial.Chebyshev.T ℝ k
  let q := Polynomial.Chebyshev.T ℝ l
  have h : (fun z : Plane=>Real.cos ((k:ℝ)*z.1)*Real.cos ((l:ℝ)*z.2))=
    ∑ a∈Finset.range (p.natDegree+1),∑ b∈Finset.range (q.natDegree+1),
      (p.coeff a*q.coeff b) • cosineMonomial a b := by
    funext z
    rw [← Polynomial.Chebyshev.T_real_cos,← Polynomial.Chebyshev.T_real_cos]
    change p.eval (Real.cos z.1)*q.eval (Real.cos z.2)=_
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,Finset.sum_mul]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cosineMonomial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [h]
  exact cosinePolynomialSpace.sum_mem (fun a ha=>cosinePolynomialSpace.sum_mem (fun b hb=>
    cosinePolynomialSpace.smul_mem _ (cosineMonomial_mem a b)))

/-- Cosine coefficient in the first coordinate, still a genuine
continuous even-periodic function of the second coordinate. -/
def firstCosCoeff (u : EvenPeriodic2 m α) (k : ℤ) (y : ℝ) : ℝ :=
  ∫ t in (-Real.pi)..Real.pi,Real.cos ((k:ℝ)*t)*u (t,y)

private theorem firstCosCoeff_continuous (u : EvenPeriodic2 m α) (k : ℤ) :
    Continuous (firstCosCoeff u k) := by
  have h : Continuous (Function.uncurry (fun y t : ℝ=>Real.cos ((k:ℝ)*t)*u (t,y))) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).mul
      (u.contDiff.continuous.comp continuous_swap)
  have he := continuous_parametric_integral_of_continuous (μ:=volume) h
    (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi))
  convert he using 1
  funext y
  rw [firstCosCoeff,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Icc_eq_integral_Ioc]

private theorem firstCosCoeff_periodic (u : EvenPeriodic2 m α) (k : ℤ) :
    Function.Periodic (firstCosCoeff u k) (2*Real.pi) := by
  intro y
  simp only [firstCosCoeff,u.period_y]

private theorem firstCosCoeff_even (u : EvenPeriodic2 m α) (k : ℤ) (y : ℝ) :
    firstCosCoeff u k (-y)=firstCosCoeff u k y := by
  simp only [firstCosCoeff,u.even_y]

private theorem firstCosCoeff_bound (u : EvenPeriodic2 m α) (k : ℤ) (y : ℝ) :
    ‖firstCosCoeff u k y‖≤2*Real.pi*‖u‖ := by
  unfold firstCosCoeff
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=‖u‖) (fun t _=>?_)).trans_eq ?_
  · rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_mul (Real.abs_cos_le_one _) (u.val.norm_apply_le (t,y)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [show Real.pi- -Real.pi=2*Real.pi by ring,abs_of_pos (by positivity)]
    ring

/-- The actual double translation Fejér average on the plane. -/
def doubleFejer (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (u : EvenPeriodic2 m α) :
    BoundedHolder Plane ℝ m α :=
  axisFejer hα hα₁ N (0,1) (axisFejer hα hα₁ N (1,0) u.val)

private theorem firstAxis_modes (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (u : EvenPeriodic2 m α) (x y : ℝ) :
    axisFejer hα hα₁ N (1,0) u.val (x,y)=
      ∑ k∈Finset.Icc (-(N:ℤ)) N,((2*Real.pi)⁻¹*fejerMode N k*firstCosCoeff u k y)*Real.cos ((k:ℝ)*x) := by
  rw [axisFejer_apply]
  have h : (fun t : ℝ=>u.val ((x,y)-t • (1,0)))=fun t=>u (x-t,y) := by
    funext t
    simp [Prod.smul_mk,Prod.mk_sub_mk]
  rw [h]
  exact fejerAverage_cosine_modes N
    (u.contDiff.continuous.comp (continuous_id.prodMk continuous_const))
    (fun t=>u.period_x t y) (fun t=>u.even_x t y) x

theorem doubleFejer_modes (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (u : EvenPeriodic2 m α)
    (x y : ℝ) : doubleFejer hα hα₁ N u (x,y)=
    ∑ k∈Finset.Icc (-(N:ℤ)) N,∑ l∈Finset.Icc (-(N:ℤ)) N,
      ((2*Real.pi)⁻¹*fejerMode N k*((2*Real.pi)⁻¹*fejerMode N l)*
        (∫ t in (-Real.pi)..Real.pi,Real.cos ((l:ℝ)*t)*firstCosCoeff u k t))*
        (Real.cos ((k:ℝ)*x)*Real.cos ((l:ℝ)*y)) := by
  unfold doubleFejer
  rw [axisFejer_apply]
  have h : (fun t : ℝ=>axisFejer hα hα₁ N (1,0) u.val ((x,y)-t • (0,1)))=
    (fun t=>∑ k∈Finset.Icc (-(N:ℤ)) N,
      ((2*Real.pi)⁻¹*fejerMode N k*firstCosCoeff u k (y-t))*Real.cos ((k:ℝ)*x)) := by
    funext t
    simpa [Prod.smul_mk,Prod.mk_sub_mk] using firstAxis_modes hα hα₁ N u x (y-t)
  rw [h,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [show (fun t=>( (2*Real.pi)⁻¹*fejerMode N k*firstCosCoeff u k (y-t))*Real.cos ((k:ℝ)*x)) =
      (fun t=>((2*Real.pi)⁻¹*fejerMode N k*Real.cos ((k:ℝ)*x))*firstCosCoeff u k (y-t)) by funext t; ring,
      integral_const_mul,fejerAverage_cosine_modes N (firstCosCoeff_continuous u k)
        (firstCosCoeff_periodic u k) (firstCosCoeff_even u k),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l hl=>by ring)
  · intro k hk
    have hh : Integrable (fun t=>firstCosCoeff u k (y-t)) (fejerProbability N) :=
      (integrable_const (μ:=fejerProbability N) (2*Real.pi*‖u‖)).mono'
        ((firstCosCoeff_continuous u k).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun t=>firstCosCoeff_bound u k (y-t))
    exact (hh.const_mul ((2*Real.pi)⁻¹*fejerMode N k)).mul_const _

theorem doubleFejer_polynomial (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (u : EvenPeriodic2 m α) :
    IsCosinePolynomial (doubleFejer hα hα₁ N u : Plane→ℝ) := by
  have he : (doubleFejer hα hα₁ N u : Plane→ℝ)=
    ∑ k∈Finset.Icc (-(N:ℤ)) N,∑ l∈Finset.Icc (-(N:ℤ)) N,
      ((2*Real.pi)⁻¹*fejerMode N k*((2*Real.pi)⁻¹*fejerMode N l)*
        (∫ t in (-Real.pi)..Real.pi,Real.cos ((l:ℝ)*t)*firstCosCoeff u k t)) •
        (fun z : Plane=>Real.cos ((k:ℝ)*z.1)*Real.cos ((l:ℝ)*z.2)) := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact doubleFejer_modes hα hα₁ N u z.1 z.2
  rw [he]
  exact cosinePolynomialSpace.sum_mem (fun k hk=>cosinePolynomialSpace.sum_mem (fun l hl=>
    cosinePolynomialSpace.smul_mem _ (cosine_mode_pair_mem k l)))

/-- Canonical approximating element of the actual even periodic space. -/
@[no_expose] def fejerPolynomial (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (u : EvenPeriodic2 m α) :
    EvenPeriodic2 m α :=
  ⟨doubleFejer hα hα₁ N u,(mem_evenPeriodicSubmodule2_iff _ _).2
    (doubleFejer_polynomial hα hα₁ N u).period_even⟩

theorem fejerPolynomial_mem (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (u : EvenPeriodic2 m α) :
    IsCosinePolynomial (fejerPolynomial hα hα₁ N u : Plane→ℝ) :=
  doubleFejer_polynomial hα hα₁ N u

theorem fejerPolynomial_norm (hα : 0<α) (hα₁ : α≤1) (N : ℕ) (u : EvenPeriodic2 m α) :
    ‖fejerPolynomial hα hα₁ N u‖≤4*‖u‖ := by
  change ‖doubleFejer hα hα₁ N u‖≤_
  unfold doubleFejer
  exact (norm_axisFejer_le _ _ _ _ _).trans ((mul_le_mul_of_nonneg_left
    (norm_axisFejer_le _ _ _ _ _) (by norm_num)).trans_eq (by change 2*(2*‖u‖)=4*‖u‖; ring))

/-- Every bounded even periodic Hölder function has uniformly bounded
actual polynomial approximants converging in the uniform jet topology. -/
theorem fejerPolynomial_uniform_jets (hα : 0<α) (hα₁ : α≤1) (u : EvenPeriodic2 m α) (n : Fin (m+1)) :
    Tendsto (fun N => (fejerPolynomial hα hα₁ N u).val.val.1 n) atTop (𝓝 (u.val.val.1 n)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N₁,hN₁⟩ := axisFejer_uniform_jets (m:=m) (F:=ℝ) hα hα₁ ((1,0):Plane) (by simp)
    ‖u‖ (norm_nonneg _) (show 0<ε/3 by positivity)
  obtain ⟨N₂,hN₂⟩ := axisFejer_uniform_jets (m:=m) (F:=ℝ) hα hα₁ ((0,1):Plane) (by simp)
    (2*‖u‖) (by positivity) (show 0<ε/3 by positivity)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  have h₁ := hN₁ N ((le_max_left _ _).trans hN) u.val le_rfl n.val (by omega)
  have h₂ := hN₂ N ((le_max_right _ _).trans hN) (axisFejer hα hα₁ N (1,0) u.val)
    (norm_axisFejer_le _ _ _ _ _) n.val (by omega)
  apply lt_of_le_of_lt (b:=2*ε/3) _ (by linarith)
  apply (BoundedContinuousFunction.dist_le (by positivity)).2
  intro z
  rw [← (fejerPolynomial hα hα₁ N u).val.iteratedFDeriv_eq_jet,
    ← u.val.iteratedFDeriv_eq_jet]
  change dist (iteratedFDeriv ℝ n.val (doubleFejer hα hα₁ N u : Plane→ℝ) z)
    (iteratedFDeriv ℝ n.val (u.val : Plane→ℝ) z)≤_
  refine (dist_triangle _ (iteratedFDeriv ℝ n.val
    (axisFejer hα hα₁ N (1,0) u.val : Plane→ℝ) z) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  dsimp [doubleFejer]
  simpa only [EvenPeriodic2.coe_val] using (add_le_add (h₂ z) (h₁ z)).trans_eq (by ring : ε/3+ε/3=2*ε/3)

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
