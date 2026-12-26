/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Landau's singularity theorem for nonnegative Dirichlet coefficients

A finite abscissa of absolute convergence of a Dirichlet series with
nonnegative coefficients is a genuine singularity. The proof uses
the actual Taylor coefficients inside the half-plane of convergence:
their nonnegative rearrangement would give convergence on its left.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Complex Filter Set Topology
open scoped Classical
namespace TruthMines.Core.NumberTheory.Analytic

private theorem logPower_cast (a : ℕ→ℝ) (k : ℕ) :
    LSeries.logMul^[k] (fun n=>(a n:ℂ)) =
      fun n=>((a n * Real.log n ^ k:ℝ):ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    funext n
    simp only [LSeries.logMul,←Complex.natCast_log,←Complex.ofReal_mul,pow_succ]
    congr 1
    ring

private theorem real_term_eq (a : ℕ→ℝ) (ha0 : a 0=0) (x : ℝ) (n : ℕ) :
    LSeries.term (fun n=>(a n:ℂ)) (x:ℂ) n = ((a n/(n:ℝ)^x:ℝ):ℂ) := by
  by_cases hn : n=0
  · subst n
    simp [LSeries.term_def,ha0]
  · rw [LSeries.term_of_ne_zero hn,←Complex.ofReal_natCast,
      ←Complex.ofReal_cpow (Nat.cast_nonneg n),←Complex.ofReal_div]

/-- Landau's theorem for ordinary Dirichlet series: at a finite
real abscissa a nonnegative series cannot agree on its convergence
half-plane with a function analytic at that point. -/
theorem not_analyticAt_of_eq_LSeries_at_abscissa
    (a : ℕ→ℝ) (ha : ∀ n,0≤a n) (ha0 : a 0=0) (σ : ℝ)
    (hσ : LSeries.abscissaOfAbsConv (fun n=>(a n:ℂ))=(σ:EReal))
    (F : ℂ→ℂ) (hEq : ∀ s : ℂ, σ<s.re→F s=LSeries (fun n=>(a n:ℂ)) s) :
    ¬AnalyticAt ℂ F (σ:ℂ) := by
  intro hF
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hF.eventually_analyticAt
  let x : ℝ := σ+r/4
  let y : ℝ := σ-r/4
  let d : ℝ := x-y
  have hx : σ<x := by dsimp [x]; linarith
  have hy : y<σ := by dsimp [y]; linarith
  have hd : 0<d := sub_pos.mpr (hy.trans hx)
  have hDiff : DifferentiableOn ℂ F (Metric.ball (x:ℂ) (3*r/4)) := by
    intro z hz
    apply (hball ?_).differentiableAt.differentiableWithinAt
    calc dist z (σ:ℂ) ≤ dist z (x:ℂ)+dist (x:ℂ) (σ:ℂ) := dist_triangle .. 
         _ < r := by
           rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hx)]
           have hz' := Metric.mem_ball.mp hz
           dsimp [x] at *
           linarith
  have hyball : (y:ℂ)∈Metric.ball (x:ℂ) (3*r/4) := by
    rw [Metric.mem_ball,Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr (hy.trans hx))]
    dsimp [x,y]; linarith
  have hTaylor := Complex.hasSum_taylorSeries_on_ball hDiff hyball
  let b (k n : ℕ) : ℝ := a n*(Real.log n)^k/(n:ℝ)^x
  have hbs (k : ℕ) : Summable (b k) := by
    have h : LSeries.abscissaOfAbsConv
        (fun n=>((a n*(Real.log n)^k:ℝ):ℂ))<(x:EReal) := by
      rw [←logPower_cast a k,LSeries.abscissaOfAbsConv_logPowMul,hσ]
      exact_mod_cast hx
    exact LSeries.summable_real_of_abscissaOfAbsConv_lt h
  have hde (k : ℕ) : iteratedDeriv k F (x:ℂ)=
      (-1)^k * ((∑' n,b k n):ℂ) := by
    have he : Set.EqOn F (LSeries (fun n=>(a n:ℂ))) {s : ℂ|σ<s.re} :=
      fun s hs=>hEq s hs
    rw [he.iteratedDeriv_of_isOpen (isOpen_lt continuous_const Complex.continuous_re) k
      (show (x:ℂ)∈{s : ℂ|σ<s.re} from by simpa using hx)]
    rw [LSeries_iteratedDeriv k (by rw [hσ,Complex.ofReal_re]; exact_mod_cast hx),
      logPower_cast a k,LSeries]
    congr 1
    apply tsum_congr
    intro n
    exact real_term_eq (fun n=>a n*(Real.log n)^k) (by simp [ha0]) x n
  let c (k n : ℕ) := d^k/(k.factorial:ℝ)*b k n
  have hcp (k n : ℕ) : 0≤c k n := by
    dsimp [c,b]
    exact mul_nonneg (div_nonneg (pow_nonneg hd.le _) (Nat.cast_nonneg _))
      (div_nonneg (mul_nonneg (ha n) (pow_nonneg (Real.log_natCast_nonneg n) _))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hcs (k : ℕ) : Summable (c k) := (hbs k).mul_left _
  have hcT (k : ℕ) :
      (k.factorial:ℂ)⁻¹ • ((y:ℂ)-(x:ℂ))^k • iteratedDeriv k F (x:ℂ) =
        ((∑' n,c k n):ℂ) := by
    rw [hde]
    simp only [c, Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_natCast,smul_eq_mul]
    rw [tsum_mul_left]
    rw [show (y:ℂ)-(x:ℂ)=-(d:ℂ) from by simp only [d,Complex.ofReal_sub]; ring,
      neg_pow]
    have he : (-1:ℂ)^k*(-1)^k=1 := by rw [←mul_pow]; simp
    calc _ = ((d:ℂ)^k/(k.factorial:ℂ))*((-1:ℂ)^k*(-1)^k)*(∑' n,(b k n:ℂ)) := by ring
         _ = _ := by rw [he,mul_one]
  have hsT : Summable (fun k=>∑' n,c k n) := by
    have h := hTaylor
    simp_rw [hcT] at h
    apply Complex.summable_ofReal.mp
    simpa only [Complex.ofReal_tsum] using h.summable
  have hp : Summable (fun p : ℕ×ℕ=>c p.1 p.2) :=
    (summable_prod_of_nonneg (fun p=>hcp p.1 p.2)).mpr ⟨hcs,hsT⟩
  have hswap : Summable (fun p : ℕ×ℕ=>c p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hp
  have hs := ((summable_prod_of_nonneg (fun p=>hcp p.2 p.1)).mp hswap).2
  have hcE (n : ℕ) : (∑' k,c k n)=a n/(n:ℝ)^y := by
    by_cases hn : n=0
    · subst n; simp [c,b,ha0]
    · have hnp : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h := (NormedSpace.expSeries_div_hasSum_exp (d*Real.log n)).mul_left (a n/(n:ℝ)^x)
      rw [←Real.exp_eq_exp_ℝ] at h
      have he (k : ℕ) : c k n =
          (a n/(n:ℝ)^x)*((d*Real.log n)^k/(k.factorial:ℝ)) := by
        simp only [c,b,mul_pow]
        ring
      simp_rw [he]
      rw [h.tsum_eq]
      have hp : Real.exp (d*Real.log n)=(n:ℝ)^d := by
        rw [Real.rpow_def_of_pos hnp,mul_comm d]
      rw [hp,show x=y+d by dsimp [d]; ring,Real.rpow_add hnp]
      field_simp [(Real.rpow_pos_of_pos hnp d).ne',(Real.rpow_pos_of_pos hnp y).ne']
  simp_rw [hcE] at hs
  have hconv : LSeriesSummable (fun n=>(a n:ℂ)) (y:ℂ) := by
    unfold LSeriesSummable
    rw [show LSeries.term (fun n=>(a n:ℂ)) (y:ℂ) =
      fun n=>((a n/(n:ℝ)^y:ℝ):ℂ) from funext (real_term_eq a ha0 y)]
    exact Complex.summable_ofReal.mpr hs
  have h := hconv.abscissaOfAbsConv_le
  rw [hσ,Complex.ofReal_re] at h
  exact hy.not_ge (EReal.coe_le_coe_iff.mp h)

end TruthMines.Core.NumberTheory.Analytic
end
