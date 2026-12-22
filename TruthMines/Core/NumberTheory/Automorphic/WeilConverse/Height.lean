module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.Basic

/-! # Uniform height bounds from absolutely convergent Dirichlet coefficients -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter Set
open scoped Topology Real
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse
open HeckeConverse

private theorem mass_kernel {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t^s * Real.exp (-c*t) ≤ K := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)))
  let A := max 1 R
  refine ⟨max 1 (A^s), (le_max_left ..).trans' zero_le_one, fun t ht => ?_⟩
  by_cases hRt : R ≤ t
  · exact (hR t hRt).trans (le_max_left ..)
  · have htA : t ≤ A := (le_of_not_ge hRt).trans (le_max_right ..)
    have e : Real.exp (-c*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc _ ≤ t^s := mul_le_of_le_one_right (Real.rpow_nonneg ht _) e
         _ ≤ A^s := Real.rpow_le_rpow ht htA hs.le
         _ ≤ _ := le_max_right ..

/-- Uniformly in the real part, y^s |f(x+iy)| is bounded when the Dirichlet
series converges absolutely at s>0. All Fourier and Dirichlet terms are genuine. -/
theorem fourier_height_bound {a : ℕ → ℂ} (ha0 : a 0=0) (ha : PolynomialGrowth a)
    {s : ℝ} (hs : 0 < s) (h : LSeriesSummable a (s : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, z.im^s * ‖fourier a z‖ ≤ C := by
  obtain ⟨K,hK,hmax⟩ := mass_kernel hs (by positivity : 0 < 2*Real.pi)
  refine ⟨K * ∑' n, ‖LSeries.term a s n‖, by positivity, fun z => ?_⟩
  have he (n : ℕ) : z.im^s * ‖fourierTerm a z n‖ ≤ K*‖LSeries.term a s n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [fourierTerm,ha0,LSeries.term]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hw := hmax (z.im*n) (mul_nonneg z.im_pos.le hn'.le)
    rw [Real.mul_rpow z.im_pos.le hn'.le] at hw
    have hp : 0 < (n : ℝ)^s := Real.rpow_pos_of_pos hn' _
    have hb : z.im^s * Real.exp (-(2*Real.pi)*(z.im*n)) ≤ K/(n : ℝ)^s := by
      apply (le_div_iff₀ hp).mpr
      convert hw using 1; ring
    rw [fourierTerm, norm_mul, norm_pow, Function.Periodic.norm_qParam, ← Real.exp_nat_mul,
      LSeries.norm_term_eq, ite_eq_right hn]
    simp only [Complex.ofReal_re, div_one, UpperHalfPlane.coe_im]
    convert mul_le_mul_of_nonneg_left hb (norm_nonneg (a n)) using 1 <;> ring
  have hf := (hasSum_fourier ha z).summable.norm
  have hm := norm_tsum_le_tsum_norm hf
  rw [(hasSum_fourier ha z).tsum_eq] at hm
  calc _ ≤ z.im^s * ∑' n, ‖fourierTerm a z n‖ :=
           mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg z.im_pos.le _)
       _ = ∑' n, z.im^s*‖fourierTerm a z n‖ := (tsum_mul_left ..).symm
       _ ≤ ∑' n, K*‖LSeries.term a s n‖ := Summable.tsum_le_tsum he (hf.mul_left _) (h.norm.mul_left _)
       _ = _ := tsum_mul_left ..

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
