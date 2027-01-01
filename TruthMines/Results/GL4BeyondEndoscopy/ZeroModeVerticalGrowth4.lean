-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.AnalyticOrbitalMoments4
public import TruthMines.Results.GL4BeyondEndoscopy.GaussianMultipoleShift4
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import TruthMines.Core.Combinatorics.GaussianBinomial
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RiemannZetaVerticalBounds

/-! # Absolute vertical decay of the quartic arithmetic factors (including the reciprocal zeta factors) -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped Classical BigOperators Topology
open ArithmeticFunction
open scoped Moebius LSeries.notation

namespace TruthMines.Results.GL4BeyondEndoscopy
open TruthMines.Core.NumberTheory.Analytic (norm_trapezoid_tail_le riemannZeta_eq_trapezoid_cutoff
  trapezoidTerm)

open TruthMines.Core.Combinatorics.GaussianBinomial

/-- Uniform absolute bound for the inverse of the real zeta function to
the right of one, from the true Möbius Dirichlet series. -/
theorem exists_invZetaBound4 (a : ℝ) (ha : 1<a) :
    ∃ C : ℝ,0<C ∧ ∀ s : ℂ,a≤s.re→‖(riemannZeta s)⁻¹‖≤C := by
  let F : ℕ→ℂ := (↗μ)
  let C := 1+∑' n,‖LSeries.term F (a:ℂ) n‖
  have hsumA : Summable (fun n=>LSeries.term F (a:ℂ) n) :=
    (LSeriesSummable_moebius_iff.mpr (show 1<(a:ℂ).re from ha))
  refine ⟨C,by dsimp [C]; exact zero_lt_one.trans_le (le_add_of_nonneg_right (tsum_nonneg fun _=>norm_nonneg _)),fun s hs=>?_⟩
  have hS : 1<s.re := ha.trans_le hs
  have hZ := LSeries_one_mul_Lseries_moebius hS
  rw [LSeries_one_eq_riemannZeta hS] at hZ
  have hEq : (riemannZeta s)⁻¹=LSeries F s := by
    change (riemannZeta s)⁻¹ = LSeries (↗μ) s
    symm
    rw [← mul_one ((riemannZeta s)⁻¹), ← hZ, ← mul_assoc,
      inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hS), one_mul]
  rw [hEq,LSeries]
  have hsumS : Summable (fun n=>LSeries.term F s n) := LSeriesSummable_moebius_iff.mpr hS
  apply (norm_tsum_le_tsum_norm hsumS.norm).trans
  exact (Summable.tsum_le_tsum (fun n=>LSeries.norm_term_le_of_re_le_re F (show (a:ℂ).re≤s.re from hs) n) hsumS.norm hsumA.norm).trans
    (by dsimp [C]; linarith)

/-- A uniform polynomial bound across all nonnegative real parts,
including the line Re(s)=1, away from the true pole. -/
theorem quarticZeta_polynomialBound4 (s : ℂ) (hs : 0≤s.re) (hi : 1≤|s.im|) :
    ‖riemannZeta s‖≤4+(‖s‖+1)^2 := by
  have hne : s≠1 := by intro h; rw [h,Complex.one_im,abs_zero] at hi; norm_num at hi
  rw [riemannZeta_eq_trapezoid_cutoff 2 (by decide) (by linarith) hne]
  have hN : (2:ℝ)^(-s.re)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hP : (2:ℝ)^(1-s.re)≤2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one _
  have hsub : 1≤‖s-1‖ := hi.trans (by simpa using Complex.abs_im_le_norm (s-1))
  have h₁ : ‖((2:ℝ):ℂ)^(1-s)/(s-1)‖≤2 := by
    rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2),Complex.sub_re,Complex.one_re]
    exact (div_le_self (Real.rpow_nonneg (by norm_num) _) hsub).trans hP
  have h₂ : ‖(1/2:ℂ)*((2:ℝ):ℂ)^(-s)‖≤1 := by
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2),Complex.neg_re]
    have h : ‖(1/2:ℂ)‖=1/2 := by norm_num [norm_div]
    rw [h]
    linarith
  have htail : ‖∑' m : ℕ,trapezoidTerm (m+(2-1)) s‖≤1/6 :=
    (norm_trapezoid_tail_le (N:=2) (by decide) hs).trans (by norm_num; linarith)
  have h₃ : ‖(s*(s+1)/2)*(∑' m : ℕ,trapezoidTerm (m+(2-1)) s)‖≤(‖s‖+1)^2 := by
    rw [norm_mul,norm_div,norm_mul]
    norm_num [Complex.norm_ofNat]
    have hh := norm_add_le s 1
    rw [norm_one] at hh
    calc
      _ ≤ ‖s‖*(‖s‖+1)/2*(1/6) := by
        apply mul_le_mul _ htail (norm_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) (by norm_num)
      _ ≤ _ := by nlinarith [norm_nonneg s,sq_nonneg ‖s‖]
  simp only [Nat.reduceSub,Finset.sum_range_one,Nat.cast_zero,zero_add,Complex.ofReal_one,Complex.one_cpow] at *
  have h := norm_add_le (1+((2:ℝ):ℂ)^(1-s)/(s-1)+(1/2:ℂ)*((2:ℝ):ℂ)^(-s))
      ((s*(s+1)/2)*(∑' m : ℕ,trapezoidTerm (m+1) s))
  have h' := norm_add_le (1+((2:ℝ):ℂ)^(1-s)/(s-1)) ((1/2:ℂ)*((2:ℝ):ℂ)^(-s))
  have h'' := norm_add_le (1:ℂ) (((2:ℝ):ℂ)^(1-s)/(s-1))
  rw [norm_one] at h''
  linarith

theorem exists_quarticZeta_stripBound4 (b : ℝ) (hb : 0≤b) :
    ∃ C : ℝ,0<C ∧ ∀ s : ℂ,0≤s.re→s.re≤b→1≤|s.im|→
      ‖riemannZeta s‖≤C*(1+|s.im|)^2 := by
  refine ⟨4+(b+1)^2,by positivity,fun s h₀ h₁ hi=>?_⟩
  have h := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_nonneg h₀] at h
  have hnorm : ‖s‖+1≤(b+1)*(1+|s.im|) := by
    nlinarith [mul_nonneg hb (abs_nonneg s.im)]
  calc
    _ ≤ 4+(‖s‖+1)^2 := quarticZeta_polynomialBound4 s h₀ hi
    _ ≤ 4*((1+|s.im|)^2)+((b+1)*(1+|s.im|))^2 := by
      apply add_le_add
      · nlinarith [abs_nonneg s.im,sq_nonneg |s.im|]
      · exact pow_le_pow_left₀ (by positivity) hnorm 2
    _ = _ := by ring

theorem exists_zeroFreqZeta_stripBound4 (p k : ℕ) (hp : p.Prime) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃ C : ℝ,0<C ∧ ∀ s : ℂ,a≤s.re→s.re≤b→1≤|s.im|→
       ‖zeroFreqZetaSeries4 p k s‖≤C*(1+|s.im|)^6 := by
  obtain ⟨D,hD,hDb⟩ := exists_invZetaBound4 (1+a) (by linarith)
  obtain ⟨Z,hZ,hZb⟩ := exists_quarticZeta_stripBound4 (4*b) (by linarith)
  let P := qBinomPoly ℂ k 3
  have hPcont : Continuous (fun z : ℂ=>P.eval z) := P.continuous
  obtain ⟨Q,hQ⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image hPcont.norm.continuousOn
  let B := max 1 Q
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(16*Z)^3*D^3*B,by positivity,fun s hsa hsb hi=>?_⟩
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1≤(p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hnum (j : ℕ) (hj : j∈Finset.Icc 2 4) : ‖riemannZeta ((j:ℂ)*s)‖≤16*Z*(1+|s.im|)^2 := by
    have hj' : 2≤j ∧ j≤4 := Finset.mem_Icc.mp hj
    have hjR : (j:ℝ)≤4 := by exact_mod_cast hj'.2
    have hj2 : (2:ℝ)≤j := by exact_mod_cast hj'.1
    have hre : ((j:ℂ)*s).re=(j:ℝ)*s.re := by simp [Complex.mul_re]
    have him : |((j:ℂ)*s).im|=(j:ℝ)*|s.im| := by simp [Complex.mul_im,abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℝ))]
    have h := hZb ((j:ℂ)*s) (by rw [hre]; exact mul_nonneg (Nat.cast_nonneg _) (ha.le.trans hsa))
      (by rw [hre]; nlinarith [mul_nonneg (sub_nonneg.mpr hjR) (show 0≤s.re from ha.le.trans hsa)])
      (by rw [him]; nlinarith [mul_nonneg (sub_nonneg.mpr hj2) (abs_nonneg s.im)])
    rw [him] at h
    apply h.trans
    calc
      _ ≤ Z*(4*(1+|s.im|))^2 := by gcongr; nlinarith [mul_nonneg (sub_nonneg.mpr hjR) (abs_nonneg s.im)]
      _ = _ := by ring
  have hden (j : ℕ) (hj : j∈Finset.Icc 1 3) : ‖(riemannZeta ((j:ℂ)*s+1))⁻¹‖≤D := by
    apply hDb
    simp only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.one_re]
    have hj1 : (1:ℝ)≤j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (show 0≤s.re from ha.le.trans hsa)]
  have hq : ‖qBinom k 3 ((p:ℂ)^(-s))‖≤B := by
    have hx : ((p:ℂ)^(-s))∈Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall,dist_zero_right,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hpR,Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    rw [←eval_qBinomPoly]
    exact (hQ ⟨_,hx,rfl⟩).trans (le_max_right _ _)
  unfold zeroFreqZetaSeries4
  rw [div_eq_mul_inv,mul_inv,mul_inv]
  have hn₂ := hnum 2 (by decide)
  have hn₃ := hnum 3 (by decide)
  have hn₄ := hnum 4 (by decide)
  have hd₁ := hden 1 (by decide)
  have hd₂ := hden 2 (by decide)
  have hd₃ := hden 3 (by decide)
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at hd₁ hd₂ hd₃ hn₂ hn₃ hn₄
  simp only [norm_mul]
  calc
    _ ≤ ((16*Z*(1+|s.im|)^2)*(16*Z*(1+|s.im|)^2)*(16*Z*(1+|s.im|)^2))*(D*D*D)*B := by
      gcongr
    _ = _ := by ring

end TruthMines.Results.GL4BeyondEndoscopy
