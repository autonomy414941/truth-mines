module

public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.MellinBlocks
public import Mathlib.Analysis.PSeries

/-!
# Uniform finite truncation of the smooth L-square series

On a bounded time interval the rapid decay of the native smooth weight
dominates every coefficient by an absolutely summable numerical majorant.
A common finite dyadic cutoff is therefore sufficient for all characters
and all times in the interval.
-/

@[expose] public section

open Complex Finset MeasureTheory Filter Topology

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

open DirichletAFE

/-- The analytic length for the square is the usual conductor times
one plus the absolute ordinate. -/
theorem analyticLength_two {q : ℕ} (σ t : ℝ) :
    analyticLength q ((σ:ℂ)+(t:ℂ)*I) 2=(q:ℝ)*(1+|t|) := by
  norm_num [analyticLength]

/-- Uniform approximation of the infinite native smooth series by one
finite dyadic block cutoff, with error at most one on the whole interval. -/
theorem exists_uniform_smooth_truncation {q U : ℕ} [NeZero q] (hU : 0<U)
    {σ : ℝ} (hσ : 1/4≤σ) (hσ' : σ≤3/4) :
    ∃ J : ℕ, ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t|≤U →
      ‖(∑' n : ℕ,smoothTerm χ ((σ:ℂ)+(t:ℂ)*I) 2 n) -
        ∑ n∈Icc 1 (2*q*U*2^J),smoothTerm χ ((σ:ℂ)+(t:ℂ)*I) 2 n‖≤1 := by
  let N : ℕ := 2*q*U
  obtain ⟨D,hD,hW⟩ := smoothWeight_bounds (δ:=1/4) (A:=4) (by norm_num) (by norm_num) (by norm_num) 2
  let g (n : ℕ) := D*(N:ℝ)^4*((n:ℝ)^3)⁻¹
  have hg : Summable g := ((Real.summable_nat_pow_inv (p:=3)).mpr (by norm_num)).mul_left _
  have htend : Tendsto (fun k : ℕ => ∑' n : ℕ,g (n+k)) atTop (𝓝 0) := tendsto_sum_nat_add g
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨J,?_⟩
  intro χ t ht
  let s : ℂ := (σ:ℂ)+(t:ℂ)*I
  have hL : analyticLength q s 2≤N := by
    rw [show s=(σ:ℂ)+(t:ℂ)*I from rfl,analyticLength_two]
    have hU1 : (1:ℝ)≤U := by exact_mod_cast hU
    unfold N
    push_cast
    nlinarith [mul_nonneg ((show (0:ℝ)≤q by positivity)) (show 0≤(U:ℝ)-|t| by linarith),
      mul_nonneg ((show (0:ℝ)≤q by positivity)) (show 0≤(U:ℝ)-1 by linarith)]
  have hs : (1/4:ℝ)≤s.re := by simpa [s] using hσ
  have hs' : s.re≤1-1/4 := by
    have h : s.re≤3/4 := by simpa [s] using hσ'
    linarith
  have hnterm (n : ℕ) : ‖smoothTerm χ s 2 n‖≤g n := by
    by_cases hn : n=0
    · subst n
      simp [smoothTerm,LSeries.term_zero,g]
    have hn1 : (1:ℝ)≤n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hn0 : (0:ℝ)<n := by positivity
    have hc : ‖powerCoefficients χ 2 n‖≤(n:ℝ) := by
      rw [powerCoefficients_two,norm_mul,Complex.norm_natCast]
      calc _ ≤ 1*(n.divisors.card:ℝ) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) (by positivity)
        _ ≤ _ := by rw [one_mul]; exact_mod_cast Nat.card_divisors_le_self n
    have hp : ‖(n:ℂ)^(-s)‖≤1 := by
      rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hwt := (hW χ s n hs hs' hn0).1
    have hwt' : ‖smoothWeight χ s 2 n‖≤D*((N:ℝ)/n)^4 := by
      calc _ ≤ D*(analyticLength q s 2/n)^ (4:ℝ) :=
        hwt.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le)
        _ ≤ _ := by
          norm_num only [Real.rpow_ofNat]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg (analyticLength_pos (NeZero.pos q) s 2).le hn0.le)
              (div_le_div_of_nonneg_right hL hn0.le) 4) hD.le
    rw [smoothTerm_eq,norm_mul,norm_mul]
    calc
      _ ≤ (n:ℝ)*1*(D*((N:ℝ)/n)^4) := by
        exact mul_le_mul (mul_le_mul hc hp (norm_nonneg _) (by positivity)) hwt' (norm_nonneg _) (by positivity)
      _ = _ := by unfold g; field_simp
  let M := N*2^J
  have hM : J≤M+1 := by
    have hN0 : 0<N := Nat.mul_pos (Nat.mul_pos (by norm_num) (NeZero.pos q)) hU
    have hN : 1≤N := hN0
    have hpow : J≤2^J := J.lt_two_pow_self.le
    exact (hpow.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (2^J) hN)).trans (Nat.le_succ _)
  have hgTail : Summable (fun n : ℕ => g (n+(M+1))) := (summable_nat_add_iff _).mpr hg
  have hf : Summable (smoothTerm χ s 2) := (hasSum_smoothTerm (by linarith : 0<s.re)
    (by linarith : s.re<1) 2).summable
  have hfn : Summable (fun n : ℕ => ‖smoothTerm χ s 2 n‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hnterm hg
  have hfnTail : Summable (fun n : ℕ => ‖smoothTerm χ s 2 (n+(M+1))‖) :=
    (summable_nat_add_iff _).mpr hfn
  have hprefix : (∑ n∈range (M+1),smoothTerm χ s 2 n)=∑ n∈Icc 1 M,smoothTerm χ s 2 n := by
    have he : range (M+1)=insert 0 (Icc 1 M) := by ext n; simp only [mem_range,mem_insert,mem_Icc]; omega
    rw [he,sum_insert (by simp)]
    simp [smoothTerm,LSeries.term_zero]
  change ‖(∑' n,smoothTerm χ s 2 n)-∑ n∈Icc 1 M,smoothTerm χ s 2 n‖≤1
  rw [← hf.sum_add_tsum_nat_add (M+1),hprefix,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hfnTail).trans
    ((hfnTail.tsum_le_tsum (fun n => hnterm _) hgTail).trans (le_of_lt (hJ _ hM)))

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
