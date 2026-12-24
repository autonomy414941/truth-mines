module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Positive Mangoldt moments for classical zero detection

The actual von Mangoldt weights satisfy the absolute right-line bound and a convergent
proper-prime-power moment. Both follow from Abel summation and the existing elementary
Chebyshev bounds, without any assertion about the location of the nontrivial zeros.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open MeasureTheory Set Filter ArithmeticFunction
open scoped BigOperators Interval

private theorem abelPositiveMoment (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 = 0)
    {A a s : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hs : a < s)
    (hcount : ∀ x : ℝ, 1 ≤ x → (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n) ≤ A*x^a) :
    Summable (fun n : ℕ => c n*(n:ℝ)^(-s)) ∧
      (∑' n : ℕ, c n*(n:ℝ)^(-s)) ≤ A*(1+s/(s-a)) := by
  have hs0 : 0 < s := ha.trans_lt hs
  let f : ℝ → ℝ := fun t => t^(-s)
  let F := fun t : ℝ => ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n
  have hd (t : ℝ) (ht : 1 ≤ t) : DifferentiableAt ℝ f t :=
    (Real.hasDerivAt_rpow_const (Or.inl (by linarith : t ≠ 0))).differentiableAt
  have hderiv (t : ℝ) : deriv f t = -s*t^(-s-1) := Real.deriv_rpow_const t (-s)
  have hdcont : ContinuousOn (deriv f) (Ici 1) := by
    rw [show deriv f = fun t : ℝ => -s*t^(-s-1) by exact funext hderiv]
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (by
      change 1 ≤ t at ht
      change t ≠ 0
      linarith))
  have hlocal : LocallyIntegrableOn (deriv f) (Ici 1) volume :=
    hdcont.locallyIntegrableOn measurableSet_Ici
  have hfinite (N : ℕ) : (∑ n ∈ Finset.Icc 0 N, c n*(n:ℝ)^(-s)) ≤ A*(1+s/(s-a)) := by
    by_cases hn : N = 0
    · simp [hn,hc0]
      positivity
    have hn1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hNpos : (0:ℝ) < N := by linarith
    have hEq := sum_mul_eq_sub_integral_mul₀' (f := f) c hc0 N
      (fun t ht => hd t ht.1)
      (hlocal.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
    have hEndpoint : f N * (∑ n ∈ Finset.Icc 0 N, c n) ≤ A := by
      have h := hcount N hn1
      rw [Nat.floor_natCast] at h
      calc
        _ ≤ f N * (A*(N:ℝ)^a) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by positivity) _)
        _ = A*(N:ℝ)^(a-s) := by
          dsimp [f]
          calc
            _ = A*((N:ℝ)^(-s)*(N:ℝ)^a) := by ring
            _ = _ := by rw [← Real.rpow_add hNpos,show -s+a=a-s by ring]
        _ ≤ _ := mul_le_of_le_one_right hA.le (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith))
    let G := fun t : ℝ => -deriv f t * F t
    have hGi : IntegrableOn G (Ioc 1 (N:ℝ)) volume := by
      have hloc := locallyIntegrableOn_mul_sum_Icc (m := 0) c (by norm_num : (0:ℝ) ≤ 1) hlocal.neg
      exact (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hUi : IntegrableOn (fun t : ℝ => A*s*t^(a-s-1)) (Ioc 1 (N:ℝ)) volume :=
      (continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (by
        have := ht.1
        change t ≠ 0
        linarith)))).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    have hcmp : (∫ t in Ioc 1 (N:ℝ), G t) ≤ ∫ t in Ioc 1 (N:ℝ), A*s*t^(a-s-1) := by
      apply setIntegral_mono_on hGi hUi measurableSet_Ioc
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      dsimp [G,F]
      rw [hderiv, show -(-s * t^(-s-1)) = s*t^(-s-1) by ring]
      calc
        _ ≤ s*t^(-s-1)*(A*t^a) :=
          mul_le_mul_of_nonneg_left (hcount t ht.1.le) (by positivity)
        _ = _ := by
          calc _ = A*s*(t^(-s-1)*t^a) := by ring
            _ = _ := by rw [← Real.rpow_add ht0,show -s-1+a=a-s-1 by ring]
    have hU : (∫ t in Ioc 1 (N:ℝ), A*s*t^(a-s-1)) ≤ A*s/(s-a) := by
      rw [← intervalIntegral.integral_of_le hn1, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, by
          rw [uIcc_of_le hn1]
          simp⟩), show a-s-1+1=-(s-a) by ring,Real.one_rpow,div_neg_eq_neg_div,← neg_div]
      have hnum : -((N:ℝ)^(-(s-a))-1) ≤ 1 := by
        have := Real.rpow_nonneg (Nat.cast_nonneg N) (-(s-a))
        linarith
      calc
        _ ≤ A*s*(1/(s-a)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hnum (by linarith)) (by positivity)
        _ = _ := by ring
    simp_rw [mul_comm (c _) (_^(-s))]
    change (∑ n ∈ Finset.Icc 0 N, f n*c n) ≤ _
    rw [hEq,sub_eq_add_neg,← integral_neg]
    simp_rw [← neg_mul]
    change f N * _ + (∫ t in Ioc 1 (N:ℝ), G t) ≤ _
    calc
      _ ≤ A+A*s/(s-a) := add_le_add hEndpoint (hcmp.trans hU)
      _ = _ := by ring
  have hsum (N : ℕ) : (∑ n ∈ Finset.range N, c n*(n:ℝ)^(-s)) ≤ A*(1+s/(s-a)) := by
    cases N with
    | zero => simp; positivity
    | succ N =>
      rw [Nat.range_eq_Icc_zero_sub_one _ (Nat.succ_ne_zero _),Nat.succ_sub_one]
      exact hfinite N
  have hnonneg (n : ℕ) : 0 ≤ c n*(n:ℝ)^(-s) := mul_nonneg (hc n) (Real.rpow_nonneg (by positivity) _)
  exact ⟨summable_of_sum_range_le hnonneg hsum, Real.tsum_le_of_sum_range_le hnonneg hsum⟩

/-- Absolute right-line Mangoldt moment, uniformly as the real part approaches one. -/
theorem mangoldt_right_moment :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      Summable (fun n : ℕ => vonMangoldt n*(n:ℝ)^(-(1+x))) ∧
      (∑' n : ℕ, vonMangoldt n*(n:ℝ)^(-(1+x))) ≤ A/x := by
  let C := Real.log 4+4
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨3*C,hC.trans_le (by linarith),?_⟩
  intro x hx hx1
  have hcount (y : ℝ) (hy : 1 ≤ y) :
      (∑ n ∈ Finset.Icc 0 ⌊y⌋₊, vonMangoldt n) ≤ C*y^(1:ℝ) := by
    rw [← Chebyshev.psi_eq_sum_Icc,Real.rpow_one]
    exact Chebyshev.psi_le_const_mul_self (by linarith)
  obtain ⟨hsum,hbound⟩ := abelPositiveMoment vonMangoldt (fun _ => vonMangoldt_nonneg)
    (by simp) hC (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 < 1+x) hcount
  refine ⟨hsum,hbound.trans ?_⟩
  rw [show 1+x-1=x by ring]
  apply (le_div_iff₀ hx).mpr
  field_simp
  nlinarith

/-- The weighted moment of proper prime powers at exponent three quarters is absolutely
convergent; Chebyshev's square-root bound supplies the full infinite tail. -/
theorem mangoldt_proper_power_moment :
    ∃ A : ℝ, 0 < A ∧
      Summable (fun n : ℕ => (if n.Prime then 0 else vonMangoldt n)*(n:ℝ)^(-(3/4:ℝ))) ∧
      (∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n)*(n:ℝ)^(-(3/4:ℝ))) ≤ A := by
  classical
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  let c := fun n : ℕ => if n.Prime then 0 else vonMangoldt n
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; split_ifs <;> simp [vonMangoldt_nonneg]
  have hc0 : c 0 = 0 := by simp [c]
  have hcount (x : ℝ) (hx : 1 ≤ x) :
      (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n) ≤ D*x^(1/2:ℝ) := by
    have heq : (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n) = Chebyshev.psi x-Chebyshev.theta x := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Finset.sum_filter,
        ← Finset.add_sum_Ioc_eq_sum_Icc (by omega : (0:ℕ) ≤ ⌊x⌋₊)]
      simp only [hc0,zero_add]
      apply Finset.sum_congr rfl
      intro n _
      simp [c]
    rw [heq,← Real.sqrt_eq_rpow]
    exact (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  obtain ⟨hsum,hbound⟩ := abelPositiveMoment c hc hc0 hD
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<3/4) hcount
  exact ⟨4*D,by positivity,hsum,hbound.trans_eq (by norm_num; ring)⟩

end TruthMines.Core.NumberTheory.Analytic
