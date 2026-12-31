module

public import TruthMines.Core.Probability.Martingale.Clock
import all TruthMines.Core.Probability.Martingale.PartitionLimit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Centered squares of martingale increments

A deterministic conditional second moment makes centered squares
martingale differences. Their exact orthogonality identity expresses
the total fourth moment on a finite partition as the mean squared
quadratic-variation error plus squared clock increments.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem memLp_sq_of_four {f : Ω → ℝ} (hf : MemLp f 4 μ) :
    MemLp (fun ω ↦ f ω^2) 2 μ := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h4,h4⟩) h2).mp
    rw [ENNReal.toReal_add h4 h4]
    norm_num⟩
  simp only [pow_two]
  exact hf.mul hf

private theorem integral_mul_condExp_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P R : Ω → ℝ} (hP : StronglyMeasurable[m] P)
    (hR : Integrable R μ) (hPR : Integrable (P * R) μ)
    (hzero : μ[R | m] =ᵐ[μ] (0 : Ω → ℝ)) :
    ∫ ω, P ω * R ω ∂μ = 0 := by
  have hc := condExp_mul_of_stronglyMeasurable_left hP hPR hR
  have hh : μ[P * R | m] =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [hc,hzero] with ω hω h0
    simp [hω,h0]
  calc
    _ = ∫ ω, (μ[P * R | m]) ω ∂μ := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae hh]; simp

omit [IsProbabilityMeasure μ] in
private theorem square_integral_of_orthogonal {P R : Ω → ℝ}
    (hP : MemLp P 2 μ) (hR : MemLp R 2 μ) (hcross : ∫ ω, P ω * R ω ∂μ = 0) :
    (∫ ω, (P ω+R ω)^2 ∂μ) = (∫ ω, P ω^2 ∂μ) + ∫ ω, R ω^2 ∂μ := by
  have h1 : Integrable (fun ω ↦ P ω^2) μ := by simp only [pow_two]; exact hP.integrable_mul hP
  have h2 : Integrable (fun ω ↦ R ω^2) μ := by simp only [pow_two]; exact hR.integrable_mul hR
  have h3 : Integrable (fun ω ↦ 2*(P ω*R ω)) μ := (hP.integrable_mul hR).const_mul 2
  have he (ω : Ω) : (P ω+R ω)^2 = (P ω^2+R ω^2)+2*(P ω*R ω) := by ring
  simp_rw [he]
  have hsum : Integrable (fun ω ↦ P ω^2+R ω^2) μ := h1.add h2
  rw [integral_add hsum h3, integral_add h1 h2, integral_const_mul, hcross, mul_zero, add_zero]

private theorem integral_partial_sum_square {τ : ℕ → ℝ} (hτ : Monotone τ)
    {R : ℕ → Ω → ℝ} (n : ℕ)
    (hR2 : ∀ k < n, MemLp (R k) 2 μ)
    (hRa : ∀ k < n, StronglyMeasurable[F (τ (k+1))] (R k))
    (hRc : ∀ k < n, μ[R k | F (τ k)] =ᵐ[μ] (0 : Ω → ℝ)) :
    (∫ ω, (∑ i ∈ Finset.range n, R i ω)^2 ∂μ) =
      ∑ i ∈ Finset.range n, ∫ ω, (R i ω)^2 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [← ih (fun k hk ↦ hR2 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hRa k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hRc k (Nat.lt_succ_of_lt hk))]
    let P : Ω → ℝ := ∑ i ∈ Finset.range n, R i
    have hP : MemLp P 2 μ := memLp_finsetSum' _ (fun i hi ↦ hR2 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hPa : StronglyMeasurable[F (τ n)] P := by
      apply Finset.stronglyMeasurable_sum
      intro i hi
      exact (hRa i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).mono
        (F.mono (hτ (by have := Finset.mem_range.mp hi; omega)))
    have hR := hR2 n (Nat.lt_succ_self n)
    have hcross := integral_mul_condExp_zero (F.le (τ n)) hPa
      (hR.integrable (by norm_num)) (hP.integrable_mul hR) (hRc n (Nat.lt_succ_self n))
    have h := square_integral_of_orthogonal hP hR hcross
    simpa only [P, Finset.sum_apply] using h

private theorem fourth_eq_centered_sq {f : Ω → ℝ} {d : ℝ} (hf : MemLp f 4 μ)
    (hmean : ∫ ω, f ω^2 ∂μ = d) :
    (∫ ω, f ω^4 ∂μ) = (∫ ω, (f ω^2-d)^2 ∂μ)+d^2 := by
  have hsq := memLp_sq_of_four hf
  have hsi := hsq.integrable (by norm_num)
  have h4 : Integrable (fun ω ↦ f ω^4) μ := by
    have h := hsq.integrable_mul hsq
    convert h using 1
    funext ω
    change f ω^4 = f ω^2*f ω^2
    ring
  have he (ω : Ω) : (f ω^2-d)^2 = f ω^4 - (2*d)*(f ω^2)+d^2 := by ring
  simp_rw [he]
  have hsub : Integrable (fun ω ↦ f ω^4 - 2*d*f ω^2) μ := h4.sub (hsi.const_mul _)
  rw [integral_add hsub (integrable_const _),
    integral_sub h4 (hsi.const_mul _), integral_const_mul, hmean, integral_const]
  simp
  ring

/-- Exact fourth-moment identity for deterministic conditional second
moments, stated independently of how those moments are obtained. -/
theorem fourth_sum_eq_variation_error_add_clock_of_condExp (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b s t : ℝ}
    (hVariance : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      μ[(fun ω ↦ (increment M x y ω)^2) | F x] =ᵐ[μ] (fun _ ↦ v y-v x))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), ∫ ω,
      (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ) =
      (∫ ω, (uniformQuadraticVariation M s t n ω - (v t-v s))^2 ∂μ) +
      ∑ i ∈ Finset.range (n+1), (v (uniformGrid s t n (i+1))-v (uniformGrid s t n i))^2 := by
  let g := uniformGrid s t n
  let D (k : ℕ) := increment M (g k) (g (k+1))
  let d (k : ℕ) := v (g (k+1))-v (g k)
  let R (k : ℕ) (ω : Ω) := D k ω^2 - d k
  have hD4 (k : ℕ) : MemLp (D k) 4 μ := (h4 _).sub (h4 _)
  have hR2 (k : ℕ) : MemLp (R k) 2 μ :=
    (memLp_sq_of_four (hD4 k)).sub (memLp_const _)
  have hRa (k : ℕ) : StronglyMeasurable[F (g (k+1))] (R k) := by
    have hsti := uniformGrid_monotone hst n (Nat.le_succ k)
    have hDsm : StronglyMeasurable[F (g (k+1))] (D k) :=
      (hM.stronglyMeasurable (g (k+1))).sub ((hM.stronglyMeasurable (g k)).mono (F.mono hsti))
    exact (hDsm.pow 2).sub stronglyMeasurable_const
  have hRc (k : ℕ) (hk : k < n+1) : μ[R k | F (g k)] =ᵐ[μ] (0 : Ω → ℝ) := by
    have hVar := hVariance (g k) (g (k+1)) (uniformGrid_mem_Icc hs ht hst hk.le)
      (uniformGrid_mem_Icc hs ht hst (by omega)) (uniformGrid_monotone hst n (Nat.le_succ k))
    have hI := (memLp_sq_of_four (hD4 k)).integrable (by norm_num)
    have he := condExp_sub hI (integrable_const (d k)) (F (g k))
    change μ[R k | F (g k)] =ᵐ[μ] _ at he
    refine he.trans ?_
    rw [condExp_const (F.le (g k))]
    filter_upwards [hVar] with ω hω
    rw [Pi.sub_apply]
    change (μ[fun ω ↦ D k ω^2 | F (g k)]) ω - d k = 0
    rw [show (μ[fun ω ↦ D k ω^2 | F (g k)]) ω = d k from hω, sub_self]
  have hRsum := integral_partial_sum_square (uniformGrid_monotone hst n) (n+1)
    (fun k _ ↦ hR2 k) (fun k _ ↦ hRa k) hRc
  have hdSum : (∑ k ∈ Finset.range (n+1), d k) = v t-v s := by
    dsimp only [d,g]
    rw [sum_clock_diff v s t n (n+1), uniformGrid_end]
  have hsumEq (ω : Ω) :
      (∑ k ∈ Finset.range (n+1), R k ω) = uniformQuadraticVariation M s t n ω - (v t-v s) := by
    simp only [R, Finset.sum_sub_distrib, hdSum]
    rfl
  simp_rw [hsumEq] at hRsum
  have hFourth (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      (∫ ω, (D k ω)^4 ∂μ) = (∫ ω, (R k ω)^2 ∂μ)+(d k)^2 := by
    have hk' := Finset.mem_range.mp hk
    have hVar := hVariance (g k) (g (k+1)) (uniformGrid_mem_Icc hs ht hst hk'.le)
      (uniformGrid_mem_Icc hs ht hst (by omega)) (uniformGrid_monotone hst n (Nat.le_succ k))
    apply fourth_eq_centered_sq (hD4 k)
    rw [← integral_condExp (F.le (g k)), integral_congr_ae hVar]
    simp [d]
  change (∑ k ∈ Finset.range (n+1), ∫ ω, (D k ω)^4 ∂μ) = _ + ∑ k ∈ Finset.range (n+1), (d k)^2
  rw [Finset.sum_congr rfl hFourth, Finset.sum_add_distrib, ← hRsum]

/-- Deterministic partition convergence supplies the conditional second
moments in the centered-square identity. -/
theorem fourth_sum_eq_variation_error_add_clock (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b s t : ℝ} (hQV : HasDeterministicQuadraticVariation M μ v a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), ∫ ω,
      (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ) =
      (∫ ω, (uniformQuadraticVariation M s t n ω - (v t-v s))^2 ∂μ) +
      ∑ i ∈ Finset.range (n+1), (v (uniformGrid s t n (i+1))-v (uniformGrid s t n i))^2 := by
  have h2 (r : ℝ) := (h4 r).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  apply fourth_sum_eq_variation_error_add_clock_of_condExp hM h4 (a := a) (b := b) ?_ hs ht hst n
  exact fun x y hx hy hxy ↦ increment_sq_condExp_eq_clock hM h2 hxy (hQV x y hx hy hxy).2

end TruthMines.Core.Probability.Martingale
