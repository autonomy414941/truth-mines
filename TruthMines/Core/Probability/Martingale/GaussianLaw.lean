module

public import TruthMines.Core.Probability.Martingale.PartitionLimit
public import Mathlib.Probability.Distributions.Gaussian.Real
import all TruthMines.Core.Probability.Martingale.PartitionLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conditional Gaussian increments for a deterministic-clock martingale

The characteristic identity is valid on every event in the original
filtration. Uniqueness of the characteristic function gives the actual
Gaussian law of the increment restricted to each past event.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

/-- A nondecreasing Lipschitz clock on a bounded real interval.
The constant is expressed by the actual two-point increment bound. -/
def IsLipschitzClockOn (v : ℝ → ℝ) (a b B : ℝ) : Prop :=
  ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → 0 ≤ v t-v s ∧ v t-v s ≤ B*(t-s)

private theorem clock_step_square_sum {a b s t B : ℝ}
    (hclock : IsLipschitzClockOn v a b B)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (n : ℕ) (u : ℝ) :
    (∑ i ∈ Finset.range (n+1), (u^2*(v (uniformGrid s t n (i+1))-v (uniformGrid s t n i))/2)^2) ≤
      (u^2*B/2)^2*(t-s)^2/(n+1) := by
  let g := uniformGrid s t n
  have hb (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (u^2*(v (g (i+1))-v (g i))/2)^2 ≤ (u^2*B/2)^2*((t-s)/(n+1))^2 := by
    have hi' := Finset.mem_range.mp hi
    have h := hclock (g i) (g (i+1)) (uniformGrid_mem_Icc hs ht hst hi'.le)
      (uniformGrid_mem_Icc hs ht hst (by omega)) (uniformGrid_monotone hst n (Nat.le_succ i))
    rw [show g (i+1)-g i = (t-s)/(n+1) from uniformGrid_step s t n i] at h
    have h' : 0 ≤ u^2*(v (g (i+1))-v (g i))/2 := div_nonneg (mul_nonneg (sq_nonneg _) h.1) (by norm_num)
    have hh : u^2*(v (g (i+1))-v (g i))/2 ≤ u^2*B/2*((t-s)/(n+1)) := by
      have hh := mul_le_mul_of_nonneg_left h.2 (sq_nonneg u)
      linarith only [hh, show u^2*(B*((t-s)/(n+1))) = 2*(u^2*B/2*((t-s)/(n+1))) by ring]
    rw [← mul_pow]
    exact pow_le_pow_left₀ h' hh _
  refine (Finset.sum_le_sum hb).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hn]

/-- The conditional Lévy characteristic-function identity for the regular
deterministic-clock case. Fourth moments and deterministic quadratic
variation are actual integral statements. The tested event may belong
to the entire original past filtration, not only the process filtration. -/
theorem conditional_gaussian_characteristic (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b B C : ℝ} (hclock : IsLipschitzClockOn v a b B)
    (hQV : HasDeterministicQuadraticVariation M μ v a b)
    (hFourth : HasFourthIncrementBound M μ a b C)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) (u : ℝ) :
    (∫ ω in A, characteristicPhase u (increment M s t ω) ∂μ) =
      Real.exp (-(u^2*(v t-v s)/2)) • ((μ.real A : ℝ) : ℂ) := by
  let X : ℂ := (∫ ω in A, characteristicPhase u (increment M s t ω) ∂μ) -
      Real.exp (-(u^2*(v t-v s)/2)) • ((μ.real A : ℝ) : ℂ)
  let c1 := (Real.exp 1+4)*|u|^3
  let c2 := Real.exp 1+2
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
  have h2 (r : ℝ) := (h4 r).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have hbound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
      ‖X‖ ≤ c1*(ε*(v t-v s)+ε⁻¹*C*(t-s)^2/(n+1)) +
        c2*((u^2*B/2)^2*(t-s)^2/(n+1)) := by
    let g := uniformGrid s t n
    let L (k : ℕ) := ∫ ω in A, characteristicPhase u (increment M s (g k) ω) ∂μ
    let p (k : ℕ) := u^2*(v (g (k+1))-v (g k))/2
    let e (k : ℕ) := c1*(∫ ω, |increment M (g k) (g (k+1)) ω|^3 ∂μ)+c2*p k^2
    have hpk (k : ℕ) (hk : k < n+1) : 0 ≤ p k := by
      have h := hclock (g k) (g (k+1)) (uniformGrid_mem_Icc hs ht hst hk.le)
        (uniformGrid_mem_Icc hs ht hst (by omega)) (uniformGrid_monotone hst n (Nat.le_succ k))
      exact div_nonneg (mul_nonneg (sq_nonneg _) h.1) (by norm_num)
    have hstep (k : ℕ) (hk : k < n+1) : ‖L (k+1) - Real.exp (-p k) • L k‖ ≤ e k := by
      have hgs : s ≤ g k := by
        calc s = g 0 := (uniformGrid_zero s t n).symm
             _ ≤ _ := uniformGrid_monotone hst n (Nat.zero_le k)
      have hgk := uniformGrid_monotone hst n (Nat.le_succ k)
      let D := increment M (g k) (g (k+1))
      let G (ω : Ω) := characteristicPhase u (increment M s (g k) ω)
      have hG : StronglyMeasurable[F (g k)] G := by
        apply (show Continuous (characteristicPhase u) by unfold characteristicPhase; fun_prop).comp_stronglyMeasurable
        exact (hM.stronglyMeasurable (g k)).sub ((hM.stronglyMeasurable s).mono (F.mono hgs))
      have hD : Integrable D μ := (increment_L4 h4 _ _).integrable (by norm_num)
      have hMean := increment_condExp_zero hM hgk
      have hVar := increment_sq_condExp_eq_clock hM h2 hgk
        (hQV (g k) (g (k+1)) (uniformGrid_mem_Icc hs ht hst hk.le)
          (uniformGrid_mem_Icc hs ht hst (by omega)) hgk)
      have hd := (hclock (g k) (g (k+1)) (uniformGrid_mem_Icc hs ht hst hk.le)
        (uniformGrid_mem_Icc hs ht hst (by omega)) hgk).1
      have h := characteristic_step (F.le (g k)) hD (increment_sq_integrable h4 _ _)
        (increment_cube_integrable h4 _ _) hG (fun ω ↦ (norm_characteristicPhase u _).le) hMean hd hVar
        (F.mono hgs A hA) u
      have hphase (ω : Ω) : G ω * characteristicPhase u (D ω) =
          characteristicPhase u (increment M s (g (k+1)) ω) := by
        rw [← characteristicPhase_add]
        congr 1
        unfold D increment
        ring
      simp_rw [hphase] at h
      exact h
    have htelescope := characteristic_telescope L p e (n+1) hpk hstep
    have hpSum : (∑ k ∈ Finset.range (n+1), p k) = u^2*(v t-v s)/2 := by
      simp only [p, ← Finset.sum_div, ← Finset.mul_sum, g, sum_clock_diff, uniformGrid_end]
    have hL0 : L 0 = ((μ.real A : ℝ) : ℂ) := by
      simp [L, g, uniformGrid_zero, increment, characteristicPhase, integral_const]
    have hLn : L (n+1) = ∫ ω in A, characteristicPhase u (increment M s t ω) ∂μ := by
      simp only [L, g, uniformGrid_end]
    rw [hpSum, hL0, hLn] at htelescope
    change ‖X‖ ≤ _ at htelescope
    refine htelescope.trans ?_
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (mesh_error_sum hM h4 hQV hFourth hs ht hst n hε) hc1)
      (mul_le_mul_of_nonneg_left (clock_step_square_sum hclock hs ht hst n u) hc2)
  have hinv : Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεbound (ε : ℝ) (hε : 0 < ε) : ‖X‖ ≤ c1*ε*(v t-v s) := by
    have hlim : Tendsto (fun n : ℕ ↦ c1*(ε*(v t-v s)+ε⁻¹*C*(t-s)^2/(n+1)) +
            c2*((u^2*B/2)^2*(t-s)^2/(n+1))) atTop (𝓝 (c1*ε*(v t-v s))) := by
      have hA := (tendsto_const_nhds (x := c1*ε*(v t-v s))).add
        (hinv.const_mul (c1*(ε⁻¹*C*(t-s)^2)+c2*((u^2*B/2)^2*(t-s)^2)))
      simp only [mul_zero, add_zero] at hA
      apply hA.congr
      intro n
      ring
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n ↦ hbound n hε)
  have hX : ‖X‖ = 0 := by
    by_contra hne
    have hx : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hd : 0 ≤ v t-v s := (hclock s t hs ht hst).1
    let ε := ‖X‖/(2*(c1*(v t-v s)+1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have he := hεbound ε hε
    have hden : 0 < 2*(c1*(v t-v s)+1) := by positivity
    have hh : ‖X‖ ≤ c1*(v t-v s)*‖X‖/(2*(c1*(v t-v s)+1)) := by
      convert he using 1
      dsimp only [ε]
      ring
    have h := (le_div_iff₀ hden).mp hh
    nlinarith [mul_nonneg hc1 hd, mul_nonneg (mul_nonneg hc1 hd) hx.le]
  exact sub_eq_zero.mp (norm_eq_zero.mp hX)

end TruthMines.Core.Probability.Martingale
