module

public import TruthMines.Core.Probability.Martingale.Clock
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

/-- The conditional Lévy characteristic-function identity for the regular
deterministic-clock case, from the vanishing fourth-order mesh error.
The mean-square theorem later derives that error from centered-square
orthogonality. The tested event may belong to the entire original past
filtration, not only the process filtration. -/
theorem conditional_gaussian_characteristic (hM : Martingale M F μ)
    (h4 : ∀ t, MemLp (M t) 4 μ)
    {a b : ℝ} (hcont : ContinuousOn v (Icc a b))
    (hQV : HasDeterministicQuadraticVariation M μ v a b)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hFourthLimit : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n+1), ∫ ω,
      (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ) atTop (𝓝 0))
    {A : Set Ω} (hA : MeasurableSet[F s] A) (u : ℝ) :
    (∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s t ω) ∂μ) =
      Real.exp (-(u^2*(v t-v s)/2)) • ((μ.real A : ℝ) : ℂ) := by
  let X : ℂ := (∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s t ω) ∂μ) -
      Real.exp (-(u^2*(v t-v s)/2)) • ((μ.real A : ℝ) : ℂ)
  let c1 := (Real.exp 1+4)*|u|^3
  let c2 := Real.exp 1+2
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
  have h2 (r : ℝ) := (h4 r).mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 4)
  have hmono : MonotoneOn v (Icc a b) :=
    fun x hx y hy hxy ↦ sub_nonneg.mp (clock_increment_nonneg hM h4 hQV hx hy hxy)
  let F4 (n : ℕ) := ∑ i ∈ Finset.range (n+1), ∫ ω,
    (increment M (uniformGrid s t n i) (uniformGrid s t n (i+1)) ω)^4 ∂μ
  let P2 (n : ℕ) := ∑ i ∈ Finset.range (n+1),
    (u^2*(v (uniformGrid s t n (i+1))-v (uniformGrid s t n i))/2)^2
  have hP2 : Tendsto P2 atTop (𝓝 0) := by
    have hh := (clock_square_sum_tendsto hcont hmono hs ht hst).const_mul ((u^2/2)^2)
    simp only [mul_zero] at hh
    apply hh.congr
    intro n
    dsimp only [P2]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hbound (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
      ‖X‖ ≤ c1*(ε*(v t-v s)+ε⁻¹*F4 n) + c2*P2 n := by
    let g := uniformGrid s t n
    let L (k : ℕ) := ∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s (g k) ω) ∂μ
    let p (k : ℕ) := u^2*(v (g (k+1))-v (g k))/2
    let e (k : ℕ) := c1*(∫ ω, |increment M (g k) (g (k+1)) ω|^3 ∂μ)+c2*p k^2
    have hpk (k : ℕ) (hk : k < n+1) : 0 ≤ p k := by
      have h := clock_increment_nonneg hM h4 hQV (uniformGrid_mem_Icc hs ht hst hk.le)
        (uniformGrid_mem_Icc hs ht hst (by omega)) (uniformGrid_monotone hst n (Nat.le_succ k))
      exact div_nonneg (mul_nonneg (sq_nonneg _) h) (by norm_num)
    have hstep (k : ℕ) (hk : k < n+1) : ‖L (k+1) - Real.exp (-p k) • L k‖ ≤ e k := by
      have hgs : s ≤ g k := by
        calc s = g 0 := (uniformGrid_zero s t n).symm
             _ ≤ _ := uniformGrid_monotone hst n (Nat.zero_le k)
      have hgk := uniformGrid_monotone hst n (Nat.le_succ k)
      let D := increment M (g k) (g (k+1))
      let G (ω : Ω) := BoundedContinuousFunction.innerProbChar u (increment M s (g k) ω)
      have hG : StronglyMeasurable[F (g k)] G := by
        apply (BoundedContinuousFunction.innerProbChar u).continuous.comp_stronglyMeasurable
        exact (hM.stronglyMeasurable (g k)).sub ((hM.stronglyMeasurable s).mono (F.mono hgs))
      have hD : Integrable D μ := (increment_L4 h4 _ _).integrable (by norm_num)
      have hMean := increment_condExp_zero hM hgk
      have hVar := increment_sq_condExp_eq_clock hM h2 hgk
        (hQV (g k) (g (k+1)) (uniformGrid_mem_Icc hs ht hst hk.le)
          (uniformGrid_mem_Icc hs ht hst (by omega)) hgk).2
      have hd := clock_increment_nonneg hM h4 hQV (uniformGrid_mem_Icc hs ht hst hk.le)
        (uniformGrid_mem_Icc hs ht hst (by omega)) hgk
      have h := characteristic_step (F.le (g k)) hD (increment_sq_integrable h4 _ _)
        (increment_cube_integrable h4 _ _) hG (fun ω ↦ (norm_characteristicPhase u _).le) hMean hd hVar
        (F.mono hgs A hA) u
      have hphase (ω : Ω) : G ω * BoundedContinuousFunction.innerProbChar u (D ω) =
          BoundedContinuousFunction.innerProbChar u (increment M s (g (k+1)) ω) := by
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
      simp [L, g, uniformGrid_zero, increment, innerProbChar_real_apply, integral_const]
    have hLn : L (n+1) = ∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s t ω) ∂μ := by
      simp only [L, g, uniformGrid_end]
    rw [hpSum, hL0, hLn] at htelescope
    change ‖X‖ ≤ _ at htelescope
    refine htelescope.trans ?_
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (mesh_error_sum hM h4 hQV hs ht hst n hε) hc1) (le_refl _)
  have hεbound (ε : ℝ) (hε : 0 < ε) : ‖X‖ ≤ c1*ε*(v t-v s) := by
    have hh : Tendsto F4 atTop (𝓝 0) := hFourthLimit
    have hlim : Tendsto (fun n : ℕ ↦ c1*(ε*(v t-v s)+ε⁻¹*F4 n) + c2*P2 n)
        atTop (𝓝 (c1*ε*(v t-v s))) := by
      have h := ((tendsto_const_nhds (x := ε*(v t-v s))).add (hh.const_mul (ε⁻¹))).const_mul c1
      have h' := h.add (hP2.const_mul c2)
      simpa only [mul_zero, add_zero, mul_assoc] using h'
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n ↦ hbound n hε)
  have hX : ‖X‖ = 0 := by
    by_contra hne
    have hx : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hd : 0 ≤ v t-v s := clock_increment_nonneg hM h4 hQV hs ht hst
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
