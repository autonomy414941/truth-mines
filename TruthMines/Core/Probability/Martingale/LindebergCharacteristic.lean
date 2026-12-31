module

public import TruthMines.Core.Probability.Martingale.FiniteLindeberg
public import TruthMines.Core.Probability.Martingale.Clock
public import TruthMines.Core.Probability.Martingale.ConditionalLaw
import all TruthMines.Core.Probability.Martingale.FiniteLindeberg
import all TruthMines.Core.Probability.Martingale.Increments
import all TruthMines.Core.Probability.Martingale.PartitionLimit
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional Gaussian characteristic law from Lindeberg's condition

The bounded imaginary-axis remainder is controlled by the second
moment on large increments and by the cubic estimate on small ones.
The classical compensated-square characterization therefore requires
only the integrability built into the martingale hypotheses.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology
noncomputable section

namespace TruthMines.Core.Probability.Martingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {M : ℝ → Ω → ℝ} {v : ℝ → ℝ}

private theorem characteristic_step_lindeberg {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : Ω → ℝ} {G : Ω → ℂ} (hD : Integrable D μ) (hDm : @Measurable Ω ℝ mΩ _ D)
    (hD2 : Integrable (fun ω ↦ D ω ^ 2) μ)
    (hG : StronglyMeasurable[m] G) (hGb : ∀ ω, ‖G ω‖ ≤ 1)
    (hMean : μ[D | m] =ᵐ[μ] (0 : Ω → ℝ))
    {d : ℝ} (hd : 0 ≤ d) (hVar : μ[(fun ω ↦ D ω ^ 2) | m] =ᵐ[μ] (fun _ ↦ d))
    {A : Set Ω} (hA : MeasurableSet[m] A) (u δ : ℝ) (hδ : 0 < δ) :
    ‖(∫ ω in A, G ω * BoundedContinuousFunction.innerProbChar u (D ω) ∂μ) -
      Real.exp (-(u^2*d/2)) • (∫ ω in A, G ω ∂μ)‖ ≤
      (Real.exp 1+4)*|u|^3*δ*d +
      (Real.exp 1+4)*|u|^2*(∫ ω in {ω | δ < |D ω|}, (D ω)^2 ∂μ) +
      (Real.exp 1+2)*(u^2*d/2)^2 := by
  let _ : MeasurableSpace Ω := mΩ
  let c1 := (Real.exp 1+4)*|u|^3
  let c2 := (Real.exp 1+4)*|u|^2
  let V := {ω | δ < |D ω|}
  let R := fun ω ↦ c1*δ*(D ω)^2+c2*V.indicator (fun ω ↦ (D ω)^2) ω
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
  have hV : MeasurableSet V := measurableSet_lt measurable_const (continuous_abs.measurable.comp hDm)
  have hi : Integrable R μ := (hD2.const_mul (c1*δ)).add ((hD2.indicator hV).const_mul c2)
  have hR (ω : Ω) : ‖BoundedContinuousFunction.innerProbChar u (D ω) -
      (1 + (u * D ω : ℝ) * Complex.I - ((u*D ω)^2/2 : ℝ))‖ ≤ R ω := by
    by_cases h : ω ∈ V
    · have hh := (characteristicPhase_taylor_quadratic u (D ω)).trans_eq
        (show (Real.exp 1+4)*|u*D ω|^2=c2*(D ω)^2 by
          dsimp only [c2]; rw [abs_mul,mul_pow,sq_abs (D ω)]; ring)
      unfold R
      rw [indicator_of_mem h]
      exact hh.trans (le_add_of_nonneg_left (by positivity))
    · have hh := (characteristicPhase_taylor u (D ω)).trans_eq
        (show (Real.exp 1+4)*|u*D ω|^3=c1*|D ω|^3 by
          dsimp only [c1]; rw [abs_mul,mul_pow]; ring)
      have hle : |D ω| ≤ δ := le_of_not_gt h
      have hp : |D ω|^3 ≤ δ*(D ω)^2 := by
        rw [← sq_abs (D ω)]
        nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg |D ω|)]
      unfold R
      rw [indicator_of_notMem h, mul_zero, add_zero]
      exact hh.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp hc1)
  have h := characteristic_step_of_remainder_bound hm hD hD2 hi hG hGb hMean hd hVar hA u hR
  have hmean : (∫ ω, D ω^2 ∂μ) = d := by
    rw [← integral_condExp hm, integral_congr_ae hVar]
    simp
  change _ ≤ (∫ ω, c1*δ*(D ω)^2+c2*V.indicator (fun ω ↦ (D ω)^2) ω ∂μ)+_ at h
  rw [integral_add (hD2.const_mul _) ((hD2.indicator hV).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hV, hmean] at h
  exact h

/-- The actual conditional Gaussian characteristic identity under
standard continuous martingale and compensated-square hypotheses. -/
theorem conditional_gaussian_characteristic_of_compensated (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {a b : ℝ} (hclock : ContinuousOn v (Icc a b))
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun r ↦ M r ω) (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) (u : ℝ) :
    (∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s t ω) ∂μ) =
      Real.exp (-(u^2*(v t-v s)/2)) • ((μ.real A : ℝ) : ℂ) := by
  let X : ℂ := (∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s t ω) ∂μ) -
      Real.exp (-(u^2*(v t-v s)/2)) • ((μ.real A : ℝ) : ℂ)
  let c1 := (Real.exp 1+4)*|u|^3
  let c2 := (Real.exp 1+4)*|u|^2
  let c3 := Real.exp 1+2
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have h2 := memLp_two_of_compensated hM hComp
  have hmono : MonotoneOn v (Icc a b) :=
    fun _ _ _ _ hxy ↦ sub_nonneg.mp (increment_clock_nonneg hM hComp hxy)
  let P2 (n : ℕ) := ∑ i ∈ Finset.range (n+1),
    (u^2*(v (uniformGrid s t n (i+1))-v (uniformGrid s t n i))/2)^2
  have hP2 : Tendsto P2 atTop (𝓝 0) := by
    have hh := (clock_square_sum_tendsto hclock hmono hs ht hst).const_mul ((u^2/2)^2)
    simp only [mul_zero] at hh
    apply hh.congr
    intro n
    dsimp only [P2]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hbound (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
      ‖X‖ ≤ c1*δ*(v t-v s) + c2*gridLindeberg M μ s t δ n + c3*P2 n := by
    let g := uniformGrid s t n
    let L (k : ℕ) := ∫ ω in A, BoundedContinuousFunction.innerProbChar u (increment M s (g k) ω) ∂μ
    let p (k : ℕ) := u^2*(v (g (k+1))-v (g k))/2
    let e (k : ℕ) := c1*δ*(v (g (k+1))-v (g k)) +
      c2*(∫ ω in {ω | δ < |increment M (g k) (g (k+1)) ω|},
        (increment M (g k) (g (k+1)) ω)^2 ∂μ)+c3*p k^2
    have hpk (k : ℕ) (_ : k < n+1) : 0 ≤ p k := by
      have h := increment_clock_nonneg hM hComp (uniformGrid_monotone hst n (Nat.le_succ k))
      exact div_nonneg (mul_nonneg (sq_nonneg _) h) (by norm_num)
    have hstep (k : ℕ) (_ : k < n+1) : ‖L (k+1) - Real.exp (-p k) • L k‖ ≤ e k := by
      have hgs : s ≤ g k := by
        calc s = g 0 := (uniformGrid_zero s t n).symm
             _ ≤ _ := uniformGrid_monotone hst n (Nat.zero_le k)
      have hgk := uniformGrid_monotone hst n (Nat.le_succ k)
      let D := increment M (g k) (g (k+1))
      let G (ω : Ω) := BoundedContinuousFunction.innerProbChar u (increment M s (g k) ω)
      have hG : StronglyMeasurable[F (g k)] G := by
        apply (BoundedContinuousFunction.innerProbChar u).continuous.comp_stronglyMeasurable
        exact (hM.stronglyMeasurable (g k)).sub ((hM.stronglyMeasurable s).mono (F.mono hgs))
      have hD : Integrable D μ := (increment_memLp h2 _ _).integrable (by norm_num)
      have hDm : @Measurable Ω ℝ mΩ _ D :=
        ((hM.stronglyMeasurable _).mono (F.le _)).measurable.sub
          ((hM.stronglyMeasurable _).mono (F.le _)).measurable
      have hD2 : Integrable (fun ω ↦ D ω^2) μ := real_sq_integrable (increment_memLp h2 _ _)
      have hMean := increment_condExp_zero hM hgk
      have hVar := increment_sq_condExp_of_compensated hM h2 hComp hgk
      have hd := increment_clock_nonneg hM hComp hgk
      have h := characteristic_step_lindeberg (F.le (g k)) hD hDm hD2 hG
        (fun ω ↦ (norm_characteristicPhase u _).le) hMean hd hVar (F.mono hgs A hA) u δ hδ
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
    simpa only [e, Finset.sum_add_distrib, ← Finset.mul_sum, g, sum_clock_diff, uniformGrid_end,
      gridLindeberg, P2, p] using htelescope
  have hεbound (δ : ℝ) (hδ : 0 < δ) : ‖X‖ ≤ c1*δ*(v t-v s) := by
    have hh := gridLindeberg_tendsto_zero hM hComp hs ht hst hδ hcont
    have hlim : Tendsto (fun n : ℕ ↦ c1*δ*(v t-v s) + c2*gridLindeberg M μ s t δ n + c3*P2 n)
        atTop (𝓝 (c1*δ*(v t-v s))) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := c1*δ*(v t-v s))).add (hh.const_mul c2)).add (hP2.const_mul c3)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n ↦ hbound n hδ)
  have hX : ‖X‖ = 0 := by
    by_contra hne
    have hx : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hd : 0 ≤ v t-v s := increment_clock_nonneg hM hComp hst
    let δ := ‖X‖/(2*(c1*(v t-v s)+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have he := hεbound δ hδ
    have hden : 0 < 2*(c1*(v t-v s)+1) := by positivity
    have hh : ‖X‖ ≤ c1*(v t-v s)*‖X‖/(2*(c1*(v t-v s)+1)) := by
      convert he using 1
      dsimp only [δ]
      ring
    have h := (le_div_iff₀ hden).mp hh
    nlinarith [mul_nonneg hc1 hd, mul_nonneg (mul_nonneg hc1 hd) hx.le]
  exact sub_eq_zero.mp (norm_eq_zero.mp hX)

/-- Lévy's deterministic-clock characterization for true continuous
martingales. Square integrability of each coordinate follows from the
native compensated-square martingale premise. No higher moments,
maximal envelope, or assumed quadratic-variation limit is needed. -/
theorem levy_of_compensated_square (hM : Martingale M F μ)
    (hComp : Martingale (fun t ω ↦ (M t ω)^2-v t) F μ)
    {a b : ℝ} (hclock : ContinuousOn v (Icc a b))
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun r ↦ M r ω) (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∀ A, MeasurableSet[F s] A →
      Measure.map (increment M s t) (μ.restrict A) =
        μ A • gaussianReal 0 ((v t-v s).toNNReal)) ∧
    Indep (F s) (MeasurableSpace.comap (increment M s t) (borel ℝ)) μ := by
  have hd := increment_clock_nonneg hM hComp hst
  have hLaw (A : Set Ω) (hA : MeasurableSet[F s] A) :
      Measure.map (increment M s t) (μ.restrict A) =
        μ A • gaussianReal 0 ((v t-v s).toNNReal) :=
    conditional_gaussian_law_of_characteristic hM hd
      (conditional_gaussian_characteristic_of_compensated hM hComp hclock hcont hs ht hst hA)
  exact ⟨hLaw, gaussian_increment_indep_of_restricted_law hM hLaw⟩

end TruthMines.Core.Probability.Martingale
