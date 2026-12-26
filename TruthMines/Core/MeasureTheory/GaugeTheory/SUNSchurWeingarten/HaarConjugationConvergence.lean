/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarConjugationL2
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Convex.Integral

/-! # Expected and almost sure vanishing of alternating centered traces

The square mean decays like N⁻². The ordinary Borel–Cantelli argument
needs only the Haar marginal at each rank and no independence between
different ranks.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology ENNReal Matrix.Norms.Frobenius
open Matrix Finset Equiv MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
open TraceContraction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Summable inverse-square mean bounds imply almost sure convergence to zero. -/
theorem ae_tendsto_zero_of_sq_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ→Ω→ℂ) (hf : ∀ n, Integrable (fun ω => ‖f n ω‖^2) μ) (C : ℝ) (hC : 0≤C)
    (hb : ∀ᶠ n : ℕ in atTop, (∫ ω,‖f n ω‖^2 ∂μ)≤C/((n:ℝ)+1)^2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 hb
  have he (m : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ‖f n ω‖<(1:ℝ)/(m+1) := by
    let δ : ℝ := 1/(m+1)
    have hδ : 0<δ := by dsimp [δ]; positivity
    let s (n : ℕ) : Set Ω := {ω | δ≤‖f n ω‖}
    have hs (n : ℕ) (hn : n0≤n) :
        μ (s n)≤ENNReal.ofReal ((C/δ^2)*(((n:ℝ)+1)^2)⁻¹) := by
      have heq : s n={ω | δ^2≤‖f n ω‖^2} := by
        ext ω
        exact (sq_le_sq₀ hδ.le (norm_nonneg _)).symm
      have hh := (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun ω => sq_nonneg ‖f n ω‖) (hf n) (δ^2)).trans (hn0 n hn)
      rw [← heq] at hh
      have hh' : (μ (s n)).toReal≤(C/δ^2)*(((n:ℝ)+1)^2)⁻¹ := by
        calc
          _ ≤ (C/((n:ℝ)+1)^2)/δ^2 := (le_div_iff₀ (sq_pos_of_pos hδ)).2 (by
            rw [mul_comm]
            exact hh)
          _ = _ := by ring
      -- The right side is the nonnegative real upper estimate.
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
        (by positivity)).2 hh'
    let g (n : ℕ) : ℝ := (C/δ^2)*((((n+n0+1:ℕ):ℝ))^2)⁻¹
    have hg : Summable g := by
      have hh : Summable (fun n : ℕ => (C/δ^2)*((n:ℝ)^2)⁻¹) :=
        ((Real.summable_nat_pow_inv (p:=2)).2 (by norm_num)).mul_left _
      simpa [g,Nat.add_assoc] using (summable_nat_add_iff (n0+1)).2 hh
    have hB : (∑' n, μ (s (n+n0)))≠⊤ := by
      apply ne_top_of_le_ne_top hg.tsum_ofReal_ne_top
      apply ENNReal.tsum_le_tsum
      intro n
      simpa [g,Nat.cast_add,Nat.cast_one] using hs (n+n0) (by omega)
    filter_upwards [ae_eventually_notMem hB] with ω hw
    obtain ⟨n1,hn1⟩ := eventually_atTop.1 hw
    apply eventually_atTop.2
    refine ⟨n1+n0,?_⟩
    intro n hn
    have hgood := hn1 (n-n0) (by omega)
    rw [Nat.sub_add_cancel (by omega : n0≤n)] at hgood
    exact lt_of_not_ge hgood
  filter_upwards [ae_all_iff.2 he] with ω hω
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω m] with n hn
  simpa only [dist_zero_right] using hn.trans hm

/-- The same square-mean estimate also controls the expected complex
trace (by the quadratic Jensen inequality on a probability space). -/
private theorem norm_integral_sq_le_integral_norm_sq (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω→ℂ) (hi : Integrable f μ)
    (hs : Integrable (fun ω => ‖f ω‖^2) μ) :
    ‖∫ ω,f ω ∂μ‖^2≤∫ ω,‖f ω‖^2 ∂μ := by
  have h := (convexOn_pow (𝕜:=ℝ) 2).map_integral_le (continuousOn_pow 2)
    isClosed_Ici (ae_of_all μ fun ω => show ‖f ω‖∈Set.Ici (0:ℝ) from norm_nonneg _)
    hi.norm hs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans h

private theorem expected_tendsto_zero_of_sq_bound
    (F : ℕ→ℂ) (C : ℝ) (hC : 0≤C)
    (hb : ∀ᶠ n in atTop, ‖F n‖^2≤C/((n:ℝ)+1)^2) :
    Tendsto F atTop (𝓝 0) := by
  have hI : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hT : Tendsto (fun n : ℕ => Real.sqrt (C/((n:ℝ)+1)^2)) atTop (𝓝 0) := by
    have ht := (hI.pow 2).const_mul C
    have hh := (Real.continuous_sqrt.tendsto _).comp ht
    simpa [Function.comp_def,inv_pow,← div_eq_mul_inv] using hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ hT
  exact hb.mono (fun n hn => (Real.le_sqrt (norm_nonneg _) (by positivity)).2 hn)

/-- A sequence of actual Haar marginals on one probability space. No
assumption about the dependence of different ranks is imposed. -/
def HaarMarginals (μ : Measure Ω) (U : ∀ n : ℕ, Ω→UN (n+1)) : Prop :=
  ∀ n, MeasurePreserving (U n) μ (unHaar (n+1))

/-- The exactly centered alternating even-word criterion, in expected
normalized trace and almost surely, for arbitrary bounded normalized
Frobenius second moments. This is the central estimate in the
deterministic Haar-rotation asymptotic freeness theorem. -/
theorem centered_normalizedMixedTrace_converges
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ∀ n : ℕ, Ω→UN (n+1))
    (hU : HaarMarginals μ U) (k : ℕ)
    (A B : ∀ n : ℕ, Fin k→Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (γ : Equiv.Perm (Fin k))
    (hA : ∀ n t, (A n t).trace=0) (hB : ∀ n t, (B n t).trace=0)
    (C : ℝ) (hC : 0≤C)
    (hAB : ∀ᶠ n : ℕ in atTop, (∀ t, ‖A n t‖^2≤C*(n+1:ℕ)) ∧
      (∀ t, ‖B n t‖^2≤C*(n+1:ℕ))) :
    (Tendsto (fun n : ℕ => ∫ U : UN (n+1),
      normalizedMixedTrace (A n) (B n) U.val γ ∂unHaar (n+1)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      normalizedMixedTrace (A n) (B n) (U n ω).val γ) atTop (𝓝 0)) := by
  let F (n : ℕ) (g : UN (n+1)) := normalizedMixedTrace (A n) (B n) g.val γ
  have hF (n : ℕ) : Continuous (F n) := continuous_const.mul
    ((continuous_mixedPermTrace (A n) (B n) γ).comp continuous_subtype_val)
  have hI (n : ℕ) : Integrable (F n) (unHaar (n+1)) :=
    (hF n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs (n : ℕ) : Integrable (fun U : UN (n+1) => ‖F n U‖^2) (unHaar (n+1)) :=
    ((hF n).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D := 2*((k+k).factorial:ℝ)^2*C^(k+k)
  have hD : 0≤D := by dsimp [D]; positivity
  have hL : Tendsto (fun n : ℕ => n+1) atTop atTop := (tendsto_add_atTop_iff_nat 1).2 tendsto_id
  have hb : ∀ᶠ n : ℕ in atTop, (∫ g : UN (n+1), ‖F n g‖^2 ∂unHaar (n+1))≤D/((n:ℝ)+1)^2 := by
    filter_upwards [(hL.eventually (eventually_normalizedMixedTrace_sq_bound k C hC)),hAB]
      with n hn hab
    simpa [D,F,Nat.cast_add,Nat.cast_one] using hn (A n) (B n) γ (hA n) (hB n) hab.1 hab.2
  constructor
  · apply expected_tendsto_zero_of_sq_bound _ D hD
    exact hb.mono (fun n hn => (norm_integral_sq_le_integral_norm_sq _ (F n) (hI n) (hs n)).trans hn)
  · let f (n : ℕ) (ω : Ω) := F n (U n ω)
    have hfi (n : ℕ) : Integrable (fun ω => ‖f n ω‖^2) μ :=
      (hU n).integrable_comp_of_integrable (hs n)
    have hfe (n : ℕ) : (∫ ω,‖f n ω‖^2 ∂μ)=∫ g,‖F n g‖^2 ∂unHaar (n+1) := by
      have hme : Measurable (fun g : UN (n+1) => ‖F n g‖^2) := ((hF n).norm.pow 2).measurable
      rw [← (hU n).map_eq,integral_map (hU n).measurable.aemeasurable hme.aestronglyMeasurable]
    apply ae_tendsto_zero_of_sq_bound μ f hfi D hD
    simp_rw [hfe]
    exact hb

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
