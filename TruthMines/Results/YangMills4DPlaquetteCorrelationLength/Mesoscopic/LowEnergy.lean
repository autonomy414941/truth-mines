module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.ContinuumBand
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.SpectralWindow

/-!
# Sharp spectral counting at vanishing lattice energies

The energy cutoffs are evaluated on the original Wilson spectral measure,
including any mass at transfer value one. Continuous ramps squeeze the
unweighted distribution function from both sides.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open Set

variable {N : ℕ} {β : ℕ → ℝ} {r : ℕ → ℕ}
    {μ : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}

theorem low_eq {r : ℕ} (hr : 0 < r) (A : ℝ) :
    low r A = {t : unitInterval | Real.exp (-A / (r : ℝ)) ≤ t.val} := by
  have he : Real.exp (-A) = Real.exp (-A / (r : ℝ)) ^ r := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
  ext t
  change Real.exp (-A) ≤ t.val ^ r ↔ _
  rw [he, pow_le_pow_iff_left₀ (Real.exp_pos _).le t.property.1 hr.ne']
  rfl

private theorem count_limit {ν : ℕ → Measure unitInterval} [∀ k, IsFiniteMeasure (ν k)]
    (hc : Tendsto (fun k => rescaled (r k) (ν k)) atTop (𝓝 (profile N)))
    {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun k => lowMass (r k) (ν k) A) atTop (𝓝 (count N A)) := by
  have hp (a b : ℝ) :
      Tendsto (fun k => ∫ t, probe a b t ∂(rescaled (r k) (ν k) : Measure unitInterval))
        atTop (𝓝 (∫ t, probe a b t ∂(profile N : Measure unitInterval))) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hc
      (BoundedContinuousFunction.mkOfCompact ⟨_, continuous_probe a b⟩)
  have ht : Continuous (count N) := by unfold count; fun_prop
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro y hy
    rcases hA.eq_or_lt with h0 | h0
    · subst A
      simp only [count, zero_pow (by decide : 8 ≠ 0), zero_div, mul_zero] at hy
      exact Eventually.of_forall fun k => hy.trans_le
        (mul_nonneg (by positivity) measureReal_nonneg)
    have he : ∀ᶠ a in 𝓝[<] A, a < A ∧ 0 < a ∧ y < count N a := by
      have ht' : Tendsto (count N) (𝓝[<] A) (𝓝 (count N A)) :=
        (ht.tendsto A).mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h0),
        ht'.eventually (lt_mem_nhds hy)] with a ha ha' hay
      exact ⟨ha, ha', hay⟩
    obtain ⟨a, ha, hpos, hy'⟩ := he.exists
    have hlt := hy'.trans_le (profile_test N hpos.le ha).1
    filter_upwards [(hp a A).eventually (lt_mem_nhds hlt)] with k hk
    exact hk.trans_le (low_test (r k) (ν k) ha).2
  · intro y hy
    have he : ∀ᶠ b in 𝓝[>] A, A < b ∧ count N b < y := by
      have ht' : Tendsto (count N) (𝓝[>] A) (𝓝 (count N A)) :=
        (ht.tendsto A).mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, ht'.eventually (gt_mem_nhds hy)] with b hb hby
      exact ⟨hb, hby⟩
    obtain ⟨b, hb, hy'⟩ := he.exists
    have hlt := (profile_test N hA hb).2.trans_lt hy'
    filter_upwards [(hp A b).eventually (gt_mem_nhds hlt)] with k hk
    exact (low_test (r k) (ν k) hb).1.trans_lt hk

/-- Low-energy Wilson spectral mass with exact coefficient. For A = 0 this
gives the small-o bound on the full stationary atom of the centered vector. -/
theorem low_energy_limit (hN : 2 ≤ N) (h : Scale β r)
    (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k)) (hβ : ∀ k, 0 ≤ β k)
    {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun k => (r k : ℝ) ^ 8 * (plaquetteMeasure (hμ k) (hβ k)).real
      {t : unitInterval | Real.exp (-A / (r k : ℝ)) ≤ t.val})
      atTop (𝓝 (amplitude N * (A ^ 8 / 40320))) := by
  have ht := count_limit (r := r) (ν := fun k => plaquetteMeasure (hμ k) (hβ k))
    (transfer_limit hN h hμ hβ) hA
  refine ht.congr' ?_
  filter_upwards [h.growing.eventually (eventually_gt_atTop 0)] with k hk
  rw [lowMass, low_eq hk]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
