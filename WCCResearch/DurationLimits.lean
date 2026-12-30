module
public import WCCResearch.DataBaire
public import WCCResearch.LocalTests

/-!
# Generic stability of lifetimes in measure

Apply to the duration compactified into [0,1], with a finite equivalent
weight on the space of labels. The comparison holds along arbitrary
sequences of data converging to each good center.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

open MeasureTheory TopologicalSpace

variable {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} {f : X → Ω → ℝ}

/-- No separability of the parameter space is used. -/
theorem lsc_continuity {g : X → ℝ} (h : LowerSemicontinuous g) :
    ∀ᶠ x in residual X, ContinuousAt g x := by
  let U (q : ℚ) := g ⁻¹' Ioi (q : ℝ)
  have ho (q : ℚ) : IsOpen (U q) := lowerSemicontinuous_iff_isOpen_preimage.mp h _
  have he : ∀ᶠ x in residual X, ∀ q : ℚ, (x ∈ closure (U q)) = (x ∈ U q) :=
    eventually_countable_forall.mpr fun q => closure_residualEq (ho q).isLocallyClosed
  filter_upwards [he] with x hx
  refine tendsto_order.mpr ⟨fun a ha => h x a ha,?_⟩
  intro a ha
  obtain ⟨q,hq,hqa⟩ := exists_rat_btwn ha
  have hn : x ∈ (closure (U q))ᶜ := by
    rw [mem_compl_iff, hx q]
    exact not_lt_of_ge hq.le
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
  exact lt_of_le_of_lt (le_of_not_gt fun h' => hy (subset_closure h')) hqa

variable [FirstCountableTopology X]

/-- An integrable reference function suffices for the lower limit. -/
theorem clipped {x : X} (hp : ∀ y ω, 0 ≤ f y ω)
    (hi : ∀ y, Integrable (f y) μ) (hl : ∀ ω, LowerSemicontinuous (fun y => f y ω)) :
    Tendsto (fun y => ∫ ω, min (f y ω) (f x ω) ∂μ) (𝓝 x) (𝓝 (∫ ω, f x ω ∂μ)) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro s hs
  refine tendsto_integral_of_dominated_convergence (F := fun n ω => min (f (s n) ω) (f x ω))
    (f := f x) (f x) (fun n => ((hi (s n)).inf (hi x)).aestronglyMeasurable) (hi x)
    (fun n => ae_of_all _ ?_) (ae_of_all _ ?_)
  · intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp _ _) (hp _ _))]
    exact min_le_right _ _
  · intro ω
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      filter_upwards [hs.eventually (hl ω x a ha)] with i hi'
      exact lt_min hi' ha
    · intro a ha
      exact Eventually.of_forall fun n => (min_le_right _ _).trans_lt ha

theorem lsc_integral (hp : ∀ y ω, 0 ≤ f y ω)
    (hi : ∀ y, Integrable (f y) μ) (hl : ∀ ω, LowerSemicontinuous (fun y => f y ω)) :
    LowerSemicontinuous (fun y => ∫ ω, f y ω ∂μ) := by
  intro x a ha
  filter_upwards [(tendsto_order.mp (clipped (x := x) hp hi hl)).1 a ha] with y hy
  exact hy.trans_le (integral_mono ((hi y).inf (hi x)) (hi y) (inf_le_left))

theorem l1_formula {u v : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
    (∫ ω, ‖u ω - v ω‖ ∂μ) =
      ((∫ ω, u ω ∂μ) - (∫ ω, min (u ω) (v ω) ∂μ)) +
      ((∫ ω, v ω ∂μ) - (∫ ω, min (u ω) (v ω) ∂μ)) := by
  have hm : Integrable (fun ω => min (u ω) (v ω)) μ := hu.inf hv
  have hu' : Integrable (fun ω => u ω - min (u ω) (v ω)) μ := hu.sub hm
  have hv' : Integrable (fun ω => v ω - min (u ω) (v ω)) μ := hv.sub hm
  rw [← integral_sub hu hm, ← integral_sub hv hm, ← integral_add hu' hv']
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    change ‖u ω - v ω‖ = u ω - min (u ω) (v ω) + (v ω - min (u ω) (v ω))
    rw [Real.norm_eq_abs]
    rcases le_total (u ω) (v ω) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring

theorem l1_centers (hp : ∀ y ω, 0 ≤ f y ω)
    (hi : ∀ y, Integrable (f y) μ) (hl : ∀ ω, LowerSemicontinuous (fun y => f y ω)) :
    ∀ᶠ x in residual X,
        Tendsto (fun y => ∫ ω, ‖f y ω - f x ω‖ ∂μ) (𝓝 x) (𝓝 0) := by
  filter_upwards [lsc_continuity (lsc_integral hp hi hl)] with x hx
  have hc := clipped (x := x) hp hi hl
  have h0 := (hx.tendsto.sub hc).add
    ((tendsto_const_nhds (x := ∫ ω, f x ω ∂μ)).sub hc)
  simp only [sub_self, add_zero] at h0
  simp_rw [fun y => l1_formula (hi y) (hi x)]
  exact h0

theorem duration_centers (hp : ∀ y ω, 0 ≤ f y ω)
    (hi : ∀ y, Integrable (f y) μ) (hl : ∀ ω, LowerSemicontinuous (fun y => f y ω)) :
    ∀ᶠ x in residual X, ∀ s : ℕ → X, Tendsto s atTop (𝓝 x) →
        ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∀ᵐ ω ∂μ, Tendsto (fun i => f (s (ns i)) ω) atTop (𝓝 (f x ω)) := by
  filter_upwards [l1_centers hp hi hl] with x hx
  intro s hs
  have hn : Tendsto (fun n => eLpNorm (f (s n) - f x) 1 μ) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hx.comp hs)
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have ht := (hi (s n)).sub (hi x)
    exact (ofReal_integral_norm_eq_lintegral_enorm ht).trans
      (eLpNorm_one_eq_lintegral_enorm ht.aestronglyMeasurable).symm
  exact (tendstoInMeasure_of_tendsto_eLpNorm (by simp) hn).exists_seq_tendsto_ae

end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
