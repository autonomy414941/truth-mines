module

public import TruthMines.Results.PhaseOverlap.Collision
public import TruthMines.Results.PhaseOverlap.Density

/-!
# Sharp L² control of the overlap of two projected measures

Two measurable families of scalar maps may have unrelated domains.
Only a cross-pair estimate is assumed. The kernel may be infinite even
on a set of positive product measure where the labels pay in full.
-/

@[expose] public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

private lemma density_sq_le (α β σ : Measure ℝ)
    [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure σ] (s : ℕ → ℝ) :
    (∫⁻ t, density α β σ s t ^ 2) ≤ lowerEnergy α β σ s := by
  have hm : Monotone (fun u : ℝ≥0∞ => u ^ 2) := fun _ _ h => pow_le_pow_left₀ zero_le h 2
  refine le_trans (b := ∫⁻ t, liminf (fun n => window α β σ (s n) t ^ 2) atTop)
    (lintegral_mono fun t => ?_) ?_
  · exact (hm.map_liminf_of_continuousAt (F := atTop) (fun n => window α β σ (s n) t)
      (ENNReal.continuous_pow 2).continuousAt).le
  exact lintegral_liminf_le (fun n => (measurable_window α β σ (s n)).pow_const (2 : ℕ))

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {γ : Measure Ω} [SFinite γ] {K : X × Y → ℝ≥0∞}
variable {P : Ω × X → ℝ} {Q : Ω × Y → ℝ}

/-- The shared projected mass is dominated by the sum of the charges and a
jointly measurable density with squared L² norm at most the shortfall energy. -/
theorem overlap (l : Label X) (r : Label Y) (hP : Measurable P) (hQ : Measurable Q)
    (ht : ∀ᵐ p ∂μ.prod ν, Transverse γ (gap P Q p) (K p))
    (hf : energy μ ν l r K < ∞) :
    ∃ H : Ω × ℝ → ℝ≥0∞, Measurable H ∧
      (∫⁻ g, ∫⁻ t, H (g, t) ^ 2 ∂volume ∂γ) ≤ energy μ ν l r K ∧
      ∀ᵐ g ∂γ, μ.map (slice P g) ⊓ ν.map (slice Q g) ≤
        charge μ ν l r (slice P g) (slice Q g) +
          volume.withDensity (fun t => H (g, t)) := by
  let s (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hr : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hs⟩
  let α (g : Ω) := μ.map (slice P g)
  let β (g : Ω) := ν.map (slice Q g)
  let σ (g : Ω) := charge μ ν l r (slice P g) (slice Q g)
  let F (n : ℕ) (g : Ω) := ∫⁻ t, window (α g) (β g) (σ g) (s n) t ^ 2
  let J (g : Ω) := lowerEnergy (α g) (β g) (σ g) s
  have hm (n : ℕ) : Measurable (F n) :=
    ((joint_window μ ν l r hP hQ (s n)).pow_const (2 : ℕ)).lintegral_prod_right'
  have hj : (∫⁻ g, J g ∂γ) ≤ energy μ ν l r K := by
    refine (lintegral_liminf_le (μ := γ) (u := atTop) hm).trans ?_
    have h : ∀ n : ℕ, (∫⁻ g, F n g ∂γ) ≤ energy μ ν l r K :=
      fun n => window_bound μ ν l r hP hQ ht (hs n)
    exact liminf_le_of_le (h := fun _ hl => (hl.and (Eventually.of_forall h)).exists.elim
      fun _ hh => hh.1.trans hh.2)
  refine ⟨fun z => density (α z.1) (β z.1) (σ z.1) s z.2,
    Measurable.liminf (fun n => joint_window μ ν l r hP hQ (s n)),
    (lintegral_mono fun g => density_sq_le (α g) (β g) (σ g) s).trans hj, ?_⟩
  filter_upwards [ae_lt_top (show Measurable J from Measurable.liminf hm)
    (hj.trans_lt hf).ne] with g hg
  let : IsFiniteMeasure (μ.map (slice P g) ⊓ ν.map (slice Q g)) :=
    ⟨lt_of_le_of_lt ((inf_le_left : μ.map (slice P g) ⊓ ν.map (slice Q g) ≤
      μ.map (slice P g)) _) (measure_lt_top _ _)⟩
  exact domination inf_le_left inf_le_right hr hg

end TruthMines.PhaseOverlap
