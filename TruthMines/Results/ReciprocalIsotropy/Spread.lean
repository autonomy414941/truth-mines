module

public import TruthMines.Results.ReciprocalIsotropy.Tail

/-!
# A quantitative two-sided theorem at logarithmic critical points

On every positive height band, the second moment is bounded above
by the product of the positive and negative extrema. Taking nested
compact sets of pairs as the lower threshold tends to one retains the
full limiting bound at a pair of logarithmic critical points.
-/

@[expose] public section

open MeasureTheory Set Real Finset Filter
open scoped Topology

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

private lemma compact_spread {μ : Measure E} [IsFiniteMeasure μ]
    {S : Set E} {f : E → ℝ} {b : ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hi : Integrable f μ) (hi' : Integrable (fun x => f x ^ 2) μ)
    (hμ : 0 < μ.real Set.univ) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hz : (∫ x, f x ∂μ) = 0)
    (hb : b * μ.real Set.univ ≤ ∫ x, f x ^ 2 ∂μ) :
    ∃ x ∈ S, ∃ y ∈ S, 0 ≤ f x ∧ f y ≤ 0 ∧ b ≤ f x * -f y := by
  have : NeZero μ := ⟨by intro h; simp [h] at hμ⟩
  obtain ⟨x, hx, hx'⟩ := hS.exists_isMaxOn hs.exists hf
  obtain ⟨y, hy, hy'⟩ := hS.exists_isMinOn hs.exists hf
  have hm := integral_mono_ae hi (integrable_const (f x)) (hs.mono fun _ h => hx' h)
  have hn := integral_mono_ae (integrable_const (f y)) hi (hs.mono fun _ h => hy' h)
  rw [hz, integral_const, smul_eq_mul] at hm hn
  refine ⟨x, hx, y, hy, nonneg_of_mul_nonneg_right hm hμ,
    nonpos_of_mul_nonpos_right hn hμ, ?_⟩
  have he : (∫ z, f z ^ 2 ∂μ) ≤ ∫ z, (f x + f y) * f z + f x * -f y ∂μ := by
    refine integral_mono_ae hi' ((hi.const_mul _).add (integrable_const _)) ?_
    filter_upwards [hs] with z h
    linarith only [mul_nonneg (sub_nonneg.mpr (hx' h)) (sub_nonneg.mpr (hy' h))]
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, hz,
    mul_zero, zero_add, integral_const, smul_eq_mul, mul_comm] at he
  exact le_of_mul_le_mul_right (hb.trans he) hμ

namespace Arrangement

variable {ι : Type*} [Fintype ι] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty ι]
    (A : Arrangement ι E) (Q : ι → ι → ℝ)

private def pairs (a : ℝ) : Set (E × E) :=
  {z | ((z ∈ A.band a ×ˢ A.band a ∧ 0 ≤ A.interaction Q z.1) ∧
    A.interaction Q z.2 ≤ 0) ∧
    2 * (1 + a) * A.defect Q ≤ A.interaction Q z.1 * -A.interaction Q z.2}

omit [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
private lemma compact_pairs {a : ℝ} (ha : 0 < a) : IsCompact (A.pairs Q a) := by
  let S := A.band a ×ˢ A.band a
  have hc : IsCompact S := (A.compact_band ha).prod (A.compact_band ha)
  have hf : ContinuousOn (fun z : E × E => A.interaction Q z.1) S :=
    (A.continuousOn_interaction Q).comp continuous_fst.continuousOn fun _ hz => hz.1.2.1
  have hg : ContinuousOn (fun z : E × E => A.interaction Q z.2) S :=
    (A.continuousOn_interaction Q).comp continuous_snd.continuousOn fun _ hz => hz.2.2.1
  have h₁ := hc.isClosed.isClosed_le (continuousOn_const (c := (0 : ℝ))) hf
  have h₂ := h₁.isClosed_le (hg.mono (fun _ hz => hz.1)) (continuousOn_const (c := (0 : ℝ)))
  exact hc.of_isClosed_subset (h₂.isClosed_le continuousOn_const
    ((hf.mul hg.neg).mono (fun _ hz => hz.1.1))) (fun _ hz => hz.1.1.1)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
private lemma pairs_anti : Antitone (A.pairs Q) := by
  intro a b hab z hz
  obtain ⟨⟨⟨⟨hx, hy⟩, h₁⟩, h₂⟩, h₃⟩ := hz
  refine ⟨⟨⟨⟨⟨hx.1, hx.2.1, hab.trans hx.2.2⟩, ⟨hy.1, hy.2.1, hab.trans hy.2.2⟩⟩,
    h₁⟩, h₂⟩, le_trans ?_ h₃⟩
  have := A.defect_nonneg Q
  gcongr

variable {Q}

private lemma pairs_nonempty (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) : (A.pairs Q a).Nonempty := by
  let μ := (surface E).restrict {x | a < A.height x}
  have hμ : 0 < μ.real Set.univ := by
    rw [show μ = _ from rfl, measureReal_restrict_apply_univ]
    exact A.upper_height_mass ha'
  have hb : ∀ᵐ x ∂μ, x ∈ A.band a := by
    have hl : ∀ᵐ x ∂μ, a < A.height x :=
      ae_restrict_mem (measurableSet_lt measurable_const A.measurable_height)
    filter_upwards [hl, ae_restrict_of_ae A.ae_surface_regular,
      ae_restrict_of_ae ae_surface_norm] with x hx hr hn
    exact ⟨hn, hr, hx.le⟩
  have hi : Integrable (A.interaction Q) μ := by
    obtain ⟨K, hK⟩ := A.interaction_bound Q
    refine Integrable.of_bound (A.measurable_interaction Q).aestronglyMeasurable K ?_
    exact hb.mono fun _ h => hK _ h.2.1
  have hc := (A.continuousOn_interaction Q).mono (show A.band a ⊆ {x | A.Regular x}
    from fun _ h => h.2.1)
  have ht := A.tail_variance hs hd ha ha'
  rw [← measureReal_restrict_apply_univ] at ht
  obtain ⟨x, hx, y, hy, hx', hy', he⟩ := compact_spread (A.compact_band ha) hc hi
    (A.integrable_interaction_sq Q A.ae_surface_regular).restrict hμ hb (A.tail_centered hd a) ht
  exact ⟨(x, y), ⟨⟨⟨hx, hy⟩, hx'⟩, hy'⟩, he⟩

/-- Two critical directions straddle the mean. The product of their
deviations is at least four times the exact planar energy defect. -/
theorem critical_spread (hs : ∀ i j, Q i j = Q j i) (hd : ∀ i, Q i i = 0) :
    ∃ x y : E, A.Critical x ∧ A.Critical y ∧
      0 ≤ A.interaction Q x ∧ A.interaction Q y ≤ 0 ∧
      4 * A.defect Q ≤ A.interaction Q x * -A.interaction Q y := by
  let T := Ioo (0 : ℝ) 1
  let S (a : T) := A.pairs Q a
  let b : T := ⟨1/2, by norm_num [T]⟩
  have : Nonempty T := ⟨b⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro i j
    rcases le_total (i : ℝ) j with h | h
    · exact ⟨j, A.pairs_anti Q h, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, A.pairs_anti Q h⟩
  have hc (i : T) : IsCompact (S i) := A.compact_pairs Q i.2.1
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir
    (fun i => A.pairs_nonempty hs hd i.2.1 i.2.2) hc (fun i => (hc i).isClosed)
  have hall (a : ℝ) (ha : a ∈ T) : z ∈ A.pairs Q a := mem_iInter.mp hz ⟨a, ha⟩
  obtain ⟨⟨⟨⟨hx, hy⟩, h₁⟩, h₂⟩, -⟩ := hall b b.2
  have hev : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ T :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  have ht : Tendsto (fun a : ℝ => a) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  refine ⟨z.1, z.2, A.critical_of_top ⟨hx.1, hx.2.1, le_of_tendsto ht ?_⟩,
    A.critical_of_top ⟨hy.1, hy.2.1, le_of_tendsto ht ?_⟩, h₁, h₂, ?_⟩
  · exact hev.mono fun _ h => (hall _ h).1.1.1.1.2.2
  · exact hev.mono fun _ h => (hall _ h).1.1.1.2.2.2
  · have hl : Tendsto (fun a : ℝ => 2 * (1 + a) * A.defect Q) (𝓝[<] 1)
        (𝓝 (2 * (1 + 1) * A.defect Q)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add ht)).mul tendsto_const_nhds
    have h := le_of_tendsto hl (hev.mono fun _ h => (hall _ h).2)
    norm_num only [show (2 : ℝ) * (1 + 1) = 4 by norm_num] at h
    exact h

end Arrangement
end TruthMines.ReciprocalIsotropy
