module

public import TruthMines.Results.SlicingSharpness.Anchor
public import TruthMines.Results.SlicingSharpness.Logarithm

/-!
# Logarithmic obstruction at the critical moment under weak tails
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m : ℕ} [NeZero d] {V : Submodule ℝ (Space d)} {q : ℝ}

/-- The tail budget and lower constant work for every sufficiently small prescribed
sliced distance. Each input pair has bounded support. The radii may grow as S shrinks. -/
theorem critical_loss (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m) (hq : 1 < q) :
    ∃ M c δ : ℝ, 0 < M ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ S ∈ Ioo (0:ℝ) δ,
      ∃ (μ ν : Measure (Space d)) (R : ℝ),
        IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ R ∧ Inside ν R ∧ Tails μ q M ∧ Tails ν q M ∧
        average μ ν V = S ∧
        ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
          Integrable (fun z => dist z.1 z.2 ^ critical m q) γ ∧
          c * S ^ mix m q * log (1/S) ^ (1 - mix m q) ≤
            ∫ z, dist z.1 z.2 ^ critical m q ∂γ := by
  let B := bandCost V m * share q
  let a := mix m q
  let K := upper B q ^ a * logSlope m q B ^ (1-a)
  have hB : 0 < B := mul_pos (bandCost_pos ..) (share_pos_of_pos (zero_lt_one.trans hq))
  have ha := mix_pos m hq
  have hu := mix_lt hm hq
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (upper_pos q hB) _)
    (Real.rpow_pos_of_pos (logSlope_pos ..) _)
  let δ := min 1 (min (limitSize m q) (B * level m q 1))
  have hδ : 0 < δ := lt_min one_pos (lt_min (limitSize_pos m hq) (mul_pos hB (level_pos ..)))
  refine ⟨extent (2*m)^q,costRate m q / K,δ,Real.rpow_pos_of_pos (extent_pos _) _,
    div_pos (costRate_pos m hq) hK,hδ,min_le_left ..,?_⟩
  rintro S ⟨hS,hδS⟩
  obtain ⟨ht,hv'⟩ := lt_min_iff.mp hδS
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hv'
  obtain ⟨N,hN,hs,hs'⟩ := bracket m hq hB hS h₂
  have hμ := pile_prob d m hq N true
  have hν := pile_prob d m hq N false
  have h₃ := pile_tails d m hq N true
  have h₄ := pile_tails d m hq N false
  obtain ⟨t,ht',he⟩ := diracMixture_prescribe_average V (h₃.first hq) (h₄.first hq)
    ((pile_average V hm hv hq N).trans hs) (h₁.le.trans (anchor hm hd hv hq hN))
  have hx : Inside (diracMixture (pile d m q N false) t) (extent (2*m)*radius N) :=
    diracMixture_ae_norm_le (pile_inside d m hq N false) (mul_pos (extent_pos _) (radius_pos' _)).le
  refine ⟨pile d m q N true,diracMixture (pile d m q N false) t,extent (2*m)*radius N,
    hμ,diracMixture_prob ht',pile_inside d m hq N true,hx,h₃,diracMixture_tails h₄ ht',he,?_⟩
  intro γ hγ hl hr
  obtain ⟨hi,hc⟩ := plan_cost hm hq hl hr
  have hb := loss_bound m q hB ha hu hN hS ht.le hs hs'
  refine ⟨hi,le_trans ?_ hc⟩
  rw [mul_assoc (costRate m q / K)]
  refine (mul_le_mul_of_nonneg_left hb (div_pos (costRate_pos m hq) hK).le).trans_eq ?_
  change costRate m q / K * (K * (N:ℝ) * level m q N ^ a) = _
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hK.ne']

end TruthMines.SlicingSharpness
