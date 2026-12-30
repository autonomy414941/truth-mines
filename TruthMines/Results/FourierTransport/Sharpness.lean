module

public import TruthMines.Results.FourierTransport.Obstruction

/-!
# Sharpness on the unit ball, even with pointwise Fourier data
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold


namespace Sharp

variable {d : ℕ} {h p D : ℝ} {U : Pair d}
  {η : Measure (Space d × Space d)}

lemma Placed.ae (hu : Placed U h) (hl : η.fst = U.l.μ) (hr : η.snd = U.r.μ) :
    ∀ᵐ z ∂η, h ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ 2 := by
  have ha : ∀ᵐ x ∂η.fst, x ∈ U.l.region := hl.symm ▸ U.l.full
  have hb : ∀ᵐ y ∂η.snd, y ∈ U.r.region := hr.symm ▸ U.r.full
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha,
    ae_of_ae_map measurable_snd.aemeasurable hb] with z hx hy
  exact ⟨hu.apart _ hx _ hy, (dist_le_norm_add_norm ..).trans
    ((add_le_add (hu.left _ hx) (hu.right _ hy)).trans_eq (by norm_num))⟩

lemma Placed.cost [IsProbabilityMeasure η] {t : ℝ} (hu : Placed U h) (hh : 0 ≤ h)
    (hl : η.fst = U.l.μ) (hr : η.snd = U.r.μ) (ht : 0 < t) :
    Integrable (fun z => dist z.1 z.2 ^ t) η ∧ h^t ≤ ∫ z, dist z.1 z.2 ^ t ∂η := by
  have hi : Integrable (fun z => dist z.1 z.2 ^ t) η := by
    refine Integrable.of_bound ((Real.continuous_rpow_const ht.le).comp
      (continuous_fst.dist continuous_snd)).aestronglyMeasurable ((2:ℝ)^t) ?_
    filter_upwards [hu.ae hl hr] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
    exact Real.rpow_le_rpow dist_nonneg hz.2 ht.le
  refine ⟨hi,le_trans (le_of_eq ?_) (integral_mono_ae (integrable_const (h^t)) hi ?_)⟩
  · simp
  filter_upwards [hu.ae hl hr] with z hz using Real.rpow_le_rpow hh hz.1 ht.le

lemma Placed.inside (hu : Placed U h) :
    SlicingSharpness.Inside U.l.μ 1 ∧ SlicingSharpness.Inside U.r.μ 1 :=
  ⟨U.l.full.mono hu.left,U.r.full.mono hu.right⟩

end Sharp

open Sharp

variable {p : ℝ}

/-- For every sufficiently small discrepancy budget, one compact pair forces
all positive transport moments and even the essential minimum separation. -/
theorem sharp_examples (d : ℕ) [NeZero d] (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 < D → D ≤ 1 →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1) ∧ (∀ᵐ x ∂ν, ‖x‖ ≤ 1) ∧ Uniform μ ν p D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        (∀ᵐ z ∂η, c * D^((loss d+p)⁻¹) ≤ dist z.1 z.2) ∧
        ∀ t : ℝ, 0 < t → Integrable (fun z => dist z.1 z.2 ^ t) η ∧
          c^t * D^(t/(loss d+p)) ≤ ∫ z, dist z.1 z.2 ^ t ∂η := by
  have hc := separation_pos d p
  refine ⟨_,hc,fun D hD hu => ?_⟩
  obtain ⟨U,hU,h⟩ := obstruction d hp hD hu
  refine ⟨_,_,U.l.prob,U.r.prob,hU.inside.1,hU.inside.2,h,fun η hη hl hr => ?_⟩
  refine ⟨(hU.ae hl hr).mono fun _ h' => h'.1,fun t ht => ?_⟩
  have he := hU.cost (by positivity) hl hr ht
  rwa [Real.mul_rpow hc.le (by positivity),← Real.rpow_mul hD.le,
    inv_mul_eq_div] at he

/-- Sharp lower bound for the squared cost under common barycentre and
unit support, uniformly over all probability couplings. -/
theorem quadratic_lower (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 0 < D → D ≤ 1 →
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1) ∧ (∀ᵐ x ∂ν, ‖x‖ ≤ 1) ∧
      (∫ x, x ∂μ) = (∫ x, x ∂ν) ∧ fourierDistance μ ν 2 ≤ D ∧
      ∀ η : Measure (Space d × Space d), IsProbabilityMeasure η → η.fst = μ → η.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ (2:ℕ)) η ∧
        c * D^(4/(4+d:ℝ)) ≤ ∫ z, dist z.1 z.2 ^ (2:ℕ) ∂η := by
  obtain ⟨c,hc,h⟩ := sharp_examples d (by norm_num : (0:ℝ) < 2)
  refine ⟨c^2,by positivity,fun D hD hu => ?_⟩
  obtain ⟨μ,ν,hμ,hν,hi,hj,he,ha⟩ := h D hD hu
  have h₁ : Second μ := SlicingSharpness.Inside.int hi (by fun_prop)
  have h₂ : Second ν := SlicingSharpness.Inside.int hj (by fun_prop)
  refine ⟨μ,ν,hμ,hν,hi,hj,he.same_mean h₁ h₂,he.le,fun η hη hl hr => ?_⟩
  have ht : 2 / (loss d + 2) = 4/(4+d:ℝ) := by unfold loss; field_simp; ring
  simpa only [Real.rpow_two,ht] using (ha η hη hl hr).2 2 (by norm_num)

end TruthMines.FourierTransport
