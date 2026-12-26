module
public import TruthMines.Results.WilsonAdjointEdge.Interpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The sharp ball constant on a grid, with cellwise upper and lower approximations. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


theorem cell_union_vol (s : Finset Grid) :
    volume (⋃ z ∈ s, cell z) ≤ s.card := by
  apply le_trans (measure_biUnion_finset_le _ _)
  simp [cell_vol]

theorem cell_vol_le {u : Set X} {s : Finset Grid}
    (h : ∀ x ∈ u, base x ∈ s) : volume.real u ≤ s.card := by
  have hs : u ⊆ ⋃ z ∈ s, cell z :=
    fun x hx => mem_iUnion₂.mpr ⟨base x, h x hx, rfl⟩
  simpa [Measure.real] using ENNReal.toReal_mono (ENNReal.natCast_ne_top s.card)
    ((measure_mono hs).trans (cell_union_vol s))

theorem cell_mass_le {f : X → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (s : Finset Grid) (n : Grid → ℝ)
    (hn : ∀ z ∈ s, 0 ≤ n z) (hl : ∀ x, base x ∈ s → n (base x) ≤ f x) :
    sizeSq s n ≤ sqMass f := by
  let g := fun z : Grid => (cell z).indicator (fun _ => n z^2)
  have ht (z : Grid) : Integrable (g z) :=
    (integrableOn_const (by rw [cell_vol]; simp : volume (cell z) ≠ ⊤)).integrable_indicator
      (cell_meas z)
  have he (z : Grid) : (∫ x, g z x) = n z^2 := by
    rw [show g z = _ from rfl, integral_indicator (cell_meas z), setIntegral_const,
      Measure.real, cell_vol]
    simp
  have hm (x : X) : (∑ z ∈ s, g z x) ≤ f x^2 := by
    by_cases hx : base x ∈ s
    · rw [Finset.sum_eq_single_of_mem (base x) hx]
      · simpa only [g, indicator_of_mem (show x ∈ cell (base x) from rfl)]
          using pow_le_pow_left₀ (hn _ hx) (hl _ hx) 2
      · exact fun z _ hz => indicator_of_notMem (show x ∉ cell z from fun hh => hz
          (show base x = z from hh).symm) _
    · rw [Finset.sum_eq_zero]
      · exact sq_nonneg _
      · exact fun z hz => indicator_of_notMem (show x ∉ cell z from fun hh => hx
          ((show base x = z from hh).symm ▸ hz)) _
  have h := integral_mono (integrable_finsetSum s fun z _ => ht z) (sq_int hc hs) hm
  rw [integral_finsetSum _ (fun z _ => ht z)] at h
  simpa only [he, sizeSq, sqMass] using h

variable {s t : Finset Grid} {b n : Grid → ℝ}

theorem Profile.interp_cell {a : ℝ} (p : Profile a) (hb : Outside s b) (x : X) :
    p.interpolate s b x = ∑ z ∈ corners (base x), b z * p.weight z x := by
  let u := corners (base x)
  apply Eq.trans (b := ∑ z ∈ s ∪ u, b z * p.weight z x)
  · exact Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hb _ hz, zero_mul]
  · symm
    apply Finset.sum_subset Finset.subset_union_right
    intro z _ hz
    rw [show p.weight z x = 0 from by_contra fun h => hz (p.weight_local h), mul_zero]

theorem Profile.interp_mass {a : ℝ} (p : Profile a) (hb : Outside s b)
    (hn : ∀ z ∈ s, 0 ≤ n z) (hm : ∀ z ∈ s, ∀ y ∈ corners z, n z ≤ b y) :
    sizeSq s n ≤ sqMass (p.interpolate s b) := by
  apply cell_mass_le (p.interp_c1 s b).continuous (p.interp_compact s b) _ _ hn
  intro x hx
  rw [p.interp_cell hb]
  calc
    _ = ∑ y ∈ corners (base x), n (base x) * p.weight y x := by
      rw [← Finset.mul_sum, p.weight_total x, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_right (hm _ hx _ hy) (p.weight_nn y x)

theorem Profile.interp_volume {a : ℝ} (p : Profile a) (hb : Outside s b)
    (hu : ∀ z, (∃ y ∈ corners z, b y ≠ 0) → z ∈ t) :
    volume.real {x | 0 < p.interpolate s b x} ≤ t.card := by
  apply cell_vol_le
  intro x hx
  apply hu
  by_contra! h
  exact (show 0 < p.interpolate s b x from hx).ne' (by
    rw [p.interp_cell hb]
    exact Finset.sum_eq_zero fun y hy => by rw [h y hy, zero_mul])

/-- Lower sampling on cells controls the mass. All cells meeting a nonzero
vertex are counted in the volume. No dimension-dependent loss in the energy. -/
theorem grid_bound (hb : Outside s b) (hb' : ∀ y, 0 ≤ b y)
    (hn : ∀ z ∈ s, 0 ≤ n z) (hm : ∀ z ∈ s, ∀ y ∈ corners z, n z ≤ b y)
    (hu : ∀ z, (∃ y ∈ corners z, b y ≠ 0) → z ∈ t)
    {Q : ℝ} (hq : 0 < Q) (hg : free s b ≤ Q) :
    ballConstant * sizeSq s n ^2 ≤ t.card * Q^2 := by
  have hv : 0 ≤ sizeSq s n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      ballConstant * sizeSq s n ^2 ≤ t.card * (1/a * Q)^2 := by
    obtain ⟨p⟩ := has_profile ha ha'
    calc
      _ ≤ ballConstant * sqMass (p.interpolate s b)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv (p.interp_mass hb hn hm) _)
          ballConstant_pos.le
      _ ≤ _ := (sharp_c1 (p.interp_c1 s b) (p.interp_compact s b) (p.interp_nn s b hb')
        (show 0 < 1/a * Q by positivity) ((p.interp_energy s b hb).trans
          (mul_le_mul_of_nonneg_left hg (by positivity)))).trans
        (mul_le_mul_of_nonneg_right (p.interp_volume hb hu) (sq_nonneg _))
  have hc : ContinuousAt (fun a : ℝ => (t.card : ℝ) * (1/a * Q)^2) 1 := by
    fun_prop (disch := norm_num)
  have ht : ballConstant * sizeSq s n ^2 ≤ (t.card : ℝ) * (1/(1:ℝ) * Q)^2 := by
    refine ge_of_tendsto (hc.continuousWithinAt (s := Iio (1:ℝ))) ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with a ha ha'
    exact h a ha' ha
  simpa using ht

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
