module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # One-dimensional slices of the signed packing argument -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open Set MeasureTheory
open scoped ENNReal

/-- A weighted Minkowski sum, with the order of the summands explicit. -/
def lineWeightedSum (a b : ℝ) (F G : Set ℝ) : Set ℝ :=
  {z | ∃ x ∈ F, ∃ y ∈ G, a * x + b * y = z}

theorem volume_line_scale {a : ℝ} (ha : 0 ≤ a) (F : Set ℝ) :
    volume ((a * ·) '' F) = ENNReal.ofReal a * volume F := by
  by_cases h : a = 0
  · subst a
    have hs : ((0 : ℝ) * ·) '' F ⊆ {0} := by
      rintro _ ⟨x, _, rfl⟩
      simp
    rw [measure_mono_null hs Real.volume_singleton]
    simp
  · have hset : (a * ·) '' F = (a⁻¹ * ·) ⁻¹' F := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        change a⁻¹ * (a * x) ∈ F
        rwa [← mul_assoc, inv_mul_cancel₀ h, one_mul]
      · intro hz
        refine ⟨a⁻¹ * z, hz, ?_⟩
        change a * (a⁻¹ * z) = z
        rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
    rw [hset, Real.volume_preimage_mul_left (inv_ne_zero h), inv_inv, abs_of_nonneg ha]

theorem volume_line_translate (c : ℝ) (F : Set ℝ) : volume ((· + c) '' F) = volume F := by
  have hset : (· + c) '' F = (· + (-c)) ⁻¹' F := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Set.mem_preimage, add_assoc, add_neg_cancel, add_zero] using hx
    · intro hz
      refine ⟨z + (-c), hz, ?_⟩
      change z + (-c) + c = z
      ring
  rw [hset, measure_preimage_add_right]

theorem volume_line_affine {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (F : Set ℝ) :
    volume ((fun x => a * x + c) '' F) = ENNReal.ofReal a * volume F := by
  rw [show (fun x => a * x + c) '' F = (· + c) '' ((a * ·) '' F) by
        rw [Set.image_image],
      volume_line_translate, volume_line_scale ha]

/-- The line comparison for each nonempty fibre: two endpoint translates
of the input fibres have disjoint interiors inside the weighted sum. -/
theorem line_weighted_volume_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {F G : Set ℝ} (hF : IsCompact F) (hG : IsCompact G)
    (hFn : F.Nonempty) (hGn : G.Nonempty) :
    ENNReal.ofReal a * volume F + ENNReal.ofReal b * volume G ≤
      volume (lineWeightedSum a b F G) := by
  let x₀ := sSup F
  let y₀ := sInf G
  have hx₀ : x₀ ∈ F := hF.sSup_mem hFn
  have hy₀ : y₀ ∈ G := hG.sInf_mem hGn
  let U := (fun x => a * x + b * y₀) '' F
  let V := (fun y => b * y + a * x₀) '' G
  have hV : MeasurableSet V :=
    (hG.image (by fun_prop : Continuous (fun y => b * y + a * x₀))).isClosed.measurableSet
  have hinter : U ∩ V ⊆ {a * x₀ + b * y₀} := by
    intro z hz
    obtain ⟨x, hx, heq⟩ := hz.1
    obtain ⟨y, hy, heq'⟩ := hz.2
    have hax : a * x ≤ a * x₀ :=
      mul_le_mul_of_nonneg_left (le_csSup hF.bddAbove hx) ha
    have hby : b * y₀ ≤ b * y :=
      mul_le_mul_of_nonneg_left (csInf_le hG.bddBelow hy) hb
    rw [mem_singleton_iff]
    linarith
  have hz : volume (U ∩ V) = 0 := measure_mono_null hinter Real.volume_singleton
  have hvol : volume (U ∪ V) = volume U + volume V := by
    have h := measure_union_add_inter U hV (μ := (volume : Measure ℝ))
    rwa [hz, add_zero] at h
  have hsub : U ∪ V ⊆ lineWeightedSum a b F G := by
    rintro z (hz | hz)
    · obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, hx, y₀, hy₀, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hz
      exact ⟨x₀, hx₀, y, hy, add_comm _ _⟩
  calc
    _ = volume U + volume V := by
      dsimp [U, V]
      rw [volume_line_affine ha, volume_line_affine hb]
    _ = volume (U ∪ V) := hvol.symm
    _ ≤ volume (lineWeightedSum a b F G) := measure_mono hsub

end TruthMines.FewDistances.ThreeDistance64
