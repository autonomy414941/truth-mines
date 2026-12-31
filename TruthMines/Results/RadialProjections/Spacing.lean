module

public import TruthMines.Results.RadialProjections.Rays

/-!
# Sizing the stacks and their cross-sections
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}

def widthFactor (k : ℕ) := 1 / (64 * extent k)

lemma factor_pos (k : ℕ) : 0 < widthFactor k := by
  have := extent_pos k
  unfold widthFactor
  positivity

structure Spacing (k m : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  order : 1 ≤ (m:ℝ)
  budget : h * m^2 * extent k = 1/64

lemma spacing (k : ℕ) (hm : 0 < m) : Spacing k m (widthFactor k / (m:ℝ)^2) := by
  have hh := factor_pos k
  refine ⟨by positivity,by exact_mod_cast hm,?_⟩
  rw [div_mul_cancel₀ _ (by positivity)]
  have he := extent_pos k
  unfold widthFactor
  field_simp

lemma Spacing.unit (hs : Spacing k m h) : h ≤ 1 := by
  have he : 1 ≤ extent k := by unfold extent; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have hu := le_mul_of_one_le_right hs.pos.le (one_le_pow₀ hs.order (n := 2))
  have hb := le_mul_of_one_le_right (hs.pos.le.trans hu) he
  linarith [hs.budget]

lemma Spacing.layers (hs : Spacing k m h) :
    ((k:ℝ)+1)*h ≤ h * extent k := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by unfold extent; linarith [(Nat.cast_nonneg (α := ℝ) k)])
    hs.pos.le

lemma Spacing.sections (hs : Spacing k m h) (i : Index n m) (hx : ‖x‖ ≤ extent k) :
    level (patch i h x) ∈ Icc (1/2:ℝ) 2 := by
  have hh := hs.pos
  have hu := (level_abs x).trans hx
  have hb := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ h * m^2)
  rw [hs.budget] at hb
  rw [← abs_of_nonneg (by positivity : 0 ≤ h * m^2),← abs_mul,abs_le] at hb
  rw [patch_level,Set.mem_Icc]
  constructor <;> linarith

lemma Spacing.inside (hs : Spacing k m h) (n : ℕ) (b : Bool) :
    Inside (strata (n+2) 1 h k b) (extent k) := by
  simpa only [abs_one,abs_of_pos hs.pos,max_eq_left hs.unit,mul_one] using
    band_inside (n+2) 1 h k b

lemma Spacing.heights (hs : Spacing k m h) (n : ℕ) (b : Bool) :
    ∀ᵐ x ∂strata (n+2) 1 h k b, |coord x - 1| ≤ h * extent k := by
  filter_upwards [band_coords (n+2) 1 hs.pos.le k b] with x hx
  have hl := hx.1
  have hu := hx.2
  have hz : 1 ≤ coord x := by
    cases b <;> simp only [start,Bool.false_eq_true,↓reduceIte] at hl <;> linarith [hs.pos]
  rw [abs_of_nonneg (sub_nonneg.mpr hz)]
  linarith [hs.layers]

end TruthMines.RadialProjections
