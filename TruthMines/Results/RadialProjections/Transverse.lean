module

public import TruthMines.Results.RadialProjections.Size

/-!
# Recovering a transverse label from a nearby ray
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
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
variable {t : ℝ}

lemma comparable (hs : Spacing k m h) (hx : ‖x‖ ≤ extent k) (hy : ‖y‖ ≤ extent k)
    (ht : 0 ≤ t) (hd : dist (patch i h x) (t • patch j h y) ≤ h) :
    1/8 ≤ t ∧ t ≤ 8 := by
  have ha := hs.sections i hx
  have hb := hs.sections j hy
  have hc := (level_lip ..).trans (hd.trans hs.tiny)
  rw [level_scale,abs_le] at hc
  constructor
  · linarith [ha.1,mul_le_mul_of_nonneg_left hb.2 ht]
  linarith [ha.2,mul_le_mul_of_nonneg_left hb.1 ht]

lemma tail_error (hs : Spacing k m h) (hx : ‖x‖ ≤ extent k) (i : Index n m) (l : Fin n) :
    |m * patch i h x l.succ.succ - level (patch i h x) * ((i.2 l).val:ℝ)| ≤ 1/64 := by
  have hm := zero_lt_one.trans_le hs.order
  have hh := hs.pos
  have h₁ := (PiLp.norm_apply_le x l.succ.succ).trans hx
  rw [Real.norm_eq_abs] at h₁
  rw [patch_tail i h x l]
  rw [show m * (level (patch i h x) * ((i.2 l).val / (m:ℝ)) + h*m*x l.succ.succ) -
      level (patch i h x)*((i.2 l).val:ℝ) = h*m^2*x l.succ.succ by field_simp; ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ h*m^2)]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq hs.budget

lemma tail_change (hs : Spacing k m h) (l : Fin n)
    (hd : dist x y ≤ h) :
    |(m:ℝ)*x l.succ.succ - (m:ℝ)*y l.succ.succ| ≤ 1/64 := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [dist_eq_norm] at hd
  have he := (PiLp.norm_apply_le (x-y) l.succ.succ).trans hd
  rw [PiLp.sub_apply,Real.norm_eq_abs] at he
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (by rw [mul_comm]; exact hs.narrow)

lemma label_eq (hs : Spacing k m h) (hx : ‖x‖ ≤ extent k) (hy : ‖y‖ ≤ extent k)
    (ht : 0 ≤ t) (hd : dist (patch i h x) (t • patch j h y) ≤ h) : i.2 = j.2 := by
  have hu := (comparable hs hx hy ht hd).2
  ext l
  by_contra he
  have hg := integer_gap (show i.2 l ≠ j.2 l from fun h => he (congrArg Fin.val h))
  have hl := (hs.sections i hx).1
  have he₁ := tail_error hs hx i l
  have he₂ := tail_error hs hy j l
  have he₃ := tail_change hs l hd
  rw [PiLp.smul_apply,smul_eq_mul] at he₃
  have he₄ := (level_lip ..).trans hd
  rw [level_scale] at he₄
  have hb : ((j.2 l).val:ℝ) ≤ m := by exact_mod_cast (j.2 l).isLt.le
  have hc := (mul_le_mul he₄ hb (Nat.cast_nonneg _) hs.pos.le).trans hs.narrow
  have hh := mul_le_mul hl hg (by norm_num) (by linarith)
  rw [← abs_of_nonneg (by linarith : 0 ≤ level (patch i h x)),← abs_mul] at hh
  have hf := (mul_le_mul_of_nonneg_left he₂ ht).trans (by linarith : t * (1/64) ≤ 8/64)
  rw [← abs_of_nonneg ht,← abs_mul] at hf
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (j.2 l).val),← abs_mul] at hc
  have hw : |level (patch i h x) * ((j.2 l).val - ((i.2 l).val:ℝ))| < 1/2 := by
    rw [abs_le] at he₁ he₃ hf hc
    rw [abs_lt]
    constructor <;> linarith
  linarith

end TruthMines.RadialProjections
