module

public import TruthMines.Results.WeakNullPatchEnergy.Average
public import TruthMines.Results.WeakNullPatchEnergy.Expansion
import TruthMines.Results.WeakNullPatchEnergy.Coercivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Localized determinant coercivity on a fixed null cut -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {d : Data g Y}
  {z : ℝ × Plane} {B a b v : ℝ}

namespace Window

variable (W : Window d)

def energy (z : ℝ × Plane) := (W.η z.2 * g.size (z.1,z.2,0)) ^ 2
def traceSq (z : ℝ × Plane) := (W.η z.2 * g.expansion (z.1,z.2,0)) ^ 2
def remainder (z : ℝ × Plane) := ∫ u in seg W.r, d.restCost (z.1,z.2,u) ^ 2
def jac (z : ℝ × Plane) :=
  W.matrix ex ey z.1 z.2 * W.matrix ey ex z.1 z.2 -
    W.matrix ex ex z.1 z.2 * W.matrix ey ey z.1 z.2

lemma energy_cont : ContinuousOn W.energy (cut W.r) := by
  intro z hz
  have hp := central W.hr hz
  have hf : ContinuousAt (fun z : ℝ × Plane => g.size (z.1,z.2,0)) z :=
    (d.reg _ hp).size_cont.comp (f := fun y : ℝ × Plane => (y.1,y.2,(0:ℝ)))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
  exact (((W.η.continuous.comp continuous_snd).continuousAt.mul hf).pow 2).continuousWithinAt

lemma trace_cont : ContinuousOn W.traceSq (cut W.r) := by
  intro z hz
  have hp := central W.hr hz
  have hf : ContinuousAt (fun z : ℝ × Plane => g.expansion (z.1,z.2,0)) z :=
    ((d.reg _ hp).expansion_smooth (d.bd _ hp)).continuousAt.comp (f := fun y : ℝ × Plane => (y.1,y.2,(0:ℝ)))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
  exact (((W.η.continuous.comp continuous_snd).continuousAt.mul hf).pow 2).continuousWithinAt

lemma remainder_cont (hv : v ∈ Ico (-W.r) 0) :
    ContinuousOn (fun x => W.remainder (v,x)) (disc W.r) := by
  refine compact_mean (f := fun x u => d.restCost (v,x,u) ^ 2)
    (disc_compact _) (seg_compact _) ?_
  exact (d.restCost_cont.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => box_slab W.le_one ⟨hv,hz⟩)

lemma jac_int (hv : v ∈ Ico (-W.r) 0) :
    IntegrableOn (fun x => W.jac (v,x)) (disc W.r) ∧
    (∫ x in disc W.r, W.jac (v,x)) = 0 := by
  have h1 := ((W.matrix_cont ex ey hv).mul (W.matrix_cont ey ex hv)).integrableOn_compact
    (μ := volume) (disc_compact _)
  have h2 := ((W.matrix_cont ex ex hv).mul (W.matrix_cont ey ey hv)).integrableOn_compact
    (μ := volume) (disc_compact _)
  refine ⟨h1.sub h2, ?_⟩
  exact (integral_sub h1 h2).trans (sub_eq_zero.mpr (W.matrix_pair hv).symm)

lemma averageError_sq (B : ℝ) (hz : z ∈ cut W.r) :
    W.averageError B z ^ 2 ≤
      ((2 + 2*B)^2 * (volume.real (seg W.r) + 1)^2) * W.remainder z := by
  have hc := W.restCost_cont_u hz
  have h := square_mean (seg_compact W.r).measure_lt_top
    (hc.integrableOn_compact (seg_compact _)) ((hc.pow 2).integrableOn_compact (seg_compact _))
  rw [averageError, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma pointwise (ha : 0 < a) (hM : a ≤ W.mass z.1 z.2)
    (hM' : W.mass z.1 z.2 ≤ b)
    (hζ : ∀ u, |deriv W.ζ u| ≤ B) (hη : ∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B)
    (hz : z ∈ cut W.r) :
    a ^ 2 * W.energy z ≤ 24 * W.jac z +
      (312 * ((2+2*B)^2 * (volume.real (seg W.r) + 1)^2)) * W.remainder z +
      (384 * b^2) * W.traceSq z := by
  have hN {i j : Plane} := W.matrix_near hζ hη hz (i := i) (j := j)
  have hx : ex ∈ ({ex,ey} : Set Plane) := by simp
  have hy : ey ∈ ({ex,ey} : Set Plane) := by simp
  have hp := central W.hr hz
  have hC := hN hy hx
  rw [(d.reg _ hp).q_symm ey ex] at hC
  have hd := negative_det (mul_nonneg W.η.nonneg (W.mass_nonneg hz))
    (show g.size (z.1,z.2,0) = _ from rfl) (hN hx hx) (hN hx hy) hC (hN hy hy)
    (trace_estimate (d.bd _ hp))
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hM 2)
    (show 0 ≤ W.energy z from sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (W.mass_nonneg hz) hM' 2)
    (show 0 ≤ W.traceSq z from sq_nonneg _)
  have h3 := W.averageError_sq B hz
  unfold jac energy traceSq
  unfold energy at h1
  unfold traceSq at h2
  simp only [mul_pow, sq_abs] at hd
  linarith only [hd,h1,h2,h3]

end Window


namespace Window

variable (W : Window d)

lemma remainder_tile (hv : v ∈ Ico (-W.r) 0) :
    (∫ x in disc W.r, W.remainder (v,x)) =
      ∫ y in tile W.r, d.restCost (v,y) ^ 2 := by
  symm
  refine compact_fubini (f := fun x u => d.restCost (v,x,u) ^ 2)
    (disc_compact _) (seg_compact _) ?_
  exact (d.restCost_cont.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => box_slab W.le_one ⟨hv,hz⟩)

def errorFactor (B : ℝ) :=
  312 * ((2+2*B)^2 * (volume.real (seg W.r) + 1)^2)

/-- After integration on one angular cut the determinant disappears. -/
lemma slice_estimate (ha : 0 < a) (hM : ∀ z ∈ cut W.r, a ≤ W.mass z.1 z.2)
    (hM' : ∀ z ∈ cut W.r, W.mass z.1 z.2 ≤ b)
    (hζ : ∀ u, |deriv W.ζ u| ≤ B) (hη : ∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B)
    (hv : v ∈ Ico (-W.r) 0) :
    a ^ 2 * (∫ x in disc W.r, W.energy (v,x)) ≤
    W.errorFactor B * (∫ z in tile W.r, d.restCost (v,z) ^ 2) +
    (384 * b ^ 2) * ∫ x in disc W.r, W.traceSq (v,x) := by
  have he := (fixed_left (f := fun v x => W.energy (v,x)) W.energy_cont hv
    ).integrableOn_compact (disc_compact _) (μ := volume)
  have ht := (fixed_left (f := fun v x => W.traceSq (v,x)) W.trace_cont hv
    ).integrableOn_compact (disc_compact _) (μ := volume)
  have hr := (W.remainder_cont hv).integrableOn_compact (disc_compact _) (μ := volume)
  have hj := W.jac_int hv
  have hi : IntegrableOn (fun x => 24 * W.jac (v,x) + W.errorFactor B * W.remainder (v,x))
      (disc W.r) := (hj.1.const_mul _).add (hr.const_mul _)
  have h := setIntegral_mono_on (he.const_mul (a^2)) (hi.add (ht.const_mul (384*b^2)))
    (disc_compact _).measurableSet (fun x hx =>
      W.pointwise (z := (v,x)) ha (hM _ ⟨hv,hx⟩) (hM' _ ⟨hv,hx⟩) hζ hη ⟨hv,hx⟩)
  simp only [Pi.add_apply] at h
  rw [integral_add hi (ht.const_mul _), integral_add (hj.1.const_mul _) (hr.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hj.2, mul_zero, zero_add, W.remainder_tile hv] at h
  exact h

/-- The constants do not deteriorate when the lower cut is moved toward zero. -/
lemma band_estimate :
    ∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ ∀ l q : ℝ, -W.r ≤ l → q < 0 →
      A * (∫ z in band W.r l q, W.energy z) ≤
        D + B * ∫ z in band W.r l q, W.traceSq z := by
  obtain ⟨a, ha, hM⟩ := W.mass_lower
  obtain ⟨b, hb, hM'⟩ := W.mass_upper
  obtain ⟨c, _, hζ, hη⟩ := W.derivative_bounds
  let R := ∫ z in box W.r, d.restCost z ^ 2
  refine ⟨a^2, 384*b^2, W.errorFactor c * R, by positivity, by positivity, ?_⟩
  intro l q hl hq
  have hs : Icc l q ⊆ Ico (-W.r) 0 := fun _ hx => ⟨hl.trans hx.1,hx.2.trans_lt hq⟩
  have hS : Icc l q ×ˢ tile W.r ⊆ box W.r := Set.prod_mono hs Subset.rfl
  have hc : ContinuousOn (fun z => d.restCost z ^ 2) (Icc l q ×ˢ tile W.r) :=
    (d.restCost_cont.pow 2).mono (hS.trans (box_slab W.le_one))
  have he := W.energy_cont.mono (band_cut hl hq)
  have ht := W.trace_cont.mono (band_cut hl hq)
  have hei := (compact_mean (f := fun v x => W.energy (v,x)) isCompact_Icc
    (disc_compact _) he).integrableOn_compact isCompact_Icc (μ := volume)
  have hti := (compact_mean (f := fun v x => W.traceSq (v,x)) isCompact_Icc
    (disc_compact _) ht).integrableOn_compact isCompact_Icc (μ := volume)
  have hri := (compact_mean (f := fun v x => d.restCost (v,x) ^ 2) isCompact_Icc
    (tile_compact _) hc).integrableOn_compact isCompact_Icc (μ := volume)
  have h := setIntegral_mono_on (hei.const_mul (a^2))
    ((hri.const_mul (W.errorFactor c)).add (hti.const_mul (384*b^2)))
    measurableSet_Icc (fun v hv => W.slice_estimate ha hM hM' hζ hη (hs hv))
  simp only [Pi.add_apply] at h
  rw [integral_add (hri.const_mul _) (hti.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, ← compact_fubini (f := fun v x => d.restCost (v,x) ^ 2)
      isCompact_Icc (tile_compact _) hc] at h
  rw [band, compact_fubini (f := fun v x => W.energy (v,x)) isCompact_Icc (disc_compact _) he,
      compact_fubini (f := fun v x => W.traceSq (v,x)) isCompact_Icc (disc_compact _) ht]
  have hr : (∫ z in Icc l q ×ˢ tile W.r, d.restCost z ^ 2) ≤ R :=
    restrict_nonnegative (measurableSet_box _) hS W.hi (fun _ _ => sq_nonneg _)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hr
    (by unfold errorFactor; positivity)) le_rfl)

end Window
end TruthMines.Results.WeakNullPatchEnergy

