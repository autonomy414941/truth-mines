module

public import TruthMines.Results.AngularMoments.Annuli

/-!
# Superposing scalar readings of the annuli
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.Core.Analysis.SlicedTransport
open TruthMines.EvenSlicing hiding shift
open TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold hiding radius
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

open TruthMines.FourierCritical.Examples
open TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.SlicingSharpness hiding axis tilt
open Fan (Model signal spacingFactor cost)

variable {d n i j N : ℕ} {a s t u x y r β m q K L B D R C : ℝ}
variable [NeZero d] {U : ℕ → Pair d} {E : ℝ}

lemma move_reading (i : ℕ) {P : Law d} (hP : Inside P.μ 1) (e : Space d) (p : Scalar) :
    let a := ⟪(5 : ℝ) • e0 d,e⟫
    (∫ x, p.f ⟪x,e⟫ ∂(move i P).μ) =
      radius i * (∫ x, (Fan.shifted p (radius_pos' i) a).f ⟪x,e⟫ ∂P.μ) +
        p.f (radius i * a) := by
  intro a
  rw [move,integral_map (measurable_shift i).aemeasurable (by fun_prop)]
  simp only [shift,real_inner_smul_left,inner_add_left]
  have ha : a = 5 * ⟪e0 d,e⟫ := by
    change ⟪(5 : ℝ) • e0 d,e⟫ = _
    rw [real_inner_smul_left]
  rw [← ha]
  have hc : Continuous (fun x : Space d => ⟪x,e⟫) := by fun_prop
  exact Fan.affine_reading hP hc p (radius_pos' i) a

def response (U : ℕ → Pair d) (q : ℝ) (i : ℕ) (g : Orth d) :=
  mass q i * radius i * signal (U i) g

namespace Annuli

variable (H : Annuli U r q E N)
include H

lemma move_gap (hi : i < N) (g : Orth d) (p : Scalar) :
    |gap (move i (U i).l).μ (move i (U i).r).μ
      (fun x => p.f ⟪x,MixedSlicing.axis g⟫)| ≤ radius i * signal (U i) g := by
  have hl : Inside (U i).l.μ 1 := (U i).l.full.mono (H.left i hi)
  have hr : Inside (U i).r.μ 1 := (U i).r.full.mono (H.right i hi)
  rw [gap,move_reading i hl,move_reading i hr,add_sub_add_right_eq_sub,
    ← mul_sub,abs_mul,abs_of_pos (radius_pos' i)]
  exact mul_le_mul_of_nonneg_left (scalar_le hl.first hr.first (MixedSlicing.axis_norm g) _)
    (radius_pos' i).le

lemma blend_signal (ht : 0 ≤ t) (g : Orth d) :
    discrepancy (blend (fun i => (U i).l) q t N) (blend (fun i => (U i).r) q t N) g ≤
      t * ∑ i ∈ range N, response U q i g := by
  refine ciSup_le fun p => ?_
  have hc : Continuous (fun x => p.f ⟪x,MixedSlicing.axis g⟫) := by fun_prop
  rw [gap,blend_integral H.left H.q_pos ht hc (by simp [p.zero]),
    blend_integral H.right H.q_pos ht hc (by simp [p.zero]),
    ← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,abs_mul,abs_of_pos (mass_pos_of_pos H.q_pos i),response,mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.move_gap (mem_range.mp hi) g p)
    (mass_pos_of_pos H.q_pos i).le

end Annuli

end TruthMines.AngularMoments
