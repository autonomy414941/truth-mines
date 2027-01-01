module

public import TruthMines.Results.AngularMoments.Superposition

/-!
# Geometric decay of the directional heights and equal layer prices
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing hiding shift
open TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold hiding radius
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

open TruthMines.FourierCritical.Examples
open TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.SlicingSharpness hiding axis tilt
open Fan (Model signal spacingFactor cost)

variable {d n i j N : ℕ} {a s t u x y r β m q K L B D R C : ℝ}
variable [NeZero d] {U : ℕ → Pair d} {E : ℝ}

def ratio (d : ℕ) (r q : ℝ) :=
  (2:ℝ)^((q-1) * ((spatial d r+1)⁻¹ * (-tilt d r)))

def height (d : ℕ) [NeZero d] (r q E : ℝ) (i : ℕ) :=
  Fan.cost d * E * meshSize 1 (spatial d r) q E i ^ (-tilt d r)

omit [NeZero d] in
lemma ratio_lt (A : Setting d r q) : ratio d r q < 1 := by
  have hm := A.scaling.loss
  have ht := tilt_pos A.dim A.low
  unfold ratio
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (sub_pos.mpr A.tail)
      (mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos ht)))

namespace Annuli

variable (H : Annuli U r q E N)
include H

lemma height_pos (i : ℕ) : 0 < height d r q E i :=
  mul_pos (mul_pos (Fan.cost_pos d) H.pos) (Real.rpow_pos_of_pos (H.size_pos _) _)

lemma falling (i : ℕ) : height d r q E (i+1) = ratio d r q * height d r q E i := by
  have he := H.pos
  have hr := radius_pos' i
  have hu : E * radius (i+1) ^ (q-1) = (2:ℝ)^(q-1) * (E * radius i ^ (q-1)) := by
    rw [radius,radius,pow_succ',Real.mul_rpow (by norm_num) (by positivity)]
    ring
  unfold height meshSize ratio
  rw [hu,← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity)]
  ring

lemma balance (i : ℕ) :
    mass q i * radius i * meshSize 1 (spatial d r) q E i ^ (spatial d r+1) ≤ E := by
  have he := H.fourier i
  have hx := H.size_pos i
  rw [physical,Real.rpow_one] at he
  rw [Real.rpow_add hx,Real.rpow_one]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left H.pos.le
    (show share q ≤ 1 by unfold share; exact sub_le_self _ (by positivity)))
  rw [← he]
  ring

lemma price (i : ℕ) (a : ℝ) :
    mass q i * radius i * (Fan.cost d * meshSize 1 (spatial d r) q E i ^ (spatial d r+1+a)) ≤
      Fan.cost d * E * meshSize 1 (spatial d r) q E i ^ a := by
  have he := H.size_pos i
  rw [Real.rpow_add he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (H.balance i) (Fan.cost_pos d).le)
    (Real.rpow_nonneg he.le a))
  ring

lemma maximum (hi : i < N) (g : Orth d) : response U q i g ≤ height d r q E i := by
  refine (mul_le_mul_of_nonneg_left ((H.model i hi).linfty g)
    (mul_pos (mass_pos_of_pos H.q_pos i) (radius_pos' i)).le).trans ?_
  have he := H.price i (-tilt d r)
  rwa [show spatial d r+1+ -tilt d r = 2 by unfold spatial; ring,Real.rpow_two] at he

lemma weighted (A : Setting d r q) (hi : i < N) :
    (∫ g, response U q i g ∂orthHaar d) * height d r q E i ^ (r-1) ≤ (Fan.cost d*E)^r := by
  have ha := H.price i (tilt d r * (r-1))
  have hr : tilt d r * r = d-2 := div_mul_cancel₀ _ A.rp.ne'
  rw [show spatial d r + 1 + tilt d r * (r-1) = d by unfold spatial; linarith,
    Real.rpow_natCast] at ha
  have hp := Fan.cost_pos d
  have hx := H.size_pos i
  have hE := H.pos
  unfold response
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ((H.model i hi).mean)
    (mul_pos (mass_pos_of_pos H.q_pos i) (radius_pos' i)).le).trans ha)
    (Real.rpow_nonneg (H.height_pos i).le (r-1))).trans_eq ?_
  rw [height,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx.le,
    neg_mul,Real.rpow_neg hx.le,Real.rpow_sub (mul_pos hp hE),Real.rpow_one]
  field_simp

end Annuli

end TruthMines.AngularMoments
