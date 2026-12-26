module

public import TruthMines.Results.WeakStationaryEnd.Decay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # A local estimate from strict timelikeness

Taylor's inequality on coordinate segments improves the decay of the
derivative of the Killing norm by a factor of the square root of its
absolute value. No lower bound on this absolute value is required.
-/

private lemma initial_bound {f v w : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v (w t) t)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, |w t| ≤ C) (h0 : f 0 = -C) (h1 : f 1 < 0) :
    v 0 < 2*C := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f v zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hi := norm_image_sub_le_of_norm_deriv_le_segment' (C := C)
    (fun t ht => (hv t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hw t (Ico_subset_Icc_self ht))
    c (Ioo_subset_Icc_self hc)
  rw [Real.norm_eq_abs] at hi
  rw [sub_zero, div_one, h0] at he
  linarith only [h1, he, (abs_le.mp hi).1, mul_le_mul_of_nonneg_left hc.2.le hC]

def segment (p : Vec4) (j : Ix) (d t : ℝ) := p + (t*d) • basisVec4 j

lemma segment_part {p : Vec4} {j : Ix} {d t : ℝ} {F : Scalar}
    (h : DifferentiableAt ℝ F (segment p j d t)) :
    HasDerivAt (fun x => F (segment p j d x)) (d * pderiv4 j F (segment p j d t)) t := by
  have hs : HasDerivAt (segment p j d) (d • basisVec4 j) t := by
    simpa only [segment, one_mul] using! ((((hasDerivAt_id' t).mul_const d).smul_const
      (basisVec4 j)).const_add p)
  refine (h.hasFDerivAt.comp_hasDerivAt t hs).congr_deriv ?_
  rw [map_smul, smul_eq_mul]
  rfl

lemma radius_segment (p : Vec4) (j : Ix) (d : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    radius p ≤ radius (segment p j d t) + |d| := by
  have hb (i : Ix) : |p i| ≤ |segment p j d t i| + |d| := by
    have hd : |t*d| ≤ |d| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    by_cases he : i = j
    · simp only [segment, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4, he, ite_true,
        mul_one]
      have he' := abs_add_le (p j + t*d) (-(t*d))
      rw [add_neg_cancel_right, abs_neg] at he'
      exact he'.trans (by gcongr)
    · simp only [segment, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4, he, ite_false,
        mul_zero, add_zero]
      exact le_add_of_nonneg_right (abs_nonneg _)
  unfold radius
  exact max_le ((hb 1).trans (add_le_add_left (le_max_left _ _) _))
    (max_le ((hb 2).trans (add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) _))
      ((hb 3).trans (add_le_add_left ((le_max_right _ _).trans (le_max_right _ _)) _)))

namespace End
variable {g : Sym2Field4} {a R : ℝ} (h : End g R a)
include h

private lemma one_side {p : Vec4} {δ r : ℝ} (hδ : 0 < δ) (j : Ix)
    (hp : 2*R < radius p) (hr : |r| ≤ 2 * radius p)
    (hs : √(-X g p) < δ / 4)
    (hb : ∀ x : Vec4, radius p ≤ 2 * radius x →
      |r ^ 2 * pderiv4 j (pderiv4 j (X g)) x| < δ ^ 2) :
    r * Xd g j p / √(-X g p) < 2*δ := by
  let u := √(-X g p)
  let d := r * u / δ
  have hx := h.sign p (by linarith [h.pos])
  have hu : 0 < u := Real.sqrt_pos.mpr (neg_pos.mpr hx)
  have he : u^2 = -X g p := Real.sq_sqrt (neg_pos.mpr hx).le
  have ha : |d| ≤ radius p / 2 := by
    unfold d
    rw [abs_div, abs_mul, abs_of_pos hu, abs_of_pos hδ, div_le_iff₀ hδ]
    have hs' : u < δ / 4 := hs
    have hm := mul_le_mul hr hs'.le hu.le (by linarith [h.pos])
    linarith
  let z := segment p j d
  have hz (t) (ht : t ∈ Icc (0:ℝ) 1) : radius p ≤ 2 * radius (z t) := by
    change radius p ≤ 2 * radius (segment p j d t)
    linarith [radius_segment p j d ht]
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ {p | R < radius p} := by
    exact show R < radius (z t) by linarith [hz t ht]
  have hz0 : z 0 = p := by simp [z, segment]
  have hi : d * Xd g j (z 0) < 2 * u ^ 2 := by
    apply initial_bound (f := fun t => X g (z t)) (v := fun t => d * Xd g j (z t))
      (w := fun t => d * (d * pderiv4 j (Xd g j) (z t))) (sq_nonneg _)
    · exact fun t ht => segment_part ((h.stat.smoothα (hm t ht) 0).differentiableAt (by simp))
    · exact fun t ht => (segment_part
        ((h.stat.smoothPart (hm t ht) j 0).differentiableAt (by simp))).const_mul d
    · intro t ht
      have hh : d * (d * pderiv4 j (Xd g j) (z t)) =
          u ^ 2 / δ ^ 2 * (r ^ 2 * pderiv4 j (pderiv4 j (X g)) (z t)) := by
        unfold d Xd
        ring
      rw [hh, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / δ ^ 2)]
      exact (mul_le_mul_of_nonneg_left (hb _ (hz _ ht)).le (by positivity)).trans
        (le_of_eq (div_mul_cancel₀ _ (by positivity)))
    · rw [hz0, he, neg_neg]
    · exact h.sign _ (hm _ (right_mem_Icc.mpr zero_le_one))
  rw [hz0] at hi
  change r * Xd g j p / u < _
  rw [div_lt_iff₀ hu]
  apply lt_of_mul_lt_mul_right _ hu.le
  have heq : δ * d = r * u := by unfold d; field_simp
  have hu' := mul_lt_mul_of_pos_left hi hδ
  rw [← mul_assoc, heq] at hu'
  linarith only [hu']

theorem improved {ι : Type*} {l : Filter ι} {s : Scale l} (hs : Far s) (j : Ix) :
    Tendsto (fun i => s.r i * Xd g j (s.p i) / √(-X g (s.p i))) l (𝓝 0) := by
  have ht : Tendsto (fun i => √(-X g (s.p i))) l (𝓝 0) := by
    simpa using (h.normJet hs).val0.neg.sqrt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  filter_upwards [hs.size, inside hs (2*R), ht.eventually (gt_mem_nhds
    (by positivity : 0 < δ/4)), hs.infinity.eventually (h.small (sq_pos_of_pos hδ))]
    with i hr hp hx hb
  have hk (r : ℝ) (hh : |r| ≤ 2 * radius (s.p i)) := h.one_side hδ j hp hh hx
    (fun p hm => (hb p hm r hh 0 0 j j).2.2)
  have h1 := hk (s.r i) hr
  have h2 := hk (-s.r i) (by rwa [abs_neg])
  rw [neg_mul, neg_div] at h2
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr ⟨by unfold δ at h1 h2; linarith, by unfold δ at h1 h2; linarith⟩

end End
end TruthMines.Results.WeakStationaryEnd
