module

public import TruthMines.FourierTransport.Differences
public import TruthMines.FourierTransport.Flatten
public import TruthMines.FourierTransport.Threshold

/-!
# Separated laws at arbitrary spatial resolution
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

open TruthMines.Core.ProbabilityMixtures

namespace Sharp

variable {d n k : ℕ} {r : ℝ} {P Q U : Pair d}

/-- Each side is contained in the unit ball and the two carriers are separated. -/
structure Placed (P : Pair d) (h : ℝ) : Prop where
  left : ∀ x ∈ P.l.region, ‖x‖ ≤ 1
  right : ∀ x ∈ P.r.region, ‖x‖ ≤ 1
  apart : ∀ x ∈ P.l.region, ∀ y ∈ P.r.region, h ≤ dist x y

lemma resolution (hr : 0 < r) (hu : r ≤ 1) :
    ∃ n : ℕ, ((2:ℝ)^n)⁻¹ ≤ r ∧ 2^n * r ≤ 2 := by
  obtain ⟨n,hl,hh⟩ := exists_nat_pow_near ((one_le_div hr).mpr hu) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1,(inv_le_iff_one_le_mul₀ (by positivity)).mpr ?_,?_⟩
  · rw [mul_comm]
    exact ((div_lt_iff₀ hr).mp hh).le
  rw [pow_succ,mul_right_comm]
  exact mul_le_of_le_one_left (by norm_num) ((le_div_iff₀ hr).mp hl)

lemma gain (hn : ((2:ℝ)^n)⁻¹ ≤ r) {ξ : Space d}
    (he : joint U Q ξ = joint P P ξ / ((2:ℝ)^n)^d) :
    ‖U.diff ξ‖ ≤ 2 * r^(loss d) * ‖P.diff ξ‖ := by
  have ha : 0 ≤ loss d := by unfold loss; positivity
  have hg := Real.rpow_le_rpow (by positivity) hn ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
    (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  have hu : ‖U.diff ξ‖^2 ≤ joint U Q ξ := le_add_of_nonneg_right (sq_nonneg _)
  refine hu.trans ?_
  have hi : (((2:ℝ)^n)⁻¹^loss d)^2 = (((2:ℝ)^n)^d)⁻¹ := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    rw [loss,div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast,inv_pow]
  rw [he,joint,mul_pow,mul_pow,hi,div_eq_mul_inv]
  nlinarith [show 0 ≤ ‖P.diff ξ‖^2 * (((2:ℝ)^n)^d)⁻¹ by positivity]

def spacing (d k : ℕ) := (2 * √d * 2^(k+1))⁻¹

lemma spacing_pos (d k : ℕ) [NeZero d] : 0 < spacing d k := by
  have := NeZero.pos d
  unfold spacing
  positivity

lemma placement [NeZero d] (hr : 0 < r) (hn : 2^n * r ≤ 2)
    (hu : Good P (spacing d k * r) (fun _ => 2^n * (2^(k+1)*(spacing d k * r)))) :
    Placed P (spacing d k * r) := by
  have hh := mul_pos (spacing_pos d k) hr
  have hd := NeZero.pos d
  have hs : √d * (2^n * (2^(k+1)*(spacing d k * r))) ≤ 1 := by
    unfold spacing
    field_simp
    linarith
  exact ⟨fun x hx => ((hu.left x hx).norm hh.le).trans hs,
    fun x hx => ((hu.right x hx).norm hh.le).trans hs,hu.apart⟩

lemma spacing_small (d k : ℕ) [NeZero d] : (2:ℝ)^(k+1) * spacing d k ≤ 1 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hs : 1 ≤ √d := by simpa using Real.sqrt_le_sqrt hd
  unfold spacing
  have := zero_lt_one.trans_le hs
  field_simp
  linarith

lemma spacing_le (d k : ℕ) [NeZero d] : spacing d k ≤ 1 :=
  (le_mul_of_one_le_left (spacing_pos d k).le (one_le_pow₀ (by norm_num))).trans
    (spacing_small d k)

theorem matched_mesh (d k : ℕ) [NeZero d] (hr : 0 < r) (hu : r ≤ 1) :
    ∃ U : Pair d, Aligned U (spacing d k * r) ∧ Placed U (spacing d k * r) ∧
      ∀ ξ, ‖U.diff ξ‖ ≤ 4 * r^loss d * min 1 ((r*‖ξ‖)^(k+1)) := by
  obtain ⟨n,hl,hh⟩ := resolution hr hu
  have hs := mul_pos (spacing_pos d k) hr
  obtain ⟨P,hm,hP,hF⟩ := differences d hs k
  obtain ⟨U,Q,hU,_,ha,he⟩ := flatten hs.le hP n
  refine ⟨U,(ha hm).1,placement hr hh hU,fun ξ => ?_⟩
  have hk : 2^(k+1) * (spacing d k*r) ≤ r := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hr.le (spacing_small ..)
  have hc : ‖P.diff ξ‖ ≤ (r*‖ξ‖)^(k+1) :=
    (hF ξ).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hk (norm_nonneg ξ)) _)
  have hg : ‖P.diff ξ‖ ≤ 2 := error_le P.l.μ P.r.μ ξ
  refine (gain hl (he ξ)).trans ?_
  have hv : ‖P.diff ξ‖ ≤ 2 * min 1 ((r*‖ξ‖)^(k+1)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (by simpa using hg) (by linarith [norm_nonneg (P.diff ξ)])
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * r^loss d)).trans_eq (by ring)

theorem mesh (d k : ℕ) [NeZero d] (hr : 0 < r) (hu : r ≤ 1) :
    ∃ U : Pair d, Placed U (spacing d k * r) ∧
      ∀ ξ, ‖U.diff ξ‖ ≤ 4 * r^loss d * min 1 ((r*‖ξ‖)^(k+1)) := by
  obtain ⟨U,_,hu,hf⟩ := matched_mesh d k hr hu
  exact ⟨U,hu,hf⟩

end Sharp

end TruthMines.FourierTransport
