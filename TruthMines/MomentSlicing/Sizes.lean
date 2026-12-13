module

public import TruthMines.MomentSlicing.Scale

/-!
# Spatial and Lipschitz bounds for the same potential increments
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

open EvenSlicing.Slice

variable {d n k : ℕ} (P : Gauge)

def cap (i : ℕ) := inflation * rateConstant^P.p * P.cost (scale i)

lemma cap_pos (i : ℕ) : 0 < cap P i :=
  mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one inflation_ge)
    (pow_pos (lt_of_lt_of_le zero_lt_one rate_ge) _)) (P.pos (scale_pos i))

lemma cap_ge (i : ℕ) : rateConstant^P.p * P.cost (scale i) ≤ cap P i := by
  rw [cap,mul_assoc]
  have h := rate_ge
  have he := P.pos (scale_pos i)
  exact le_mul_of_one_le_left (by positivity) inflation_ge

lemma increment_cap {i j : ℕ} (a : i ≤ j) (b : j ≤ i+1) :
    slope P j * width j ≤ cap P (i+1) := by
  have hw : width j ≤ inflation * scale (i+1) := by
    unfold width inflation
    linarith [scale_anti a,scale_pos (i+1),scale_step i]
  have he : slope P j ≤ rate P j := by
    unfold rate
    exact le_mul_of_one_le_left (slope_pos ..).le (by linarith [show 0 ≤ (272:ℝ)^P.p by positivity])
  refine (mul_le_mul he hw (width_pos _).le (rate_pos ..).le).trans ?_
  rw [mul_left_comm,cap,mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate_bound P a b) (zero_le_one.trans inflation_ge)

lemma coarse_cap : P.cost 12 ≤ cap P 1 := by
  calc
    _ ≤ 272^P.p * P.cost 12 := le_mul_of_one_le_left (P.nonneg (by norm_num))
      (one_le_pow₀ (by norm_num))
    _ = P.slope 12 * 12 := (P.normalize (by norm_num)).symm
    _ ≤ P.slope 12 * (inflation * scale 1) :=
      mul_le_mul_of_nonneg_left (by norm_num [scale,inflation]) (P.slope_pos (by norm_num)).le
    _ ≤ cap P 1 := by
      rw [mul_left_comm,cap,mul_assoc]
      exact mul_le_mul_of_nonneg_left (coarse_bound P) (zero_le_one.trans inflation_ge)

variable {P} [NeZero d] (A : Slab d n) (E : Envelope d k P)

lemma commutator_size (N : ℕ) {i j : ℕ} (a : i ≤ j) (b : j ≤ i+1) {s : ℝ} (hs : 0 < s)
    (hw : s ≤ width j) (x : Space d) :
    |A.commutator E N j s x| ≤ cap P (i+1) := by
  rw [A.commutator_apply]
  have h : Continuous (fun t : Slab.Draw d s => increment E N j x (Slab.jump t)) := by
    unfold increment
    fun_prop
  refine (abs_integral_le_integral_abs ..).trans ?_
  have he := integral_mono (μ := A.samples s) (compact_int h.abs) (integrable_const (cap P (i+1)))
    (fun t => (increment_size E N x ((Slab.jump_le hs t).trans hw)).trans (increment_cap P a b))
  simpa only [integral_const,probReal_univ,one_smul] using! he

lemma commutator_lip (N : ℕ) {i j : ℕ} (a : i ≤ j) (b : j ≤ i+1) {s : ℝ} (hs : 0 < s)
    (hw : s ≤ width j) (x y : Space d) :
    |A.commutator E N j s x - A.commutator E N j s y| ≤ cap P (i+1) / scale (i+1) * dist x y :=
  (A.commutator_lip E N j hs hw ..).trans <| mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (scale_pos _)).mpr ((rate_bound P a b).trans (cap_ge ..))) dist_nonneg

lemma base_lip (x y : Space d) :
    |A.smooth (scale 0) E.mid x - A.smooth (scale 0) E.mid y| ≤ cap P 1 / scale 1 * dist x y := by
  rw [Slab.smooth_apply,Slab.smooth_apply]
  apply A.average_lip (by fun_prop) (by fun_prop)
  intro t
  have he := mid_global E (x+Slab.jump t) (y+Slab.jump t)
  rw [dist_add_right] at he
  exact he.trans <| mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (scale_pos _)).mpr ((coarse_bound P).trans (cap_ge ..))) dist_nonneg

end TruthMines.MomentSlicing
