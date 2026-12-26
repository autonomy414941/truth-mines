module

public import TruthMines.Results.TwistDivisors.Contour.Glue

/-! # Simplicity and location of every zero of the glued completion -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V : Profile)

lemma right_conj (i : Twist) {z : ℂ} (hz : inner h < z.re) :
    A.right F V (dual i) (conj z) = conj (A.right F V i z) := by
  rw [right, right,A.side_conj F V i (by unfold lo; linarith [A.inner_pos]),
    A.paired_conj F V i le_rfl A.inner_lt.le, map_mul, exp_conj]

lemma whole_conj (i : Twist) (z : ℂ) :
    A.whole F V (dual i) (conj z) = conj (A.whole F V i z) := by
  by_cases hz : |z.re| < h
  · rw [A.central F V i hz,A.central F V (dual i) (z := conj z) hz,
      middle,middle,both,both,reflected,reflected,← map_neg (starRingEnd ℂ),
      F.dual_phase,A.side_conj F V i (A.strip hz.le),A.side_conj F V (dual i) (A.neg_strip hz.le),
      A.paired_conj F V i A.inner_lt.le le_rfl, map_mul,map_add,map_mul,exp_conj]
  rcases le_abs.mp (not_lt.mp hz) with hl | hr
  · have he := A.inner_lt.trans_le hl
    rw [A.on_right F V i he, A.on_right F V (dual i) (z := conj z) he,A.right_conj F V i he]
  · have he : z.re < -inner h := by linarith [A.inner_lt]
    rw [A.on_left F V i he, A.on_left F V (dual i) (z := conj z) he,← map_neg (starRingEnd ℂ),
      A.right_conj F V (dual i) (z := -z) (by rw [neg_re];linarith), F.dual_phase, map_mul]

lemma middle_zero (i : Twist) {z : ℂ} (hz : |z.re| < h) :
    A.whole F V i z = 0 ↔ A.both F V i z = 0 := by
  rw [A.central F V i hz, middle, mul_eq_zero, or_iff_left (exp_ne_zero _)]

lemma zero_free (i : Twist) {z : ℂ} (hz : 0 < z.re) : A.whole F V i z ≠ 0 := by
  have hn := A.side_ne F V i (z := z) (by unfold lo;linarith)
  by_cases he : z.re < h
  · intro hv
    have hb := (A.middle_zero F V i (by rwa [abs_of_pos hz])).mp hv
    have hr := eq_neg_of_add_eq_zero_right hb
    have ht := A.quotient_lt F V i hz he.le
    rw [quotient,hr,neg_div,div_self hn,norm_neg,norm_one] at ht
    exact lt_irrefl _ ht
  · rw [A.on_right F V i (A.inner_lt.trans_le (not_lt.mp he)),right]
    exact mul_ne_zero hn (exp_ne_zero _)

lemma zero_re (i : Twist) {z : ℂ} (hz : A.whole F V i z = 0) : z.re = 0 := by
  rcases lt_trichotomy z.re 0 with h₁ | h₁ | h₁
  · rw [A.whole_fe] at hz
    exact (mul_ne_zero (norm_pos_iff.mp (by rw [F.unit];exact one_pos))
      (A.zero_free F V (dual i) (z := -z) (by rwa [neg_re,neg_pos])) hz).elim
  · exact h₁
  · exact (A.zero_free F V i h₁ hz).elim

lemma side_deriv_conj (i : Twist) {z : ℂ} (hz : lo < z.re) :
    HasDerivAt (A.side F V (dual i)) (conj (deriv (A.side F V i) z)) (conj z) := by
  refine (A.side_diff F V i hz).hasDerivAt.conj_conj.congr_of_eventuallyEq ?_
  have h₀ : lo < (conj z).re := hz
  filter_upwards [(continuous_re.continuousAt (x := conj z)).eventually (lt_mem_nhds h₀)] with w hw
  simpa only [Function.comp_apply,starRingEnd_self_apply] using A.side_conj F V i (z := conj w) hw

lemma both_simple (i : Twist) {z : ℂ} (hz : z.re = 0) (h₀ : A.both F V i z = 0) :
    deriv (A.both F V i) z ≠ 0 := by
  have hs : |z.re| ≤ h := by rw [hz,abs_zero]; exact A.pos.le
  have hz' := A.strip hs
  have he : conj z = -z := by apply Complex.ext <;> simp [hz]
  have hd := A.side_deriv_conj F V i hz'
  rw [he] at hd
  have hd' : HasDerivAt (A.both F V i)
      (deriv (A.side F V i) z + F.phase i * (conj (deriv (A.side F V i) z) * (-1))) z :=
    (A.side_diff F V i hz').hasDerivAt.add
      ((hd.comp z (hasDerivAt_id' z).neg).const_mul _)
  have hp := A.slope_positive F V i hs
  have hs₀ := A.side_conj F V i hz'
  rw [he] at hs₀
  rw [both,reflected,hs₀] at h₀
  rw [hd'.deriv]
  intro h₁
  have hn := A.side_ne F V i hz'
  have h₂ : logDeriv (A.side F V i) z = -conj (logDeriv (A.side F V i) z) := by
    rw [logDeriv_apply,map_div₀,← neg_div,div_eq_div_iff hn (by simpa using hn)]
    linear_combination conj (A.side F V i z) * h₁ + conj (deriv (A.side F V i) z) * h₀
  have hh := congrArg Complex.re h₂
  rw [neg_re,conj_re] at hh
  linarith

lemma whole_simple (i : Twist) {z : ℂ} (hz : A.whole F V i z = 0) :
    deriv (A.whole F V i) z ≠ 0 := by
  have h₀ := A.zero_re F V i hz
  have hh := A.pos
  have hs : |z.re| < h := by rwa [h₀,abs_zero]
  have he : A.whole F V i =ᶠ[𝓝 z] A.middle F V i := by
    filter_upwards [(continuous_re.abs.continuousAt (x := z)).eventually (gt_mem_nhds hs)] with w hw
    exact A.central F V i hw
  have hb := (A.middle_zero F V i hs).mp hz
  have hd := A.paired_diff F V i A.inner_lt.le le_rfl (z := z) (by linarith) (by linarith)
  rw [he.deriv.eq_of_nhds]
  unfold middle
  rw [((A.both_diff F V i hs.le).hasDerivAt.fun_mul hd.cexp.hasDerivAt).deriv,
    hb, zero_mul,add_zero]
  exact mul_ne_zero (A.both_simple F V i h₀ hb) (exp_ne_zero _)

end TruthMines.Results.TwistDivisors.Boundary.System
