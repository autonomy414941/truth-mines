module

public import TruthMines.Results.TwistDivisors.Contour.Shift

/-! # Gluing an entire solution to the functional equation -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V : Profile)

def both (i : Twist) (z : ℂ) := A.side F V i z + A.reflected F V i z
def middle (i : Twist) (z : ℂ) := A.both F V i z * cexp (A.paired F V h i z)
def right (i : Twist) (z : ℂ) := A.side F V i z * cexp (A.paired F V (inner h) i z)

/-- The completion in the centered variable. On both overlaps,
the additive jump of the Cauchy integral supplies the reflected summand. -/
def whole (i : Twist) (z : ℂ) :=
  if |z.re| < h then A.middle F V i z
  else if 0 < z.re then A.right F V i z
  else F.phase i * A.right F V (dual i) (-z)

lemma central (i : Twist) {z : ℂ} (hz : |z.re| < h) :
    A.whole F V i z = A.middle F V i z := ite_eq_left hz

lemma both_fe (i : Twist) (z : ℂ) :
    A.both F V i z = F.phase i * A.both F V (dual i) (-z) := by
  simp only [both,reflected,dual_dual,neg_neg,mul_add,← mul_assoc,F.cancel,one_mul]
  exact add_comm _ _

lemma middle_fe (i : Twist) (z : ℂ) :
    A.middle F V i z = F.phase i * A.middle F V (dual i) (-z) := by
  rw [middle,middle,A.paired_dual,← mul_assoc,← A.both_fe]

lemma whole_fe (i : Twist) (z : ℂ) :
    A.whole F V i z = F.phase i * A.whole F V (dual i) (-z) := by
  rw [whole,whole,neg_re,abs_neg]
  by_cases hz : |z.re| < h
  · rw [ite_eq_left hz,ite_eq_left hz,A.middle_fe]
  rw [ite_eq_right hz,ite_eq_right hz]
  by_cases hw : 0 < z.re
  · rw [ite_eq_left hw,ite_eq_right (by linarith : ¬0 < -z.re),dual_dual,neg_neg,← mul_assoc,F.cancel,one_mul]
  · have h₀ : 0 < -z.re := by rw [abs_of_nonpos (not_lt.mp hw)] at hz; linarith [A.pos]
    rw [ite_eq_right hw,ite_eq_left h₀]

lemma glue (i : Twist) {z : ℂ} (hl : inner h < z.re) (hr : z.re < h) :
    A.right F V i z = A.middle F V i z := by
  have hz := A.inner_pos.trans hl
  rw [right, middle,A.between F V i hl hr,exp_add, mul_comm (cexp _),← mul_assoc,jump,
    exp_log (slitPlane_ne_zero (LocalTheory.slit (A.quotient_lt F V i hz hr.le))),
    mul_add, mul_one, quotient, mul_div_cancel₀ _ (A.side_ne F V i
      (A.strip (by rw [abs_of_pos hz];exact hr.le)))]
  rfl

lemma on_right (i : Twist) {z : ℂ} (hz : inner h < z.re) :
    A.whole F V i z = A.right F V i z := by
  have h₀ := A.inner_pos.trans hz
  rw [whole,abs_of_pos h₀,ite_eq_left h₀]
  split
  · exact (A.glue F V i hz ‹_›).symm
  · rfl

lemma on_left (i : Twist) {z : ℂ} (hz : z.re < -inner h) :
    A.whole F V i z = F.phase i * A.right F V (dual i) (-z) := by
  rw [A.whole_fe,A.on_right F V (dual i) (z := -z) (by rw [neg_re]; linarith)]

lemma on_far_right (i : Twist) {z : ℂ} (hz : h < z.re) :
    A.whole F V i z = F.factor i z * cexp (A.adjustment V i z + A.paired F V h i z) := by
  rw [A.on_right F V i (A.inner_lt.trans hz),right, A.outside F V i hz, side,exp_add,mul_assoc]

lemma both_diff (i : Twist) {z : ℂ} (hz : |z.re| ≤ h) :
    DifferentiableAt ℂ (A.both F V i) z :=
  (A.side_diff F V i (A.strip hz)).add
    (((A.side_diff F V (dual i) (A.neg_strip hz)).comp z differentiableAt_id.neg).const_mul _)

lemma middle_diff (i : Twist) {z : ℂ} (hz : |z.re| < h) :
    DifferentiableAt ℂ (A.middle F V i) z := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hz
  exact (A.both_diff F V i hz.le).mul
    (A.paired_diff F V i A.inner_lt.le le_rfl hb.ne (by linarith)).cexp

lemma right_diff (i : Twist) {z : ℂ} (hz : inner h < z.re) :
    DifferentiableAt ℂ (A.right F V i) z := by
  have hh := A.inner_pos
  exact (A.side_diff F V i (by unfold lo;linarith)).mul
    (A.paired_diff F V i le_rfl A.inner_lt.le hz.ne' (by linarith)).cexp

lemma whole_entire (i : Twist) : Differentiable ℂ (A.whole F V i) := by
  intro z
  by_cases hz : |z.re| < h
  · refine (A.middle_diff F V i hz).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_re.abs.continuousAt (x := z)).eventually (gt_mem_nhds hz)] with w hw
    exact A.central F V i hw
  rcases le_abs.mp (not_lt.mp hz) with hl | hr
  · have hz' := A.inner_lt.trans_le hl
    refine (A.right_diff F V i hz').congr_of_eventuallyEq ?_
    filter_upwards [(continuous_re.continuousAt (x := z)).eventually (lt_mem_nhds hz')] with w hw
    exact A.on_right F V i hw
  · have hz' : z.re < -inner h := by linarith [A.inner_lt]
    have hd := A.right_diff F V (dual i) (z := -z) (by rw [neg_re];linarith)
    refine ((hd.comp z differentiableAt_id.neg).const_mul (F.phase i)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_re.continuousAt (x := z)).eventually (gt_mem_nhds hz')] with w hw
    exact A.on_left F V i hw

end TruthMines.Results.TwistDivisors.Boundary.System
