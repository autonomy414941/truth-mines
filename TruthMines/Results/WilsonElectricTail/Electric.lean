module

public import TruthMines.Results.WilsonElectricTail.Statement
public import TruthMines.Results.WilsonElectricTail.Density
public import TruthMines.Results.WilsonElectricTail.Factorial

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

open Real

theorem Box.prob_pos (B : Box) {b : ℝ} (hb : 0 < b) (n : ℕ) : 0 < B.prob b n :=
  (show 0 < lowerSize b n by unfold lowerSize; positivity).trans_le
    (B.bounds hb le_rfl n).2.1

theorem Box.prob_sum (B : Box) {b : ℝ} (hb : 0 < b) : HasSum (B.prob b) 1 := by
  let f := density B.dh b (B.exterior_rp hb.le) B.regular
  have hz := (B.bounds hb le_rfl 0).1
  have he (n) : moment f n / B.Z b = B.prob b n := by
    rw [show moment f n = _ from
      density_moment B.dh b (B.exterior_rp hb.le) B.regular n]
    rfl
  have hn (n) : 0 ≤ moment f n := by
    have e := (B.prob_pos hb n).le
    rw [← he, le_div_iff₀ hz, zero_mul] at e
    exact e
  have h1 : f 1 = B.Z b := density_one B.dh b (B.exterior_rp hb.le) B.regular
  have h := (sum_moments f hn).div_const (B.Z b)
  simp only [he, h1, div_self hz.ne'] at h
  exact h

theorem tail_result : Claim.electricTail := by
  intro B b hb
  refine ⟨(B.bounds hb le_rfl 0).1,B.prob_pos hb,B.prob_sum hb,?_⟩
  intro n hn hbn
  have hR := (one_le_div hb).mpr hbn
  obtain ⟨_,hl,hu⟩ := B.bounds hb hR n
  have ep : 0 < lowerSize b n := by unfold lowerSize; positivity
  dsimp only
  constructor
  · linarith [log_le_log ep hl, lower_log hb n hn]
  · linarith [log_le_log (B.prob_pos hb n) hu, upper_log hb n hn]

end TruthMines.Results.WilsonElectricTail
