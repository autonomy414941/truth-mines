module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFourSpan

/-!
# Two Wilson schedules with certified sizes and conditional exits

For each grid one still needs the displayed log ratio inequality on
its nodes. An auxiliary pair and the two-cut covariance can be chosen
separately at each node.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect

open DeletedSpin DeletedSpin.Bounds WilsonSlabExit BalancedSeam WilsonBallBridge.Geometry

/-- Three grids on the original boxes, totaling 2622 cells. -/
theorem face_grids :
    Nonempty (Schedule 1 1.08 1.55 0.003 179) ∧
    Nonempty (Schedule 2 1.55 2.20 0.004 737) ∧
    Nonempty (Schedule 4 2.20 2.48 0.004 1706) := by
  have h₁ := change_span 1 (by norm_num) (by norm_num) (by norm_num)
    lower108 (by norm_num) (by norm_num) upper155
  have h₂ := change_span 2 (by norm_num) (by norm_num) (by norm_num)
    lower155 (by norm_num) (by norm_num) upper220
  have h₃ := change_span 4 (by norm_num) (by norm_num) (by norm_num)
    lower220 (by norm_num) (by norm_num) upper248
  exact ⟨schedule_of_span (by norm_num) (by norm_num) (by decide) h₁ (by norm_num),
    schedule_of_span (by norm_num) (by norm_num) (by decide) h₂ (by norm_num),
    schedule_of_span (by norm_num) (by norm_num) (by decide) h₃ (by norm_num)⟩

/-- A separate scale at the top end. This schedule has 3427 cells. -/
theorem split_grids :
    Nonempty (Schedule 1 1.09 1.55 0.003 177) ∧
    Nonempty (Schedule 2 1.55 2.20 0.004 737) ∧
    Nonempty (Schedule 4 2.20 2.44 0.004 1569) ∧
    Nonempty (Schedule 5 2.44 2.48 0.004 944) := by
  have h₁ := change_span 1 (by norm_num) (by norm_num) (by norm_num)
    lower109 (by norm_num) (by norm_num) upper155
  have h₃ := change_span 4 (by norm_num) (by norm_num) (by norm_num)
    lower220 (by norm_num) (by norm_num) upper244
  have h₄ := change_span 5 (by norm_num) (by norm_num) (by norm_num)
    lower244 (by norm_num) (by norm_num) upper248
  exact ⟨schedule_of_span (by norm_num) (by norm_num) (by decide) h₁ (by norm_num),face_grids.2.1,
    schedule_of_span (by norm_num) (by norm_num) (by decide) h₃ (by norm_num),
    schedule_of_span (by norm_num) (by norm_num) (by decide) h₄ (by norm_num)⟩

variable {s n : ℕ} [NeZero s] {β δ a b f x : ℝ}

/-- The interpolation reserve and the perturbation cost are additive. -/
def Node (s : ℕ) [NeZero s] (β δ : ℝ) : Prop :=
  logRatio s β ≤ Real.log (1.004975^2) - δ

theorem Node.of_pair {Q : Pair} (hm : Match (triple.pair 2 β s) Q f)
    (hr : Q.small^2/Q.big ≤ x)
    (hb : x * Real.exp (f+δ) ≤ 1.004975^2) : Node s β δ := by
  have hx := (div_pos (pow_pos Q.s 2) Q.b).trans_le hr
  have h := Real.log_le_log (mul_pos hx (Real.exp_pos (f+δ))) hb
  rw [Real.log_mul hx.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  have ht : logRatio s β ≤ Q.excess + f := hm.transport
  exact ht.trans (by
    unfold Pair.excess
    have he := Real.log_le_log (div_pos (pow_pos Q.s 2) Q.b) hr
    linarith)

theorem Node.of_gates {X : Type*} [MeasurableSpace X] {μ : _root_.MeasureTheory.Measure X}
    {F G F' G' : X → ℝ} {c d : ℝ} {Q : Pair} (hm : Match (triple.pair 2 β s) Q f)
    (h : Four μ F G F' G' (Q.small^2) Q.big) (hc : 0 < c) (hd : 0 < d)
    (hx : x < 1) (hcov : relative μ F G (gate F F' c) (gate G G' d) ≤ x)
    (hb : (1+x)/(1-x) * Real.exp (f+δ) ≤ 1.004975^2) : Node s β δ :=
  .of_pair hm (h.ratio hc hd hx hcov) hb

def Checked (g : Schedule s a b δ n) : Prop :=
  ∀ i, i ≤ n → Node s (g.node i) δ

theorem Checked.test {g : Schedule s a b δ n} (h : Checked g)
    (ha : a ≤ β) (hb : β ≤ b) : Test 2 β s :=
  test_of_schedule g h ha hb

/-- Sufficient conditions for a common gap of 0.001104 at every
coupling of the four windows. The node checks are hypotheses. -/
theorem split_exit
    {g₁ : Schedule 1 1.09 1.55 0.003 177} {g₂ : Schedule 2 1.55 2.20 0.004 737}
    {g₃ : Schedule 4 2.20 2.44 0.004 1569} {g₄ : Schedule 5 2.44 2.48 0.004 944}
    (h₁ : Checked g₁) (h₂ : Checked g₂) (h₃ : Checked g₃) (h₄ : Checked g₄)
    (ha : 1.09 ≤ β) (hb : β ≤ 2.48) :
    ∃ t : ℕ, ∃ ht : NeZero t, @Test 2 β t ht ∧ t ≤ 5 := by
  rcases le_total β 1.55 with p | p
  · exact ⟨1,inferInstance,h₁.test ha p,by decide⟩
  rcases le_total β 2.20 with q | q
  · exact ⟨2,inferInstance,h₂.test p q,by decide⟩
  rcases le_total β 2.44 with r | r
  · exact ⟨4,inferInstance,h₃.test q r,by decide⟩
  exact ⟨5,inferInstance,h₄.test r hb,by decide⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.MatchedAspect
