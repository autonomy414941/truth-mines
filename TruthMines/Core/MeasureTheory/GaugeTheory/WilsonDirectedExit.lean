module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlabCycle
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMatchedLimit

/-!
# A non-self-adjoint auxiliary step in the Wilson aspect test

The only power inputs off the large mode are at three and six. The
auxiliary step can be directed. Both oppositely based integrated
relative covariance estimates hold, and the one-sided log budget
for returning to the original isotropic theory is 0.00027.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonSlabExit WilsonBallBridge.Geometry BalancedSeam

namespace DirectedSlab

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The complement is in the original splitting of the directed step.
No diagonalization of the perturbed operator is an input. -/
structure Input (K : Block E) (b : HilbertBasis ι ℝ E) (Q : Pair)
    (a N e α d : ℝ) : Prop extends Budget K a N e α d where
  scalar : N ≤ 0.169*a
  slack : (1+0.169^2)*e^2 ≤ (0.169*a-N)^2
  short : K.Cycle b 3 Q.small
  long : K.Cycle b 6 Q.big
  third : Moment b K.D 3 (N+d)
  sixth : Moment b K.D 6 (N+d)

namespace Input

variable {K : Block E} {b : HilbertBasis ι ℝ E} {Q : Pair} {a N e α d : ℝ}
  [CompleteSpace E] (h : Input K b Q a N e α d)

include h

theorem interval :
    ∃ m : ℝ, 0 < m ∧
      ((1-0.169^3)*m)^2 ≤ Q.small^2 ∧ Q.small^2 ≤ ((1+0.169^3)*m)^2 ∧
      (1-0.169^6)*m^2 ≤ Q.big ∧ Q.big ≤ (1+0.169^6)*m^2 := by
  obtain ⟨z,hz,hZ⟩ := h.toBudget.cycles (by norm_num) h.scalar h.slack
  have hs := abs_le.mp (hZ b 3 Q.small h.short h.third)
  have hl := abs_le.mp (hZ b 6 Q.big h.long h.sixth)
  rw [mul_pow] at hs hl
  refine ⟨z^3,by positivity,?_,?_,?_,?_⟩
  · exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (by positivity))
      (by linarith only [hs.1]) 2
  · exact pow_le_pow_left₀ Q.s.le (by linarith only [hs.2]) 2
  · linarith only [hl.1]
  · linarith only [hl.2]

theorem ratio : Q.small^2 / Q.big ≤ (1+0.169^3)/(1-0.169^3) := by
  obtain ⟨m,hm,_,hs,hl,_⟩ := h.interval
  rw [div_le_iff₀ Q.b, div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 1-0.169^3)]
  linarith only [hs,hl]

theorem gates {X : Type*} [MeasurableSpace X] {μ : _root_.MeasureTheory.Measure X}
    {F G F' G' : X → ℝ} {c t : ℝ} (hf : Four μ F G F' G' (Q.small^2) Q.big)
    (hc : 0 < c) (ht : 0 < t) :
    |relative μ F G (gate F F' c) (gate G G' t)| ≤ 0.004851 ∧
    |relative μ F G' (gate F F' c) (gate G' G t)| ≤ 0.004851 := by
  obtain ⟨m,hm,hs,hs',hl,hl'⟩ := h.interval
  rw [hf.opposite hc ht, abs_neg, and_self, abs_le, hf.lower_iff hc ht, hf.upper_iff hc ht]
  constructor
  · linarith only [hs,hl',sq_nonneg m]
  · linarith only [hs',hl,sq_nonneg m]

theorem test {M s : ℕ} [NeZero s] {β f : ℝ}
    (hm : Match (triple.pair M β s) Q f) (hf : f ≤ 0.00027) :
    MatchedAspect.Test M β s := by
  apply MatchedAspect.Test.of_match hm h.ratio
  have he := (Real.exp_le_exp.mpr hf).trans
    (Real.exp_bound' (x := 0.00027) (by norm_num) (by norm_num) (n := 4) (by decide))
  apply (mul_le_mul_of_nonneg_left he (by norm_num :
    (0:ℝ) ≤ (1+0.169^3)/(1-0.169^3))).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

end Input

end DirectedSlab

end TruthMines.Core.MeasureTheory.GaugeTheory
