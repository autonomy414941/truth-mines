module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DirectedGraphSlab

/-!
# One squared allowance for both sides of a slab split

Use a square summable perturbation in the splitting off a large mode.
The product of the two off-diagonal errors pays for the change of
coordinates on the complement. The remaining diagonal errors are
combined in Euclidean norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two diagonal errors are one-sided. The complementary moment
bounds used with this structure are stated separately. -/
structure Budget (K : Block E) (a N e α d : ℝ) : Prop where
  mode : a ≤ K.p + α
  other : ‖K.D‖ ≤ N + d
  nonneg : 0 ≤ N
  pos : 0 < e
  gap : N + 6*e < a
  square : α^2 + d^2 + ‖K.u‖^2 + ‖K.v‖^2 ≤ e^2

namespace Budget

variable {K : Block E} {a N e α d q : ℝ}

private theorem absorb {c : ℝ} (h : Budget K a N e α d)
    (hc : 0 ≤ c) (hp : 2*e*c ≤ ‖K.u‖*‖K.v‖) :
    (α+c)^2 + (d+c)^2 ≤ e^2 := by
  have he := h.pos
  have hcost : α^2 + d^2 + 4*e*c ≤ e^2 := by
    nlinarith only [h.square, hp, sq_nonneg (‖K.u‖-‖K.v‖)]
  have hc₀ : c ≤ e/4 := by
    apply le_of_mul_le_mul_left _ he
    nlinarith only [hcost, sq_nonneg α, sq_nonneg d]
  have ht : α+d ≤ 1.5*e := by
    nlinarith only [he, h.square, sq_nonneg (α-d), sq_nonneg ‖K.u‖, sq_nonneg ‖K.v‖]
  have hsum : α+d+c ≤ 2*e := by linarith only [ht,hc₀,he]
  nlinarith only [hcost, mul_le_mul_of_nonneg_right hsum hc]

/-- A complementary bound divided by the leading real eigenvalue.
This is applicable to a moment estimate after the same rank-one change. -/
theorem isolate [CompleteSpace E] (h : Budget K a N e α d)
    (hq : 0 ≤ q) (ha : N ≤ q*a) (hs : (1+q^2)*e^2 ≤ (q*a-N)^2) :
    ∃ x : E, K.v + K.D x = K.eigen x • x ∧ 0 < K.eigen x ∧
      N+d+‖K.u‖*‖x‖ ≤ q*K.eigen x := by
  have he := h.pos
  have hN := h.nonneg
  have hα : α ≤ e := by
    nlinarith only [he,h.square,sq_nonneg d,sq_nonneg ‖K.u‖,sq_nonneg ‖K.v‖]
  have hd : d ≤ e := by
    nlinarith only [he,h.square,sq_nonneg α,sq_nonneg ‖K.u‖,sq_nonneg ‖K.v‖]
  have hu : ‖K.u‖ ≤ e := by
    nlinarith only [he,h.square,sq_nonneg α,sq_nonneg d,sq_nonneg ‖K.v‖]
  have hv : ‖K.v‖ ≤ e := by
    nlinarith only [he,h.square,sq_nonneg α,sq_nonneg d,sq_nonneg ‖K.u‖]
  have hp : N+5*e < K.p := by linarith only [h.gap,h.mode,hα]
  have hD : ‖K.D‖ ≤ N+e := by linarith only [h.other,hd]
  obtain ⟨x,hx,hv'⟩ := K.graph (by linarith only [hp,hN,he])
    (by linarith only [hp,hD,hu,hv,he]) (by linarith only [hp,hD,hu,he])
  have hvx : 2*e*‖x‖ ≤ ‖K.v‖ := by
    apply le_trans _ hv'
    exact mul_le_mul_of_nonneg_right (by linarith only [hp,hD,hu,he]) (norm_nonneg _)
  let c := ‖K.u‖ * ‖x‖
  have hxc : 2*e*c ≤ ‖K.u‖*‖K.v‖ := by
    dsimp only [c]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hvx (norm_nonneg _)
  have hcost := h.absorb (by dsimp only [c]; positivity) hxc
  have hz : a - (α+c) ≤ K.eigen x := by
    have hx₀ : -K.u x ≤ c := (neg_le_abs _).trans
      (by rw [← Real.norm_eq_abs]; exact K.u.le_opNorm x)
    unfold Block.eigen
    linarith only [h.mode,hx₀]
  have hz' : α+c ≤ e := by nlinarith only [he,hcost,sq_nonneg (d+c)]
  refine ⟨x,hx,by linarith only [h.gap,hz,hz',he,hN],?_⟩
  have hsq : (d+c+q*(α+c))^2 ≤ (q*a-N)^2 := by
    refine le_trans ?_ hs
    apply le_trans _ (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 1+q^2))
    nlinarith only [sq_nonneg (α+c-q*(d+c))]
  have hlin : d+c+q*(α+c) ≤ q*a-N := by nlinarith only [ha,hsq]
  change N+d+c ≤ _
  linarith only [hlin, mul_le_mul_of_nonneg_left hz hq]

end Budget

end TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlab
