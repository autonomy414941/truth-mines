module

public import TruthMines.WeakRelay.Inner

@[expose] public noncomputable section

namespace TruthMines.WeakRelay
open Filter Topology
variable {s u : ℝ}

/-- Natural-log rate region from the destination cut and the auxiliary
receiver bound. The parameter x is the correlation times √s. The
quadratic is (22) in El Gamal, Gohari and Nair at S₁₂ = S₁₃ = s. -/
def secular (s t x L : ℝ) :=
  (1+s)*L^2 - (t*(s-x^2)+s+t+s+2+2*x*Real.sqrt t)*L + (1+s+t+2*x*Real.sqrt t)

def Outer (s t R : ℝ) : Prop :=
  ∃ x L : ℝ, x^2 ≤ s ∧ 0 < L ∧ secular s t x L = 0 ∧
    R ≤ Real.log (1+s+t+2*x*Real.sqrt t)/2 ∧
    R ≤ Real.log ((1+s-x^2)*L)/2

def gapPoly (s u x y : ℝ) :=
  (1+s)*y^2 - ((1+s-x^2)*u^2+2*x)*y - (s-x^2)

theorem sqrt_fourth (u : ℝ) : Real.sqrt (u^4) = u^2 := by
  rw [show u^4 = (u^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

theorem reduced_eq (s u x y : ℝ) :
    secular s (u^4) x (1+u^2*y) = u^4 * gapPoly s u x y := by
  unfold secular gapPoly
  rw [sqrt_fourth]; ring

/-- Above the direct rate the eigenvalue constraint forces the input
correlation to be small. -/
theorem normalize {R : ℝ} (hs : 0 < s) (hu : 0 < u) (h : Outer s (u^4) R)
    (hr : direct s < R) :
    ∃ x y : ℝ, x^2 ≤ s ∧ 0 < y ∧ gapPoly s u x y = 0 ∧
      x^2 ≤ (1+s)*u^2*y ∧
      R - direct s ≤ (u^4+2*x*u^2)/(2*(1+s)) := by
  obtain ⟨x,L,hx,hL,he,h1,h2⟩ := h
  have hm : 0 < 1+s := by linarith
  have hv : 0 < 1+s-x^2 := by linarith
  have hl : 1+s < (1+s-x^2)*L := by
    apply (Real.log_lt_log_iff hm (mul_pos hv hL)).mp
    unfold direct at hr; linarith
  have hL1 : 1 < L := by
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle hv.le]
  let y := (L-1) / u^2
  have hy : 0 < y := div_pos (by linarith) (pow_pos hu _)
  have heq : 1+u^2*y = L := by unfold y; field_simp; ring
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · have hh := reduced_eq s u x y
    rw [heq,he] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)
  · rw [← heq] at hl
    nlinarith only [hl,show 0 ≤ x^2*u^2*y from by positivity]
  rw [sqrt_fourth] at h1
  have hp : 0 < 1+s+u^4+2*x*u^2 := by nlinarith [sq_nonneg (u^2+x)]
  have he' := Real.log_le_sub_one_of_pos (div_pos hp hm)
  rw [Real.log_div hp.ne' hm.ne'] at he'
  have hu' : (1+s+u^4+2*x*u^2)/(1+s)-1 =
      2*((u^4+2*x*u^2)/(2*(1+s))) := by field_simp; ring
  rw [hu'] at he'
  unfold direct
  linarith only [h1,he']

end TruthMines.WeakRelay
