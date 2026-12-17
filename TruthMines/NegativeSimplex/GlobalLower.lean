module

public import TruthMines.NegativeSimplex.Transport
public import TruthMines.NegativeSimplex.Transverse

/-!
# An exponential lower bound uniform in the number of labels
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def rate (t : ℝ) := t/(1-t)
def fee (t : ℝ) := 2*t^2/(1-t^2)

theorem fee_nonneg {t : ℝ} (ht : t^2 < 1) : 0 ≤ fee t :=
  div_nonneg (by positivity) (sub_nonneg.mpr ht.le)

theorem fee_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) : fee t ≤ 3*t^2 := by
  rw [fee, div_le_iff₀ (by nlinarith : 0 < 1-t^2)]
  nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-3*t^2 by nlinarith)]

private theorem charge_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/107) :
    54 * fee t ≤ rate t := by
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 0 < 1-t^2 := by nlinarith
  unfold fee rate
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ t*(1-t) by positivity) (show 0 ≤ 1-107*t by linarith)]

/-- A tangent inequality that allows summation even at zero-mass cells. -/
private theorem exp_tangent {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (b z : ℝ) :
    exp b * (p*(2 + z-b) - 1/q) ≤ q * (p^2 * exp z) := by
  let r := exp ((z-b)/2)
  have he : exp z = exp b * r^2 := by
    unfold r
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have hh : q*p*(2+z-b)-1 ≤ (q*p)^2*r^2 := by
    have hr : 2+z-b ≤ 2*r := by unfold r; linarith [add_one_le_exp ((z-b)/2)]
    linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ q*p by positivity), sq_nonneg (q*p*r-1)]
  rw [he, ← mul_le_mul_iff_right₀ hq, mul_left_comm, mul_sub, mul_one_div, div_self hq.ne']
  linarith only [mul_le_mul_of_nonneg_left hh (exp_pos b).le]

private def budget (q a t b : ℝ) (f : E → ℝ) :=
  mass f * (2-b-fee t*(33+54*a^2)) - (rate t - 54*fee t)*gain f -
    (1+1008*fee t)/q

variable [Nontrivial E]

private theorem Cell.budget_lower {f : E → ℝ} (hf : Cell f) {q a t : ℝ} (h : Scale a q)
    (ht : 0 ≤ t) (hu : t^2 < 1) (b : ℝ) :
    exp b * budget q a t b f ≤ q * cross (-t) f f := by
  have hq := h.qpos
  have hk := fee_nonneg hu
  rcases hf.mass_nonneg.eq_or_lt with hz | hp
  · have hn : 0 ≤ cross (-t) f f := integral_nonneg (fun _ =>
      mul_nonneg (hf.nonneg _) (hf.nonneg _))
    apply le_trans _ (mul_nonneg hq.le hn)
    rw [budget, gain, ← hz, zero_mul, zero_mul, mul_zero, sub_zero, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (neg_nonpos.mpr (by positivity))
  have := hf.law_prob hp
  obtain ⟨P,hP,hQ,hcost⟩ := plan_of_dual IsGaussian.memLp_two_id hf.law_lp (hf.centered_dual h hp)
  have hpP : IsProbabilityMeasure P :=
    ⟨by simpa using hP.measure_preimage (s := Set.univ) MeasurableSet.univ.nullMeasurableSet⟩
  let W := (∫ z, ‖z.2-z.1-center f‖^2 ∂P)
  let L := 9 * (1 + 6*(a^2-‖center f‖^2) + 112 / q / mass f) + 24
  let z := -rate t * ‖center f‖^2 - fee t * L
  have hl : z ≤ -rate t * ‖center f‖^2 - fee t * W :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left hcost hk) _
  have he : budget q a t b f = mass f*(2+z-b)-1/q := by
    unfold budget z L gain
    field_simp
    ring
  rw [he]
  refine (exp_tangent hq hp.le b z).trans (mul_le_mul_of_nonneg_left ?_ hq.le)
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl) (sq_nonneg _)).trans
    (transportation hu hP ht hf hQ)

open Finset
variable {ι : Type*} [Fintype ι] [Nontrivial ι]

theorem Partition.exp_lower {A : ι → E → ℝ} (h : Partition A)
    {a t : ℝ} (ha : Scale a (Fintype.card ι)) (ht : 0 ≤ t) (hu : t ≤ 1/107) :
    exp (-rate t * radiusSq ι - fee t * (1041 + 54*(a^2-radiusSq ι))) ≤
      Fintype.card ι * agreement (-t) A := by
  let q := (Fintype.card ι : ℝ)
  let b := -rate t * radiusSq ι - fee t * (1041 + 54*(a^2-radiusSq ι))
  have hs : 1 ≤ ∑ i, budget q a t b (A i) := by
    have hz : q ≠ 0 := ha.qpos.ne'
    simp only [budget, sum_sub_distrib, ← sum_mul, ← mul_sum, h.mass_sum, sum_const, card_univ,
      nsmul_eq_mul, one_mul]
    rw [show (Fintype.card ι : ℝ) * ((1+1008*fee t)/q) = 1+1008*fee t from mul_div_cancel₀ _ hz]
    have hh := mul_le_mul_of_nonneg_left h.gain_le (sub_nonneg.mpr (charge_le ht hu))
    unfold b
    linarith
  refine (le_mul_of_one_le_right (exp_pos b).le hs).trans ?_
  rw [agreement, mul_sum, mul_sum]
  exact sum_le_sum fun i _ => (h.cell i).budget_lower ha ht (by nlinarith) b
