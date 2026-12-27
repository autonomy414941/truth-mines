module

public import TruthMines.Results.VacuumCurvatureContinuation.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted integral for temporal parallel transport -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Time

def weight (d t : ℝ) := (-t)^d

def load (f : ℝ → ℝ) (u : ℝ) := weight (-1/4) u * f u

def bank (R c : ℝ) (f : ℝ → ℝ) (t : ℝ) := c + total R (load f) t

def envelope (R c : ℝ) (f : ℝ → ℝ) (t : ℝ) := weight (-3/4) t * bank R c f t

variable {R c d t : ℝ} {f : ℝ → ℝ}

theorem weight_pos (ht : t < 0) (d : ℝ) : 0 < weight d t :=
  Real.rpow_pos_of_pos (neg_pos.mpr ht) d

theorem weight_cont (R d : ℝ) : ContinuousOn (weight d) (span R) :=
  continuousOn_id.neg.rpow_const fun _ ht => .inl (neg_pos.mpr ht.2).ne'

theorem weight_mul (ht : t < 0) (a b : ℝ) :
    weight a t * weight b t = weight (a+b) t :=
  (Real.rpow_add (neg_pos.mpr ht) a b).symm

theorem weight_time (ht : t < 0) (d : ℝ) : (-t) * weight d t = weight (d+1) t := by
  rw [← weight_mul ht, mul_comm]
  simp [weight]

theorem weight_diff (ht : t < 0) (d : ℝ) :
    HasDerivAt (weight d) (-d * weight (d-1) t) t := by
  unfold weight
  simpa only [Pi.neg_apply,neg_mul,one_mul] using
    ((hasDerivAt_id' t).neg.rpow_const (p := d) (.inl (neg_pos.mpr ht).ne'))

theorem Budget.load_cont (h : Budget R f) : ContinuousOn (load f) (span R) :=
  (weight_cont _ _).mul h.smooth

theorem Budget.bank_cont (h : Budget R f) : ContinuousOn (bank R c f) (span R) :=
  (total_cont h.load_cont).const_add _

theorem Budget.env_cont (h : Budget R f) : ContinuousOn (envelope R c f) (span R) :=
  (weight_cont _ _).mul h.bank_cont

theorem Budget.bank_nn (h : Budget R f) (hc : 0 ≤ c) (ht : t ∈ span R) :
    0 ≤ bank R c f t :=
  add_nonneg hc (total_nn (fun u hu =>
    mul_nonneg (weight_pos hu.2 _).le (h.sign u hu)) ht)

theorem Budget.env_nn (h : Budget R f) (hc : 0 ≤ c) (ht : t ∈ span R) :
    0 ≤ envelope R c f t :=
  mul_nonneg (weight_pos ht.2 _).le (h.bank_nn hc ht)

theorem env_scale (ht : t < 0) (R c : ℝ) (f : ℝ → ℝ) :
    (-t)*envelope R c f t = weight (1/4) t * bank R c f t := by
  rw [envelope,← mul_assoc,weight_time ht];norm_num

theorem Budget.env_diff (h : Budget R f) (ht : t ∈ span R) (c : ℝ)
    (u : ℝ) (hu : u ∈ Ioo (-R) t) :
    HasDerivAt (fun s => weight (1/4) s * bank R c f s)
      (f u - (1/4)*envelope R c f u) u := by
  have hu' := hu.2.trans ht.2
  have hb : HasDerivAt (bank R c f) (load f u) u :=
    (primitive_deriv (h.load_cont.mono (earlier ht)) hu).const_add c
  apply ((weight_diff hu' (1/4)).mul hb).congr_deriv
  rw [load,← mul_assoc (weight (1/4) u), weight_mul hu']
  norm_num [envelope,show weight 0 u = 1 by simp [weight]]
  ring

theorem Budget.hardy (h : Budget R f) (hc : 0 ≤ c) : Budget R (envelope R c f) := by
  refine ⟨h.positive,h.env_cont,fun _ ht => h.env_nn hc ht,?_⟩
  obtain ⟨B,hB⟩ := h.finite
  refine ⟨4*(B + weight (1/4) (-R) * c),fun t ht => ?_⟩
  have hi := local_int (h.env_cont (c := c)) ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((weight_cont _ _).mul (h.bank_cont (c := c))).mono (earlier ht))
    (h.env_diff ht c) ((local_int h.smooth ht).sub (hi.const_mul (1/4)))
  rw [intervalIntegral.integral_sub (local_int h.smooth ht) (hi.const_mul _),
    intervalIntegral.integral_const_mul] at he
  have hb : bank R c f (-R) = c := by simp [bank,total]
  simp only [Pi.mul_apply,hb] at he
  have hn := mul_nonneg (weight_pos ht.2 (1/4)).le (h.bank_nn hc ht)
  unfold total at *
  linarith [hB t ht]

end Time

end TruthMines.Results.VacuumCurvatureContinuation
