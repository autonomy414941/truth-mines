module

public import TruthMines.RamseyPriceBarrier.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From published price tests to the zero-score inequality

See the one-column and two-column tests in §3 of Sukhatankar's
*A proposed diagonal Ramsey bound below three*, and the normalized parameters
of Grenfell's profile criterion. Only the scalar consequences needed by
the barrier are imposed. In particular these conditions are on how the
prices are proved admissible, not on combinatorial admissibility alone.
-/

@[expose] public section

open Real Set

namespace TruthMines.RamseyPriceBarrier

/-- The probability cap at a column of weight μ, price a and degree d. -/
noncomputable def cap (w μ a d : ℝ) : ℝ := exp (-(a+μ*log d)/w)

/-- The regular and jump scores can all be zero, with the colour a
single coin. This predicate asks for exclusion even on just the
interior of the two cap constraints. -/
def ExcludesCoin (D E : ℝ) : Prop :=
  ¬ ∃ t ∈ Icc (0 : ℝ) 1, t < D ∧ 1-t < E

/-- Permit arbitrary cap overestimates D,E and any calibration between
the fitting thresholds and the two actual degrees. No upper comparison
with the actual degree is required for a dummy column. -/
def LawTest (w u a c p q d : ℝ) : Prop :=
  ∃ r s D E : ℝ, p ≤ r ∧ r ≤ d ∧ q ≤ s ∧ (0 < u → s ≤ 1-d) ∧
    cap w 1 a r ≤ D ∧ cap w u c s ≤ E ∧ ExcludesCoin D E

/-- The one-column formulas (allowing price inflation). The lower
estimate U on the expectation of the minimum must hold at the
identically zero regular entry. This gives both upper bounds on U.
The term J - wΔ in the blue price is (1-α) J + α K. -/
def OneTest (w a c p : ℝ) : Prop :=
  ∃ ξ U ζ J K : ℝ, ξ ∈ Ioo (0 : ℝ) 1 ∧ 0 < U ∧ U ≤ 1 ∧ U ≤ exp ζ ∧
    0 ≤ J ∧ 0 ≤ K ∧ -log p - w*log ((1-ξ)*U) ≤ a ∧
    (1-0.85*(1-ξ))*J + 0.85*(1-ξ)*K + w*ζ - w*log (ξ*U) ≤ c

variable {w u a c p q d : ℝ}

private theorem cap_mono {r d : ℝ} (hw : 0 < w) (hu : 0 ≤ u) (hp : 0 < r)
    (hd : r ≤ d) (a : ℝ) : cap w u a d ≤ cap w u a r := by
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg
    (add_le_add_right (mul_le_mul_of_nonneg_left (log_le_log hp hd) hu) _)) hw.le

theorem LawTest.bound (hw : 0 < w) (hu : 0 ≤ u) (hp : 0 < p) (hq : 0 < q)
    (h : LawTest w u a c p q d) : cap w 1 a d + cap w u c (1-d) ≤ 1 := by
  obtain ⟨r,s,D,E,hr,hr',hs,hs',hD,hE,hcoin⟩ := h
  have ha := (cap_mono hw zero_le_one (hp.trans_le hr) hr' a).trans hD
  have hc : cap w u c (1-d) ≤ E := by
    rcases hu.eq_or_lt with he | he
    · simpa only [← he, cap, zero_mul] using hE
    · exact (cap_mono hw hu (hq.trans_le hs) (hs' he) c).trans hE
  apply (add_le_add ha hc).trans
  by_contra! h
  have h₁ : 0 < D := (exp_pos _).trans_le ha
  have h₂ : 0 < E := (exp_pos _).trans_le hc
  have ht := add_pos h₁ h₂
  refine hcoin ⟨D/(D+E), ⟨div_nonneg h₁.le ht.le,
    (div_le_one ht).mpr (by linarith)⟩, (div_lt_self h₁ h), ?_⟩
  rw [show 1-D/(D+E) = E/(D+E) by
    rw [sub_eq_iff_eq_add, ← add_div, add_comm, div_self ht.ne']]
  exact div_lt_self h₂ h

theorem OneTest.bound (hw : 0 < w) (hp : 0 < p) (hd : p ≤ d)
    (h : OneTest w a c p) : cap w 1 a d + cap w 0 c (1-d) ≤ 1 := by
  obtain ⟨ξ,U,ζ,J,K,hξ,hU,hU₁,hU₂,hJ,hK,ha,hc⟩ := h
  have he := sub_pos.mpr hξ.2
  have hl := hξ.1
  have h₁ : cap w 1 a p ≤ (1-ξ)*U := by
    rw [cap, one_mul, ← le_log_iff_exp_le (mul_pos he hU), div_le_iff₀ hw]
    linarith
  have h₂ : cap w 0 c (1-d) ≤ ξ := by
    rw [cap, zero_mul, add_zero, ← le_log_iff_exp_le hl, div_le_iff₀ hw]
    rw [Real.log_mul hl.ne' hU.ne'] at hc
    have h₃ := (log_le_iff_le_exp hU).mpr hU₂
    have h₄ := mul_nonneg (show 0 ≤ 1-0.85*(1-ξ) by linarith) hJ
    have h₅ := mul_nonneg (show 0 ≤ 0.85*(1-ξ) by positivity) hK
    linarith only [hc, mul_le_mul_of_nonneg_left h₃ hw.le, h₄, h₅]
  linarith only [cap_mono hw zero_le_one hp hd a, h₁, h₂,
    mul_le_mul_of_nonneg_left hU₁ he.le]

end TruthMines.RamseyPriceBarrier
