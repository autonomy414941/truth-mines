module
public import TruthMines.Results.DistributedReadoutBarrier.TradeInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Between the roots, the two polynomials have opposite signs. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Trade

open Real Corner

variable {n : ℕ} {A B x y s p q : ℝ}

private theorem f_mono (r : Roots A B p q) (hx : 0 < x) (h : x < y) :
    f A B x < f A B y := by
  have h1 := pow_lt_pow_left₀ h hx.le (by decide : 3 ≠ 0)
  have h2 := pow_le_pow_left₀ hx.le h.le 2
  unfold f
  linarith only [mul_lt_mul_of_pos_left h1 r.ap,mul_le_mul_of_nonneg_left h2 r.bp.le]

private theorem g_mono (r : Roots A B p q) (hx : 0 < x) (h : x < y) :
    g A B x < g A B y := by
  have h2 := pow_le_pow_left₀ hx.le h.le 2
  unfold g
  linarith only [mul_lt_mul_of_pos_left h r.ap,mul_le_mul_of_nonneg_left h2 r.bp.le]

private theorem f_ge (r : Roots A B p q) (h1 : p ≤ x) : 0 ≤ f A B x := by
  rcases h1.eq_or_lt with rfl | h
  · exact r.fp.ge
  · exact r.fp.ge.trans (f_mono r r.p0 h).le

private theorem g_ge (r : Roots A B p q) (h1 : q ≤ x) : 0 ≤ g A B x := by
  rcases h1.eq_or_lt with rfl | h
  · exact r.gq.ge
  · exact r.gq.ge.trans (g_mono r r.q0 h).le

private theorem zeros (r : Roots A B p q) (hn : p ≠ q) (h0 : 0 < x)
    (hf : f A B x = 0) (hg : g A B x = 0) : False := by
  have hp : p = x := by
    rcases lt_trichotomy p x with h | h | h
    · linarith only [f_mono r r.p0 h,hf,r.fp]
    · exact h
    · linarith only [f_mono r h0 h,hf,r.fp]
  apply hn
  rw [hp]
  rcases lt_trichotomy x q with h | h | h
  · linarith only [g_mono r h0 h,hg,r.gq]
  · exact h
  · linarith only [g_mono r r.q0 h,hg,r.gq]

private theorem interval_sign (r : Roots A B p q) (hx : x ∈ Set.uIcc p q) :
    (0 ≤ f A B x ∧ g A B x ≤ 0) ∨ (0 ≤ g A B x ∧ f A B x ≤ 0) := by
  have h0 := (r.inside hx).1
  rcases Set.mem_uIcc.mp hx with h | h
  · refine Or.inl ⟨f_ge r h.1,?_⟩
    rcases h.2.eq_or_lt with rfl | h'
    · exact r.gq.le
    · exact (g_mono r h0 h').le.trans r.gq.le
  · refine Or.inr ⟨g_ge r h.1,?_⟩
    rcases h.2.eq_or_lt with rfl | h'
    · exact r.fp.le
    · exact (f_mono r h0 h').le.trans r.fp.le

private theorem denom (r : Roots A B p q) (hn : p ≠ q) (hx : x ∈ Set.uIcc p q) :
    f A B x - g A B x ≠ 0 := by
  intro he
  apply zeros r hn (r.inside hx).1 <;> rcases interval_sign r hx with h | h <;> linarith

@[expose] public def interpolant (A B x : ℝ) := x * f A B x / (f A B x - g A B x)

public theorem path (r : Roots A B p q) (hn : p ≠ q) :
    ContinuousOn (interpolant A B) (Set.uIcc p q) ∧
    interpolant A B p = 0 ∧ interpolant A B q = q ∧
    ∀ x ∈ Set.uIcc p q,
      0 ≤ interpolant A B x ∧ interpolant A B x ≤ x ∧
      2*B*(1-x^2) = A*(2*x^3+(1-2*x^2)*interpolant A B x) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold interpolant
    apply ContinuousOn.div
    · unfold f; fun_prop
    · unfold f g; fun_prop
    · exact fun _ h => denom r hn h
  · simp [interpolant,r.fp]
  · have hq := denom r hn Set.right_mem_uIcc
    rw [r.gq,sub_zero] at hq
    rw [interpolant,r.gq,sub_zero,mul_div_cancel_right₀ _ hq]
  intro x hx
  have h0 := (r.inside hx).1
  have he := denom r hn hx
  have hb : 0 ≤ interpolant A B x ∧ interpolant A B x ≤ x := by
    unfold interpolant
    rcases lt_or_gt_of_ne he with h | h
    · rw [le_div_iff_of_neg h,div_le_iff_of_neg h]
      rcases interval_sign r hx with hs | hs
      · linarith
      · constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos h0.le hs.2,
          mul_nonneg h0.le hs.1]
    · rw [le_div_iff₀ h,div_le_iff₀ h]
      rcases interval_sign r hx with hs | hs
      · constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos h0.le hs.2,
          mul_nonneg h0.le hs.1]
      · linarith
  refine ⟨hb.1,hb.2,?_⟩
  unfold interpolant
  field_simp
  unfold f g
  ring

end Trade

end
end TruthMines.Results.DistributedReadoutBarrier
