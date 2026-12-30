module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Trade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Two polynomial roots enclose all the required values of the endpoint attenuation. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Trade

open Real Corner

variable {n : ℕ} {A B x y s p q : ℝ}

@[expose] public def f (A B x : ℝ) := 2*A*x^3 - 2*B*(1-x^2)
@[expose] public def g (A B x : ℝ) := A*x - 2*B*(1-x^2)

public structure Roots (A B p q : ℝ) : Prop where
  ap : 0 < A
  bp : 0 < B
  p0 : 0 < p
  p1 : p < 1
  q0 : 0 < q
  q1 : q < 1
  fp : f A B p = 0
  gq : g A B q = 0

public theorem roots (ha : 0 < A) (hb : 0 < B) : ∃ p q, Roots A B p q := by
  have hf : Continuous (f A B) := by unfold f; fun_prop
  have hg : Continuous (g A B) := by unfold g; fun_prop
  have f0 : f A B 0 < 0 := by unfold f; nlinarith
  have f1 : 0 < f A B 1 := by unfold f; nlinarith
  have g0 : g A B 0 < 0 := by unfold g; nlinarith
  have g1 : 0 < g A B 1 := by unfold g; nlinarith
  obtain ⟨p,hp,hp'⟩ := intermediate_value_Ioo zero_le_one hf.continuousOn
    (show 0 ∈ Set.Ioo (f A B 0) (f A B 1) from ⟨f0,f1⟩)
  obtain ⟨q,hq,hq'⟩ := intermediate_value_Ioo zero_le_one hg.continuousOn
    (show 0 ∈ Set.Ioo (g A B 0) (g A B 1) from ⟨g0,g1⟩)
  exact ⟨p,q,ha,hb,hp.1,hp.2,hq.1,hq.2,hp',hq'⟩

public theorem Roots.inside (r : Roots A B p q) (hx : x ∈ Set.uIcc p q) : 0 < x ∧ x < 1 := by
  rcases Set.mem_uIcc.mp hx with h | h
  · exact ⟨r.p0.trans_le h.1,h.2.trans_lt r.q1⟩
  · exact ⟨r.q0.trans_le h.1,h.2.trans_lt r.p1⟩

private theorem large_p (r : Roots A B p q) (hw : A ≤ 2*B) : 1-p^2 ≤ p := by
  have h1 : 0 < 1-p^2 := by nlinarith only [r.p0,r.p1]
  have he := r.fp
  unfold f at he
  have h2 : 1-p^2 ≤ 2*p^3 := by
    apply le_of_mul_le_mul_left _ r.ap
    linarith only [he,mul_le_mul_of_nonneg_right hw h1.le]
  by_contra! h
  have h3 : 2*p^2 ≤ 1 := by
    by_contra! hp
    have hp1 : 1/2 < p := by nlinarith only [hp,r.p0]
    linarith
  linarith only [h,h2,mul_le_mul_of_nonneg_right h3 r.p0.le]

private theorem large_q (r : Roots A B p q) (hw : A ≤ 2*B) : 1-q^2 ≤ q := by
  have he := r.gq
  unfold g at he
  apply le_of_mul_le_mul_left _ r.ap
  linarith only [he,mul_le_mul_of_nonneg_right hw (by nlinarith only [r.q0,r.q1] : 0 ≤ 1-q^2)]

public theorem Roots.threshold (r : Roots A B p q) (hx : x ∈ Set.uIcc p q)
    (hw : A ≤ 2*B) : A*(1-x^2) ≤ 2*B*x := by
  have h0 := r.inside hx
  have hl : 1-x^2 ≤ x := by
    rcases Set.mem_uIcc.mp hx with h | h
    · linarith only [large_p r hw,h.1,pow_le_pow_left₀ r.p0.le h.1 2]
    · linarith only [large_q r hw,h.1,pow_le_pow_left₀ r.q0.le h.1 2]
  exact (mul_le_mul_of_nonneg_left hl r.ap.le).trans (mul_le_mul_of_nonneg_right hw h0.1.le)

end Trade

end
end TruthMines.Results.DistributedReadoutBarrier
