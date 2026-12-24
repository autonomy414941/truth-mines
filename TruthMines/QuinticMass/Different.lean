module

public import TruthMines.QuinticMass.Blocks

/-!
# Integral real multiplication obtained from the order-five action
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

omit [NormedSpace ℂ V] in
theorem Rotation.fourth {T : V →ₗ[ℝ] V} {a : ℝ} {x : V} (h : Rotation T a x)
    (e : a^2+a=1) : T x + T (T (T (T x))) = a • x := by
  have ea : a^2-1 = -a := by linear_combination e
  rw [h.cubic,ea,map_sub,map_smul,map_smul,show T (T x) = a • T x - x from h]
  rw [smul_sub,smul_smul,neg_mul,← pow_two]
  rw [show a^2=1-a by linear_combination e]
  module

namespace Blocks

variable (s : Blocks V)

/-- The action of the different generator of the real quadratic field. -/
def D (x : V) : V := s.d • (s.P x - s.Q x)

theorem trace_action (x : V) :
    s.T x + s.T (s.T (s.T (s.T x))) = s.a • s.P x + s.b • s.Q x := by
  rw [← (s.rotP x).fourth s.eq_a, ← (s.rotQ x).fourth s.eq_b]
  rw [add_add_add_comm]
  congr 1
  · rw [← map_add,s.split]
  · rw [← map_add,← map_add,← map_add,← map_add,s.split]

theorem D_apply (x : V) :
    s.D x = x + (2:ℝ) • (s.T x + s.T (s.T (s.T (s.T x)))) := by
  rw [s.trace_action, D, smul_sub, smul_add, smul_smul, smul_smul]
  have ha : s.d = 1+2*s.a := by unfold d; linear_combination -s.trace_add
  have hb : s.d = -(1+2*s.b) := by unfold d; linear_combination s.trace_add
  conv_lhs =>
    lhs
    rw [ha,add_smul,one_smul]
  conv_lhs =>
    rhs
    rw [hb,neg_smul,add_smul,one_smul]
  rw [sub_neg_eq_add,add_add_add_comm,s.split]

theorem D_mem {L : Submodule ℤ V} (h : ∀ x ∈ L, s.T x ∈ L) {x : V} (hx : x ∈ L) :
    s.D x ∈ L := by
  rw [s.D_apply,two_smul]
  have e := L.add_mem (h x hx) (h _ (h _ (h _ (h _ hx))))
  exact L.add_mem hx (L.add_mem e e)

theorem PD (x : V) : s.P (s.D x) = s.d • s.P x := by
  rw [D,map_smul,map_sub,s.idem,s.PQ,sub_zero]

theorem QD (x : V) : s.Q (s.D x) = -s.d • s.Q x := by
  rw [D,map_smul,map_sub,s.QP,s.QQ,zero_sub,smul_neg,neg_smul]

end Blocks

end

end TruthMines.QuinticMass
