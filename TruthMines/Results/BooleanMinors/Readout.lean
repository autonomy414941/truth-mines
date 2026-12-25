module

public import TruthMines.Results.BooleanMinors.Plan

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
variable {G : Type} [Group G] {k : ℕ}

namespace Alphabet
variable (E : Alphabet G)

theorem fixed_step (u : ℤ → Bit) (h : ∀ i, u (i+1) = u i) (j : ℤ) : u j = u 0 := by
  induction j using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (h _).trans ih
  | pred i ih => exact (h _).symm.trans (by rw [sub_add_cancel]; exact ih)

structure Reads (F : G → Bit) : Prop where
  left : ∀ w, E.W w → F (E.a * E.a * w) = F w
  right : ∀ w, E.W w → F (w * E.c) = F w

variable {E} {F : G → Bit}

theorem Reads.ends (h : E.Reads F) (w : G) (hw : E.W w) (m n : ℤ) :
    F (E.a^(2*m) * w * E.c^n) = F w := by
  have hc : ∀ i : ℤ, F (w * E.c ^ (i+1)) = F (w * E.c^i) := by
    intro i
    rw [zpow_add_one,← mul_assoc]
    exact h.right _ (hw.mul (E.wzpow E.wc _))
  have ha (j : ℤ) : F (E.a^(2*(j+1)) * w * E.c^n) = F (E.a^(2*j) * w * E.c^n) := by
    have hh := h.left _ (((E.wzpow .a (2*j)).mul hw).mul (E.wzpow E.wc n))
    rw [show 2*(j+1) = 2+2*j by ring,zpow_add,show E.a^(2:ℤ) = E.a * E.a by
      rw [show (2:ℤ) = 1+1 by rfl,zpow_add,zpow_one]]
    simpa only [mul_assoc] using hh
  refine (fixed_step (fun j => F (E.a^(2*j) * w * E.c^n)) ha m).trans ?_
  simpa using fixed_step (fun i => F (w*E.c^i)) hc n

theorem Reads.symmetric (h : E.Reads F) (hk : Odd k) (i : Fin k) (x : Input k) :
    F (E.a^iv (x i) * E.plan (E.count i x)) = F (E.plan (E.scale k * wt x)) := by
  rw [E.weight_ref]
  rcases bits (x i) with e|e
  · simp [e]
  rw [e,iv_one,zpow_one,ite_eq_right one_ne_zero,E.plan_period hk,← E.reflection]
  let t := E.scale k * wt x
  have he : E.a * E.a ^ (1-2*t) = E.a ^ (2*(1-t)) := by
    rw [← zpow_one_add,show 1+(1-2*t) = 2*(1-t) by ring]
  rw [← mul_assoc,← mul_assoc,he]
  exact h.ends _ (E.plan_word _) _ _

end Alphabet

end TruthMines.Results.BooleanMinors
