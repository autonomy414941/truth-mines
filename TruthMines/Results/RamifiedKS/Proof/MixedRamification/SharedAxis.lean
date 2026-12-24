module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Definiteness

/-!
# Transfer along a common positive axis

For perpendicular unit vectors x and y relative to z, one of the
two operators attached to x+y and x-y is invertible. It relates
the forms for the planes spanned with z.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open Module
open scoped TensorProduct

variable {X Y V : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup V] [Module ℚ V] {q : QuadraticForm ℚ V}

namespace Sign

variable {W T : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup T] [Module ℝ T]
variable {p : QuadraticForm ℝ W} {A : W →ₗ[ℝ] Module.End ℝ T} {E : LinearMap.BilinForm ℝ T}

variable {x y z : W}

theorem symm {x y : W} (h : p.polarBilin x y = 0) : p.polarBilin y x = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar_comm]
  exact h

theorem shared_sum (h : Square p A) (hs : ∀ x, Skew E (A x))
    (hx : p x = 1) (hy : p y = 1) (hzx : p.polarBilin z x = 0)
    (hzy : p.polarBilin z y = 0) (hn : p (x+y) ≠ 0)
    (hd : Definite E (A z * A x)) : Definite E (A z * A y) := by
  have hv : p.polarBilin z (x + y) = 0 := by rw [map_add,hzx,hzy,add_zero]
  have he (u) : A x (A (x+y) u) = A (x+y) (A y u) := by
    rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,h x,h y,hx,hy,add_comm]
  refine hd.scale (A (x+y)) hn ?_ ?_
  · intro u hu he
    have e := h (x+y) u
    rw [he,map_zero] at e
    exact smul_ne_zero hn hu e.symm
  intro u
  change E (A (x+y) u) (A z (A x (A (x+y) u))) = p (x+y) * E u (A z (A y u))
  rw [he,h.anti hv,map_neg,hs,h,neg_neg,map_smul,smul_eq_mul]

theorem shared (h : Square p A) (hs : ∀ x, Skew E (A x))
    (hx : p x = 1) (hy : p y = 1) (hzx : p.polarBilin z x = 0)
    (hzy : p.polarBilin z y = 0) (hd : Definite E (A z * A x)) :
    Definite E (A z * A y) := by
  by_cases hn : p (x+y) = 0
  · have hn' : p (x + -y) ≠ 0 := by
      have e : p.polarBilin x y = -2 := by
        rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,hn,hx,hy]
        norm_num
      rw [QuadraticMap.map_add p,← QuadraticMap.polarBilin_apply_apply,map_neg (p.polarBilin x),
        e,p.map_neg,hx,hy]
      norm_num
    have ht := shared_sum h hs hx (show p (-y) = 1 by rw [p.map_neg,hy]) hzx
      (by rw [map_neg,hzy,neg_zero]) hn' hd
    rw [map_neg,mul_neg] at ht
    simpa only [neg_neg] using ht.neg
  exact shared_sum h hs hx hy hzx hzy hn hd

end Sign

end KS

end

end TruthMines.MixedRamification
