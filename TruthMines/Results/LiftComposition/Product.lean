module

public import TruthMines.Results.LiftComposition.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Products in measurement coordinates and their literal energy. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {A X U T I J : Type} [Fintype A] [DecidableEq A] [Fintype X]
  [Fintype U] [Fintype T] [Fintype I] [Fintype J]

variable (u : A → X → ℂ)

omit [Fintype X] in
theorem tensor_slice (a : A) (w : A → X) :
    (fun x => tensor u (Function.update w a x)) =
    (∏ b ∈ univ.erase a, u b (w b)) • u a := by
  funext x
  unfold tensor
  rw [← prod_erase_mul _ _ (mem_univ a),Function.update_self]
  simp only [Pi.smul_apply,smul_eq_mul]
  exact congrArg (· * u a x) (prod_congr rfl fun i hi =>
    congrArg (u i) (Function.update_of_ne (mem_erase.mp hi).1 x w))

theorem tensor_unit (hu : ∀ a, unit (u a)) : unit (tensor u) := by
  simp only [unit,tensor,norm_prod, ← prod_pow] at hu ⊢
  rw [← Fintype.prod_sum (fun a x => ‖u a x‖^2)]
  exact Fintype.prod_eq_one _ hu

def born (hu : ∀ a, unit (u a)) : Law (A → X) :=
  ⟨fun w => ‖tensor u w‖^2,fun _ => sq_nonneg _,tensor_unit u hu⟩

omit [Fintype X] in
private theorem consistent (a : A) (w : A → X) (x : X) :
    ‖tensor u (Function.update w a x)‖^2 * ‖u a (w a)‖^2 =
    ‖tensor u w‖^2 * ‖u a x‖^2 := by
  have h := congrFun (tensor_slice u a w) x
  have h' := congrFun (tensor_slice u a w) (w a)
  rw [Function.update_eq_self] at h'
  simp only [h,h',Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  ring

private theorem refresh (hu : ∀ a, unit (u a)) (a : A) (f : (A → X) → ℝ) :
    (born u hu).mean f =
    (born u hu).mean (fun w => pay (u a) fun x => f (Function.update w a x)) := by
  let g := fun p : (A → X) × X =>
    ‖tensor u p.1‖^2 * (‖u a p.2‖^2 * f (Function.update p.1 a p.2))
  have h := Equiv.sum_comp (toggle a) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine sum_congr rfl fun w _ => ?_
    change ‖tensor u w‖^2 * f w = _
    have he : (∑ x, g (toggle a (w,x))) =
        ∑ x, ((‖tensor u w‖^2 * f w) * ‖u a x‖^2) := by
      refine sum_congr rfl fun x _ => ?_
      change ‖tensor u (Function.update w a x)‖^2 * (‖u a (w a)‖^2 * f (Function.update (Function.update w a x) a (w a))) = _
      rw [Function.update_idem,Function.update_eq_self,← mul_assoc,consistent]
      ring
    rw [he,← mul_sum,show ∑ x, ‖u a x‖^2 = 1 from hu a,mul_one]
  simp only [Law.mean,born,pay,g,mul_sum]

theorem three_pay (hu : ∀ a, unit (u a)) {a b c : A} (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
    (f : X → X → X → ℝ) :
    (born u hu).mean (fun w => f (w a) (w b) (w c)) =
    pay (u a) fun x => pay (u b) fun y => pay (u c) (f x y) := by
  rw [refresh u hu a]
  simp only [Function.update_self, Function.update_of_ne (Ne.symm ha),
    Function.update_of_ne (Ne.symm hb)]
  rw [pay_mean]
  refine congrArg (pay (u a)) (funext fun x => ?_)
  rw [refresh u hu b]
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hc)]
  rw [pay_mean]
  refine congrArg (pay (u b)) (funext fun y => ?_)
  rw [refresh u hu c]
  simp only [Function.update_self,Law.const]

namespace Gadget

variable {R : Type} [Fintype R] (H : Gadget R X U T)
    {v : Site R → X → ℂ}

omit [Fintype U] in
theorem product_eq (hv : H.legal v) (τ : Twist R) :
    H.energy τ (tensor v) = H.productEnergy τ v := by
  let h := fun a => (hv a).1
  change (born v h).mean (H.cost τ) / mass R = _
  unfold cost
  simp only [Law.sum_mean,productEnergy]
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact three_pay v h (a := .inl (left s i)) (b := .inl (right τ s i j))
    (c := .inr (s,i,j)) (by simp [left,right]) (by simp) (by simp) (H.edge i j)

end Gadget

end TruthMines.Results.LiftComposition
