module

public import TruthMines.Results.JacobianElliptic.Steps
public import TruthMines.Results.JacobianElliptic.Denominator

/-!
# Unit order at a prime transverse to the first coordinate
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

variable [CharZero K]

theorem order_increase (he : Prime E) (ht : ¬E ∣ jacobianBracket P E)
    (hx : x≠0) (hs : 0<(liftWeight (along he)).val x) :
    diff P x≠0 ∧ (liftWeight (along he)).val (diff P x) =
      (liftWeight (along he)).val x+1 := by
  let W := liftWeight (along he)
  change 0<W.val x at hs
  have hn := div_ne_zero one_ne_zero hx
  have h : W.val (1/x)<0 := by rw [value_div W one_ne_zero hx,W.one];omega
  obtain ⟨hu,heq⟩ := order_diff he ht hn h
  have e := diff_div P 1 hx
  rw [diff_one,zero_sub] at e
  have h' : -(1/x*diff P x)≠0 := e ▸ mul_ne_zero hx hu
  change W.val (diff P (1/x))=W.val (1/x)+1 at heq
  have hd := right_ne_zero_of_mul (neg_ne_zero.mp h')
  have he' := congrArg W.val e
  rw [W.mul hx hu,W.neg (neg_ne_zero.mp h'),W.mul hn hd,heq] at he'
  refine ⟨hd,?_⟩
  change W.val (diff P x)=W.val x+1
  omega

theorem Model.unit_order (f : Model P a b x y t) (he : Prime E)
    (hv : ¬Vertical P E) (ht : ¬E ∣ jacobianBracket P E) :
    (liftWeight (along he)).val t=0 := by
  let W := liftWeight (along he)
  have hw : OnFiber P W := away he hv
  have hE : W.val (inc E)= -1 := (lift_inc _ he.ne_zero).trans (along_self he)
  have step (m : ℤ) (hp : 0<m) (hd : m ∣ W.val (inc E)) : m=1 := by
    rw [hE,dvd_neg] at hd
    exact le_antisymm (Int.le_of_dvd (by decide) hd) hp
  rcases le_or_gt (W.val x) 0 with hx|hx
  · have hu : W.val t≤0 := smooth_order f.toFlow he hv f.left f.right f.nonsingular hx
    have hp : W.val t<1 := by omega
    have hm := field_steps (r:=1) f hw hx (fun h₁ h₂ => order_diff he ht h₁ h₂) hp (inc_ne he.ne_zero)
    have := step _ (sub_pos.mpr hp) hm
    change W.val t=0
    omega
  have h := f.infinity hw hx
  have heq := (order_increase he ht f.xn hx).2
  change W.val (diff P x)=W.val x+1 at heq
  rw [f.dx,W.mul f.tn f.yn] at heq
  have hh := step _ h.pos (f.every hw h (inc_ne he.ne_zero))
  change W.val t=0
  omega

end
end TruthMines.JacobianElliptic
