module

public import TruthMines.Results.JacobianElliptic.Residue

/-!
# Putting any chosen pole of Q at the infinite point of the cubic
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

variable {W : WeightFn (Plane K)}

theorem residue_cubic (f : Model P a b x y t) (hw : OnFiber P W)
    (hx : Reduces P W x u) (hy : Reduces P W y v) : v^2=u^3+a*u+b := by
  have h₁ := hy.mul hy hw
  have h₂ := (((hx.mul hx hw).mul hx hw).add ((reduces_base f.left).mul hx hw)).add
    (reduces_base f.right)
  rw [← sq,f.cubic] at h₁
  rw [← sq,← pow_succ] at h₂
  rw [sq,pow_succ,sq]
  exact h₁.unique h₂ hw

variable [CharZero K]

theorem secant_pole (f : Model P a b x y t) (hw : OnFiber P W)
    (hx : Reduces P W x u) (hy : Reduces P W y v)
    (hc : v^2=u^3+a*u+b) {l : Plane K} (hl : l*(x-u)=y+v) :
    l≠0 ∧ 0<W.val l := by
  have hn : x-u≠0 := sub_ne_zero.mpr fun e => f.not_base (e.symm ▸ hx.base)
  have h₂ : l*(y-v)=x^2+x*u+u^2+a := by
    apply mul_left_cancel₀ hn
    linear_combination (y-v)*hl + f.cubic - hc
  have h : ¬AtMost W 0 l := by
    intro h
    have h₁ := h.mul hx.small
    rw [hl] at h₁
    have hv : v=0 := by
      have hv' : v+v=0 := by
        apply hw.reduce ((ground P).add_mem hy.base hy.base)
        rw [show v+v=(y+v)-(y-v) by ring]
        exact h₁.sub hy.small
      exact (mul_eq_zero.mp ((two_mul v).trans hv')).resolve_left two_ne_zero
    have h₃ := h.mul hy.small
    rw [h₂] at h₃
    have h₄ := (((hx.mul hx hw).add (hx.mul (reduces_base hx.base) hw)).add
      (reduces_base ((ground P).mul_mem hx.base hx.base))).add (reduces_base f.left)
    rw [← sq x,← sq u] at h₄
    have h₅ : Reduces P W (x^2+x*u+u^2+a) 0 :=
      ⟨(ground P).zero_mem,by rw [sub_zero];exact h₃⟩
    have hz : slope a u=0 := by unfold slope;linear_combination h₄.unique h₅ hw
    exact f.nonsingular (singular hc hv hz)
  unfold AtMost at h
  push Not at h
  exact h

theorem center (h : IsPlanarKellerPair P Q) (f : Model P a b x y t)
    (L : Pole P Q) : ∃ X Y, Model P a b X Y t ∧ 0<(liftWeight L.weight).val X := by
  let W := liftWeight L.weight
  by_cases hp : 0<W.val x
  · exact ⟨x,y,f,hp⟩
  have hw : OnFiber P W := pole_fiber L
  obtain ⟨u,hx⟩ := pole_reduce L f.xn (le_of_not_gt hp)
  obtain ⟨v,hy⟩ := pole_reduce L f.yn (f.finite hw (le_of_not_gt hp))
  have hc := residue_cubic f hw hx hy
  have hn : x-u≠0 := sub_ne_zero.mpr fun e => f.not_base (e.symm ▸ hx.base)
  let l := (y+v)/(x-u)
  let X := l^2-x-u
  let Y := v+l*(u-X)
  obtain ⟨hl,hr⟩ := secant_pole f hw hx hy hc (div_mul_cancel₀ (y+v) hn)
  have hs : 0<W.val (l^2) := by rw [W.pow hl];omega
  obtain ⟨h₁,he⟩ := strict_sub (pow_ne_zero 2 hl) (hx.bound hw) hs
  obtain ⟨h₂,he'⟩ := strict_sub h₁ (hw.bound hx.base) (hs.trans_eq he.symm)
  have hwX : 0<W.val X := hs.trans_eq (he'.trans he).symm
  have hne : X≠u := by
    intro e
    have hu := hw.bound hx.base
    rw [← e] at hu
    exact hwX.not_ge (hu h₂)
  have hg := translate_span (X:=X) (Y:=Y) f.spans hx.base hy.base hn rfl rfl rfl hne
  obtain ⟨h₃,h₄⟩ := translate_equation (X:=X) (Y:=Y) f.toFlow hx.base hy.base hc hn rfl rfl rfl
  have hf := flow (diff_base f.left) (diff_base f.right) f.nonsingular h₃ (hg.moving h)
  rw [h₄,mul_div_cancel_right₀ _ hf.yn] at hf
  exact ⟨X,Y,⟨hf,f.left,f.right,f.nonsingular,hg⟩,hwX⟩

end
end TruthMines.JacobianElliptic
