module

public import TruthMines.Results.JacobianElliptic.Translate
public import TruthMines.Results.JacobianElliptic.Smooth

/-!
# A generating cubic and weights trivial on its base field
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

/-- The field and differential data are kept together when the origin changes. -/
structure Model (P : MvPolynomial (Fin 2) K) (a b x y t : Plane K) : Prop
    extends Flow P a b x y t where
  left : a∈ground P
  right : b∈ground P
  nonsingular : 4*a^3+27*b^2≠0
  spans : Spans P x y

def OnFiber (P : MvPolynomial (Fin 2) K) (W : WeightFn (Plane K)) : Prop :=
  ∀ {u}, u∈ground P → u≠0 → W.val u=0

variable {W : WeightFn (Plane K)}

theorem OnFiber.bound (hw : OnFiber P W) (hu : u∈ground P) : AtMost W 0 u :=
  fun hn => (hw hu hn).le

theorem OnFiber.reduce (hw : OnFiber P W) (hu : u∈ground P) (h : AtMost W (-1) u) :
    u=0 := by
  by_contra hn
  have := h hn
  rw [hw hu hn] at this
  omega

theorem Model.not_base (f : Model P a b x y t) : x∉ground P := by
  intro hx
  exact (mul_ne_zero f.tn f.yn) (f.dx.symm.trans (diff_base hx))

theorem Model.finite (f : Model P a b x y t) (hw : OnFiber P W) (hx : W.val x≤0) :
    W.val y≤0 := by
  have hX : AtMost W 0 x := fun _ => hx
  have h := ((bounded_pow hX 3).add (bounded_mul (hw.bound f.left) hX)).add (hw.bound f.right)
  rw [← f.cubic] at h
  have h₁ := h (pow_ne_zero 2 f.yn)
  rw [W.pow f.yn] at h₁
  omega

theorem cubic_pole (hw : OnFiber P W) (ha : a∈ground P) (hb : b∈ground P)
    (he : y^2=x^3+a*x+b) (hx : x≠0) (hp : 0<W.val x) :
    y≠0 ∧ 2*W.val y=3*W.val x := by
  have h := ((hw.bound ha).mul (AtMost.self W x)).add ((hw.bound hb).weaken (by omega))
  obtain ⟨hn,ht⟩ := strict_add (pow_ne_zero 3 hx) h (by rw [W.pow hx];omega)
  rw [← add_assoc,← he] at hn ht
  have hy : y≠0 := fun e => hn (by rw [e];norm_num)
  rw [W.pow hy,W.pow hx] at ht
  exact ⟨hy,by omega⟩

end
end TruthMines.JacobianElliptic
