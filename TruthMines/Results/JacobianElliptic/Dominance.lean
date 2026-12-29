module

public import TruthMines.Results.JacobianElliptic.Refine
public import TruthMines.Results.JacobianElliptic.Place

/-!
# The dominant cubic term for a refined order
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

variable {W : WeightFn (Plane K)} {S R : Plane K → ℤ}

theorem Refines.div_value (p : Refines W S) (hx : x≠0) (hy : y≠0) :
    S (x/y)=S x-S y := by
  have h := p.mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at h
  omega

theorem Refines.cubic (p : Refines W S) (f : Flow P a b x y t)
    (ha : a≠0 → W.val a<2*W.val x ∨ (W.val a=2*W.val x ∧ S a<2*S x))
    (hb : b≠0 → W.val b<3*W.val x ∨ (W.val b=3*W.val x ∧ S b<3*S x)) :
    2*S y=3*S x := by
  have h₁ : S (x^3)=3*S x := by
    rw [pow_succ,p.mul (pow_ne_zero _ f.xn) f.xn,sq,p.mul f.xn f.xn]
    omega
  have h₂ : x^3+a*x≠0 ∧ W.val (x^3+a*x)=3*W.val x ∧ S (x^3+a*x)=3*S x := by
    rw [← h₁,show 3*W.val x=W.val (x^3) by rw [W.pow f.xn];norm_num]
    by_cases e : a=0
    · rw [e,zero_mul,add_zero]
      exact ⟨pow_ne_zero _ f.xn,rfl,rfl⟩
    apply p.add (pow_ne_zero _ f.xn) (mul_ne_zero e f.xn)
    rw [W.mul e f.xn,p.mul e f.xn,h₁,W.pow f.xn]
    have := ha e
    omega
  have h₃ : S (x^3+a*x+b)=3*S x := by
    by_cases e : b=0
    · rw [e,add_zero,h₂.2.2]
    exact (p.add h₂.1 e (by rw [h₂.2.1,h₂.2.2];exact hb e)).2.2.trans h₂.2.2
  rw [← f.cubic,sq,p.mul f.yn f.yn] at h₃
  omega

theorem refined_pair (p : Refines W S) (q : Refines W R)
    (h : ∀ {x}, x∈ground P → x≠0 → S x=0 ∧ R x=0) :
    Compatible P S R := by
  refine ⟨fun hx hy => p.mul hx hy,fun hx hy => q.mul hx hy,h,?_⟩
  intro x y hx hy hs hr
  rcases lt_trichotomy (W.val x) (W.val y) with h|h|h
  · rw [add_comm]
    exact .inr ⟨(p.add hy hx (.inl h)).2.2,(q.add hy hx (.inl h)).2.2⟩
  · rw [add_comm]
    exact .inr ⟨(p.add hy hx (.inr ⟨h,hs⟩)).2.2,(q.add hy hx (.inr ⟨h,hr⟩)).2.2⟩
  exact .inl ⟨(p.add hx hy (.inl h)).2.2,(q.add hx hy (.inl h)).2.2⟩

end
end TruthMines.JacobianElliptic
