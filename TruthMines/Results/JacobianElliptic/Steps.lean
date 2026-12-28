module

public import TruthMines.Results.JacobianElliptic.Algebra

/-!
# Equal spacing of orders at a finite point of the cubic
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

variable {W : WeightFn (Plane K)}

theorem RegularAt.bounded (f : Model P a b x y t) (hw : OnFiber P W)
    (hx : W.val x≤0) (h : RegularAt P x y u) : AtMost W 0 u := by
  have hX : AtMost W 0 x := fun _ => hx
  have hY : AtMost W 0 y := fun _ => f.finite hw hx
  have e (A : Polynomial (ground P)) : AtMost W 0 (Polynomial.aeval x A) := by
    induction A using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C];exact hw.bound c.property
    | add p q hp hq => rw [map_add];exact hp.add hq
    | monomial n c ih =>
      rw [pow_succ,← mul_assoc,map_mul,Polynomial.aeval_X]
      exact bounded_mul ih hX
  obtain ⟨A,B,rfl⟩ := h
  exact (e A).add (bounded_mul (e B) hY)

variable [CharZero K]

/-- Iterating the regular vector field D/T cannot pass from a zero
to a pole. Hence its order increment divides the order of every zero. -/
theorem ring_steps {r : ℤ} (f : Model P a b x y t) (hw : OnFiber P W)
    (hx : W.val x≤0) (h : ∀ {z}, z≠0 → W.val z<0 →
      diff P z≠0 ∧ W.val (diff P z)=W.val z+r)
    (hp : W.val t<r) {z : Plane K} (hz : z≠0) (hu : RegularAt P x y z) :
    r-W.val t ∣ W.val z := by
  rcases (hu.bounded f hw hx hz).eq_or_lt with he|hl
  · rw [he];exact dvd_zero _
  obtain ⟨hn,hs⟩ := h hz hl
  obtain ⟨v,hv,e⟩ := hu.invariant_diff f
  rw [e] at hn hs
  have hv' := right_ne_zero_of_mul hn
  rw [W.mul f.tn hv'] at hs
  have dec : (-W.val v).toNat < (-W.val z).toNat := by omega
  have h' := ring_steps f hw hx h hp hv' hv
  rw [show W.val z=W.val v-(r-W.val t) by omega]
  exact dvd_sub h' (dvd_refl _)
termination_by (-W.val z).toNat
decreasing_by exact dec

theorem field_steps {r : ℤ} (f : Model P a b x y t) (hw : OnFiber P W)
    (hx : W.val x≤0) (h : ∀ {z}, z≠0 → W.val z<0 →
      diff P z≠0 ∧ W.val (diff P z)=W.val z+r)
    (hp : W.val t<r) (hu : u≠0) : r-W.val t ∣ W.val u := by
  obtain ⟨p,q,h₁,h₂,hn,e⟩ := f.quotient u
  have hn' := (div_ne_zero_iff.mp (e ▸ hu : p/q≠0)).1
  rw [e,value_div W hn' hn]
  exact dvd_sub (ring_steps f hw hx h hp hn' h₁) (ring_steps f hw hx h hp hn h₂)

end
end TruthMines.JacobianElliptic
