module

public import TruthMines.Results.JacobianElliptic.Bounds
public import TruthMines.Results.JacobianElliptic.Regular

/-!
# Regularity of the invariant differential over an affine prime off the base
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

section
variable {R : Type*} [Field R] {W : WeightFn R} {u v : R}

theorem bounded_mul (hu : AtMost W 0 u) (hv : AtMost W 0 v) :
    AtMost W 0 (u*v) := hu.mul hv

theorem bounded_pow (hu : AtMost W 0 u) (n : ℕ) : AtMost W 0 (u^n) := by
  induction n with
  | zero => rw [pow_zero];exact fun _ => W.one.le
  | succ n ih => rw [pow_succ];exact bounded_mul ih hu

end

theorem smooth_order [CharZero K] (f : Flow P a b x y t)
    (he : Prime E) (hv : ¬Vertical P E) (ha : a∈ground P) (hb : b∈ground P)
    (hd : 4*a^3+27*b^2≠0) (hx : (liftWeight (along he)).val x≤0) :
    (liftWeight (along he)).val t≤0 := by
  let W := liftWeight (along he)
  have ground₀ {u : Plane K} (h : u∈ground P) : AtMost W 0 u :=
    fun hn => (along_base he hv h hn).le
  have c2 : (2:Plane K)∈ground P := by
    simpa only [map_ofNat] using (ground P).algebraMap_mem 2
  have c3 : (3:Plane K)∈ground P := by
    simpa only [map_ofNat] using (ground P).algebraMap_mem 3
  have c4 : (4:Plane K)∈ground P := by
    simpa only [map_ofNat] using (ground P).algebraMap_mem 4
  have c9 : (9:Plane K)∈ground P := by
    simpa only [map_ofNat] using (ground P).algebraMap_mem 9
  have c27 : (27:Plane K)∈ground P := by
    simpa only [map_ofNat] using (ground P).algebraMap_mem 27
  have hX : AtMost W 0 x := fun _ => hx
  have hY : AtMost W 0 y := by
    have h := ((bounded_pow hX 3).add (bounded_mul (ground₀ ha) hX)).add (ground₀ hb)
    rw [← f.cubic] at h
    have h₁ := h (pow_ne_zero 2 f.yn)
    rw [W.pow f.yn] at h₁
    intro _
    omega
  have hy := diff_regular he P f.yn (hY f.yn)
  have hu := diff_regular he P f.xn hx
  rw [f.dx] at hu
  have h₂ : AtMost W 0 (t*slope a x) := by
    rw [← f.dy]
    exact bounded_mul (ground₀ c2) hy
  have h₃ : AtMost W 0 (t*(b-2*x^3)) := by
    have h : t*(b-2*x^3)=t*y*y-t*slope a x*x := by
      unfold slope
      linear_combination -t*f.cubic
    rw [h]
    exact (bounded_mul hu hY).sub (bounded_mul h₂ hX)
  have e : t*(4*a^3+27*b^2) =
      t*slope a x*(4*(a^2-3*a*x^2+9*x^4))+t*(b-2*x^3)*(27*(b+2*x^3)) := by
    unfold slope
    ring
  have hw : AtMost W 0 (t*(4*a^3+27*b^2)) := by
    rw [e]
    have hA := ground₀ ha
    have hB := ground₀ hb
    have h₁ := (bounded_pow hA 2).sub
      (bounded_mul (bounded_mul (ground₀ c3) hA) (bounded_pow hX 2))
    have h₂' := h₁.add (bounded_mul (ground₀ c9) (bounded_pow hX 4))
    have h₃' := hB.add (bounded_mul (ground₀ c2) (bounded_pow hX 3))
    exact (bounded_mul h₂ (bounded_mul (ground₀ c4) h₂')).add
      (bounded_mul h₃ (bounded_mul (ground₀ c27) h₃'))
  have h₄ : 4*a^3+27*b^2∈ground P := by
    exact (ground P).add_mem ((ground P).mul_mem c4 ((ground P).pow_mem ha 3))
      ((ground P).mul_mem c27 ((ground P).pow_mem hb 2))
  have h := hw (mul_ne_zero f.tn hd)
  rwa [W.mul f.tn hd,along_base he hv h₄ hd,add_zero] at h

end
end TruthMines.JacobianElliptic
