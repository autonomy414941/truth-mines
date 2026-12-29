module

public import TruthMines.Results.JacobianElliptic.Rules

/-!
# The invariant differential in short Weierstrass coordinates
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

instance [CharZero K] : CharZero (Plane K) where
  cast_injective n m e := Nat.cast_injective (R:=K)
    ((algebraMap K (Plane K)).injective (by rw [map_natCast,map_natCast,e]))

/-- Rational coefficients of the cubic and its derivative with respect to X. -/
def slope (a x : Plane K) := 3*x^2+a

/-- The invariant differential is evaluated on the bracket with P. -/
structure Flow (P : MvPolynomial (Fin 2) K) (a b x y t : Plane K) : Prop where
  cubic : y^2=x^3+a*x+b
  xn : x≠0
  yn : y≠0
  sn : slope a x≠0
  tn : t≠0
  dx : diff P x=t*y
  dy : 2*diff P y=t*slope a x
  ds : diff P (slope a x)=6*x*(t*y)

theorem singular (he : y^2=x^3+a*x+b) (hy : y=0) (hs : slope a x=0) :
    4*a^3+27*b^2=0 := by
  have ha : a= -3*x^2 := by unfold slope at hs;linear_combination hs
  have hb : b=2*x^3 := by rw [hy,ha] at he;linear_combination -he
  rw [ha,hb]
  ring

theorem flow [CharZero K] (ha : diff P a=0) (hb : diff P b=0) (hd : 4*a^3+27*b^2≠0)
    (he : y^2=x^3+a*x+b) (hn : diff P x≠0 ∨ diff P y≠0) :
    Flow P a b x y (diff P x/y) := by
  have e : 2*y*diff P y=slope a x*diff P x := by
    have h := congrArg (diff P) he
    rw [diff_sq,diff_add,diff_add,diff_cube,diff_mul,ha,hb] at h
    unfold slope
    linear_combination h
  have hy : y≠0 := by
    intro h
    have hu : diff P x≠0 := hn.resolve_right (by rw [h,diff_zero];simp)
    have hs : slope a x=0 := (mul_eq_zero.mp (by rw [← e,h,mul_zero,zero_mul] :
      slope a x*diff P x=0)).resolve_right hu
    exact hd (singular he h hs)
  have hu : diff P x≠0 := by
    intro h
    rw [h,mul_zero] at e
    exact mul_ne_zero (mul_ne_zero two_ne_zero hy) (hn.resolve_left (not_not.mpr h)) e
  have hx : x≠0 := fun h => hu (by rw [h,diff_zero])
  have hs : diff P (slope a x)=6*x*diff P x := by
    rw [slope,diff_add,diff_mul,diff_three,diff_sq,ha]
    ring
  have hw : slope a x≠0 := by
    intro h
    rw [h,diff_zero] at hs
    exact mul_ne_zero (mul_ne_zero (by norm_num) hx) hu hs.symm
  refine ⟨he,hx,hy,hw,div_ne_zero hu hy,(div_mul_cancel₀ _ hy).symm,?_,?_⟩
  · field_simp
    linear_combination e
  rw [div_mul_cancel₀ _ hy,hs]

theorem Spans.moving (hg : Spans P x y) (h : IsPlanarKellerPair P Q) :
    diff P x≠0 ∨ diff P y≠0 := by
  by_contra! hn
  exact keller_diff h (hg.test hn.1 hn.2 _)

end
end TruthMines.JacobianElliptic
