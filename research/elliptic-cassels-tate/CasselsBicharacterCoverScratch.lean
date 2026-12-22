import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Action.Defs

set_option autoImplicit false
noncomputable section

namespace CasselsBicharacterCoverScratch

variable {C A : Type} [CommGroup C] [Group A]

/-- The group on coefficient units and a multiplicative module, twisted
by a bicharacter. The parameter determines the group law on the carrier. -/
@[ext] structure BicharacterCover (e : A →* A →* C) where
  unit : C
  point : A

variable (e : A →* A →* C)

instance : Group (BicharacterCover e) where
  mul x y := ⟨x.unit * y.unit * e x.point y.point, x.point * y.point⟩
  one := ⟨1,1⟩
  inv x := ⟨(x.unit * e x.point⁻¹ x.point)⁻¹,x.point⁻¹⟩
  mul_assoc x y z := by
    apply BicharacterCover.ext
    · change
        (x.unit * y.unit * e x.point y.point) * z.unit * e (x.point*y.point) z.point =
          x.unit * (y.unit * z.unit * e y.point z.point) * e x.point (y.point*z.point)
      simp only [map_mul,MonoidHom.mul_apply]
      simp only [mul_assoc,mul_left_comm,mul_comm]
    · exact mul_assoc _ _ _
  one_mul x := by
    apply BicharacterCover.ext
    · change 1 * x.unit * e 1 x.point = x.unit
      simp
    · exact one_mul _
  mul_one x := by
    apply BicharacterCover.ext
    · change x.unit * 1 * e x.point 1 = x.unit
      simp
    · exact mul_one _
  inv_mul_cancel x := by
    apply BicharacterCover.ext
    · change (x.unit * e x.point⁻¹ x.point)⁻¹ * x.unit * e x.point⁻¹ x.point = 1
      rw [mul_assoc,inv_mul_cancel]
    · exact inv_mul_cancel _

@[simp] theorem unit_mul (x y : BicharacterCover e) :
    (x*y).unit = x.unit*y.unit*e x.point y.point := rfl

@[simp] theorem point_mul (x y : BicharacterCover e) :
    (x*y).point = x.point*y.point := rfl

def scalar : C →* BicharacterCover e where
  toFun a := ⟨a,1⟩
  map_one' := rfl
  map_mul' a b := by
    apply BicharacterCover.ext
    · change a*b = a*b*e 1 1
      simp
    · exact (mul_one _).symm

def projection : BicharacterCover e →* A where
  toFun := BicharacterCover.point
  map_one' := rfl
  map_mul' _ _ := rfl

theorem scalar_commute (a : C) (x : BicharacterCover e) : Commute (scalar e a) x := by
  apply BicharacterCover.ext
  · change a*x.unit*e 1 x.point = x.unit*a*e x.point 1
    simp [mul_comm]
  · change 1*x.point = x.point*1
    rw [one_mul,mul_one]

/-- The underlying split-as-sets extension uses Mathlib's actual
`GroupExtension`, including its range/kernel equality. -/
def coverExtension : GroupExtension C (BicharacterCover e) A where
  inl := scalar e
  rightHom := projection e
  inl_injective := fun _ _ h => congrArg BicharacterCover.unit h
  rightHom_surjective := fun a => ⟨⟨1,a⟩,rfl⟩
  range_inl_eq_ker_rightHom := by
    ext x
    change (∃ a, (⟨a,1⟩ : BicharacterCover e) = x) ↔ x.point = 1
    constructor
    · rintro ⟨a,rfl⟩
      rfl
    · intro hx
      exact ⟨x.unit, BicharacterCover.ext rfl hx.symm⟩

/-- A quadratic refinement on a subgroup produces an honest homomorphic
section into the twisted product. -/
def liftRefinement {D : Type} [Group D] (i : D →* A) (q : D → C)
    (h₀ : q 1 = 1) (h : ∀ a b, q (a*b) = q a * q b * e (i a) (i b)) :
    D →* BicharacterCover e where
  toFun a := ⟨q a,i a⟩
  map_one' := BicharacterCover.ext h₀ (map_one i)
  map_mul' a b := BicharacterCover.ext (h a b) (map_mul i a b)

theorem liftRefinement_commute {D : Type} [Group D] (i : D →* A) (q : D → C)
    (h₀ : q 1 = 1) (h : ∀ a b, q (a*b) = q a * q b * e (i a) (i b))
    (hi : ∀ a b, Commute (i a) b) (hs : ∀ a b, e (i a) b = e b (i a))
    (a : D) (x : BicharacterCover e) :
    Commute (liftRefinement e i q h₀ h a) x := by
  apply BicharacterCover.ext
  · change q a * x.unit * e (i a) x.point = x.unit * q a * e x.point (i a)
    rw [hs, mul_comm (q a)]
  · exact (hi a x.point).eq

section Action

variable {G : Type} [Group G] [MulDistribMulAction G C] [MulDistribMulAction G A]

/-- The coefficient and point actions give automorphisms of the twisted
group exactly when the bicharacter is equivariant. -/
def coverAction (h : ∀ (g : G) (a b : A), e (g • a) (g • b) = g • e a b) :
    MulDistribMulAction G (BicharacterCover e) where
  smul g x := ⟨g • x.unit, g • x.point⟩
  one_smul x := BicharacterCover.ext (one_smul G x.unit) (one_smul G x.point)
  mul_smul g h x := BicharacterCover.ext (mul_smul g h x.unit) (mul_smul g h x.point)
  smul_mul g x y := by
    apply BicharacterCover.ext
    · change g • (x.unit * y.unit * e x.point y.point) =
        (g • x.unit) * (g • y.unit) * e (g • x.point) (g • y.point)
      rw [smul_mul',smul_mul',h]
    · exact smul_mul' g _ _
  smul_one g := BicharacterCover.ext (smul_one g) (smul_one g)

end Action

#print axioms coverExtension
#print axioms liftRefinement_commute
#print axioms coverAction

end CasselsBicharacterCoverScratch
