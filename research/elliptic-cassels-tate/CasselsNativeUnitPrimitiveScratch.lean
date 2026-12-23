import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.WithZero
import Mathlib.Tactic.Group

set_option autoImplicit false
noncomputable section

namespace CasselsNativeUnitPrimitiveScratch

open scoped WithZero

variable {M : Type} [Field M]
variable (v : Valuation M ℤᵐ⁰) (π : Mˣ)

private theorem log_mul_units (x y : Mˣ) :
    WithZero.log (v ((x*y : Mˣ) : M)) = WithZero.log (v (x : M)) + WithZero.log (v (y : M)) := by
  rw [Units.val_mul,map_mul,WithZero.log_mul ((map_ne_zero v).mpr x.ne_zero)
    ((map_ne_zero v).mpr y.ne_zero)]

/-- The unit part for a chosen discrete uniformizer. Away from the
finite ramified set the uniformizer can be chosen in the base
completion, so this projection is Galois equivariant. -/
def unitPart : Mˣ →* Mˣ where
  toFun x := x * π ^ WithZero.log (v (x : M))
  map_one' := by simp [WithZero.log_one]
  map_mul' x y := by
    rw [log_mul_units,zpow_add]
    ac_rfl

theorem unitPart_of_value_one (x : Mˣ) (hx : v (x : M) = 1) : unitPart v π x = x := by
  change x * π ^ WithZero.log (v (x : M)) = x
  rw [hx,WithZero.log_one,zpow_zero,mul_one]

theorem unitPart_value (hπ : v (π : M) = WithZero.exp (-1 : ℤ)) (x : Mˣ) :
    v (unitPart v π x : Mˣ) = 1 := by
  let n : ℤ := WithZero.log (v (x : M))
  have hx : v (x : M) ≠ 0 := (map_ne_zero v).mpr x.ne_zero
  have hn : n • (-1 : ℤ) = -n := by simp
  have he : WithZero.exp (-1 : ℤ) ^ n = (v (x : M))⁻¹ := by
    rw [← WithZero.exp_zsmul,hn,WithZero.exp_neg]
    exact congrArg Inv.inv (WithZero.exp_log hx)
  change v ((x * π ^ n : Mˣ) : M) = 1
  rw [Units.val_mul,Units.val_zpow_eq_zpow_val,map_mul,map_zpow₀,hπ,he,mul_inv_cancel₀ hx]

theorem unitPart_equivariant (e : Mˣ ≃* Mˣ)
    (hv : ∀ x : Mˣ, v (e x : Mˣ) = v (x : M)) (hπ : e π = π) (x : Mˣ) :
    unitPart v π (e x) = e (unitPart v π x) := by
  change e x * π ^ WithZero.log (v (e x : Mˣ)) = e (x * π ^ WithZero.log (v (x : M)))
  rw [hv,map_mul,map_zpow,hπ]

/-- The inhomogeneous degree-two multiplicative differential,
used on actual rational units and on finite-stage field units. -/
def differential2 {G A : Type} [Group G] [CommGroup A] (ρ : G →* MulAut A)
    (f : G → G → A) (g h k : G) : A :=
  (ρ g (f h k)) * (f (g*h) k)⁻¹ * f g (h*k) * (f g h)⁻¹

/-- Equivariant local evaluation commutes with the differential. The
identity is used also after the unit-part projection, which fixes the
finite set of scalar boundary values at every good place. -/
theorem differential2_map {G A B : Type} [Group G] [CommGroup A] [CommGroup B]
    (ρ : G →* MulAut A) (θ : G →* MulAut B)
    (ε : A →* B) (hε : ∀ (g : G) x, ε (ρ g x) = θ g (ε x))
    (f : G → G → A) (g h k : G) :
    differential2 θ (fun g h => ε (f g h)) g h k = ε (differential2 ρ f g h k) := by
  simp only [differential2,map_mul,map_inv,hε]

theorem differential2_unit_primitive {G : Type} [Group G]
    (ρ : G →* MulAut Mˣ)
    (hv : ∀ (g : G) (x : Mˣ), v (ρ g x : Mˣ) = v (x : M))
    (hπ : ∀ g : G, ρ g π = π) (f : G → G → Mˣ)
    (hu : ∀ g h k, v (differential2 ρ f g h k : Mˣ) = 1) (g h k : G) :
    differential2 ρ (fun g h => unitPart v π (f g h)) g h k =
      differential2 ρ f g h k := by
  rw [differential2_map ρ ρ _ (fun g x => unitPart_equivariant v π (ρ g) (hv g) (hπ g) x),
    unitPart_of_value_one v π _ (hu g h k)]

#print axioms unitPart_value
#print axioms differential2_unit_primitive

end CasselsNativeUnitPrimitiveScratch
