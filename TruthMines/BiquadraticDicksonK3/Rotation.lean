module

public import TruthMines.BiquadraticDicksonK3.Lift
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Group.Prod

/-!
# Rotations of the product field

Use the two deck groups independently. The diagonal subgroup will
count the lifts over the discriminant double cover. The first deck
group alone gives the two independent real multiplications.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K L : Type*} [Field K] [Field L]

abbrev Deck (K : Type*) [Field K] := rootsOfUnity 8 K × rootsOfUnity 10 K

namespace Deck

variable (g : Deck K)

def ξ : K := g.1.val.val

def η : K := g.2.val.val

theorem ξ_ne : g.ξ ≠ 0 := g.1.val.ne_zero
theorem η_ne : g.η ≠ 0 := g.2.val.ne_zero

theorem ξ_pow : g.ξ ^ 8 = 1 := by
  simpa [ξ] using congrArg Units.val (show g.1.val ^ 8 = 1 from g.1.property)

theorem η_pow : g.η ^ 10 = 1 := by
  simpa [η] using congrArg Units.val (show g.2.val ^ 10 = 1 from g.2.property)

@[simp] theorem ξ_inv : (g⁻¹).ξ = g.ξ⁻¹ := by simp [ξ]
@[simp] theorem η_inv : (g⁻¹).η = g.η⁻¹ := by simp [η]

@[simp] theorem ξ_one : (1 : Deck K).ξ = 1 := rfl
@[simp] theorem η_one : (1 : Deck K).η = 1 := rfl

theorem ext {g h : Deck K} (hx : g.ξ = h.ξ) (hv : g.η = h.η) : g = h :=
  Prod.ext (rootsOfUnity.coe_injective hx) (rootsOfUnity.coe_injective hv)

end Deck

theorem Kills.smul {i : K →+* L} {D : Tangent L} (h : Kills i D) (c : K) (x : L) :
    D (i c * x) = i c * D x := by
  rw [D.leibniz, smul_eq_mul, h c, smul_zero, add_zero]

namespace Parameters

variable [CharZero K] (p : Parameters K) (g h : Deck K)

def rotate : Source (p.map p.const) where
  x := p.const g.ξ * p.generic.x
  y := p.const h.ξ * p.generic.y
  v₁ := p.const g.η * p.generic.v₁
  v₂ := p.const h.η * p.generic.v₂
  x_ne := mul_ne_zero (by simpa using p.const.injective.ne g.ξ_ne) p.generic.x_ne
  y_ne := mul_ne_zero (by simpa using p.const.injective.ne h.ξ_ne) p.generic.y_ne
  v₁_ne := mul_ne_zero (by simpa using p.const.injective.ne g.η_ne) p.generic.v₁_ne
  v₂_ne := mul_ne_zero (by simpa using p.const.injective.ne h.η_ne) p.generic.v₂_ne
  first := by
    rw [mul_pow, ← map_pow, g.η_pow, map_one, one_mul, p.generic.first]
    unfold branch
    rw [mul_pow, ← map_pow, g.ξ_pow, map_one, one_mul]
  second := by
    rw [mul_pow, ← map_pow, h.η_pow, map_one, one_mul, p.generic.second]
    unfold branch
    rw [mul_pow, ← map_pow, h.ξ_pow, map_one, one_mul]

theorem rotate_independent : Independent p.const (p.rotate g h).x (p.rotate g h).y := by
  obtain ⟨D, E, hd, he, dx, dy, ex, ey⟩ := p.coordinate_derivations
  refine ⟨D, E, hd, he, ?_⟩
  simp [rotate, wedge, hd.smul, he.smul, dx, dy, ex, ey, g.ξ_ne, h.ξ_ne]

def rotationMap : ProductMap p p.const (p.rotate g h) :=
  (ProductMap.exists_of_independent (p.rotate_independent g h)).some

theorem cancel_rotation :
    (p.rotationMap g h).hom.comp (p.rotationMap g⁻¹ h⁻¹).hom = RingHom.id p.Product := by
  apply RingHom.ext
  apply p.generators (closed_equal _ _)
  · intro c
    simp only [RingHom.comp_apply, ProductMap.constants, RingHom.id_apply]
  · simp [ProductMap.x, rotate, ProductMap.constants, g.ξ_ne]
  · simp [ProductMap.y, rotate, ProductMap.constants, h.ξ_ne]
  · simp [ProductMap.v₁, rotate, ProductMap.constants, g.η_ne]
  · simp [ProductMap.v₂, rotate, ProductMap.constants, h.η_ne]

omit [CharZero K] in
private theorem inv_twice (u : Deck K) : u⁻¹⁻¹ = u := by
  apply Deck.ext <;> simp

def rotation : p.Product ≃+* p.Product :=
  RingEquiv.ofRingHom (p.rotationMap g h).hom (p.rotationMap g⁻¹ h⁻¹).hom
    (p.cancel_rotation g h) (by
      have e := p.cancel_rotation g⁻¹ h⁻¹
      rw [inv_twice, inv_twice] at e
      exact e)

@[simp] theorem rotation_const (c : K) : p.rotation g h (p.const c) = p.const c :=
  (p.rotationMap g h).constants c

theorem rotation_x : p.rotation g h p.generic.x = p.const g.ξ * p.generic.x :=
  (p.rotationMap g h).x

theorem rotation_y : p.rotation g h p.generic.y = p.const h.ξ * p.generic.y :=
  (p.rotationMap g h).y

theorem rotation_v₁ : p.rotation g h p.generic.v₁ = p.const g.η * p.generic.v₁ :=
  (p.rotationMap g h).v₁

theorem rotation_v₂ : p.rotation g h p.generic.v₂ = p.const h.η * p.generic.v₂ :=
  (p.rotationMap g h).v₂

theorem rotation_symm : (p.rotation g h).symm = p.rotation g⁻¹ h⁻¹ := by
  ext u
  rfl

end Parameters


end TruthMines.BiquadraticDicksonK3
