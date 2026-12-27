/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.LocalFactors
public import Mathlib.RepresentationTheory.Coinduced

/-!
# The relative Weil group of the quadratic extension

Use the cyclic crossed product for the unramified quadratic extension
with Frobenius lift F satisfying F² = 19. Thus a pair (x,i) denotes
x Fⁱ with x in the full multiplicative group of the extension. This
retains arbitrary ramified characters on the inducing subgroup.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

/-- The nontrivial automorphism of the actual quadratic field. -/
structure Conjugation (D : InducingData) where
  σ : D.E ≃ₐ[ℚ_[19]] D.E
  ne : σ ≠ 1
  square : σ * σ = 1

variable {D : InducingData} (c : Conjugation D)

def Conjugation.onUnits : D.Eˣ →* D.Eˣ :=
  Units.map c.σ.toRingEquiv.toRingHom.toMonoidHom

theorem Conjugation.twice (x : D.Eˣ) : c.onUnits (c.onUnits x) = x := by
  apply Units.ext
  change (c.σ * c.σ) x.val = x.val
  rw [c.square, AlgEquiv.one_apply]

theorem Conjugation.fixes : c.onUnits (uniformizer19 D.E) = uniformizer19 D.E := by
  apply Units.ext
  change c.σ (19 : D.E) = 19
  exact map_ofNat _ _

@[ext]
structure Relative {D : InducingData} (_c : Conjugation D) where
  unit : D.Eˣ
  parity : Bool

namespace Relative

variable {c}

instance : Mul (Relative c) where
  mul a b := ⟨a.unit * (if a.parity then c.onUnits b.unit else b.unit) *
    (if a.parity && b.parity then uniformizer19 D.E else 1), a.parity ^^ b.parity⟩

instance : One (Relative c) := ⟨⟨1,false⟩⟩

instance : Inv (Relative c) where
  inv a := ⟨if a.parity then (c.onUnits a.unit * uniformizer19 D.E)⁻¹ else a.unit⁻¹,
    a.parity⟩

instance : Group (Relative c) := by
  have product (x y : D.Eˣ) (i j : Bool) :
      (⟨x,i⟩ : Relative c) * ⟨y,j⟩ = ⟨x * (if i then c.onUnits y else y) *
        (if i && j then uniformizer19 D.E else 1), i ^^ j⟩ := rfl
  exact {
    mul_assoc := by
      rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩
      cases i <;> cases j <;> cases k <;>
        simp [product, map_mul, c.twice, c.fixes, mul_assoc, mul_comm, mul_left_comm]
    one_mul := by
      rintro ⟨x,i⟩
      change (⟨1,false⟩ : Relative c) * _ = _
      simp [product]
    mul_one := by
      rintro ⟨x,i⟩
      change _ * (⟨1,false⟩ : Relative c) = _
      simp [product]
    inv_mul_cancel := by
      rintro ⟨x,(_|_)⟩
      · change (⟨x⁻¹,false⟩ : Relative c) * ⟨x,false⟩ = ⟨1,false⟩
        simp [product]
      · change (⟨(c.onUnits x * uniformizer19 D.E)⁻¹,true⟩ : Relative c) *
          ⟨x,true⟩ = ⟨1,false⟩
        simp [product, mul_assoc] }

variable (c)

def incl : D.Eˣ →* Relative c where
  toFun t := ⟨t,false⟩
  map_one' := rfl
  map_mul' x y := by
    change (⟨x*y,false⟩ : Relative c) = ⟨x*y*1,false⟩
    rw [mul_one]

def F : Relative c := ⟨1,true⟩

end Relative

end TruthMines.Results.TripleProductFiberObstruction
