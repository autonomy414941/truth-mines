module

public import TruthMines.OddTrace.Scalar

/-!
# Detecting the multiplier on the geometric generic fiber

The form is nonzero even after mapping to relative differentials
over the full coefficient field. The same embedded quadratic element
gives the multiplier before and after this passage.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Relative

open Polynomial Branch Transfer

variable {k : Type*} [Field k] [CharZero k] {P : k[X]} {j l ζ : k}

theorem change_base {F : Type*} [Field F] [CharZero F] (f : k →+* F)
    (h : IsPrimitiveRoot ζ 5) :
    place (h.map_of_injective f.injective) (multiplier ℚ) = f (place h (multiplier ℚ)) := by
  simp only [multiplier_at,Characters.alpha,map_sub,map_add,map_pow,map_ofNat]

def Multiplies (a : At P j) (b : At P l) (u : k) : Prop :=
  HasScalar k a b (param k) (algebraMap k (Base k) u)

theorem multiplies (a : At P j) (b : At P l) (hp : P.natDegree ≠ 0)
    (hj : j^2 = 1) (hl : l^2 = 1) (he : l = -j) (hζ : IsPrimitiveRoot ζ 5)
    (h : Incident ((algebraMap k (Ambient k) ζ)^(2:ℤ)) a b) (hx : a.x = xy k 0) :
    Multiplies a b (place hζ (multiplier ℚ)) := by
  let m := algebraMap k (Base k)
  have h₁ : (m j)^2 = 1 := mapped_square hj
  have h₂ : (m l)^2 = 1 := mapped_square hl
  have h₃ : m l = -(m j) := by rw [he,map_neg]
  have h₄ := hζ.map_of_injective m.injective
  have h₅ : Incident ((algebraMap (Base k) (Ambient k) (m ζ))^(2:ℤ)) a b := h
  have hv := parameter_regular hp
  have ht : Transcendental (Base k) a.x := by rw [hx]; exact vertical k
  have hw : exterior k (wedge a.x (algebraMap (Base k) (Ambient k) (param k))) ≠ 0 := by
    rw [hx]
    exact relative_ne k
  have hr := has_scalar a b h₁ h₂ h₃ hv h₄ h₅ ht (param k) hw
  rw [change_base m hζ] at hr
  exact hr

end Relative

end Twist

end

end TruthMines.OddTrace
