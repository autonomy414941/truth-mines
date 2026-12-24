module

public import TruthMines.OddRotation.Axis
import Mathlib.Tactic.FieldSimp

/-!
# Orthogonal projection onto the real summand containing the periods
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open LinearMap

variable {A : Type*} [AddCommGroup A] [Module ℝ A]
variable (g : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] A) (d : ℝ)

/-- Normalize the coordinates in a real subspace on which the form
is a nonzero multiple of the signature (3,1) form. -/
def coordinates : A →ₗ[ℝ] V := d⁻¹ • LinearMap.pi
  ![g (u xAxis), g (u yAxis), g (u (extra 0)), -g (u normal)]

theorem decompose (x : V) :
    x = x 0 • xAxis + x 1 • yAxis + x 2 • extra 0 + x 3 • normal := by
  ext i
  fin_cases i <;> simp [xAxis, yAxis, extra, normal]

theorem pairing (hd : d ≠ 0) (x : V) (a : A) :
    g (u x) a = d * lorentz x (coordinates g u d a) := by
  rw [lorentz_apply]
  have hh := congrArg (fun v : V => g (u v) a) (decompose x)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at hh
  rw [hh]
  simp [coordinates]
  field_simp

theorem lorentz_ext {x y : V} (h : ∀ v, lorentz v x = lorentz v y) : x = y := by
  ext i
  fin_cases i
  · simpa [xAxis] using h xAxis
  · simpa [yAxis] using h yAxis
  · simpa [extra] using h (extra 0)
  · simpa [normal] using h normal

theorem retract (hd : d ≠ 0) (hu : ∀ x y, g (u x) (u y) = d * lorentz x y)
    (x : V) : coordinates g u d (u x) = x := by
  apply lorentz_ext
  intro v
  apply mul_left_cancel₀ hd
  rw [← pairing g u d hd, hu]

theorem coordinate_inj (hd : d ≠ 0) (hu : ∀ x y, g (u x) (u y) = d * lorentz x y) :
    Function.Injective u := Function.LeftInverse.injective (show Function.LeftInverse (coordinates g u d) u from
    retract g u d hd hu)

theorem coordinate_orthogonal (a : A) :
    coordinates g u d a = 0 ↔ (∀ v : V, g (u v) a = 0) ∨ d = 0 := by
  by_cases hd : d = 0
  · simp [hd, coordinates]
  rw [or_iff_left hd]
  constructor
  · intro h v
    rw [pairing g u d hd, h, map_zero, mul_zero]
  · intro h
    apply lorentz_ext
    intro v
    apply mul_left_cancel₀ hd
    rw [← pairing g u d hd, h, map_zero, mul_zero]

end

end TruthMines.OddRotation
