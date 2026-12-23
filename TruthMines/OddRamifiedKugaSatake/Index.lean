module

public import TruthMines.OddRamifiedKugaSatake.Frame
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A quadratic certificate of the Hodge index condition

A linear map to two real coordinates with negative definite kernel
certifies that the orthogonal complement of any positive orthonormal
pair is negative definite.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {q : QuadraticForm ℝ U}

namespace Frame

/-- Polarization condition for the real K3 period plane. -/
def NegativeComplement (P : Frame q) : Prop :=
  ∀ z : U, z ≠ 0 → QuadraticMap.polar q P.x z = 0 →
    QuadraticMap.polar q P.y z = 0 → q z < 0

/-- The isometric parametrization of the oriented positive plane. -/
def plane (P : Frame q) : (ℝ × ℝ) →ₗ[ℝ] U where
  toFun w := w.1 • P.x + w.2 • P.y
  map_add' v w := by simp [add_smul]; module
  map_smul' c v := by simp [mul_smul, smul_add]

theorem plane_value (P : Frame q) (w : ℝ × ℝ) :
    q (P.plane w) = w.1 ^ 2 + w.2 ^ 2 := by
  change q (w.1 • P.x + w.2 • P.y) = _
  rw [QuadraticMap.map_add q, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, P.first, P.second, P.perp]
  simp [sq]

theorem negative_of_project (P : Frame q) (f : U →ₗ[ℝ] ℝ × ℝ)
    (hn : ∀ z, f z = 0 → 0 ≤ q z → z = 0) : P.NegativeComplement := by
  have inj : Function.Injective (f.comp P.plane) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have he := hn (P.plane w) hw (by rw [plane_value]; positivity)
    have h : w.1 ^ 2 + w.2 ^ 2 = 0 := by rw [← P.plane_value, he, map_zero]
    exact Prod.ext (show w.1 = 0 by nlinarith [sq_nonneg w.2])
      (show w.2 = 0 by nlinarith [sq_nonneg w.1])
  intro z hz hx hy
  by_contra! h
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp inj (-f z)
  have hf : f (P.plane w + z) = 0 := by
    rw [map_add, show f (P.plane w) = -f z from hw, neg_add_cancel]
  have hp : QuadraticMap.polar q (P.plane w) z = 0 := by
    change QuadraticMap.polar q (w.1 • P.x + w.2 • P.y) z = 0
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, hx, hy, smul_zero, smul_zero, zero_add]
  have he : q (P.plane w + z) = w.1 ^ 2 + w.2 ^ 2 + q z := by
    rw [QuadraticMap.map_add q, P.plane_value, hp, add_zero]
  have he' := hn _ hf (by rw [he]; positivity)
  rw [he', map_zero] at he
  have h₁ : w.1 = 0 := by nlinarith [sq_nonneg w.2]
  have h₂ : w.2 = 0 := by nlinarith [sq_nonneg w.1]
  rw [show w = 0 from Prod.ext h₁ h₂, map_zero, zero_add] at he'
  exact hz he'

end Frame

end KS

end TruthMines.OddRamifiedKugaSatake
