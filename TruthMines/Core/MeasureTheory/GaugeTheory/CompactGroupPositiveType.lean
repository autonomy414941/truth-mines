module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Positive type on a group

A scalar function is of positive type when every finite Gram matrix
`[f(x_i⁻¹ x_j)]` is positive semidefinite. The two-point restrictions
give the normalization, involution symmetry, and uniform bound needed
for the compact-group Bochner theorem.
-/

@[expose] public section

open scoped ComplexOrder BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {G : Type*} [Group G]

def IsPositiveType (f : G → ℂ) : Prop :=
  ∀ (n : ℕ) (xs : Fin n → G), Matrix.PosSemidef (fun i j => f ((xs i)⁻¹ * xs j))

namespace IsPositiveType

variable {f : G → ℂ}

theorem one_nonneg (h : IsPositiveType f) : 0 ≤ f 1 := by
  have hd := (h 1 (fun _ => 1)).diag_nonneg (i := (0 : Fin 1))
  simpa using hd

theorem inverse_eq_star (h : IsPositiveType f) (g : G) : f g⁻¹ = star (f g) := by
  let x : Fin 2 → G := fun i => if i = 0 then 1 else g
  have he := (h 2 x).isHermitian.apply (0 : Fin 2) (1 : Fin 2)
  have hs : star (f g⁻¹) = f g := by simpa [x] using he
  exact (star_star (f g⁻¹)).symm.trans (congrArg star hs)

theorem norm_le_at_one (h : IsPositiveType f) (g : G) : ‖f g‖ ≤ (f 1).re := by
  let x : Fin 2 → G := fun i => if i = 0 then 1 else g
  let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => f ((x i)⁻¹ * x j)
  have hM : M.PosSemidef := h 2 x
  have hdet := hM.det_nonneg
  have he := Matrix.det_fin_two M
  rw [he] at hdet
  have hd : 0 ≤ f 1 * f 1 - f g * star (f g) := by
    simpa [M, x, h.inverse_eq_star g] using hdet
  have hr := (Complex.le_def.mp hd).1
  have h₀ := Complex.le_def.mp h.one_nonneg
  have hi : (f 1).im = 0 := h₀.2.symm
  have hz : (f g * star (f g)).re = ‖f g‖ ^ 2 := by
    change (f g * (starRingEnd ℂ) (f g)).re = _
    rw [Complex.mul_conj]
    exact (Complex.sq_norm (f g)).symm
  simp only [Complex.zero_re, Complex.sub_re, hz] at hr
  rw [Complex.mul_re, hi, zero_mul, sub_zero] at hr
  exact (sq_le_sq₀ (norm_nonneg _) h₀.1).mp (sub_nonneg.mp (by simpa only [pow_two] using hr))

end IsPositiveType

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
