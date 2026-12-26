/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-!
# Spin(3) in an oriented orthonormal frame

The realification of the two-complex-dimensional spin representation is ℍ.
Left multiplication by a pure quaternion gives spatial Clifford multiplication;
right complex scalars commute with this action. This normalization fixes the
factor of one half in the spin lift of a rotation. No spacetime lift is involved.
-/
@[expose] public noncomputable section
open scoped RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
abbrev Spinor := Quaternion ℝ
abbrev Triple := Fin 3 → ℝ

/-- Clifford symbol of the vector with these three frame components. -/
def symbol (v : Triple) : Spinor := ⟨0, v 0, v 1, v 2⟩

/-- The commutator uses this orientation of the spatial cross product. -/
def cross (u v : Triple) : Triple :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def dot (u v : Triple) : ℝ := u 0*v 0 + u 1*v 1 + u 2*v 2

/-- The infinitesimal spin rotation corresponding to the axial vector ω. -/
def spinLift (ω : Triple) : Spinor := (1/2 : ℝ) • symbol ω

theorem symbol_mul (u v : Triple) :
    symbol u * symbol v = (-(dot u v) : ℝ) + symbol (cross u v) := by
  ext <;> simp [symbol, cross, dot, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem symbol_anticomm (u v : Triple) :
    symbol u * symbol v + symbol v * symbol u = ((-2 * dot u v : ℝ) : Spinor) := by
  ext <;> simp [symbol, dot, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem symbol_square (u : Triple) :
    symbol u * symbol u = ((-dot u u : ℝ) : Spinor) := by
  ext <;> simp [symbol, dot, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- The lift intertwines the vector and spin representations of so(3);
in particular its coefficient is fixed by the Clifford connection law. -/
theorem spinLift_symbol_comm (u v : Triple) :
    spinLift u * symbol v - symbol v * spinLift u = symbol (cross u v) := by
  ext <;> simp [spinLift, symbol, cross, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem spinLift_comm (u v : Triple) :
    spinLift u * spinLift v - spinLift v * spinLift u = spinLift (cross u v) := by
  ext <;> simp [spinLift, symbol, cross, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem symbol_skew (v : Triple) (a b : Spinor) :
    ⟪symbol v * a,b⟫ = -⟪a,symbol v * b⟫ := by
  simp [Quaternion.inner_def, symbol, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem spinLift_skew (v : Triple) (a b : Spinor) :
    ⟪spinLift v * a,b⟫ = -⟪a,spinLift v * b⟫ := by
  simp only [spinLift, smul_mul_assoc, real_inner_smul_left, real_inner_smul_right, symbol_skew]
  ring

/-- Curvature contraction in the oriented bivector order (23,31,12).
Pair symmetry, not a choice of Ricci eigenframe, cancels the mixed terms. -/
theorem contract_spin_curvature (F : Fin 3 → Triple)
    (hs : ∀ i j, F i j = F j i) (ψ : Spinor) :
    ((⟨0,1,0,0⟩ : Spinor) * spinLift (F 0) +
     (⟨0,0,1,0⟩ : Spinor) * spinLift (F 1) +
     (⟨0,0,0,1⟩ : Spinor) * spinLift (F 2)) * ψ =
      ((-2 * (F 0 0 + F 1 1 + F 2 2))/4 : ℝ) • ψ := by
  have h₀₁ := hs 0 1
  have h₀₂ := hs 0 2
  have h₁₂ := hs 1 2
  ext <;> simp [spinLift, symbol, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, h₀₁, h₀₂, h₁₂] <;> ring <;> simp
end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
