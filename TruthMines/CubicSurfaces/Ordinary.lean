import TruthMines.CubicSurfaces.Gradient
import TruthMines.CubicSurfaces.Blocks

/-! # The four ordinary charts and their Jacobians -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {L : Type} [Field L]

def ordinary (k : Fin 4) (x : Vec L) : Fin 2 → L :=
  ![![x 1,x 2],![x 2,x 0],![x 0,x 1],![x 0 / x 2,x 1 / x 2]] k

/-- Jacobian relative to the residue form da ∧ db / F_z in w = 1. -/
def ratio (k : Fin 4) (x g : Vec L) :=
  ![g 0 / (x 1 * x 2), g 1 / (x 2 * x 0), g 2 / (x 0 * x 1),
    -g 3 / (x 0 * x 1 * x 2)] k

variable [CharZero L]

def logDer (δ : Derivation ℚ L L) (x : L) := x⁻¹ * δ x

def area (D₀ D₁ : Derivation ℚ L L) (f : Fin 2 → L) :=
  logDer D₀ (f 0) * logDer D₁ (f 1) - logDer D₀ (f 1) * logDer D₁ (f 0)

lemma ordinary_det {x g : Vec L} (D₀ D₁ : Derivation ℚ L L)
    (a₀ : D₀ (x 0) = 1) (a₁ : D₁ (x 0) = 0)
    (b₀ : D₀ (x 1) = 0) (b₁ : D₁ (x 1) = 1)
    (c₀ : D₀ (x 2) = -g 0 / g 2) (c₁ : D₁ (x 2) = -g 1 / g 2)
    (he : x 0*g 0 + x 1*g 1 + x 2*g 2 + g 3 = 0)
    (hx : x 0 ≠ 0) (hy : x 1 ≠ 0) (hc : x 2 ≠ 0) (hg : g 2 ≠ 0)
    (k : Fin 4) :
    area D₀ D₁ (ordinary k x) = ratio k x g / g 2 := by
  fin_cases k <;>
    simp [area,logDer,ordinary,ratio,Derivation.leibniz_div,smul_eq_mul,a₀,a₁,b₀,b₁,c₀,c₁]
  all_goals field_simp
  all_goals linear_combination (x 2 * g 2) * he

lemma ordinary_const {x : Vec L} (δ : Derivation ℚ L L)
    (a : δ (x 0) = 0) (b : δ (x 1) = 0) (c : δ (x 2) = 0)
    (k : Fin 4) (j : Fin 2) : logDer δ (ordinary k x j) = 0 := by
  fin_cases k <;> fin_cases j <;> simp [logDer,ordinary,Derivation.leibniz_div,a,b,c]

omit [CharZero L] in
lemma ordinary_ne {x : Vec L} (hx : x 0 ≠ 0) (hy : x 1 ≠ 0) (hc : x 2 ≠ 0)
    (k : Fin 4) (j : Fin 2) : ordinary k x j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [ordinary,hx,hy,hc]

omit [CharZero L] in
lemma ratio_ne {x g : Vec L} (hx : x 0 ≠ 0) (hy : x 1 ≠ 0) (hc : x 2 ≠ 0)
    {k : Fin 4} (hg : g k ≠ 0) : ratio k x g ≠ 0 := by
  fin_cases k <;> simp_all [ratio]

end CubicSurfaces
