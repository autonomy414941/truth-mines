module

public import TruthMines.OddTrace.Parameter
public import TruthMines.OddTrace.Gamma
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.FieldSimp

/-!
# A ternary form over the field of discriminant five

The same formulas work after any extension of the rational
coefficients. The quadratic algebra has basis 1, √5, including at
places where the quadratic algebra splits.
-/

@[expose] public section


namespace TruthMines.OddTrace

open Matrix
open scoped Matrix


noncomputable section

open Parameter

scoped instance irreducible_five : Fact (∀ x : ℚ, x ^ 2 ≠ 5 + 0 * x) := by
  have ns : ¬IsSquare (5 : ℚ) := by norm_num
  refine ⟨fun x e => ns ⟨x,?_⟩⟩
  simpa [sq] using e.symm

abbrev E (F : Type*) [Field F] := QuadraticAlgebra F 5 0
abbrev Six (F : Type*) := Fin 6 → F
abbrev Three (F : Type*) [Field F] := Fin 3 → E F

variable {F : Type*} [Field F]

def groups (F : Type*) [Field F] : Six F ≃ₗ[F] Three F where
  toFun x := ![⟨x 0,x 1⟩,⟨x 2,x 3⟩,⟨x 4,x 5⟩]
  invFun x := ![(x 0).re,(x 0).im,(x 1).re,(x 1).im,(x 2).re,(x 2).im]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

def multiplier (F : Type*) [Field F] : E F := ⟨5/2,-1/2⟩

def c (N : ℕ) (F : Type*) [Field F] : F := 2 * (K N : F) / L N

def beta (N : ℕ) (F : Type*) [Field F] : E F :=
  ⟨1/2,((H N : F) - K N) / (2*(L N : F))⟩

/-- The form has entries c√5, (1+√5)/2 and −Nβ. -/
def ternary (N : ℕ) (v : Three F) : E F :=
  (⟨0,c N F⟩ : E F) * (v 0)^2 + (⟨1/2,1/2⟩ : E F) * (v 1)^2 -
    (N : F) • (beta N F * (v 2)^2)

def tr (N : ℕ) (v : Six F) := QuadraticAlgebra.trace (ternary N (groups F v))
def twisted (N : ℕ) (v : Six F) :=
  QuadraticAlgebra.trace (multiplier F * ternary N (groups F v))

variable [CharZero F]

theorem L_ne {N : ℕ} (h : 0 < N) : (L N : F) ≠ 0 := by exact_mod_cast (L_pos h).ne'
theorem K_ne {N : ℕ} (h : 0 < N) : (K N : F) ≠ 0 := by exact_mod_cast (K_pos h).ne'
theorem R_ne (N : ℕ) : (R N : F) ≠ 0 := by exact_mod_cast (R_pos N).ne'
theorem Δ_ne {N : ℕ} (h : 0 < N) : (Δ N : F) ≠ 0 := by exact_mod_cast (Δ_pos h).ne'

theorem c_ne {N : ℕ} (h : 0 < N) : c N F ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero (K_ne h)) (L_ne h)

theorem tr_expand (N : ℕ) (v : Six F) :
    tr N v = 20 * c N F * v 0 * v 1 +
      ((v 2 + 5*v 3)^2 - 5*(2*v 3)^2)
        - N * ((v 4)^2 + 5*(v 5)^2 +
          20*(((H N : F) - K N) / (2*(L N : F)))*v 4*v 5) := by
  simp [tr,ternary,groups,beta,QuadraticAlgebra.trace_def,sq]
  ring

theorem trace_binary {N : ℕ} (h : 0 < N) (x y : F) :
    x^2+5*y^2+20*(((H N : F) - K N) / (2*(L N : F)))*x*y =
      (x + 5*((H N : F) - K N)*y/L N)^2 + 5 * Δ N * (2*y/L N)^2 := by
  have hl : (L N : F) ≠ 0 := L_ne h
  field_simp
  rw [other_norm,L]
  push_cast
  ring

end

end TruthMines.OddTrace
