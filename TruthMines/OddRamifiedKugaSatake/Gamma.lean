module

public import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring

/-!
# A representation for the rank-six even Clifford algebra

Use a negative unit vector to identify the even Clifford algebra with
the full Clifford algebra of a five-dimensional form. Two anticommuting
matrices generate the split matrix factor. Their product times the three
pure quaternion generators gives the remaining directions. Opposite signs
of the local square root give the two factors over the split centre.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Spin

open scoped Quaternion

variable {K : Type*} [Field K]

/-- Quaternion algebra with generators squaring to 2 and b. -/
abbrev D (b : K) := ℍ[K, (2 : K), b]

/-- One simple factor of the even Clifford algebra when the centre splits. -/
abbrev Block (b : K) := Matrix (Fin 2) (Fin 2) (D b)

/-- The five-dimensional complement of a negative unit vector. -/
def five (b c : K) : QuadraticForm K (Fin 5 → K) :=
  QuadraticMap.weightedSumSquares K ![1, 1, -2, -b, c]

/-- Normal form for the rank-six rational trace polarization. -/
abbrev six (b c : K) := CliffordAlgebra.EquivEven.Q' (five b c)

theorem five_apply (b c : K) (v : Fin 5 → K) :
    five b c v = v 0 ^ 2 + v 1 ^ 2 - 2 * v 2 ^ 2 - b * v 3 ^ 2 + c * v 4 ^ 2 := by
  simp [five, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]
  ring

theorem six_apply (b c : K) (v : (Fin 5 → K) × K) :
    six b c v = v.1 0 ^ 2 + v.1 1 ^ 2 - 2 * v.1 2 ^ 2 - b * v.1 3 ^ 2 +
      c * v.1 4 ^ 2 - v.2 ^ 2 := by
  rw [CliffordAlgebra.EquivEven.Q'_apply, five_apply, sq v.2]

/-- Images of vectors in a single block, with root parameter t. -/
def gamma (b t : K) : (Fin 5 → K) →ₗ[K] Block b where
  toFun v :=
    !![⟨v 0, 0, 0, 0⟩, ⟨v 1, v 2, v 3, t * v 4⟩;
       ⟨v 1, -v 2, -v 3, -(t * v 4)⟩, ⟨-v 0, 0, 0, 0⟩]
  map_add' x y := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;> simp [mul_add, add_comm]
  map_smul' a x := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
      simp [mul_left_comm, QuaternionAlgebra.smul_mk]

theorem gamma_square (b c t : K) (h : 2 * b * t ^ 2 = c) (v : Fin 5 → K) :
    gamma b t v * gamma b t v = algebraMap K (Block b) (five b c v) := by
  subst c
  rw [five_apply, Matrix.algebraMap_eq_diagonal]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply QuaternionAlgebra.ext <;>
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_two, sq,
      QuaternionAlgebra.algebraMap_eq] <;> ring

/-- Clifford map for one sign of the square root. -/
def representation (b c t : K) (h : 2 * b * t ^ 2 = c) :
    CliffordAlgebra (five b c) →ₐ[K] Block b :=
  CliffordAlgebra.lift _ ⟨gamma b t, gamma_square b c t h⟩

theorem representation_ι (b c t : K) (h : 2 * b * t ^ 2 = c) (v : Fin 5 → K) :
    representation b c t h (CliffordAlgebra.ι (five b c) v) = gamma b t v := by
  simp [representation]

/-- Simultaneous evaluation at the two possible signs. -/
def pair (b c t : K) (h : 2 * b * t ^ 2 = c) :
    CliffordAlgebra (five b c) →ₐ[K] Block b × Block b :=
  (representation b c t h).prod (representation b c (-t) (by rw [neg_sq, h]))

theorem pair_ι (b c t : K) (h : 2 * b * t ^ 2 = c) (v : Fin 5 → K) :
    pair b c t h (CliffordAlgebra.ι (five b c) v) = (gamma b t v, gamma b (-t) v) := by
  simp [pair, representation_ι]

end Spin

end TruthMines.OddRamifiedKugaSatake
