module

public import TruthMines.Core.LinearAlgebra.PauliOperators
public import Mathlib.Analysis.Matrix.Order

/-!
# Statement: Exponential block lengths for the depolarizing quadratic criterion

States `Claim.depolarizing_schwarz`: for every integer `m ≥ 100`, if the
depolarizing error probability `e` satisfies `1/4 - 1/(10^25 * m^2) ≤ e ≤ 1/4`,
then the symmetrized Schwarz operator inequality holds on every block of length
`n ≤ 2^m` for every complex matrix `Z`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Depolarizing

open scoped BigOperators ComplexOrder Matrix
open Matrix

abbrev Letter := Fin 4
abbrev Word (ι : Type*) := ι → Letter
abbrev Bit := Fin 2
abbrev Bits (ι : Type*) := ι → Bit
abbrev Block (ι : Type*) := Matrix (Bits ι) (Bits ι) ℂ

def letter : Letter → Matrix Bit Bit ℂ := Core.LinearAlgebra.pauliMatrix

def pauli {ι : Type*} [Fintype ι] (P : Word ι) : Block ι :=
  Matrix.of fun i j => ∏ a, letter (P a) (i a) (j a)

def prob (e : ℝ) (a : Letter) := if a = 0 then 1 - e else e / 3

/-- The tensor power of the qubit depolarizing channel, with independent
probabilities `(1-e, e/3, e/3, e/3)` at every coordinate. -/
def dep (ι : Type*) [Fintype ι] [DecidableEq ι] (e : ℝ) : Block ι →ₗ[ℂ] Block ι where
  toFun Z := ∑ R : Word ι, ((∏ i, prob e (R i) : ℝ) : ℂ) • (pauli R * Z * pauli R)
  map_add' X Y := by simp [mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

/-- All symmetrized Schwarz inequalities through length `2^m`, up to the
cloning threshold from below. The operator difference is positive
semidefinite on the entire input Hilbert space. -/
def Claim.depolarizing_schwarz : Prop :=
  ∀ {m n : ℕ}, 100 ≤ m → n ≤ 2 ^ m →
    ∀ {e : ℝ}, e ≤ 1 / 4 → 1 / 4 - 1 / (10 ^ 25 * (m : ℝ) ^ 2) ≤ e →
      ∀ (Z : Block (Fin n)),
        (dep (Fin n) e (Z * Zᴴ + Zᴴ * Z) -
          (2 : ℂ) • (dep (Fin n) e Z * (dep (Fin n) e Z)ᴴ)).PosSemidef

end TruthMines.Results.Depolarizing
