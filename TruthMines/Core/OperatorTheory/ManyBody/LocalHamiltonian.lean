/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Local Hamiltonians on finite product Hilbert spaces

The product basis is indexed by functions from the sites to the onsite basis.
An embedding of a window lifts a local matrix by the identity on spectator
sites; in particular, a periodic wrap is not a boundary condition on vectors.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.ManyBody

variable {α β σ : Type*} {L r : ℕ}

/-- The computational product basis of a finite chain of length `L`. -/
abbrev Configuration (L : ℕ) (σ : Type*) := Fin L → σ

/-- The actual complex finite-dimensional product Hilbert space. -/
abbrev SpinSpace (L : ℕ) (σ : Type*) [Fintype σ] :=
  EuclideanSpace ℂ (Configuration L σ)

/-- Configurations agreeing outside the interaction window. -/
def SameSpectators (sites : α ↪ β) (x y : β → σ) : Prop :=
  ∀ i ∉ Set.range sites, x i = y i

/-- Extend a matrix on the embedded sites by the identity on the complement. -/
noncomputable def liftLocal (sites : α ↪ β) (h : Matrix (α → σ) (α → σ) ℂ) :
    Matrix (β → σ) (β → σ) ℂ := by
  classical
  exact fun x y => if SameSpectators sites x y then h (x ∘ sites) (y ∘ sites) else 0

/-- The consecutive cyclic window of width `r` starting at `j`. -/
def periodicWindow [NeZero L] (hr : r ≤ L) (j : Fin L) : Fin r ↪ Fin L where
  toFun k := j + k.castLE hr
  inj' := by
    intro a b hab
    have hcast : a.castLE hr = b.castLE hr := add_left_cancel hab
    exact Fin.ext (congrArg (fun i : Fin L => i.val) hcast)

variable [Fintype σ] [DecidableEq σ]

/-- A periodic Hamiltonian obtained by summing all translates of one term. -/
noncomputable def periodicHamiltonian [NeZero L] (hr : r ≤ L)
    (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) :
    Matrix (Configuration L σ) (Configuration L σ) ℂ :=
  ∑ j : Fin L, liftLocal (periodicWindow hr j) h

/-- The usual total charge in the product basis. -/
def totalCharge (q : σ → ℤ) (x : Configuration L σ) : ℤ := ∑ i, q (x i)

/-- A local term preserving the total onsite charge of its window. -/
def PreservesLocalCharge (q : σ → ℤ) (h : Matrix (Fin r → σ) (Fin r → σ) ℂ) : Prop :=
  ∀ x y, totalCharge q x ≠ totalCharge q y → h x y = 0

/-- A spin vector in the charge sector `M`, stated in the computational basis. -/
def InChargeSector (q : σ → ℤ) (M : ℤ) (ψ : SpinSpace L σ) : Prop :=
  ∀ x, totalCharge q x ≠ M → ψ x = 0

/-- The real Rayleigh expectation of a matrix in a spin vector. -/
noncomputable def energy (H : Matrix (Configuration L σ) (Configuration L σ) ℂ)
    (ψ : SpinSpace L σ) : ℝ :=
  (inner ℂ ψ (H.toEuclideanLin ψ)).re

/-- One-cell translation, given by the permutation of the computational basis. -/
noncomputable def translate [NeZero L] (ψ : SpinSpace L σ) : SpinSpace L σ :=
  WithLp.toLp 2 fun x => ψ (fun i => x (i + 1))

omit [Fintype σ] [DecidableEq σ] in
theorem liftLocal_isHermitian {sites : α ↪ β} {h : Matrix (α → σ) (α → σ) ℂ}
    (hh : h.IsHermitian) : (liftLocal sites h).IsHermitian := by
  classical
  rw [Matrix.IsHermitian]
  ext x y
  have hsymm : SameSpectators sites y x ↔ SameSpectators sites x y :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  have hu := congrFun (congrFun hh.eq (x ∘ sites)) (y ∘ sites)
  simp only [Matrix.conjTranspose_apply] at hu
  by_cases hx : SameSpectators sites x y
  · simpa [liftLocal, hx, hsymm] using hu
  · simp [liftLocal, hx, hsymm]

end TruthMines.Core.OperatorTheory.ManyBody
