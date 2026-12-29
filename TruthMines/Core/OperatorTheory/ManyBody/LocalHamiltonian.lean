/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Endpoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fin.Embedding

/-!
# Local Hamiltonians on finite product Hilbert spaces

The product basis is indexed by functions from the sites to the onsite basis.
An embedding of a window lifts a local matrix by the identity on spectator
sites; in particular, a periodic wrap is not a boundary condition on vectors.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker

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

/-- A product-basis configuration splits into the embedded window and
its complementary spectator configuration. -/
noncomputable def splitConfigurations (sites : α ↪ β) :
    (β → σ) ≃ (α → σ) × ({i : β // i ∉ Set.range sites} → σ) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (· ∈ Set.range sites) (fun _ => σ)).trans
    ((Equiv.arrowCongr (Equiv.ofInjective sites sites.injective).symm (Equiv.refl σ)).prodCongr
      (Equiv.refl _))

@[simp] theorem splitConfigurations_fst (sites : α ↪ β) (x : β → σ) :
    (splitConfigurations sites x).1 = x ∘ sites := rfl

@[simp] theorem splitConfigurations_snd (sites : α ↪ β) (x : β → σ) :
    (splitConfigurations sites x).2 = fun i : {j : β // j ∉ Set.range sites} => x i.val := rfl

theorem sameSpectators_iff (sites : α ↪ β) (x y : β → σ) :
    SameSpectators sites x y ↔ (splitConfigurations sites x).2 = (splitConfigurations sites y).2 := by
  rw [splitConfigurations_snd, splitConfigurations_snd]
  exact ⟨fun h => funext fun i => h i i.prop, fun he i hi => congrFun he ⟨i, hi⟩⟩

/-- Extend a matrix on the embedded sites by the identity on the complement.
This specializes the shared `Kitaev.inflate` along the embedding-induced
decomposition of the configuration basis. -/
noncomputable def liftLocal (sites : α ↪ β) (h : Matrix (α → σ) (α → σ) ℂ) :
    Matrix (β → σ) (β → σ) ℂ := by
  classical
  exact Kitaev.inflate (splitConfigurations sites) h

theorem liftLocal_apply (sites : α ↪ β) (h : Matrix (α → σ) (α → σ) ℂ) (x y : β → σ) :
    liftLocal sites h x y =
      (by classical exact if SameSpectators sites x y then h (x ∘ sites) (y ∘ sites) else 0) := by
  classical
  rw [liftLocal, Kitaev.inflate_apply, ← sameSpectators_iff,
    splitConfigurations_fst, splitConfigurations_fst]

/-- The consecutive cyclic window of width `r` starting at `j`. -/
def periodicWindow [NeZero L] (hr : r ≤ L) (j : Fin L) : Fin r ↪ Fin L :=
  (Fin.castLEEmb hr).trans (Equiv.addLeft j).toEmbedding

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

/-- The Euclidean-space Rayleigh expectation is the shared coordinate
expectation in the many-body operator API. -/
theorem energy_eq_kitaev_energy (H : Matrix (Configuration L σ) (Configuration L σ) ℂ)
    (ψ : SpinSpace L σ) : energy H ψ = Kitaev.energy H (fun x => ψ x) := by
  rw [energy, EuclideanSpace.inner_eq_star_dotProduct, Kitaev.energy, Kitaev.overlap,
    dotProduct_comm] <;> rfl

/-- One-cell translation, given by the permutation of the computational basis. -/
noncomputable def translate [NeZero L] (ψ : SpinSpace L σ) : SpinSpace L σ :=
  WithLp.toLp 2 fun x => ψ (fun i => x (i + 1))

omit [Fintype σ] [DecidableEq σ] in
theorem liftLocal_isHermitian {sites : α ↪ β} {h : Matrix (α → σ) (α → σ) ℂ}
    (hh : h.IsHermitian) : (liftLocal sites h).IsHermitian := by
  classical
  change (Kitaev.inflate (splitConfigurations sites) h)ᴴ =
    Kitaev.inflate (splitConfigurations sites) h
  change hᴴ = h at hh
  rw [Kitaev.inflate_adjoint, hh]

end TruthMines.Core.OperatorTheory.ManyBody
