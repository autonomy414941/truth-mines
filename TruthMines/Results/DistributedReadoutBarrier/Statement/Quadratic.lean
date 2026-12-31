module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Outgoing

/-!
# Quadratic spectral comparison of protected programs

One of two opposite phases can be chosen for each changed player.
The chosen unitary may depend on a list of test vectors. It preserves
all their mutual overlaps and transfers the sum of their energies.
This applies to a single ground vector or a family of eigenvectors.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def twoPhases (U V G H : Op α) (e : ℝ) : Prop :=
  ∀ x, |energy H (U *ᵥ x) + energy H (V *ᵥ x) - 2 * energy G x| ≤
    2 * (e * vectorNormSq x)

def ensemble {k : ℕ} (L : Op α) (v : Fin k → α → ℂ) : ℝ := ∑ j, energy L (v j)

def transfer (G H : Op α) (e : ℝ) : Prop :=
  ∀ (k : ℕ) (v : Fin k → α → ℂ), ∃ U : Op α, Uᴴ*U = 1 ∧ U*Uᴴ = 1 ∧
    ensemble H (fun i => U *ᵥ v i) ≤ ensemble G v + e * ∑ i, vectorNormSq (v i)

def price {m : ℕ} (q : ℕ) (ends : Fin m → Finset ℕ) (p : Fin m → ℝ) : ℝ :=
  ∑ i, p i * ((ends i).card * chord q ^ 2)

def quadratic {m : ℕ} (q : ℕ) (Y N : Fin m → Op α) (ends : Fin m → Finset ℕ) : Prop :=
  ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    price q ends p ≤ 2 * (Real.pi / (2*q))^2 ∧
    transfer (program Y p) (program N p) (price q ends p) ∧
    transfer (program N p) (program Y p) (price q ends p)

end
end TruthMines.Results.DistributedReadoutBarrier
