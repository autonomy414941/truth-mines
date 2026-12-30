module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Clock

/-!
# Folded Boolean lattice in a data frame

Here the energy is a sum over edges of the entire Boolean lattice.
The full and empty subsets share their clock vertex with twist J.
The amplitudes s determine each two-vertex orthogonal rejection
projector. The data at every distinct vertex are arbitrary.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



namespace Clock

abbrev Subsets (d : ℕ) := Finset (Fin d)

def layer (d t : ℕ) := powersetCard t (univ : Subsets d)

def levelMass (d : ℕ) (s : ℕ → ℝ) (t : ℕ) : ℝ := (d.choose t:ℝ) * (s t)^2

def profile (d : ℕ) (z : ℝ) (s : ℕ → ℝ) : Prop :=
  (∀ t ≤ d, 0 < s t) ∧ s d = s 0 ∧ weights d z (levelMass d s)

variable {α : Type} [Fintype α]

def dataNorm (d : ℕ) (v : Subsets d → α → ℂ) : ℝ :=
  ∑ t ∈ range d, ∑ S ∈ layer d t, vectorNormSq (v S)

def test (a b : ℝ) (u v : α → ℂ) : ℝ :=
  vectorNormSq ((a:ℂ) • v - (b:ℂ) • u) / (a^2 + b^2)

def lattice (d : ℕ) (s : ℕ → ℝ) (v : Subsets d → α → ℂ) : ℝ :=
  (∑ t ∈ range d, ∑ S ∈ layer d t, ∑ i ∈ Sᶜ,
    test (s t) (s (t+1)) (v S) (v (insert i S))) / d

def folded (d : ℕ) (s : ℕ → ℝ) (B : Op α) (v : Subsets d → α → ℂ) : ℝ :=
  (vectorNormSq (B *ᵥ v ∅) + lattice d s v) / 3

end Clock

open Clock

def Claim.folded : Prop :=
  ∀ (d : ℕ) (z : ℝ) (s : ℕ → ℝ), 2 ≤ d → profile d z s →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (B J : Op α),
      Jᴴ * J = 1 → (1+J)*B = 1+J →
      ∀ v : Subsets d → α → ℂ, v univ = J *ᵥ v ∅ →
        dataNorm d v ≤ 18 * z * (d:ℝ)^2 * Clock.folded d s B v

def Claim.folded_zero : Prop :=
  ∀ (d : ℕ) (z : ℝ) (s : ℕ → ℝ), 2 ≤ d → profile d z s →
    ∀ (α : Type) [Fintype α] (B J : Op α) (u : α → ℂ),
      0 < vectorNormSq u → J *ᵥ u = u → B *ᵥ u = 0 →
      ∃ v : Subsets d → α → ℂ, v univ = J *ᵥ v ∅ ∧
        0 < dataNorm d v ∧ Clock.folded d s B v = 0

end
end TruthMines.Results.DistributedReadoutBarrier
