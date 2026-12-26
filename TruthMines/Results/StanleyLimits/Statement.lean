module

public import TruthMines.Results.AnalyticSpread.Statement
public import TruthMines.Core.Combinatorics.StanleyDecomposition

/-!
# Statements for Limiting Stanley Depths from Compact Faces

Defines the dilated lattice family `lattice`, lower/upper depth witnesses `Floor` and `Ceiling`,
and exact Stanley depth `Exact`, together with `Claim.lower_all` and `Claim.eventual_depths`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StanleyLimits

open TruthMines.Core.Combinatorics
open TruthMines.Results.AnalyticSpread

variable {W : Type}

/-- The lattice points of a positive real dilate. -/
def lattice (G : Finset (W → ℕ)) (a : ℝ) :=
  {x : W → ℕ | a⁻¹ • point x ∈ newton G}

/-- A decomposition witnessing Stanley depth at least n-d. -/
def Floor [Fintype W] (D : Set (W → ℕ)) (d : ℕ) :=
  ∃ P, Decomposes D P ∧ ∀ p ∈ P, Fintype.card W ≤ p.free.card + d

def Ceiling [Fintype W] (D : Set (W → ℕ)) (d : ℕ) :=
  ∀ P, Decomposes D P → ∃ p ∈ P, p.free.card + d ≤ Fintype.card W

/-- The maximum over decompositions of the minimum number of free
variables is exactly the number of variables minus d. -/
def Exact [Fintype W] (D : Set (W → ℕ)) (d : ℕ) := Floor D d ∧ Ceiling D d

/-! ## Claims -/

/-- Lower bounds hold at every positive real scale `a > 0`. -/
def Claim.lower_all : Prop :=
  ∀ {W : Type} [Fintype W] {G : Finset (W → ℕ)}, G.Nonempty →
    ∀ {d : ℕ}, spread G = d + 1 →
    ∀ {a : ℝ}, 0 < a →
      Floor (lattice G a) d ∧ Floor (lattice G a)ᶜ (d + 1)

/-- For a nonempty proper Newton polyhedron, if d is the maximum
compact face dimension, the lattice ideal and its quotient eventually
have Stanley depths n-d and n-d-1, respectively. -/
def Claim.eventual_depths : Prop :=
  ∀ {W : Type} [Fintype W] (G : Finset (W → ℕ)), G.Nonempty →
    (0 : W → ℝ) ∉ newton G →
    ∃ (d : ℕ) (R : ℝ), spread G = d + 1 ∧ 0 < R ∧ ∀ a : ℝ, R ≤ a →
      Exact (lattice G a) d ∧ Exact (lattice G a)ᶜ (d + 1)

end TruthMines.Results.StanleyLimits
