module

public import TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Statement

/-!
# Open Frontier Questions for Chern's Second Gap Conjecture

Records the open full Chern second gap conjectures (`S > n ⟹ 2 n ≤ S` for `n ≥ 4`) beyond the
settled pinching bounds proved in `TruthMines.Results.ChernMinimalHypersurfaceSecondGap.Solution`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

/-- **Full Chern Second Gap Conjecture (Complete CSC Minimal Hypersurface Models, `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `2 n ≤ S`. -/
def ChernFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompleteCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

/-- **Full Chern Second Gap Conjecture (Closed CSC Minimal Hypersurface Models, `n ≥ 4`)**:
every closed CSC minimal hypersurface model `M : CompactCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `2 n ≤ S`. -/
def ChernCompactFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → CompactCSCMinimalHypersurfaceModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

/-- **Full Chern Second Gap Conjecture on General-Orthonormal-Frame 5-Jet Models (`n ≥ 4`)**:
every complete general-frame CSC minimal hypersurface model `M : GaussCodazziCompleteModel n S`
of dimension `n ≥ 4` with `S > n` satisfies `2 n ≤ S`. -/
def ChernGaussCodazziFullSecondGapConjecture : Prop :=
  ∀ (n : ℕ) (S : ℝ), 4 ≤ n → GaussCodazziCompleteModel n S →
    (n : ℝ) < S → 2 * (n : ℝ) ≤ S

end TruthMines.ChernMinimalHypersurfaceSecondGap
