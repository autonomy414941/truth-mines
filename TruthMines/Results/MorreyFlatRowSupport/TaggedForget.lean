module

public import TruthMines.Results.MorreyFlatRowSupport.Statement.TaggedTree
public import TruthMines.Results.MorreyFlatRowSupport.Completion

@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- Forgetting tags and counts keeps precisely the actual positive measure
and produces a finite rank-one laminate in the ordinary sense. -/
theorem CompletedTree.forget {S : Set Mat₂} {p₀ : Row} {m : ℝ} {A : Mat₂}
    {μ ν : AtomicMass} {n s : ℕ} (T : CompletedTree S p₀ m A μ ν n s) :
    FiniteLaminate S m A (μ+ν) := by
  induction T with
  | original A hA w hw => simpa using FiniteLaminate.leaf A hA w hw
  | correcting A hA _ w hw => simpa using FiniteLaminate.leaf A hA w hw
  | join _ _ h hC hbar ih jh =>
    simpa only [add_add_add_comm] using FiniteLaminate.join ih jh h hC hbar

end TruthMines.Results.MorreyFlatRowSupport
end
