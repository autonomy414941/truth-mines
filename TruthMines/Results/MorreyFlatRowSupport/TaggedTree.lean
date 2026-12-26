module

public import TruthMines.Results.MorreyFlatRowSupport.Completion

/-! Provenance and multiplicity of the leaves of an actual finite split. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- Besides the usual root, this tree certifies *separately* the exact two
leaf measures and the number of leaves producing each. A correction leaf
can only occur on the prescribed first-row plane. The two colours can share
a matrix without loss of provenance. -/
inductive CompletedTree (S : Set Mat₂) (p₀ : Row) :
    ℝ → Mat₂ → AtomicMass → AtomicMass → ℕ → ℕ → Prop where
  | original (A : Mat₂) (hA : A ∈ S) (w : ℝ) (hw : 0 < w) :
      CompletedTree S p₀ w A (Finsupp.single A w) 0 1 0
  | correcting (A : Mat₂) (hA : A ∈ S) (hrow : A 0 = p₀) (w : ℝ) (hw : 0 < w) :
      CompletedTree S p₀ w A 0 (Finsupp.single A w) 0 1
  | join {A B C : Mat₂} {u v : ℝ} {μ μ' ν ν' : AtomicMass} {n n' s s' : ℕ}
      (left : CompletedTree S p₀ u A μ ν n s)
      (right : CompletedTree S p₀ v B μ' ν' n' s') (singular : (A-B).det = 0)
      (hC : C ∈ S) (barycentre : (u+v) • C = u • A + v • B) :
      CompletedTree S p₀ (u+v) C (μ+μ') (ν+ν') (n+n') (s+s')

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
