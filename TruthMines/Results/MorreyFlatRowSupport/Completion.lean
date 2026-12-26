module

public import TruthMines.Results.MorreyFlatRowSupport.Statement.AtomicMass

@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- A finite binary rank-one splitting tree, recording its leaf measure,
root mass and root matrix. A branch with equal end matrices is allowed. -/
inductive FiniteLaminate (S : Set Mat₂) : ℝ → Mat₂ → AtomicMass → Prop where
  | leaf (A : Mat₂) (hA : A ∈ S) (w : ℝ) (hw : 0 < w) :
      FiniteLaminate S w A (Finsupp.single A w)
  | join {A B C : Mat₂} {u v : ℝ} {μ ν : AtomicMass}
      (left : FiniteLaminate S u A μ) (right : FiniteLaminate S v B ν)
      (singular : (A - B).det = 0) (hC : C ∈ S)
      (barycentre : (u + v) • C = u • A + v • B) :
      FiniteLaminate S (u + v) C (μ + ν)

end TruthMines.Results.MorreyFlatRowSupport
end
