module

public import TruthMines.Results.MorreyFlatRowSupport.Statement.AtomicMass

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

end TruthMines.Results.MorreyFlatRowSupport
end
