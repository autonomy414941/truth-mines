module

public import TruthMines.Results.LocalDegeneracy.Products
public import TruthMines.Results.LocalDegeneracy.Discount
public import TruthMines.Results.LocalDegeneracy.Choice

/-!
# Supermartingale estimates with a local update rule
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

open TruthMines.Core.Combinatorics

variable {K : Type*} {A : OrderData V} {x y : V}

namespace Scale

variable {P : Scale} {w : V → K → ℚ} {L : V → Finset K} {W : Finset V}

variable {D : Law K}

theorem Allowed.penalty_mean (ok : P.Allowed w x D) (h : P.Bounded w)
    (tri : Sparse A) (L : V → Finset K) (y : V) :
    D.mean (fun i => P.penalty A L (P.update A w x D i) y) ≤ P.penalty A L w y := by
  let f (i) := P.factor A (P.update A w x D i) y
  let b := P.factor A (P.skip A w x D) y
  have off (i c : K) (hne : i ≠ c) : f i c = b c := by
    simp [f, b, factor, score, update, hne]
  unfold penalty
  rw [D.scale]
  exact mul_le_mul_of_nonneg_left (D.product f b (P.factor A w y)
    (fun i c => (ok.bounds h A i).factor_nn A y c)
    ((ok.skip_bounds h A).factor_nn A y) off (ok.side h tri y)
    (ok.factor_mean h tri y) (L y)) (by positivity)

/-- A decision only changes the penalty at a successor or a successor of one. -/
def affects (A : OrderData V) (x y : V) : Prop :=
  x ∈ A.pred y ∨ ∃ z ∈ A.pred y, x ∈ A.pred z

theorem penalty_fixed (P : Scale) (A : OrderData V) (w : V → K → ℚ) (L : V → Finset K)
    (x : V) (D : Law K) (i : K) (y : V) (hn : ¬affects A x y) :
    P.penalty A L (P.update A w x D i) y = P.penalty A L w y := by
  have self : x ∉ A.pred y := fun he => hn (Or.inl he)
  unfold penalty
  congr 1
  refine prod_congr rfl fun c _ => ?_
  have eq : (∑ z ∈ A.pred y, P.update A w x D i z c) = ∑ z ∈ A.pred y, w z c :=
    sum_congr rfl fun z hz => P.fixed (fun he => hn (Or.inr ⟨z, hz, he⟩)) w D i c
  simp only [factor, score, eq, P.fixed self]

variable [Fintype V] {Z : Zone V}

/-- One can assign x a color of positive mass preserving positivity everywhere. -/
theorem Allowed.decide (ok : P.Allowed w x D) (h : P.Bounded w)
    (tri : Sparse A) (cover : Z.Together (affects A x))
    (safe : Z.Safe (P.penalty A L w)) :
    ∃ i ∈ D.choices, 0 < D.mass i ∧ Z.Safe (P.penalty A L (P.update A w x D i)) :=
  Zone.choose D _ safe (h.penalty_nn A L)
    (fun i => (ok.bounds h A i).penalty_nn A L) cover
    (P.penalty_fixed A w L x D) (ok.penalty_mean h tri L)

end Scale

end TruthMines.Results.LocalDegeneracy
