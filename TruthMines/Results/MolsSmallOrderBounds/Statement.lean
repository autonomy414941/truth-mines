module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Statement: Certified Small-Order MOLS Lower Bounds and RDM Row-Quotient Width Barriers
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MolsSmallOrderBounds

/-- A Latin square of order `n` is an `n × n` matrix over `Fin n` in which every row and every
column is injective (hence a permutation of `Fin n`). -/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  row_injective : ∀ i, Function.Injective (mat i)
  col_injective : ∀ j, Function.Injective (mat.transpose j)

noncomputable instance latinSquareFintype (n : ℕ) : Fintype (LatinSquare n) := by
  classical
  exact Fintype.ofEquiv
    {mat : Matrix (Fin n) (Fin n) (Fin n) //
      (∀ i, Function.Injective (mat i)) ∧ (∀ j, Function.Injective (mat.transpose j))}
    { toFun := fun ⟨mat, h⟩ => ⟨mat, h.1, h.2⟩
      invFun := fun L => ⟨L.mat, L.row_injective, L.col_injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Two Latin squares `L` and `M` of order `n` are orthogonal if their cellwise superposition
`(i, j) ↦ (L_{i,j}, M_{i,j})` is injective on `Fin n × Fin n`. -/
def IsOrthogonal {n : ℕ} (L M : LatinSquare n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (L.mat p.1 p.2, M.mat p.1 p.2)

/-- `maxMOLS n` is `N(n)` (OEIS `A001438` / Erdős Problem `#724`), the maximum cardinality of a
pairwise orthogonal family of Latin squares of order `n`. -/
noncomputable def maxMOLS (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (LatinSquare n), S.card = k ∧
    (S : Set (LatinSquare n)).Pairwise IsOrthogonal}

/-- A pure index-1 relative difference matrix `RDM(w, 1; G, K)` over an additive abelian group `G`
relative to an additive subgroup `K`. -/
structure RelativeDifferenceMatrix (ρ : Type*) [Fintype ρ] (G : Type*) [AddCommGroup G]
    (K : AddSubgroup G) (w : ℕ) where
  entry : ρ → Fin w → G
  diff_not_mem : ∀ r : ρ, ∀ i j : Fin w, i ≠ j → entry r j - entry r i ∉ K
  diff_injective : ∀ i j : Fin w, i ≠ j →
    Function.Injective (fun r : ρ => entry r j - entry r i)

/-- A single-infinity relative difference matrix `RDM*(w, 1; G, K)` with entries in `Option G`. -/
structure SingleInfinityRDM (ρ : Type*) [Fintype ρ] (G : Type*) [AddCommGroup G]
    (K : AddSubgroup G) (w : ℕ) where
  entry : ρ → Fin w → Option G
  no_double_infinity : ∀ r : ρ, ∀ i j : Fin w, i ≠ j → entry r i = none → entry r j ≠ none
  finite_diff_not_mem : ∀ r : ρ, ∀ i j : Fin w, i ≠ j → ∀ x y : G,
    entry r i = some x → entry r j = some y → y - x ∉ K

/-- Row-quotient width barrier for pure and single-infinity `(G, K)`-relative difference matrices. -/
def Claim.rdmRowQuotientWidthBarrier : Prop :=
  ∀ (ρ G : Type) [Fintype ρ] [Nonempty ρ] [AddCommGroup G]
    (K : AddSubgroup G) [Fintype (G ⧸ K)] (k : ℕ),
    (Nonempty (RelativeDifferenceMatrix ρ G K (k + 2)) → k ≤ Fintype.card (G ⧸ K) - 2) ∧
    (Nonempty (SingleInfinityRDM ρ G K (k + 2)) → k ≤ Fintype.card (G ⧸ K) - 1)

def Claim.maxMOLS_134_ge_7 : Prop := 7 ≤ maxMOLS 134
def Claim.maxMOLS_190_ge_7 : Prop := 7 ≤ maxMOLS 190
def Claim.maxMOLS_204_ge_7 : Prop := 7 ≤ maxMOLS 204
def Claim.maxMOLS_218_ge_7 : Prop := 7 ≤ maxMOLS 218
def Claim.maxMOLS_249_ge_8 : Prop := 8 ≤ maxMOLS 249
def Claim.maxMOLS_260_ge_7 : Prop := 7 ≤ maxMOLS 260
def Claim.maxMOLS_330_ge_7 : Prop := 7 ≤ maxMOLS 330
def Claim.maxMOLS_345_ge_8 : Prop := 8 ≤ maxMOLS 345
def Claim.maxMOLS_478_ge_7 : Prop := 7 ≤ maxMOLS 478
def Claim.maxMOLS_498_ge_7 : Prop := 7 ≤ maxMOLS 498
def Claim.maxMOLS_945_ge_16 : Prop := 16 ≤ maxMOLS 945
def Claim.maxMOLS_1137_ge_16 : Prop := 16 ≤ maxMOLS 1137
def Claim.maxMOLS_1265_ge_16 : Prop := 16 ≤ maxMOLS 1265
def Claim.maxMOLS_1329_ge_16 : Prop := 16 ≤ maxMOLS 1329
def Claim.maxMOLS_1713_ge_16 : Prop := 16 ≤ maxMOLS 1713
def Claim.maxMOLS_2097_ge_16 : Prop := 16 ≤ maxMOLS 2097
def Claim.maxMOLS_2673_ge_16 : Prop := 16 ≤ maxMOLS 2673
def Claim.maxMOLS_2865_ge_16 : Prop := 16 ≤ maxMOLS 2865
def Claim.maxMOLS_3185_ge_16 : Prop := 16 ≤ maxMOLS 3185
def Claim.maxMOLS_3377_ge_16 : Prop := 16 ≤ maxMOLS 3377
def Claim.maxMOLS_3633_ge_16 : Prop := 16 ≤ maxMOLS 3633
def Claim.maxMOLS_3825_ge_16 : Prop := 16 ≤ maxMOLS 3825
def Claim.maxMOLS_4209_ge_16 : Prop := 16 ≤ maxMOLS 4209
def Claim.maxMOLS_4529_ge_16 : Prop := 16 ≤ maxMOLS 4529
def Claim.maxMOLS_4977_ge_16 : Prop := 16 ≤ maxMOLS 4977
def Claim.maxMOLS_5553_ge_16 : Prop := 16 ≤ maxMOLS 5553
def Claim.maxMOLS_5745_ge_16 : Prop := 16 ≤ maxMOLS 5745
def Claim.maxMOLS_5873_ge_16 : Prop := 16 ≤ maxMOLS 5873
def Claim.maxMOLS_6897_ge_16 : Prop := 16 ≤ maxMOLS 6897
def Claim.maxMOLS_9393_ge_16 : Prop := 16 ≤ maxMOLS 9393
def Claim.maxMOLS_9585_ge_16 : Prop := 16 ≤ maxMOLS 9585
def Claim.maxMOLS_7377_ge_16 : Prop := 16 ≤ maxMOLS 7377
def Claim.maxMOLS_8337_ge_16 : Prop := 16 ≤ maxMOLS 8337

end TruthMines.Results.MolsSmallOrderBounds
