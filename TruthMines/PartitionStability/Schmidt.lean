import TruthMines.PartitionStability.Recovery

/-!
The multilinear polynomial on the direct sum of all n+1 coordinate
spaces. Factors in a Schmidt decomposition may be inhomogeneous.
-/

open Finset MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {V K E ι ο : Type} [Field K] [Field E] [Fintype ι] [Fintype ο] {n : ℕ}

abbrev Variables (n : ℕ) (ι ο : Type) := (Fin n × ι) ⊕ ο

abbrev Form (n : ℕ) (ι ο K : Type) [Field K] := MvPolynomial (Variables n ι ο) K

def multilinear (T : Tensor n ι ο K) : Form n ι ο K :=
  ∑ o, X (Sum.inr o) * polynomial T (shift Sum.inl 0) o

theorem map_multilinear [Algebra K E] (T : Tensor n ι ο K) :
    MvPolynomial.map (algebraMap K E) (multilinear T) = multilinear (change E T) := by
  simp [multilinear,polynomial,shift,change]

/-- At most r products of polynomials of degree strictly below d. -/
def Products (d : ℕ) (P : MvPolynomial V K) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (L R : I → MvPolynomial V K), Fintype.card I ≤ r ∧
    (∀ i, (L i).totalDegree < d ∧ (R i).totalDegree < d) ∧ P = ∑ i, L i * R i

/-- Used for forms of degree d, including zero, with d ≥ 2. -/
def schmidt (d : ℕ) (P : MvPolynomial V K) := sInf {r | Products d P r}

def SchmidtStable (n : ℕ) (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι ο : Type) [Fintype ι] [Fintype ο] (T : Tensor n ι ο K),
    schmidt (n+1) (multilinear T) ≤
      C * schmidt (n+1) (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (multilinear T))

def Piece.leftForm (P : Piece n ι ο K) : Form n ι ο K :=
  ∑ f, C (P.coeff f) * ∏ i : ↥P.mask, X (Sum.inl (i.val,f i))

def Piece.rightForm (P : Piece n ι ο K) : Form n ι ο K :=
  ∑ o, X (Sum.inr o) * ∑ g, C (P.other g o) *
    ∏ i : {i // i ∉ P.mask}, X (Sum.inl (i.val,g i))

theorem Piece.degree (P : Piece n ι ο K) :
    P.leftForm.totalDegree < n+1 ∧ P.rightForm.totalDegree < n+1 := by
  have hc : P.mask.card ≤ n := by simpa using card_le_univ P.mask
  have hp := P.active.card_pos
  constructor
  · apply Nat.lt_succ_of_le
    refine totalDegree_finsetSum_le fun i _ =>
      (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_C _).le
        (totalDegree_finsetProd _ _)).trans ?_)
    simpa using hc
  apply Nat.lt_succ_of_le
  refine totalDegree_finsetSum_le fun o _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  refine (Nat.add_le_add_left (show _ ≤ n - P.mask.card from ?_) 1).trans (by omega)
  refine totalDegree_finsetSum_le fun g _ =>
    (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_C _).le
      (totalDegree_finsetProd _ _)).trans ?_)
  simp [Fintype.card_subtype_compl (fun i => i ∈ P.mask)]

end
end TruthMines.PartitionStability
