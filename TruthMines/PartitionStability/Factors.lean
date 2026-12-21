import TruthMines.Core.Algebra.PartitionRank

/-! A partition product is a product of two lower-degree polynomials. -/

open Finset MvPolynomial TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.PartitionStability

noncomputable section

variable {V K E ι ο : Type} [Field K] [Field E] [Fintype ι] [Fintype ο] {n : ℕ}

theorem map_multilinear [Algebra K E] (T : Tensor n ι ο K) :
    MvPolynomial.map (algebraMap K E) (multilinear T) = multilinear (change E T) := by
  simp [multilinear,polynomial,shift,change]

/-- At most r products of polynomials of degree strictly below d. -/
def Products (d : ℕ) (P : MvPolynomial V K) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (L R : I → MvPolynomial V K), Fintype.card I ≤ r ∧
    (∀ i, (L i).totalDegree < d ∧ (R i).totalDegree < d) ∧ P = ∑ i, L i * R i

/-- Used for forms of degree d, including zero, with d ≥ 2. -/
def schmidt (d : ℕ) (P : MvPolynomial V K) := sInf {r | Products d P r}

def leftForm (P : Piece n ι ο K) : Form n ι ο K :=
  ∑ f, C (P.coeff f) * ∏ i : ↥P.mask, X (Sum.inl (i.val,f i))

def rightForm (P : Piece n ι ο K) : Form n ι ο K :=
  ∑ o, X (Sum.inr o) * ∑ g, C (P.other g o) *
    ∏ i : {i // i ∉ P.mask}, X (Sum.inl (i.val,g i))

theorem piece_degree (P : Piece n ι ο K) :
    (leftForm P).totalDegree < n+1 ∧ (rightForm P).totalDegree < n+1 := by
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

theorem piece_factor (P : Piece n ι ο K) :
    multilinear P.entry = leftForm P * rightForm P := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ P.mask) (fun _ => ι)
  let a (f : ↥P.mask → ι) : Form n ι ο K :=
    C (P.coeff f) * ∏ i : ↥P.mask, X (Sum.inl (i.val,f i))
  let b (o : ο) (g : {i // i ∉ P.mask} → ι) : Form n ι ο K :=
    C (P.other g o) * ∏ i : {i // i ∉ P.mask}, X (Sum.inl (i.val,g i))
  rw [multilinear,rightForm,mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_left_comm (leftForm P)]
  refine congrArg (X (Sum.inr o) * ·) ?_
  calc
    _ = ∑ f, a (e f).1 * b o (e f).2 := by
      refine sum_congr rfl fun f _ => ?_
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ P.mask)]
      simp only [Piece.entry,map_mul,shift,Pi.zero_apply,map_zero,add_zero]
      rw [mul_mul_mul_comm]
      unfold a b
      congr! 4
    _ = ∑ fg : (↥P.mask → ι) × ({i // i ∉ P.mask} → ι), a fg.1 * b o fg.2 :=
      e.sum_comp (fun fg => a fg.1 * b o fg.2)
    _ = (∑ f, a f) * ∑ g, b o g := by
      rw [Fintype.sum_prod_type,sum_mul]
      simp only [mul_sum]

theorem products_of_rank (hn : 0 < n) (T : Tensor n ι ο K) :
    Products (n+1) (multilinear T) (rank T) := by
  obtain ⟨I,hI,P,hc,hP⟩ := attained hn T
  refine ⟨I,hI,fun i => leftForm (P i),fun i => rightForm (P i),hc,
    fun i => piece_degree (P i),?_⟩
  unfold Represents at hP
  simp only [← piece_factor,multilinear,polynomial,hP,map_sum,sum_mul]
  rw [sum_comm (f := fun i o => X (Sum.inr o) * ∑ f, C ((P i).entry f o) *
    ∏ j, shift Sum.inl 0 j (f j))]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm, mul_sum]

theorem schmidt_le (hn : 0 < n) (T : Tensor n ι ο K) :
    schmidt (n+1) (multilinear T) ≤ rank T :=
  Nat.sInf_le (s := {r | Products (n+1) (multilinear T) r}) (products_of_rank hn T)

end
end TruthMines.PartitionStability
