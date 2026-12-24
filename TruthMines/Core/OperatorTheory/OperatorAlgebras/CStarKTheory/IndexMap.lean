module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.ComplexK

import Mathlib.Topology.Instances.Matrix

/-!
# `K₁` half-exactness, the index map `δ₁`, and the six-term left exact sequence

For any short exact sequence `0 → I →[φ] A →[ψ] B → 0` of complex (possibly non-unital)
C*-algebras, this module establishes:

* `K0.map_zero` and `K1.map_zero`: zero `⋆`-homomorphisms induce zero maps on `K₀` and `K₁`.
* `K1.halfExact`: exactness of `K₁(I) → K₁(A) → K₁(B)`.
* `K1.map_injective_of_splitExact` and `K1.splitExactEquiv`: split-exactness `K₁(A) ≃+ K₁(I) × K₁(B)`.
* `K1.indexMap`: the connecting index homomorphism `δ₁ : K₁(B) →+ K₀(I)`, constructed by lifting
  `u ⊕ u* ∈ U₀(M_{2n}(B⁺¹))` to `w ∈ U_{2n}(A⁺¹)` and pulling back `w (1_n ⊕ 0_n) w*` into
  `M_{2n}(I⁺¹)`, together with `K1.indexMap_eq_of_lift` and `K1.indexMap_naturality`.
* `K1.exact_map_indexMap` and `K1.exact_indexMap_map`: exactness at `K₁(B)` and `K₀(I)`, yielding
  the six-term left exact sequence `K₁(I) → K₁(A) → K₁(B) →[δ₁] K₀(I) → K₀(A) → K₀(B)`.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 9 (Sections 9.1–9.3).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. IV (§8).
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 8.
-/

@[expose] public section

open scoped CStarAlgebra

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

section BlockHelpers

private lemma diagSum_apply_finSum {R : Type*} [Zero R] {m n : ℕ} (a : Mat m R) (b : Mat n R)
    (i j : Fin (m + n)) :
    diagSum a b i j = match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
      | .inl i', .inl j' => a i' j'
      | .inr i', .inr j' => b i' j'
      | _, _ => 0 := by
  simp only [diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

private lemma equiv_sumSumSumComm_apply {α β γ δ : Type*} (x : (α ⊕ β) ⊕ (γ ⊕ δ)) :
    Equiv.sumSumSumComm α β γ δ x = match x with
      | .inl (.inl a) => .inl (.inl a)
      | .inl (.inr b) => .inr (.inl b)
      | .inr (.inl c) => .inl (.inr c)
      | .inr (.inr d) => .inr (.inr d) := by
  rcases x with (a | b) | (c | d) <;> rfl

private lemma block_trans_symm_inl {α₁ α₂ β₁ β₂ γ : Type*}
    (e₀ : γ ≃ α₁ ⊕ α₂) (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (x : β₁) :
    (e₀.trans (e₁.sumCongr e₂)).symm (Sum.inl x) = e₀.symm (Sum.inl (e₁.symm x)) := rfl

private lemma block_trans_symm_inr {α₁ α₂ β₁ β₂ γ : Type*}
    (e₀ : γ ≃ α₁ ⊕ α₂) (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (x : β₂) :
    (e₀.trans (e₁.sumCongr e₂)).symm (Sum.inr x) = e₀.symm (Sum.inr (e₂.symm x)) := rfl

private lemma diagSum_inl_inl {R : Type*} [Zero R] {m n : ℕ} (a : Mat m R) (b : Mat n R)
    (i j : Fin m) :
    diagSum a b (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = a i j := by
  simp [diagSum_apply_finSum]

private lemma diagSum_inr_inr {R : Type*} [Zero R] {m n : ℕ} (a : Mat m R) (b : Mat n R)
    (i j : Fin n) :
    diagSum a b (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = b i j := by
  simp [diagSum_apply_finSum]

private lemma diagSum_inl_inr {R : Type*} [Zero R] {m n : ℕ} (a : Mat m R) (b : Mat n R)
    (i : Fin m) (j : Fin n) :
    diagSum a b (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0 := by
  simp [diagSum_apply_finSum]

private lemma diagSum_inr_inl {R : Type*} [Zero R] {m n : ℕ} (a : Mat m R) (b : Mat n R)
    (i : Fin n) (j : Fin m) :
    diagSum a b (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0 := by
  simp [diagSum_apply_finSum]

private lemma diagSum_zero_zero {R : Type*} [Zero R] {m n : ℕ} :
    diagSum (0 : Mat m R) (0 : Mat n R) = 0 := by
  refine Matrix.ext fun i j => ?_
  rw [diagSum_apply_finSum]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

private lemma reindex_apply' {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] {m n : ℕ}
    (e : Fin m ≃ Fin n) (M : Mat m R) (i j : Fin n) :
    reindexStarAlgEquiv e M i j = M (e.symm i) (e.symm j) := rfl

private lemma reindex_symm_apply_reindex {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {m n : ℕ} (e : Fin m ≃ Fin n) (M : Mat m R) :
    reindexStarAlgEquiv e.symm (reindexStarAlgEquiv e M) = M :=
  Matrix.ext fun i j => by simp [reindex_apply']

private lemma mapMat_reindex {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [Ring S] [StarRing S] [Algebra ℂ S] {m n : ℕ} (e : Fin m ≃ Fin n) (f : R →⋆ₐ[ℂ] S)
    (M : Mat m R) :
    mapMat n f (reindexStarAlgEquiv e M) = reindexStarAlgEquiv e (mapMat m f M) :=
  Matrix.ext fun _ _ => rfl

private def reindexUnitary {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] {m n : ℕ}
    (e : Fin m ≃ Fin n) (u : unitary (Mat m R)) : unitary (Mat n R) :=
  ⟨reindexStarAlgEquiv e u.1, Unitary.mem_iff.mpr
    ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one],
     by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).2, map_one]⟩⟩

private lemma reindex_eq_of_sum_equiv {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {m n : ℕ} {S T : Type*} (eS : Fin m ≃ S) (eT : T ≃ Fin n) (mid : S ≃ T)
    (M : Mat m R) (N : Mat n R)
    (h : ∀ s₁ s₂ : S, M (eS.symm s₁) (eS.symm s₂) = N (eT (mid s₁)) (eT (mid s₂))) :
    reindexStarAlgEquiv (eS.trans (mid.trans eT)) M = N :=
  Matrix.ext fun i j => by
    have := h (mid.symm (eT.symm i)) (mid.symm (eT.symm j))
    simpa [reindex_apply'] using this

private lemma classOf_congr {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] {n : ℕ}
    {p q : Mat n R} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p = q) :
    K0Unital.classOf p hp = K0Unital.classOf q hq := by subst h; rfl

private abbrev blockMidS (m n : ℕ) := (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)
private abbrev blockMidT (m n : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)

private abbrev blockMidES (m n : ℕ) : Fin ((m + n) + (m + n)) ≃ blockMidS m n :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)

private abbrev blockMidET (m n : ℕ) : blockMidT m n ≃ Fin ((m + m) + (n + n)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

private def blockMidEquiv (m n : ℕ) : Fin ((m + n) + (m + n)) ≃ Fin ((m + m) + (n + n)) :=
  (blockMidES m n).trans ((Equiv.sumSumSumComm (Fin m) (Fin n) (Fin m) (Fin n)).trans (blockMidET m n))

private lemma blockMidES_symm_eq (m n : ℕ) (s : blockMidS m n) :
    (blockMidES m n).symm s = finSumFinEquiv (match s with
      | .inl (.inl x) => .inl (finSumFinEquiv (.inl x))
      | .inl (.inr x) => .inl (finSumFinEquiv (.inr x))
      | .inr (.inl x) => .inr (finSumFinEquiv (.inl x))
      | .inr (.inr x) => .inr (finSumFinEquiv (.inr x))) := by
  rcases s with (x | x) | (x | x) <;> rfl

private lemma reindex_blockMid_diagSum {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {m n : ℕ} (a₁ a₂ : Mat m R) (b₁ b₂ : Mat n R) :
    reindexStarAlgEquiv (blockMidEquiv m n) (diagSum (diagSum a₁ b₁) (diagSum a₂ b₂)) =
      diagSum (diagSum a₁ a₂) (diagSum b₁ b₂) :=
  reindex_eq_of_sum_equiv (blockMidES m n) (blockMidET m n) _ _ _ fun s₁ s₂ => by
    rw [blockMidES_symm_eq, blockMidES_symm_eq]
    rcases s₁ with (x | x) | (x | x) <;> rcases s₂ with (y | y) | (y | y) <;>
      simp only [blockMidET, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        equiv_sumSumSumComm_apply, diagSum_inl_inl, diagSum_inr_inr, diagSum_inl_inr,
        diagSum_inr_inl]

private lemma reindex_blockMid_symm_diagSum {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {m n : ℕ} (a₁ a₂ : Mat m R) (b₁ b₂ : Mat n R) :
    reindexStarAlgEquiv (blockMidEquiv m n).symm (diagSum (diagSum a₁ a₂) (diagSum b₁ b₂)) =
      diagSum (diagSum a₁ b₁) (diagSum a₂ b₂) := by
  rw [← reindex_blockMid_diagSum a₁ a₂ b₁ b₂, reindex_symm_apply_reindex]

private def swapTwoEquiv (N : ℕ) : Fin (N + N) ≃ Fin (N + N) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin N) (Fin N)).trans finSumFinEquiv)

private lemma reindex_swapTwo_diagSum {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {N : ℕ} (a b : Mat N R) :
    reindexStarAlgEquiv (swapTwoEquiv N) (diagSum a b) = diagSum b a :=
  reindex_eq_of_sum_equiv finSumFinEquiv.symm finSumFinEquiv _ _ _ fun s₁ s₂ => by
    cases s₁ <;> cases s₂ <;>
      simp only [Equiv.symm_symm, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
        diagSum_inl_inl, diagSum_inr_inr, diagSum_inl_inr, diagSum_inr_inl]

private def padShuffleMid (n k : ℕ) :
    ((((Fin n ⊕ Fin n) ⊕ Fin k) ⊕ (Fin (n + n) ⊕ Fin k)) ⊕ Fin (n + n)) ≃
      ((Fin n ⊕ (Fin k ⊕ Fin (n + n))) ⊕ (Fin n ⊕ (Fin k ⊕ Fin (n + n)))) where
  toFun
    | .inl (.inl (.inl (.inl p1))) => .inl (.inl p1)
    | .inl (.inl (.inl (.inr p2))) => .inr (.inl p2)
    | .inl (.inl (.inr ok)) => .inl (.inr (.inl ok))
    | .inl (.inr (.inl z0)) => .inr (.inr (.inr z0))
    | .inl (.inr (.inr zk)) => .inr (.inr (.inl zk))
    | .inr o1 => .inl (.inr (.inr o1))
  invFun
    | .inl (.inl p1) => .inl (.inl (.inl (.inl p1)))
    | .inl (.inr (.inl ok)) => .inl (.inl (.inr ok))
    | .inl (.inr (.inr o1)) => .inr o1
    | .inr (.inl p2) => .inl (.inl (.inl (.inr p2)))
    | .inr (.inr (.inl zk)) => .inl (.inr (.inr zk))
    | .inr (.inr (.inr z0)) => .inl (.inr (.inl z0))
  left_inv := by rintro ((((x | x) | x) | (x | x)) | x) <;> rfl
  right_inv := by rintro ((x | (x | x)) | (x | (x | x))) <;> rfl

private def padShuffleES (n k : ℕ) :
    Fin ((((n + n) + k) + ((n + n) + k)) + (n + n)) ≃
      ((((Fin n ⊕ Fin n) ⊕ Fin k) ⊕ (Fin (n + n) ⊕ Fin k)) ⊕ Fin (n + n)) :=
  finSumFinEquiv.symm.trans <| Equiv.sumCongr
    (finSumFinEquiv.symm.trans <| Equiv.sumCongr
      (finSumFinEquiv.symm.trans <| Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
      finSumFinEquiv.symm)
    (Equiv.refl _)

private def padShuffleET (n k : ℕ) :
    ((Fin n ⊕ (Fin k ⊕ Fin (n + n))) ⊕ (Fin n ⊕ (Fin k ⊕ Fin (n + n)))) ≃
      Fin ((n + (k + (n + n))) + (n + (k + (n + n)))) :=
  (Equiv.sumCongr
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

private def padShuffleEquiv (n k : ℕ) :
    Fin ((((n + n) + k) + ((n + n) + k)) + (n + n)) ≃
      Fin ((n + (k + (n + n))) + (n + (k + (n + n)))) :=
  (padShuffleES n k).trans ((padShuffleMid n k).trans (padShuffleET n k))

private lemma reindex_padShuffle_block {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {n k : ℕ} (p : Mat (n + n) R) (a b : Mat n R) (c : Mat k R)
    (e1 z0 : Mat (n + n) R) (zk : Mat k R) (hp : p = diagSum a b) :
    reindexStarAlgEquiv (padShuffleEquiv n k)
        (diagSum (diagSum (diagSum p c) (diagSum z0 zk)) e1) =
      diagSum (diagSum a (diagSum c e1)) (diagSum b (diagSum zk z0)) := by
  subst hp
  exact reindex_eq_of_sum_equiv (padShuffleES n k) (padShuffleET n k) (padShuffleMid n k) _ _
    fun s₁ s₂ => by
      rcases s₁ with ((((x | x) | x) | (x | x)) | x) <;>
        rcases s₂ with ((((y | y) | y) | (y | y)) | y) <;>
        simp only [padShuffleES, padShuffleET, padShuffleMid, Equiv.coe_fn_mk,
          block_trans_symm_inl, block_trans_symm_inr, Equiv.symm_symm, Equiv.refl_symm,
          Equiv.refl_apply, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          diagSum_inl_inl, diagSum_inr_inr, diagSum_inl_inr, diagSum_inr_inl]

private lemma reindex_padShuffle_one_zero {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {n k : ℕ} :
    reindexStarAlgEquiv (padShuffleEquiv n k)
        (diagSum (diagSum (diagSum (diagSum (1 : Mat n R) 0) (1 : Mat k R))
          (0 : Mat ((n + n) + k) R)) (1 : Mat (n + n) R)) =
      diagSum (1 : Mat (n + (k + (n + n))) R) (0 : Mat (n + (k + (n + n))) R) := by
  have hz : (0 : Mat ((n + n) + k) R) = diagSum 0 0 := diagSum_zero_zero.symm
  rw [hz, reindex_padShuffle_block _ (1 : Mat n R) 0 (1 : Mat k R) 1 0 0 rfl]
  simp only [diagSum_one, diagSum_zero_zero]

private lemma reindex_padShuffle_unitary {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {n k : ℕ} (u : Mat n R) :
    reindexStarAlgEquiv (padShuffleEquiv n k)
        (diagSum (diagSum (diagSum (diagSum u (star u)) (1 : Mat k R))
          (1 : Mat ((n + n) + k) R)) (1 : Mat (n + n) R)) =
      diagSum (diagSum u (1 : Mat (k + (n + n)) R))
        (diagSum (star u) (1 : Mat (k + (n + n)) R)) := by
  have ho : (1 : Mat ((n + n) + k) R) = diagSum 1 1 := diagSum_one.symm
  rw [ho, reindex_padShuffle_block _ u (star u) (1 : Mat k R) 1 1 1 rfl]
  simp only [diagSum_one]

private def fourSlotMid (N : ℕ) :
    ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ≃ ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr (.inr x)
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr x) => .inl (.inr x)
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr x) => .inr (.inr x)
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr x) => .inl (.inr x)
  left_inv := by rintro ((x | x) | (x | x)) <;> rfl
  right_inv := by rintro ((x | x) | (x | x)) <;> rfl

private def fourSlotES (N : ℕ) : Fin ((N + N) + (N + N)) ≃ ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)

private def fourSlotET (N : ℕ) : ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ≃ Fin ((N + N) + (N + N)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

private def fourSlotEquiv (N : ℕ) : Fin ((N + N) + (N + N)) ≃ Fin ((N + N) + (N + N)) :=
  (fourSlotES N).trans ((fourSlotMid N).trans (fourSlotET N))

private lemma reindex_fourSlot_diagSum {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {N : ℕ} (a b c d : Mat N R) :
    reindexStarAlgEquiv (fourSlotEquiv N) (diagSum (diagSum a b) (diagSum c d)) =
      diagSum (diagSum a d) (diagSum c b) :=
  reindex_eq_of_sum_equiv (fourSlotES N) (fourSlotET N) (fourSlotMid N) _ _ fun s₁ s₂ => by
    rcases s₁ with (x | x) | (x | x) <;> rcases s₂ with (y | y) | (y | y) <;>
      simp only [fourSlotES, fourSlotET, fourSlotMid, Equiv.coe_fn_mk,
        block_trans_symm_inl, block_trans_symm_inr, Equiv.symm_symm,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        diagSum_inl_inl, diagSum_inr_inr, diagSum_inl_inr, diagSum_inr_inl]

private def beta4Mid (N : ℕ) :
    ((Fin N ⊕ (Fin N ⊕ Fin N)) ⊕ Fin N) ≃ ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr (.inl b)) => .inl (.inr b)
    | .inl (.inr (.inr c)) => .inr (.inl c)
    | .inr d => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inl (.inr (.inl b))
    | .inr (.inl c) => .inl (.inr (.inr c))
    | .inr (.inr d) => .inr d
  left_inv := by rintro ((x | (x | x)) | x) <;> rfl
  right_inv := by rintro ((x | x) | (x | x)) <;> rfl

private def beta4ES (N : ℕ) :
    Fin ((N + (N + N)) + N) ≃ ((Fin N ⊕ (Fin N ⊕ Fin N)) ⊕ Fin N) :=
  finSumFinEquiv.symm.trans <| Equiv.sumCongr
    (finSumFinEquiv.symm.trans <| Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
    (Equiv.refl _)

private def beta4Equiv (N : ℕ) : Fin ((N + (N + N)) + N) ≃ Fin ((N + N) + (N + N)) :=
  (beta4ES N).trans ((beta4Mid N).trans (fourSlotET N))

private lemma reindex_beta4_diagSum {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {N : ℕ} (a b c d : Mat N R) :
    reindexStarAlgEquiv (beta4Equiv N) (diagSum (diagSum a (diagSum b c)) d) =
      diagSum (diagSum a b) (diagSum c d) :=
  reindex_eq_of_sum_equiv (beta4ES N) (fourSlotET N) (beta4Mid N) _ _ fun s₁ s₂ => by
    rcases s₁ with ((x | (x | x)) | x) <;> rcases s₂ with ((y | (y | y)) | y) <;>
      simp only [beta4ES, fourSlotET, beta4Mid, Equiv.coe_fn_mk,
        block_trans_symm_inl, block_trans_symm_inr, Equiv.symm_symm, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        diagSum_inl_inl, diagSum_inr_inr, diagSum_inl_inr, diagSum_inr_inl]

private lemma classOf_unitary_conj {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] {n : ℕ}
    (u : unitary (Mat n R)) (p : Mat n R) (hp : IsStarProjection p) :
    K0Unital.classOf (u.1 * p * star u.1) (isStarProjection_conj_unitary hp u) =
      K0Unital.classOf p hp := by
  have hv : MvNEq p (u.1 * p * star u.1) :=
    ⟨u.1 * p, by
      rw [star_mul, hp.2.star_eq, mul_assoc, ← mul_assoc (star u.1) u.1 p,
        (Unitary.mem_iff.mp u.2).1, one_mul, hp.1.eq],
     by
      calc (u.1 * p) * star (u.1 * p)
          = u.1 * (p * p) * star u.1 := by rw [star_mul, hp.2.star_eq]; simp only [mul_assoc]
        _ = u.1 * p * star u.1 := by rw [hp.1.eq]⟩
  exact (congrArg K0Unital.of (Quotient.sound
    (ProjZeroEq.of_mvNEq hp (isStarProjection_conj_unitary hp u) hv))).symm

private lemma unitary_lift_pathComponentOne_mat {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]
    {π : C →⋆ₐ[ℂ] D} (hπ : Function.Surjective π) {k : ℕ}
    {u : unitary (Mat k D)} (hu : u ∈ pathComponent 1) :
    ∃ v : unitary (Mat k C), v ∈ pathComponent 1 ∧ mapMat k π v.1 = u.1 := by
  let _ : PartialOrder C := CStarAlgebra.spectralOrder C
  let _ : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  let _ : PartialOrder D := CStarAlgebra.spectralOrder D
  let _ : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  let eC : Mat k C ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) C := CStarMatrix.ofMatrixStarAlgEquiv
  let eD : Mat k D ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) D := CStarMatrix.ofMatrixStarAlgEquiv
  let eCL : Mat k C ≃L[ℂ] CStarMatrix (Fin k) (Fin k) C := CStarMatrix.ofMatrixL
  let eDL : Mat k D ≃L[ℂ] CStarMatrix (Fin k) (Fin k) D := CStarMatrix.ofMatrixL
  let piM : CStarMatrix (Fin k) (Fin k) C →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) D :=
    (eD.toStarAlgHom.comp (mapMat k π)).comp eC.symm.toStarAlgHom
  have hpiM : Function.Surjective piM := fun M => by
    choose N hN using fun i j => hπ (eD.symm M i j)
    refine ⟨eC N, eD.symm.injective ?_⟩
    change eD.symm (eD (mapMat k π (eC.symm (eC N)))) = eD.symm M
    rw [StarAlgEquiv.symm_apply_apply]
    change mapMat k π N = eD.symm M
    exact Matrix.ext fun i j => hN i j
  let uCS : unitary (CStarMatrix (Fin k) (Fin k) D) :=
    ⟨eD u.1, Unitary.mem_iff.mpr
      ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).1, map_one],
       by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp u.2).2, map_one]⟩⟩
  have huCS : uCS ∈ pathComponent 1 := by
    obtain ⟨γ⟩ := hu
    refine ⟨⟨⟨fun t => ⟨eD (γ t).1, Unitary.mem_iff.mpr
        ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).1, map_one],
         by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).2, map_one]⟩⟩,
      (eDL.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩, ?_, ?_⟩⟩
    · apply Subtype.ext; change eD (γ 0).1 = 1; rw [γ.source, Submonoid.coe_one, map_one]
    · apply Subtype.ext; change eD (γ 1).1 = eD u.1; rw [γ.target]
  obtain ⟨vCS, hvCS_pc, hvCS_eq⟩ := K0.unitary_lift_pathComponentOne hpiM huCS
  let v : unitary (Mat k C) :=
    ⟨eC.symm vCS.1, Unitary.mem_iff.mpr
      ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp vCS.2).1, map_one],
       by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp vCS.2).2, map_one]⟩⟩
  have hv_pc : v ∈ pathComponent 1 := by
    obtain ⟨γ⟩ := hvCS_pc
    refine ⟨⟨⟨fun t => ⟨eC.symm (γ t).1, Unitary.mem_iff.mpr
        ⟨by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).1, map_one],
         by rw [← map_star, ← map_mul, (Unitary.mem_iff.mp (γ t).2).2, map_one]⟩⟩,
      (eCL.symm.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩, ?_, ?_⟩⟩
    · apply Subtype.ext; change eC.symm (γ 0).1 = 1; rw [γ.source, Submonoid.coe_one, map_one]
    · apply Subtype.ext; change eC.symm (γ 1).1 = eC.symm vCS.1; rw [γ.target]
  have hv_eq : mapMat k π v.1 = u.1 := eD.injective (by simpa [piM, v, uCS] using hvCS_eq)
  exact ⟨v, hv_pc, hv_eq⟩

end BlockHelpers

section ZeroMaps

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The zero `⋆`-homomorphism induces the zero map on `K₀`. -/
@[simp]
lemma K0.map_zero : K0.map (0 : A →⋆ₙₐ[ℂ] B) = 0 := by
  ext x
  change (K0.map (0 : A →⋆ₙₐ[ℂ] B) x).1 = 0
  change K0Unital.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B)) x.1 = 0
  have hcomp : Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B) =
      (StarAlgHom.ofId ℂ (Unitization ℂ B)).comp (unitizationProjHom A) := by
    apply StarAlgHom.ext; intro y
    cases y using Unitization.ind with
    | inl_add_inr c a => simp [map_add, Algebra.algebraMap_eq_smul_one]
  rw [hcomp, K0Unital.map_comp, AddMonoidHom.comp_apply, x.2, _root_.map_zero]

/-- The zero `⋆`-homomorphism induces the zero map on `K₁`. -/
@[simp]
lemma K1.map_zero : K1.map (0 : A →⋆ₙₐ[ℂ] B) = 0 := by
  ext x
  change K1Unital.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B))
    (map_continuous (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B))) x = 0
  have hfac : K1Unital.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B))
      (map_continuous (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] B))) =
      (K1Unital.map (StarAlgHom.ofId ℂ (Unitization ℂ B))
        (map_continuous (StarAlgHom.ofId ℂ (Unitization ℂ B)))).comp
        (K1Unital.map (unitizationProjHom A) (map_continuous (unitizationProjHom A))) := by
    rw [← K1Unital.map_comp]
    apply AddMonoidHom.ext; intro y
    refine Quotient.inductionOn y fun ⟨n, u⟩ => ?_
    change K1Unital.classOf _ = K1Unital.classOf _
    congr 1; apply Subtype.ext; refine Matrix.ext fun i j => ?_
    have hval := u.1 i j
    cases hval using Unitization.ind with
    | inl_add_inr c a => simp [mapMat_apply, Algebra.algebraMap_eq_smul_one]
  rw [show K1Unital.map _ _ x = _ from congrFun (congrArg DFunLike.coe hfac) x]
  simp only [AddMonoidHom.comp_apply]
  have h0 : K1Unital.map (unitizationProjHom A)
      (map_continuous (unitizationProjHom A)) x = 0 := Subsingleton.elim _ _
  rw [h0, _root_.map_zero]

end ZeroMaps

section ExactHelpers

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

lemma unitization_starMap_comp_of_exact {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hex : Function.Exact φ ψ) (x : Unitization ℂ I) :
    Unitization.starMap ψ (Unitization.starMap φ x) =
      Unitization.inl (unitizationProjHom I x) := by
  cases x using Unitization.ind with
  | inl_add_inr c r =>
    have h0 : ψ (φ r) = 0 := (hex (φ r)).mpr ⟨r, rfl⟩
    simp only [map_add, Algebra.algebraMap_eq_smul_one, ← Unitization.inl_one,
      ← Unitization.inl_smul, smul_eq_mul, mul_one, Unitization.starMap_inl,
      Unitization.starMap_inr, h0, Unitization.inr_zero, add_zero, unitizationProjHom_apply]
    simp

lemma mapMat_starMap_comp_of_exact {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hex : Function.Exact φ ψ) {n : ℕ} (M : Mat n (Unitization ℂ I)) :
    mapMat n (Unitization.starMap ψ) (mapMat n (Unitization.starMap φ) M) =
      mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ B)) (mapMat n (unitizationProjHom I) M) :=
  Matrix.ext fun i j => by
    simp only [mapMat_apply, StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one]
    rw [unitization_starMap_comp_of_exact hex, ← Unitization.inl_one, ← Unitization.inl_smul]
    simp

lemma mapMat_scalar_eq_of_mapMat_starMap {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hex : Function.Exact φ ψ) {n : ℕ} (M₀ : Mat n (Unitization ℂ I)) (S : Mat n ℂ)
    (hS : mapMat n (Unitization.starMap ψ) (mapMat n (Unitization.starMap φ) M₀) =
      mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ B)) S) :
    mapMat n (unitizationScalarHom I) M₀ =
      mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ I)) S :=
  Matrix.ext fun i j => by
    have hij := congrFun (congrFun hS i) j
    rw [mapMat_starMap_comp_of_exact hex] at hij
    have hfst : unitizationProjHom I (M₀ i j) = S i j := by
      have := congrArg (unitizationProjHom B) hij
      have h1 : ∀ c : ℂ, unitizationProjHom B (StarAlgHom.ofId ℂ (Unitization ℂ B) c) = c := fun c => by
        simp [StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one, ← Unitization.inl_one,
          ← Unitization.inl_smul, unitizationProjHom_apply]
      simp only [mapMat_apply] at this
      rw [h1, h1] at this
      exact this
    rw [mapMat_apply, mapMat_apply, unitizationScalarHom_apply]
    change Unitization.inl (unitizationProjHom I (M₀ i j)) = _
    rw [hfst]
    simp [StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one, ← Unitization.inl_one,
      ← Unitization.inl_smul]

lemma isInducing_unitization_starMap {φ : I →⋆ₙₐ[ℂ] A} (hφ : Function.Injective φ) :
    Topology.IsInducing (Unitization.starMap φ) :=
  (AddMonoidHomClass.isometry_of_norm _ fun x =>
    NonUnitalStarAlgHom.norm_map (Unitization.starMap φ).toNonUnitalStarAlgHom
      (Unitization.starMap_injective hφ) x).isEmbedding.isInducing

lemma surj_unitization_starMap {ψ : A →⋆ₙₐ[ℂ] B} (hψ : Function.Surjective ψ) :
    Function.Surjective (Unitization.starMap ψ) := fun y => by
  cases y using Unitization.ind with
  | inl_add_inr c b =>
    obtain ⟨a, rfl⟩ := hψ b
    exact ⟨Unitization.inl c + (a : Unitization ℂ A), by
      rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr,
        Algebra.algebraMap_eq_smul_one, ← Unitization.inl_one, ← Unitization.inl_smul,
        smul_eq_mul, mul_one]⟩

lemma lift_mat_of_exact_scalar {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hex : Function.Exact φ ψ) {n : ℕ} (M : Mat n (Unitization ℂ A)) (S : Mat n ℂ)
    (hM : mapMat n (Unitization.starMap ψ) M =
      mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ B)) S) :
    ∃ M₀ : Mat n (Unitization ℂ I), mapMat n (Unitization.starMap φ) M₀ = M :=
  K0.lift_mat_of_exact hex M (by
    rw [hM]; refine Matrix.ext fun i j => ?_
    simp [mapMat_apply, unitizationScalarHom_apply, Algebra.algebraMap_eq_smul_one,
      ← Unitization.inl_one, ← Unitization.inl_smul])

lemma lift_unitary_of_exact_scalar {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hex : Function.Exact φ ψ) {n : ℕ}
    (u : unitary (Mat n (Unitization ℂ A))) (S : Mat n ℂ)
    (hu : mapMat n (Unitization.starMap ψ) u.1 =
      mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ B)) S) :
    ∃ u₀ : unitary (Mat n (Unitization ℂ I)),
      unitaryMapMat (Unitization.starMap φ) u₀ = u := by
  obtain ⟨M₀, hM₀⟩ := lift_mat_of_exact_scalar hex u.1 S hu
  have hinj := mapMat_injective n (Unitization.starMap_injective hφ)
  have hmem : M₀ ∈ unitary (Mat n (Unitization ℂ I)) := Unitary.mem_iff.mpr
    ⟨hinj (by rw [map_mul, map_star, hM₀, map_one]; exact (Unitary.mem_iff.mp u.2).1),
     hinj (by rw [map_mul, map_star, hM₀, map_one]; exact (Unitary.mem_iff.mp u.2).2)⟩
  exact ⟨⟨M₀, hmem⟩, Subtype.ext hM₀⟩

lemma lift_path_of_exact_scalar {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hex : Function.Exact φ ψ) {n : ℕ}
    (γ : unitInterval → Mat n (Unitization ℂ A)) (hγ : Continuous γ)
    (S : unitInterval → Mat n ℂ)
    (hS : ∀ t, mapMat n (Unitization.starMap ψ) (γ t) =
      mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ B)) (S t)) :
    ∃ γ₀ : unitInterval → Mat n (Unitization ℂ I),
      Continuous γ₀ ∧ ∀ t, mapMat n (Unitization.starMap φ) (γ₀ t) = γ t := by
  choose γ₀ hγ₀ using fun t => lift_mat_of_exact_scalar hex (γ t) (S t) (hS t)
  have hind := isInducing_unitization_starMap hφ
  have hcont : Continuous γ₀ :=
    continuous_matrix fun i j => by
      rw [hind.continuous_iff]
      have hfn : (Unitization.starMap φ ∘ fun t => γ₀ t i j) = fun t => γ t i j :=
        funext fun t => congrFun (congrFun (hγ₀ t) i) j
      rw [hfn]; exact hγ.matrix_elem i j
  exact ⟨γ₀, hcont, hγ₀⟩

lemma classOf_eq_zero_of_mem_pathComponentOne {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [TopologicalSpace R] {n : ℕ} {u : unitary (Mat n R)} (hu : u ∈ pathComponent 1) :
    K1Unital.classOf u = 0 := by
  rw [← K1Unital.classOf_one n]
  exact Quotient.sound (UOneEq.of_joined (Joined.symm hu))

lemma joined_iff_mul_inv_mem_pathComponentOne {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] {n : ℕ}
    {u v : unitary (Mat n R)} :
    Joined u v ↔ v * u⁻¹ ∈ pathComponent 1 := by
  constructor
  · intro h; change Joined 1 (v * u⁻¹)
    simpa only [mul_inv_cancel] using h.mul (Joined.refl u⁻¹)
  · intro h; change Joined 1 (v * u⁻¹) at h
    simpa only [one_mul, inv_mul_cancel_right] using h.mul (Joined.refl u)

lemma classOf_eq_zero_iff_exists_mem_pathComponentOne {R : Type*} [Ring R] [StarRing R]
    [Algebra ℂ R] [TopologicalSpace R] {n : ℕ} {u : unitary (Mat n R)} :
    K1Unital.classOf u = 0 ↔ ∃ (k : ℕ) (h : n ≤ k), unitaryEmbedTo h u ∈ pathComponent 1 := by
  constructor
  · intro h0
    obtain ⟨k, hnk, _, hj⟩ := Quotient.exact h0
    rw [unitaryEmbedTo_one] at hj; exact ⟨k, hnk, hj.symm⟩
  · rintro ⟨k, hnk, hk⟩
    rw [← K1Unital.classOf_embedTo hnk u]
    exact classOf_eq_zero_of_mem_pathComponentOne hk

/-- A unitary in `Mat (n + n) R` preserves `diagSum 1 0` under conjugation iff it is block diagonal. -/
lemma unitary_comm_diagSum_one_zero_iff {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    {n : ℕ} (w : unitary (Mat (n + n) R)) :
    w.1 * diagSum (1 : Mat n R) (0 : Mat n R) * star w.1 =
        diagSum (1 : Mat n R) (0 : Mat n R) ↔
      ∃ v₁ v₂ : unitary (Mat n R), w = unitaryDiagSum v₁ v₂ := by
  constructor
  · intro hcomm
    have hmul : w.1 * diagSum (1 : Mat n R) 0 = diagSum (1 : Mat n R) 0 * w.1 := by
      calc w.1 * diagSum (1 : Mat n R) 0
          = w.1 * diagSum 1 0 * (star w.1 * w.1) := by rw [(Unitary.mem_iff.mp w.2).1, mul_one]
        _ = (w.1 * diagSum 1 0 * star w.1) * w.1 := by simp only [mul_assoc]
        _ = diagSum 1 0 * w.1 := by rw [hcomm]
    let a : Mat n R := Matrix.of fun i j => w.1 (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
    let b : Mat n R := Matrix.of fun i j => w.1 (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
    have hoff₁ : ∀ i j : Fin n,
        w.1 (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0 := by
      intro i j
      have := congrFun (congrFun hmul (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inr j))
      rw [Matrix.mul_apply, ← (finSumFinEquiv (m := n) (n := n)).sum_comp,
        Matrix.mul_apply, ← (finSumFinEquiv (m := n) (n := n)).sum_comp] at this
      simp only [Fintype.sum_sum_type, diagSum_inl_inl, diagSum_inl_inr,
        diagSum_inr_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Matrix.zero_apply] at this
      exact this.symm
    have hoff₂ : ∀ i j : Fin n,
        w.1 (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0 := by
      intro i j
      have := congrFun (congrFun hmul (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inl j))
      rw [Matrix.mul_apply, ← (finSumFinEquiv (m := n) (n := n)).sum_comp,
        Matrix.mul_apply, ← (finSumFinEquiv (m := n) (n := n)).sum_comp] at this
      simp only [Fintype.sum_sum_type, diagSum_inl_inl, diagSum_inr_inl,
        diagSum_inr_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.zero_apply] at this
      exact this
    have hweq : w.1 = diagSum a b := Matrix.ext fun i j => by
      obtain ⟨si, rfl⟩ := (finSumFinEquiv (m := n) (n := n)).surjective i
      obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := n) (n := n)).surjective j
      cases si <;> cases sj
      · rw [diagSum_inl_inl]; rfl
      · rw [diagSum_inl_inr]; exact hoff₁ _ _
      · rw [diagSum_inr_inl]; exact hoff₂ _ _
      · rw [diagSum_inr_inr]; rfl
    have hw1 : star w.1 * w.1 = 1 := (Unitary.mem_iff.mp w.2).1
    have hw2 : w.1 * star w.1 = 1 := (Unitary.mem_iff.mp w.2).2
    rw [hweq, diagSum_star, ← diagSum_mul, ← diagSum_one] at hw1 hw2
    have ha_mem : a ∈ unitary (Mat n R) := Unitary.mem_iff.mpr
      ⟨Matrix.ext fun i j => by
          have h := congrFun (congrFun hw1 (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
          rw [diagSum_inl_inl, diagSum_inl_inl] at h; exact h,
       Matrix.ext fun i j => by
          have h := congrFun (congrFun hw2 (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
          rw [diagSum_inl_inl, diagSum_inl_inl] at h; exact h⟩
    have hb_mem : b ∈ unitary (Mat n R) := Unitary.mem_iff.mpr
      ⟨Matrix.ext fun i j => by
          have h := congrFun (congrFun hw1 (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
          rw [diagSum_inr_inr, diagSum_inr_inr] at h; exact h,
       Matrix.ext fun i j => by
          have h := congrFun (congrFun hw2 (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
          rw [diagSum_inr_inr, diagSum_inr_inr] at h; exact h⟩
    exact ⟨⟨a, ha_mem⟩, ⟨b, hb_mem⟩, Subtype.ext hweq⟩
  · rintro ⟨v₁, v₂, rfl⟩
    change diagSum v₁.1 v₂.1 * diagSum (1 : Mat n R) 0 * star (diagSum v₁.1 v₂.1) = diagSum 1 0
    rw [diagSum_star, ← diagSum_mul, ← diagSum_mul]
    simp [(Unitary.mem_iff.mp v₁.2).2]

lemma classOfSubScalar_complex_unitary_conj {R : Type*}
    [NonUnitalCStarAlgebra R] {k : ℕ}
    (v : unitary (Mat k ℂ)) (p : Mat k (Unitization ℂ R)) (hp : IsStarProjection p) :
    let vR := unitaryMapMat (StarAlgHom.ofId ℂ (Unitization ℂ R)) v
    K0.classOfSubScalar (vR.1 * p * star vR.1) (isStarProjection_conj_unitary hp vR) =
      K0.classOfSubScalar p hp := by
  intro vR
  apply Subtype.ext
  change K0Unital.classOf (vR.1 * p * star vR.1) _ -
      K0Unital.classOf (mapMat k (unitizationScalarHom R) (vR.1 * p * star vR.1)) _ =
    K0Unital.classOf p hp - K0Unital.classOf (mapMat k (unitizationScalarHom R) p) _
  have h1 := classOf_unitary_conj vR p hp
  let vS := unitaryMapMat (unitizationScalarHom R) vR
  have h2_eq : mapMat k (unitizationScalarHom R) (vR.1 * p * star vR.1) =
      vS.1 * mapMat k (unitizationScalarHom R) p * star vS.1 := by
    rw [map_mul, map_mul, map_star]; rfl
  have h2 : K0Unital.classOf (mapMat k (unitizationScalarHom R) (vR.1 * p * star vR.1))
      (IsStarProjection.map (isStarProjection_conj_unitary hp vR) _) =
      K0Unital.classOf (mapMat k (unitizationScalarHom R) p) (IsStarProjection.map hp _) := by
    have := classOf_unitary_conj vS (mapMat k (unitizationScalarHom R) p) (IsStarProjection.map hp _)
    convert this using 2
  rw [h1, h2]

lemma classOfSubScalar_reindex {R : Type*} [NonUnitalCStarAlgebra R] {m n : ℕ}
    (e : Fin m ≃ Fin n) (p : Mat m (Unitization ℂ R)) (hp : IsStarProjection p) :
    K0.classOfSubScalar (reindexStarAlgEquiv e p) (isStarProjection_reindex e hp) =
      K0.classOfSubScalar p hp := by
  apply Subtype.ext
  change K0Unital.classOf (reindexStarAlgEquiv e p) _ -
      K0Unital.classOf (mapMat n (unitizationScalarHom R) (reindexStarAlgEquiv e p)) _ =
    K0Unital.classOf p hp - K0Unital.classOf (mapMat m (unitizationScalarHom R) p) _
  have h1 : K0Unital.classOf (reindexStarAlgEquiv e p) (isStarProjection_reindex e hp) =
      K0Unital.classOf p hp :=
    congrArg K0Unital.of (Quotient.sound (projZeroEq_reindex e hp).symm)
  have hmap : mapMat n (unitizationScalarHom R) (reindexStarAlgEquiv e p) =
      reindexStarAlgEquiv e (mapMat m (unitizationScalarHom R) p) := mapMat_reindex e _ p
  have h2 : K0Unital.classOf (mapMat n (unitizationScalarHom R) (reindexStarAlgEquiv e p))
      (IsStarProjection.map (isStarProjection_reindex e hp) _) =
      K0Unital.classOf (mapMat m (unitizationScalarHom R) p) (IsStarProjection.map hp _) := by
    have hre : K0Unital.classOf (reindexStarAlgEquiv e (mapMat m (unitizationScalarHom R) p))
        (isStarProjection_reindex e (IsStarProjection.map hp _)) =
        K0Unital.classOf (mapMat m (unitizationScalarHom R) p) (IsStarProjection.map hp _) :=
      congrArg K0Unital.of (Quotient.sound (projZeroEq_reindex e (IsStarProjection.map hp _)).symm)
    rw [← hre]
    exact classOf_congr _ _ hmap
  rw [h1, h2]

lemma classOfSubScalar_diagSum_scalar {R : Type*} [NonUnitalCStarAlgebra R] {m n : ℕ}
    (p : Mat m (Unitization ℂ R)) (hp : IsStarProjection p)
    (s : Mat n ℂ) (hs : IsStarProjection s) :
    K0.classOfSubScalar (diagSum p (mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ R)) s))
      (isStarProjection_diagSum hp (IsStarProjection.map hs _)) =
      K0.classOfSubScalar p hp := by
  apply Subtype.ext
  let sR := mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ R)) s
  have hsR : IsStarProjection sR := IsStarProjection.map hs _
  change K0Unital.classOf (diagSum p sR) _ -
      K0Unital.classOf (mapMat (m + n) (unitizationScalarHom R) (diagSum p sR)) _ =
    K0Unital.classOf p hp - K0Unital.classOf (mapMat m (unitizationScalarHom R) p) _
  rw [K0Unital.classOf_diagSum p hp sR hsR]
  have hsc : mapMat (m + n) (unitizationScalarHom R) (diagSum p sR) =
      diagSum (mapMat m (unitizationScalarHom R) p) sR := by
    rw [diagSum_mapMat]
    exact congrArg (diagSum (mapMat m (unitizationScalarHom R) p)) (Matrix.ext fun i j => by
      simp [sR, mapMat_apply, unitizationScalarHom_apply, Algebra.algebraMap_eq_smul_one,
        ← Unitization.inl_one, ← Unitization.inl_smul])
  have hsc_cls : K0Unital.classOf (mapMat (m + n) (unitizationScalarHom R) (diagSum p sR))
      (IsStarProjection.map (isStarProjection_diagSum hp hsR) _) =
      K0Unital.classOf (mapMat m (unitizationScalarHom R) p) (IsStarProjection.map hp _) +
      K0Unital.classOf sR hsR := by
    rw [← K0Unital.classOf_diagSum (mapMat m (unitizationScalarHom R) p)
      (IsStarProjection.map hp _) sR hsR]
    exact classOf_congr _ _ hsc
  rw [hsc_cls]; abel

lemma exists_unitary_conj_pad_diagSum {R : Type*} [CStarAlgebra R] {n : ℕ}
    {p : Mat (n + n) R} (hp : IsStarProjection p)
    (heq : K0Unital.classOf p hp =
      K0Unital.classOf (diagSum (1 : Mat n R) 0)
        (isStarProjection_diagSum (IsStarProjection.one (Mat n R)) (IsStarProjection.zero (Mat n R)))) :
    ∃ (k : ℕ) (z : unitary (Mat (((n + n) + k) + ((n + n) + k)) R)),
      z.1 * diagSum (diagSum p (1 : Mat k R)) (0 : Mat ((n + n) + k) R) * star z.1 =
        diagSum (diagSum (diagSum (1 : Mat n R) 0) (1 : Mat k R)) (0 : Mat ((n + n) + k) R) := by
  have he := isStarProjection_diagSum (IsStarProjection.one (Mat n R))
    (IsStarProjection.zero (Mat n R))
  obtain ⟨k, hk⟩ := (K0Unital.classOf_eq_iff_exists_add_one hp he).mp heq
  have hmv : MvNEq (diagSum p (1 : Mat k R)) (diagSum (diagSum (1 : Mat n R) 0) (1 : Mat k R)) := by
    obtain ⟨v, hv1, hv2⟩ := hk
    exact ⟨v, by simpa [Matrix.star_eq_conjTranspose] using hv1,
      by simpa [Matrix.star_eq_conjTranspose] using hv2⟩
  obtain ⟨z, hz⟩ := MvNEq.unitaryEq_diagSum_zero
    (isStarProjection_diagSum hp (IsStarProjection.one _))
    (isStarProjection_diagSum he (IsStarProjection.one _)) hmv
  exact ⟨k, z, hz⟩

private lemma mapMat_diagSum_one_zero {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [Ring S] [StarRing S] [Algebra ℂ S] {n : ℕ} (f : R →⋆ₐ[ℂ] S) :
    mapMat (n + n) f (diagSum (1 : Mat n R) 0) = diagSum (1 : Mat n S) 0 := by
  rw [diagSum_mapMat, map_one, _root_.map_zero]

private lemma ofId_proj_eq_scalar {R : Type*} [NonUnitalCStarAlgebra R] {n : ℕ}
    (M : Mat n (Unitization ℂ R)) (S : Mat n ℂ)
    (h : mapMat n (unitizationScalarHom R) M = mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ R)) S) :
    mapMat n (unitizationProjHom R) M = S :=
  Matrix.ext fun i j => by
    have hij := congrArg (unitizationProjHom R) (congrFun (congrFun h i) j)
    have hL : unitizationProjHom R (unitizationScalarHom R (M i j)) = unitizationProjHom R (M i j) := by
      simp [unitizationScalarHom_apply, unitizationProjHom_apply]
    have hR : unitizationProjHom R (StarAlgHom.ofId ℂ (Unitization ℂ R) (S i j)) = S i j := by
      simp [StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one, ← Unitization.inl_one,
        ← Unitization.inl_smul, unitizationProjHom_apply]
    rw [mapMat_apply, mapMat_apply, hL, hR] at hij
    exact hij

private lemma diagSum_ofId_one_zero {R : Type*} [NonUnitalCStarAlgebra R] {n : ℕ} :
    mapMat (n + n) (StarAlgHom.ofId ℂ (Unitization ℂ R)) (diagSum (1 : Mat n ℂ) 0) =
      diagSum (1 : Mat n (Unitization ℂ R)) 0 :=
  mapMat_diagSum_one_zero _

end ExactHelpers

namespace K1

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **Half-exactness of `K₁`** (Rørdam Section 9.3): for any short exact sequence
`0 → I →[φ] A →[ψ] B → 0` of C*-algebras, `Function.Exact (K1.map φ) (K1.map ψ)`. -/
theorem halfExact {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) :
    Function.Exact (map φ) (map ψ) := by
  intro x
  constructor
  · intro hx
    refine Quotient.inductionOn x (fun ⟨n, u⟩ hx => ?_) hx
    have hψu : K1Unital.classOf (unitaryMapMat (Unitization.starMap ψ) u) = 0 := hx
    obtain ⟨k, hnk, hk⟩ := classOf_eq_zero_iff_exists_mem_pathComponentOne.mp hψu
    let u' : unitary (Mat k (Unitization ℂ A)) := unitaryEmbedTo hnk u
    have hu'_pc : unitaryMapMat (Unitization.starMap ψ) u' ∈ pathComponent 1 := by
      rwa [unitaryMapMat_unitaryEmbedTo]
    obtain ⟨w, hw_pc, hw_eq⟩ := unitary_lift_pathComponentOne_mat (surj_unitization_starMap hψ) hu'_pc
    let v : unitary (Mat k (Unitization ℂ A)) := w⁻¹ * u'
    have hψv : mapMat k (Unitization.starMap ψ) v.1 =
        mapMat k (StarAlgHom.ofId ℂ (Unitization ℂ B)) (1 : Mat k ℂ) := by
      change mapMat k (Unitization.starMap ψ) (star w.1 * u'.1) = _
      rw [map_mul, map_star, hw_eq, map_one]
      exact (Unitary.mem_iff.mp (unitaryMapMat (Unitization.starMap ψ) u').2).1
    obtain ⟨v₀, hv₀⟩ := lift_unitary_of_exact_scalar hφ hex v 1 hψv
    refine ⟨K1Unital.classOf v₀, ?_⟩
    change K1Unital.classOf (unitaryMapMat (Unitization.starMap φ) v₀) = K1Unital.classOf u
    rw [hv₀, show v = w⁻¹ * u' from rfl, K1Unital.classOf_mul]
    have hwi : K1Unital.classOf w⁻¹ = 0 := by
      change -K1Unital.classOf w = 0
      rw [classOf_eq_zero_of_mem_pathComponentOne hw_pc, neg_zero]
    rw [hwi, zero_add, K1Unital.classOf_embedTo]
  · rintro ⟨y, rfl⟩
    have hψφ : ψ.comp φ = 0 := by ext r; exact (hex (φ r)).mpr ⟨r, rfl⟩
    change map ψ (map φ y) = 0
    rw [← AddMonoidHom.comp_apply, ← map_comp, hψφ, map_zero, AddMonoidHom.zero_apply]

/-- For a split short exact sequence `0 → I →[φ] A →[ψ] B → 0` with section `s`,
`K1.map φ` is injective. -/
theorem map_injective_of_splitExact {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    {s : B →⋆ₙₐ[ℂ] A}
    (hφ : Function.Injective φ) (hex : Function.Exact φ ψ)
    (hs : ψ.comp s = NonUnitalStarAlgHom.id ℂ B) :
    Function.Injective (map φ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Quotient.inductionOn x (fun ⟨n, u₀⟩ hx => ?_) hx
  have hφu : K1Unital.classOf (unitaryMapMat (Unitization.starMap φ) u₀) = 0 := hx
  obtain ⟨k, hnk, hk⟩ := classOf_eq_zero_iff_exists_mem_pathComponentOne.mp hφu
  let u₀' : unitary (Mat k (Unitization ℂ I)) := unitaryEmbedTo hnk u₀
  have hφu' : unitaryMapMat (Unitization.starMap φ) u₀' ∈ pathComponent 1 := by
    rwa [unitaryMapMat_unitaryEmbedTo]
  obtain ⟨γ⟩ := hφu'
  let rMap : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ A :=
    (Unitization.starMap s).comp (Unitization.starMap ψ)
  let δ : unitInterval → Mat k (Unitization ℂ A) :=
    fun t => star (mapMat k rMap (γ t).1) * (γ t).1
  have hδ_cont : Continuous δ :=
    ((continuous_subtype_val.comp γ.continuous).matrix_map (map_continuous rMap)).star.mul
      (continuous_subtype_val.comp γ.continuous)
  have hψr : ∀ y, Unitization.starMap ψ (rMap y) = Unitization.starMap ψ y := by
    intro y
    have hcomp : (Unitization.starMap ψ).comp (Unitization.starMap s) = StarAlgHom.id ℂ _ := by
      rw [← Unitization.starMap_comp, hs]
      apply StarAlgHom.ext; intro z
      cases z using Unitization.ind with
      | inl_add_inr c b =>
        simp
    exact congrFun (congrArg DFunLike.coe hcomp) (Unitization.starMap ψ y)
  have hδ_scalar : ∀ t, mapMat k (Unitization.starMap ψ) (δ t) =
      mapMat k (StarAlgHom.ofId ℂ (Unitization ℂ B)) (1 : Mat k ℂ) := fun t => by
    change mapMat k (Unitization.starMap ψ) (star (mapMat k rMap (γ t).1) * (γ t).1) = _
    rw [map_mul, map_star, map_one,
      show mapMat k (Unitization.starMap ψ) (mapMat k rMap (γ t).1) =
        mapMat k (Unitization.starMap ψ) (γ t).1 from Matrix.ext fun i j => hψr ((γ t).1 i j)]
    exact (Unitary.mem_iff.mp (unitaryMapMat (Unitization.starMap ψ) (γ t)).2).1
  obtain ⟨δ₀, hδ₀_cont, hδ₀_eq⟩ := lift_path_of_exact_scalar hφ hex δ hδ_cont (fun _ => 1) hδ_scalar
  have hinj := mapMat_injective k (Unitization.starMap_injective hφ)
  have hδ₀_mem : ∀ t, δ₀ t ∈ unitary (Mat k (Unitization ℂ I)) := fun t => by
    have hmem : δ t ∈ unitary (Mat k (Unitization ℂ A)) :=
      Submonoid.mul_mem _ (Unitary.star_mem (unitaryMapMat rMap (γ t)).2) (γ t).2
    exact Unitary.mem_iff.mpr
      ⟨hinj (by rw [map_mul, map_star, hδ₀_eq, map_one]; exact (Unitary.mem_iff.mp hmem).1),
       hinj (by rw [map_mul, map_star, hδ₀_eq, map_one]; exact (Unitary.mem_iff.mp hmem).2)⟩
  let uδ : unitInterval → unitary (Mat k (Unitization ℂ I)) := fun t => ⟨δ₀ t, hδ₀_mem t⟩
  let sc : unitary (Mat k ℂ) := unitaryMapMat (unitizationProjHom I) u₀'
  let scI : unitary (Mat k (Unitization ℂ I)) := unitaryMapMat (StarAlgHom.ofId ℂ (Unitization ℂ I)) sc
  have hjoin1 : Joined (1 : unitary (Mat k (Unitization ℂ I))) (star scI * u₀') :=
    ⟨⟨⟨uδ, hδ₀_cont.subtype_mk hδ₀_mem⟩, by
      apply Subtype.ext; apply hinj; rw [hδ₀_eq, Submonoid.coe_one, map_one]; simp [δ, γ.source], by
      apply Subtype.ext; apply hinj; rw [hδ₀_eq]
      change star (mapMat k rMap (γ 1).1) * (γ 1).1 =
        mapMat k (Unitization.starMap φ) (star scI.1 * u₀'.1)
      rw [γ.target, map_mul, map_star]; congr 1
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.star_apply, mapMat_apply, coe_unitaryMapMat, rMap, StarAlgHom.comp_apply,
        scI, sc, StarAlgHom.ofId_apply]
      rw [unitization_starMap_comp_of_exact hex, Algebra.algebraMap_eq_smul_one,
        ← Unitization.inl_one, ← Unitization.inl_smul, smul_eq_mul, mul_one,
        Unitization.starMap_inl, Unitization.starMap_inl]⟩⟩
  have hsc_join : Joined (1 : unitary (Mat k (Unitization ℂ I))) scI := by
    obtain ⟨η⟩ := (unitary_complex_joined_one sc).symm
    have hf : Continuous (StarAlgHom.ofId ℂ (Unitization ℂ I)) :=
      map_continuous (StarAlgHom.ofId ℂ (Unitization ℂ I))
    refine ⟨⟨⟨fun t => unitaryMapMat (StarAlgHom.ofId ℂ (Unitization ℂ I)) (η t),
      (continuous_matrix fun i j => hf.comp
        ((continuous_subtype_val.comp η.continuous).matrix_elem i j)).subtype_mk _⟩, ?_, ?_⟩⟩
    · apply Subtype.ext; change mapMat k (StarAlgHom.ofId ℂ (Unitization ℂ I)) (η 0).1 = 1; rw [show (η 0).1 = 1 from congrArg Subtype.val η.source, map_one]
    · apply Subtype.ext; change mapMat k (StarAlgHom.ofId ℂ (Unitization ℂ I)) (η 1).1 = scI.1; rw [show (η 1).1 = sc.1 from congrArg Subtype.val η.target]; rfl
  have hjoin2 : Joined (star scI * u₀') u₀' := by
    have h := hsc_join.mul (Joined.refl (star scI * u₀'))
    have hcancel : scI * (star scI * u₀') = u₀' := by
      apply Subtype.ext; change scI.1 * (star scI.1 * u₀'.1) = u₀'.1
      rw [← mul_assoc, (Unitary.mem_iff.mp scI.2).2, one_mul]
    rw [one_mul, hcancel] at h; exact h
  change K1Unital.classOf u₀ = 0
  rw [← K1Unital.classOf_embedTo hnk u₀]
  exact classOf_eq_zero_of_mem_pathComponentOne (hjoin1.trans hjoin2)

/-- **Split-exactness isomorphism for `K₁`**: a split short exact sequence
`0 → I →[φ] A →[ψ] B → 0` of C*-algebras gives `K₁(A) ≃+ K₁(I) × K₁(B)`. -/
noncomputable def splitExactEquiv {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    {s : B →⋆ₙₐ[ℂ] A}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ)
    (hs : ψ.comp s = NonUnitalStarAlgHom.id ℂ B) :
    K1 A ≃+ K1 I × K1 B :=
  have hφ_inj : Function.Injective (map φ).toIntLinearMap :=
    map_injective_of_splitExact hφ hex hs
  have hex_K1 : Function.Exact (map φ).toIntLinearMap (map ψ).toIntLinearMap :=
    halfExact hφ hψ hex
  have hψs : (map ψ).toIntLinearMap ∘ₗ (map s).toIntLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro z
    have := congrFun (congrArg DFunLike.coe (map_comp ψ s)) z
    change map ψ (map s z) = z
    rw [show map ψ (map s z) = map (ψ.comp s) z from this.symm, hs, map_id]; rfl
  (hex_K1.splitSurjectiveEquiv hφ_inj ⟨(map s).toIntLinearMap, hψs⟩).1.toAddEquiv

section IndexMapDef

variable {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}

lemma exists_lift_diagSum_star (hψ : Function.Surjective ψ) {n : ℕ}
    (u : unitary (Mat n (Unitization ℂ B))) :
    ∃ w : unitary (Mat (n + n) (Unitization ℂ A)),
      w ∈ pathComponent 1 ∧
        unitaryMapMat (Unitization.starMap ψ) w = unitaryDiagSum u (star u) := by
  have hpc : unitaryDiagSum u (star u) ∈ pathComponent 1 := by
    rw [Unitary.star_eq_inv]; exact (whitehead_joined u).symm
  obtain ⟨w, hw_pc, hw_eq⟩ := unitary_lift_pathComponentOne_mat (surj_unitization_starMap hψ) hpc
  exact ⟨w, hw_pc, Subtype.ext hw_eq⟩

private lemma mapMat_conj_eq_diagSum_one_zero {n : ℕ}
    (u : unitary (Mat n (Unitization ℂ B)))
    (w : unitary (Mat (n + n) (Unitization ℂ A)))
    (hw : unitaryMapMat (Unitization.starMap ψ) w = unitaryDiagSum u (star u)) :
    mapMat (n + n) (Unitization.starMap ψ) (w.1 * diagSum (1 : Mat n (Unitization ℂ A)) 0 * star w.1) =
      mapMat (n + n) (StarAlgHom.ofId ℂ (Unitization ℂ B)) (diagSum (1 : Mat n ℂ) 0) := by
  rw [map_mul, map_mul, map_star,
    show mapMat (n + n) (Unitization.starMap ψ) w.1 = diagSum u.1 (star u.1) from congrArg Subtype.val hw,
    mapMat_diagSum_one_zero, diagSum_star, ← diagSum_mul, ← diagSum_mul, diagSum_ofId_one_zero]
  simp [(Unitary.mem_iff.mp u.2).2]

lemma exists_indexProj (hφ : Function.Injective φ) (hex : Function.Exact φ ψ) {n : ℕ}
    (u : unitary (Mat n (Unitization ℂ B)))
    (w : unitary (Mat (n + n) (Unitization ℂ A)))
    (hw : unitaryMapMat (Unitization.starMap ψ) w = unitaryDiagSum u (star u)) :
    ∃ (p₀ : Mat (n + n) (Unitization ℂ I)) (_hp₀ : IsStarProjection p₀),
      mapMat (n + n) (Unitization.starMap φ) p₀ =
        w.1 * diagSum (1 : Mat n (Unitization ℂ A)) 0 * star w.1 ∧
      mapMat (n + n) (unitizationScalarHom I) p₀ =
        diagSum (1 : Mat n (Unitization ℂ I)) 0 := by
  let p : Mat (n + n) (Unitization ℂ A) := w.1 * diagSum 1 0 * star w.1
  have hp : IsStarProjection p :=
    isStarProjection_conj_unitary (isStarProjection_diagSum (IsStarProjection.one _)
      (IsStarProjection.zero _)) w
  have hψp := mapMat_conj_eq_diagSum_one_zero u w hw
  obtain ⟨p₀, hp₀_eq⟩ := lift_mat_of_exact_scalar hex p (diagSum 1 0) hψp
  have hinj := mapMat_injective (n + n) (Unitization.starMap_injective hφ)
  have hp₀ : IsStarProjection p₀ :=
    ⟨hinj (by rw [map_mul, hp₀_eq, hp.1.eq]), hinj (by rw [map_star, hp₀_eq, hp.2.star_eq])⟩
  have hsc : mapMat (n + n) (unitizationScalarHom I) p₀ = diagSum 1 0 := by
    rw [mapMat_scalar_eq_of_mapMat_starMap hex p₀ (diagSum 1 0) (by rw [hp₀_eq, hψp])]
    exact diagSum_ofId_one_zero
  exact ⟨p₀, hp₀, hp₀_eq, hsc⟩

lemma indexProj_class_indep_lift (hφ : Function.Injective φ) (hex : Function.Exact φ ψ) {n : ℕ}
    (u : unitary (Mat n (Unitization ℂ B)))
    {w₁ w₂ : unitary (Mat (n + n) (Unitization ℂ A))}
    (hw₁ : unitaryMapMat (Unitization.starMap ψ) w₁ = unitaryDiagSum u (star u))
    (hw₂ : unitaryMapMat (Unitization.starMap ψ) w₂ = unitaryDiagSum u (star u))
    {p₁ p₂ : Mat (n + n) (Unitization ℂ I)}
    (hp₁ : IsStarProjection p₁) (hp₂ : IsStarProjection p₂)
    (heq₁ : mapMat (n + n) (Unitization.starMap φ) p₁ =
      w₁.1 * diagSum (1 : Mat n (Unitization ℂ A)) 0 * star w₁.1)
    (heq₂ : mapMat (n + n) (Unitization.starMap φ) p₂ =
      w₂.1 * diagSum (1 : Mat n (Unitization ℂ A)) 0 * star w₂.1) :
    K0.classOfSubScalar p₁ hp₁ = K0.classOfSubScalar p₂ hp₂ := by
  let v : unitary (Mat (n + n) (Unitization ℂ A)) := w₂ * star w₁
  have hψv : mapMat (n + n) (Unitization.starMap ψ) v.1 =
      mapMat (n + n) (StarAlgHom.ofId ℂ (Unitization ℂ B)) (1 : Mat (n + n) ℂ) := by
    change mapMat _ _ (w₂.1 * star w₁.1) = _
    rw [map_mul, map_star, map_one,
      show mapMat _ _ w₁.1 = diagSum u.1 (star u.1) from congrArg Subtype.val hw₁,
      show mapMat _ _ w₂.1 = diagSum u.1 (star u.1) from congrArg Subtype.val hw₂]
    exact (Unitary.mem_iff.mp (unitaryDiagSum u (star u)).2).2
  obtain ⟨v₀, hv₀⟩ := lift_unitary_of_exact_scalar hφ hex v 1 hψv
  have hinj := mapMat_injective (n + n) (Unitization.starMap_injective hφ)
  have hconj : p₂ = v₀.1 * p₁ * star v₀.1 := by
    apply hinj
    rw [map_mul, map_mul, map_star, show mapMat _ _ v₀.1 = v.1 from congrArg Subtype.val hv₀,
      heq₁, heq₂]
    have hvw : v.1 * w₁.1 = w₂.1 := by
      change w₂.1 * star w₁.1 * w₁.1 = w₂.1
      rw [mul_assoc, (Unitary.mem_iff.mp w₁.2).1, mul_one]
    have hvw' : star w₁.1 * star v.1 = star w₂.1 := by rw [← star_mul, hvw]
    calc w₂.1 * diagSum 1 0 * star w₂.1
        = (v.1 * w₁.1) * diagSum 1 0 * (star w₁.1 * star v.1) := by rw [hvw, hvw']
      _ = v.1 * (w₁.1 * diagSum 1 0 * star w₁.1) * star v.1 := by simp only [mul_assoc]
  have hsc₁ : mapMat (n + n) (unitizationScalarHom I) p₁ = diagSum 1 0 := by
    rw [mapMat_scalar_eq_of_mapMat_starMap hex p₁ (diagSum 1 0)
      (by rw [heq₁]; exact mapMat_conj_eq_diagSum_one_zero u w₁ hw₁)]
    exact diagSum_ofId_one_zero
  have hsc₂ : mapMat (n + n) (unitizationScalarHom I) p₂ = diagSum 1 0 := by
    rw [mapMat_scalar_eq_of_mapMat_starMap hex p₂ (diagSum 1 0)
      (by rw [heq₂]; exact mapMat_conj_eq_diagSum_one_zero u w₂ hw₂)]
    exact diagSum_ofId_one_zero
  apply Subtype.ext
  change K0Unital.classOf p₁ hp₁ - K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₁) _ =
    K0Unital.classOf p₂ hp₂ - K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₂) _
  have hcls : K0Unital.classOf p₂ hp₂ = K0Unital.classOf p₁ hp₁ := by
    have := classOf_unitary_conj v₀ p₁ hp₁; convert this using 2
  rw [hcls]; congr 2; exact hsc₁.trans hsc₂.symm

noncomputable def indexMapRaw (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) (u : UInf (Unitization ℂ B)) : K0 I :=
  let w := (exists_lift_diagSum_star hψ u.2).choose
  let hw := (exists_lift_diagSum_star hψ u.2).choose_spec.2
  let hp := exists_indexProj hφ hex u.2 w hw
  K0.classOfSubScalar hp.choose hp.choose_spec.choose

lemma indexMapRaw_eq_of_lift (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) {n : ℕ}
    (u : unitary (Mat n (Unitization ℂ B)))
    (w : unitary (Mat (n + n) (Unitization ℂ A)))
    (hw : unitaryMapMat (Unitization.starMap ψ) w = unitaryDiagSum u (star u))
    (p₀ : Mat (n + n) (Unitization ℂ I)) (hp₀ : IsStarProjection p₀)
    (heq : mapMat (n + n) (Unitization.starMap φ) p₀ =
      w.1 * diagSum (1 : Mat n (Unitization ℂ A)) 0 * star w.1) :
    indexMapRaw hφ hψ hex ⟨n, u⟩ = K0.classOfSubScalar p₀ hp₀ := by
  unfold indexMapRaw
  set w₀ := (exists_lift_diagSum_star hψ u).choose
  set hw₀ := (exists_lift_diagSum_star hψ u).choose_spec.2
  set hp := exists_indexProj hφ hex u w₀ hw₀
  exact indexProj_class_indep_lift hφ hex u hw₀ hw hp.choose_spec.choose hp₀
    hp.choose_spec.choose_spec.1 heq

lemma indexMapRaw_eq_of_joined (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) {n : ℕ}
    {u u' : unitary (Mat n (Unitization ℂ B))} (hj : Joined u u') :
    indexMapRaw hφ hψ hex ⟨n, u⟩ = indexMapRaw hφ hψ hex ⟨n, u'⟩ := by
  obtain ⟨w, -, hw⟩ := exists_lift_diagSum_star hψ u
  obtain ⟨p₀, hp₀, hp₀_eq, hsc₀⟩ := exists_indexProj hφ hex u w hw
  have hpc : u' * u⁻¹ ∈ pathComponent 1 := joined_iff_mul_inv_mem_pathComponentOne.mp hj
  obtain ⟨z, hz_pc, hz_eq⟩ := unitary_lift_pathComponentOne_mat (surj_unitization_starMap hψ) hpc
  let w' : unitary (Mat (n + n) (Unitization ℂ A)) :=
    unitaryDiagSum z 1 * w * unitaryDiagSum 1 (star z)
  have hw' : unitaryMapMat (Unitization.starMap ψ) w' = unitaryDiagSum u' (star u') := by
    apply Subtype.ext
    change mapMat _ _ (diagSum z.1 1 * w.1 * diagSum 1 (star z.1)) = diagSum u'.1 (star u'.1)
    rw [map_mul, map_mul, diagSum_mapMat, diagSum_mapMat, map_one, map_star,
      show mapMat n (Unitization.starMap ψ) z.1 = u'.1 * star u.1 from hz_eq,
      show mapMat _ _ w.1 = diagSum u.1 (star u.1) from congrArg Subtype.val hw,
      ← diagSum_mul, ← diagSum_mul]
    congr 1
    · rw [mul_one, mul_assoc, (Unitary.mem_iff.mp u.2).1, mul_one]
    · rw [one_mul, star_mul, star_star, ← mul_assoc, (Unitary.mem_iff.mp u.2).1, one_mul]
  let p : Mat (n + n) (Unitization ℂ A) := w.1 * diagSum 1 0 * star w.1
  let p' : Mat (n + n) (Unitization ℂ A) := w'.1 * diagSum 1 0 * star w'.1
  have hp'_eq : p' = diagSum z.1 1 * p * star (diagSum z.1 1) := by
    let Z1 : Mat (n + n) (Unitization ℂ A) := diagSum z.1 1
    let Z2 : Mat (n + n) (Unitization ℂ A) := diagSum 1 (star z.1)
    let E10 : Mat (n + n) (Unitization ℂ A) := diagSum 1 0
    have hcomm : Z2 * E10 * star Z2 = E10 := by
      change diagSum 1 (star z.1) * diagSum 1 0 * star (diagSum 1 (star z.1)) = diagSum 1 0
      rw [diagSum_star, ← diagSum_mul, ← diagSum_mul]; simp
    change (Z1 * w.1 * Z2) * E10 * star (Z1 * w.1 * Z2) = Z1 * (w.1 * E10 * star w.1) * star Z1
    rw [star_mul, star_mul]
    calc (Z1 * w.1 * Z2) * E10 * (star Z2 * (star w.1 * star Z1))
        = Z1 * w.1 * (Z2 * E10 * star Z2) * star w.1 * star Z1 := by simp only [mul_assoc]
      _ = Z1 * (w.1 * E10 * star w.1) * star Z1 := by rw [hcomm]; simp only [mul_assoc]
  obtain ⟨γ⟩ := hz_pc
  let q : unitInterval → Mat (n + n) (Unitization ℂ A) :=
    fun t => diagSum (γ t).1 1 * p * star (diagSum (γ t).1 1)
  have hγ_cont : Continuous (fun t => diagSum (γ t).1 (1 : Mat n (Unitization ℂ A))) :=
    continuous_diagSum.comp ((continuous_subtype_val.comp γ.continuous).prodMk continuous_const)
  have hq_cont : Continuous q := (hγ_cont.mul continuous_const).mul hγ_cont.star
  have hψp : mapMat (n + n) (Unitization.starMap ψ) p = diagSum 1 0 := by
    rw [mapMat_conj_eq_diagSum_one_zero u w hw, diagSum_ofId_one_zero]
  have hq_scalar : ∀ t, mapMat (n + n) (Unitization.starMap ψ) (q t) =
      mapMat (n + n) (StarAlgHom.ofId ℂ (Unitization ℂ B)) (diagSum 1 0) := fun t => by
    change mapMat _ _ (diagSum (γ t).1 1 * p * star (diagSum (γ t).1 1)) = _
    rw [map_mul, map_mul, map_star, diagSum_mapMat, map_one, hψp,
      diagSum_star, ← diagSum_mul, ← diagSum_mul, diagSum_ofId_one_zero]
    have hgt := (Unitary.mem_iff.mp (unitaryMapMat (Unitization.starMap ψ) (γ t)).2).2
    simp only [mul_one, mul_zero, zero_mul]
    rw [show mapMat n (Unitization.starMap ψ) (γ t).1 *
        star (mapMat n (Unitization.starMap ψ) (γ t).1) = 1 from by simpa [map_star] using hgt]
  obtain ⟨q₀, hq₀_cont, hq₀_eq⟩ :=
    lift_path_of_exact_scalar hφ hex q hq_cont (fun _ => diagSum 1 0) hq_scalar
  have hinj := mapMat_injective (n + n) (Unitization.starMap_injective hφ)
  have hq₀_proj : ∀ t, IsStarProjection (q₀ t) := fun t => by
    have hqp : IsStarProjection (q t) :=
      isStarProjection_conj_unitary
        (isStarProjection_conj_unitary (isStarProjection_diagSum (IsStarProjection.one _)
          (IsStarProjection.zero _)) w)
        (unitaryDiagSum (γ t) 1)
    exact ⟨hinj (by rw [map_mul, hq₀_eq, hqp.1.eq]),
      hinj (by rw [map_star, hq₀_eq, hqp.2.star_eq])⟩
  have hq₀_0 : q₀ 0 = p₀ := hinj (by rw [hq₀_eq, hp₀_eq]; simp [q, p, γ.source, diagSum_one])
  have hq₀_1 : mapMat (n + n) (Unitization.starMap φ) (q₀ 1) = p' := by
    rw [hq₀_eq, hp'_eq]; simp [q, γ.target]
  have hhom : ProjHomotopic p₀ (q₀ 1) := ⟨⟨⟨q₀, hq₀_cont⟩, hq₀_0, rfl⟩, hq₀_proj⟩
  rw [indexMapRaw_eq_of_lift hφ hψ hex u w hw p₀ hp₀ hp₀_eq,
    indexMapRaw_eq_of_lift hφ hψ hex u' w' hw' (q₀ 1) (hq₀_proj 1) hq₀_1]
  apply Subtype.ext
  change K0Unital.classOf p₀ hp₀ - K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₀) _ =
    K0Unital.classOf (q₀ 1) (hq₀_proj 1) -
      K0Unital.classOf (mapMat _ (unitizationScalarHom I) (q₀ 1)) _
  have hcls : K0Unital.classOf p₀ hp₀ = K0Unital.classOf (q₀ 1) (hq₀_proj 1) :=
    congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_projHomotopic hp₀ (hq₀_proj 1) hhom))
  have hsc₁ : mapMat (n + n) (unitizationScalarHom I) (q₀ 1) = diagSum 1 0 := by
    rw [mapMat_scalar_eq_of_mapMat_starMap hex (q₀ 1) (diagSum 1 0) (by rw [hq₀_eq, hq_scalar])]
    exact diagSum_ofId_one_zero
  rw [hcls]; congr 2; exact hsc₀.trans hsc₁.symm

lemma indexMapRaw_diagSum (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) {m n : ℕ}
    (u : unitary (Mat m (Unitization ℂ B)))
    (v : unitary (Mat n (Unitization ℂ B))) :
    indexMapRaw hφ hψ hex ⟨m + n, unitaryDiagSum u v⟩ =
      indexMapRaw hφ hψ hex ⟨m, u⟩ + indexMapRaw hφ hψ hex ⟨n, v⟩ := by
  obtain ⟨w₁, -, hw₁⟩ := exists_lift_diagSum_star hψ u
  obtain ⟨w₂, -, hw₂⟩ := exists_lift_diagSum_star hψ v
  obtain ⟨p₁, hp₁, hp₁_eq, -⟩ := exists_indexProj hφ hex u w₁ hw₁
  obtain ⟨p₂, hp₂, hp₂_eq, -⟩ := exists_indexProj hφ hex v w₂ hw₂
  let e := (blockMidEquiv m n).symm
  let w : unitary (Mat ((m + n) + (m + n)) (Unitization ℂ A)) :=
    reindexUnitary e (unitaryDiagSum w₁ w₂)
  have hw : unitaryMapMat (Unitization.starMap ψ) w =
      unitaryDiagSum (unitaryDiagSum u v) (star (unitaryDiagSum u v)) := by
    apply Subtype.ext
    change mapMat _ _ (reindexStarAlgEquiv e (diagSum w₁.1 w₂.1)) =
      diagSum (diagSum u.1 v.1) (star (diagSum u.1 v.1))
    rw [mapMat_reindex, diagSum_mapMat, diagSum_star,
      show mapMat _ _ w₁.1 = diagSum u.1 (star u.1) from congrArg Subtype.val hw₁,
      show mapMat _ _ w₂.1 = diagSum v.1 (star v.1) from congrArg Subtype.val hw₂]
    exact reindex_blockMid_symm_diagSum u.1 (star u.1) v.1 (star v.1)
  let p₀ : Mat ((m + n) + (m + n)) (Unitization ℂ I) := reindexStarAlgEquiv e (diagSum p₁ p₂)
  have hp₀ : IsStarProjection p₀ := isStarProjection_reindex e (isStarProjection_diagSum hp₁ hp₂)
  have heq : mapMat _ (Unitization.starMap φ) p₀ =
      w.1 * diagSum (1 : Mat (m + n) (Unitization ℂ A)) 0 * star w.1 := by
    change mapMat _ _ (reindexStarAlgEquiv e (diagSum p₁ p₂)) =
      reindexStarAlgEquiv e (diagSum w₁.1 w₂.1) * diagSum 1 0 *
        star (reindexStarAlgEquiv e (diagSum w₁.1 w₂.1))
    have he1 : diagSum (1 : Mat (m + n) (Unitization ℂ A)) 0 =
        reindexStarAlgEquiv e (diagSum (diagSum (1 : Mat m (Unitization ℂ A)) 0)
          (diagSum (1 : Mat n (Unitization ℂ A)) 0)) := by
      simpa only [diagSum_one, diagSum_zero_zero] using
        (reindex_blockMid_symm_diagSum (1 : Mat m (Unitization ℂ A)) 0
          (1 : Mat n (Unitization ℂ A)) 0).symm
    rw [mapMat_reindex, diagSum_mapMat, hp₁_eq, hp₂_eq, he1, ← map_star, ← map_mul, ← map_mul]
    congr 1; rw [diagSum_star, ← diagSum_mul, ← diagSum_mul]
  rw [indexMapRaw_eq_of_lift hφ hψ hex (unitaryDiagSum u v) w hw p₀ hp₀ heq,
    indexMapRaw_eq_of_lift hφ hψ hex u w₁ hw₁ p₁ hp₁ hp₁_eq,
    indexMapRaw_eq_of_lift hφ hψ hex v w₂ hw₂ p₂ hp₂ hp₂_eq]
  apply Subtype.ext
  change K0Unital.classOf p₀ hp₀ - K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₀) _ =
    (K0Unital.classOf p₁ hp₁ - K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₁) _) +
    (K0Unital.classOf p₂ hp₂ - K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₂) _)
  have hp₀_cls : K0Unital.classOf p₀ hp₀ = K0Unital.classOf p₁ hp₁ + K0Unital.classOf p₂ hp₂ := by
    rw [← K0Unital.classOf_diagSum]
    exact congrArg K0Unital.of (Quotient.sound (projZeroEq_reindex e (isStarProjection_diagSum hp₁ hp₂)).symm)
  have hsc_cls : K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₀)
      (IsStarProjection.map hp₀ _) =
      K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₁) (IsStarProjection.map hp₁ _) +
      K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₂) (IsStarProjection.map hp₂ _) := by
    have hmap : mapMat _ (unitizationScalarHom I) p₀ =
        reindexStarAlgEquiv e (diagSum (mapMat _ (unitizationScalarHom I) p₁)
          (mapMat _ (unitizationScalarHom I) p₂)) := by
      rw [show p₀ = reindexStarAlgEquiv e (diagSum p₁ p₂) from rfl, mapMat_reindex, diagSum_mapMat]
    rw [← K0Unital.classOf_diagSum]
    have hre := congrArg K0Unital.of (Quotient.sound
      (projZeroEq_reindex e (isStarProjection_diagSum
        (IsStarProjection.map hp₁ (mapMat (m + m) (unitizationScalarHom I)))
        (IsStarProjection.map hp₂ (mapMat (n + n) (unitizationScalarHom I))))).symm)
    exact (classOf_congr _ _ hmap).trans hre
  rw [hp₀_cls, hsc_cls]; abel

lemma indexMapRaw_one (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) (d : ℕ) :
    indexMapRaw hφ hψ hex ⟨d, 1⟩ = 0 := by
  have hw : unitaryMapMat (Unitization.starMap ψ) (1 : unitary (Mat (d + d) (Unitization ℂ A))) =
      unitaryDiagSum (1 : unitary (Mat d (Unitization ℂ B))) (star 1) :=
    Subtype.ext (by simp [diagSum_one])
  let p₀ : Mat (d + d) (Unitization ℂ I) := diagSum 1 0
  have hp₀ : IsStarProjection p₀ :=
    isStarProjection_diagSum (IsStarProjection.one _) (IsStarProjection.zero _)
  have heq : mapMat (d + d) (Unitization.starMap φ) p₀ =
      (1 : Mat (d + d) (Unitization ℂ A)) * diagSum 1 0 * star 1 := by
    simp [p₀, mapMat_diagSum_one_zero]
  rw [indexMapRaw_eq_of_lift hφ hψ hex 1 1 hw p₀ hp₀ heq]
  apply Subtype.ext
  change K0Unital.classOf p₀ hp₀ - K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₀) _ = 0
  have hsc : mapMat (d + d) (unitizationScalarHom I) p₀ = p₀ := mapMat_diagSum_one_zero _
  simp only [hsc, sub_self]

lemma indexMapRaw_cast (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) {m n : ℕ} (h : m = n)
    (u : unitary (Mat m (Unitization ℂ B))) :
    indexMapRaw hφ hψ hex ⟨n, unitaryCast h u⟩ = indexMapRaw hφ hψ hex ⟨m, u⟩ := by
  subst h; congr 1

lemma indexMapRaw_wellDef (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) {u v : UInf (Unitization ℂ B)} (huv : UOneEq u v) :
    indexMapRaw hφ hψ hex u = indexMapRaw hφ hψ hex v := by
  obtain ⟨k, hu, hv, hj⟩ := huv
  have hstab : ∀ {m : ℕ} (hm : m ≤ k) (w : unitary (Mat m (Unitization ℂ B))),
      indexMapRaw hφ hψ hex ⟨k, unitaryEmbedTo hm w⟩ = indexMapRaw hφ hψ hex ⟨m, w⟩ := by
    intro m hm w
    have hsplit : unitaryEmbedTo hm w =
        unitaryCast (Nat.add_sub_of_le hm) (unitaryDiagSum w (1 : unitary (Mat (k - m) _))) := by
      apply Subtype.ext; refine Matrix.ext fun i j => ?_
      rw [coe_unitaryEmbedTo_apply, unitaryCast_apply]
      change _ = diagSum w.1 (1 : Mat (k - m) _) (Fin.cast (Nat.add_sub_of_le hm).symm i) (Fin.cast (Nat.add_sub_of_le hm).symm j)
      obtain ⟨si, hsi⟩ := (finSumFinEquiv (m := m) (n := k - m)).surjective (Fin.cast (Nat.add_sub_of_le hm).symm i)
      obtain ⟨sj, hsj⟩ := (finSumFinEquiv (m := m) (n := k - m)).surjective (Fin.cast (Nat.add_sub_of_le hm).symm j)
      have hi_val : i.val = (finSumFinEquiv si).val := by rw [hsi]; rfl
      have hj_val : j.val = (finSumFinEquiv sj).val := by rw [hsj]; rfl
      rw [← hsi, ← hsj]
      cases si with
      | inl i' =>
        cases sj with
        | inl j' =>
          rw [diagSum_inl_inl]
          simp only [show i.val < m by simp [hi_val, i'.isLt],
            show j.val < m by simp [hj_val, j'.isLt], ↓reduceDIte]
          change w.1 ⟨i.val, _⟩ ⟨j.val, _⟩ = w.1 i' j'
          exact congrArg₂ (w.1 · ·)
            (Fin.ext (by simpa [finSumFinEquiv_apply_left] using hi_val))
            (Fin.ext (by simpa [finSumFinEquiv_apply_left] using hj_val))
        | inr j' =>
          rw [diagSum_inl_inr]
          simp only [show i.val < m by simp [hi_val, i'.isLt],
            show ¬j.val < m by rw [hj_val, finSumFinEquiv_apply_right]; simp [Fin.val_natAdd],
            ↓reduceDIte]
      | inr i' =>
        cases sj with
        | inl j' =>
          rw [diagSum_inr_inl]
          have hni : ¬i.val < m := by rw [hi_val, finSumFinEquiv_apply_right]; simp [Fin.val_natAdd]
          have hltj : j.val < m := by simp [hj_val, finSumFinEquiv_apply_left, j'.isLt]
          simp only [hni, ↓reduceDIte]
          simp [show i ≠ j from fun h => by have := congrArg Fin.val h; omega]
        | inr j' =>
          simp only [show ¬i.val < m by rw [hi_val, finSumFinEquiv_apply_right]; simp [Fin.val_natAdd],
            ↓reduceDIte, diagSum_inr_inr, Matrix.one_apply]
          have hiff : i = j ↔ i' = j' :=
            ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp [hi_val, hj_val] at this; exact this),
             fun h => Fin.ext (by subst h; simp [hi_val, hj_val])⟩
          simp [hiff]
    rw [hsplit, indexMapRaw_cast, indexMapRaw_diagSum, indexMapRaw_one, add_zero]
  rw [← hstab hu u.2, ← hstab hv v.2]
  exact indexMapRaw_eq_of_joined hφ hψ hex hj

end IndexMapDef

/-- **The connecting index map** `δ₁ : K₁(B) →+ K₀(I)` (Rørdam Section 9.1–9.2)
associated to a short exact sequence `0 → I →[φ] A →[ψ] B → 0` of C*-algebras. -/
noncomputable def indexMap {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) : K1 B →+ K0 I where
  toFun := Quotient.lift (indexMapRaw hφ hψ hex) fun _ _ huv =>
    indexMapRaw_wellDef hφ hψ hex huv
  map_zero' := indexMapRaw_one hφ hψ hex 0
  map_add' := Quotient.ind₂ fun u v => indexMapRaw_diagSum hφ hψ hex u.2 v.2

lemma indexMap_eq_of_lift {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) {n : ℕ}
    (u : unitary (Mat n (Unitization ℂ B)))
    (w : unitary (Mat (n + n) (Unitization ℂ A)))
    (hw : unitaryMapMat (Unitization.starMap ψ) w = unitaryDiagSum u (star u))
    (p₀ : Mat (n + n) (Unitization ℂ I)) (hp₀ : IsStarProjection p₀)
    (heq : mapMat (n + n) (Unitization.starMap φ) p₀ =
      w.1 * diagSum (1 : Mat n (Unitization ℂ A)) 0 * star w.1) :
    indexMap hφ hψ hex (K1Unital.classOf u) = K0.classOfSubScalar p₀ hp₀ :=
  indexMapRaw_eq_of_lift hφ hψ hex u w hw p₀ hp₀ heq

/-- **Naturality of the index map** `δ₁` under morphisms of short exact sequences. -/
theorem indexMap_naturality
    {I₁ A₁ B₁ I₂ A₂ B₂ : Type*}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra B₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra B₂]
    {φ₁ : I₁ →⋆ₙₐ[ℂ] A₁} {ψ₁ : A₁ →⋆ₙₐ[ℂ] B₁}
    {φ₂ : I₂ →⋆ₙₐ[ℂ] A₂} {ψ₂ : A₂ →⋆ₙₐ[ℂ] B₂}
    (hφ₁ : Function.Injective φ₁) (hψ₁ : Function.Surjective ψ₁) (hex₁ : Function.Exact φ₁ ψ₁)
    (hφ₂ : Function.Injective φ₂) (hψ₂ : Function.Surjective ψ₂) (hex₂ : Function.Exact φ₂ ψ₂)
    (α : I₁ →⋆ₙₐ[ℂ] I₂) (β : A₁ →⋆ₙₐ[ℂ] A₂) (γ : B₁ →⋆ₙₐ[ℂ] B₂)
    (hleft : β.comp φ₁ = φ₂.comp α) (hright : γ.comp ψ₁ = ψ₂.comp β) :
    (K0.map α).comp (indexMap hφ₁ hψ₁ hex₁) =
      (indexMap hφ₂ hψ₂ hex₂).comp (K1.map γ) := by
  apply AddMonoidHom.ext; intro x
  refine Quotient.inductionOn x fun ⟨n, u⟩ => ?_
  obtain ⟨w₁, -, hw₁⟩ := exists_lift_diagSum_star hψ₁ u
  obtain ⟨p₁, hp₁, hp₁_eq, -⟩ := exists_indexProj hφ₁ hex₁ u w₁ hw₁
  change K0.map α (indexMap hφ₁ hψ₁ hex₁ (K1Unital.classOf u)) =
    indexMap hφ₂ hψ₂ hex₂ (K1Unital.classOf (unitaryMapMat (Unitization.starMap γ) u))
  let w₂ := unitaryMapMat (Unitization.starMap β) w₁
  have hw₂ : unitaryMapMat (Unitization.starMap ψ₂) w₂ =
      unitaryDiagSum (unitaryMapMat (Unitization.starMap γ) u)
        (star (unitaryMapMat (Unitization.starMap γ) u)) := by
    apply Subtype.ext
    change ((mapMat _ (Unitization.starMap ψ₂)).comp (mapMat _ (Unitization.starMap β))) w₁.1 = _
    rw [← mapMat_comp, ← Unitization.starMap_comp, ← hright, Unitization.starMap_comp,
      mapMat_comp]
    change mapMat _ (Unitization.starMap γ) (mapMat _ (Unitization.starMap ψ₁) w₁.1) = _
    rw [show mapMat _ _ w₁.1 = diagSum u.1 (star u.1) from congrArg Subtype.val hw₁,
      diagSum_mapMat, map_star]; rfl
  let p₂ := mapMat (n + n) (Unitization.starMap α) p₁
  have hp₂ : IsStarProjection p₂ := IsStarProjection.map hp₁ _
  have heq₂ : mapMat (n + n) (Unitization.starMap φ₂) p₂ =
      w₂.1 * diagSum (1 : Mat n (Unitization ℂ A₂)) 0 * star w₂.1 := by
    change ((mapMat _ (Unitization.starMap φ₂)).comp (mapMat _ (Unitization.starMap α))) p₁ = _
    rw [← mapMat_comp, ← Unitization.starMap_comp, ← hleft, Unitization.starMap_comp,
      mapMat_comp]
    change mapMat _ (Unitization.starMap β) (mapMat _ (Unitization.starMap φ₁) p₁) = _
    rw [hp₁_eq, map_mul, map_mul, map_star, mapMat_diagSum_one_zero]; rfl
  rw [indexMap_eq_of_lift hφ₁ hψ₁ hex₁ u w₁ hw₁ p₁ hp₁ hp₁_eq, K0.map_classOfSubScalar,
    indexMap_eq_of_lift hφ₂ hψ₂ hex₂ _ w₂ hw₂ p₂ hp₂ heq₂]

/-- **Exactness at `K₁(B)`** in the six-term left exact sequence (Rørdam Section 9.3). -/
theorem exact_map_indexMap {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) :
    Function.Exact (map ψ) (indexMap hφ hψ hex) := by
  intro x
  constructor
  · intro hx
    refine Quotient.inductionOn x (fun ⟨n, u⟩ hx => ?_) hx
    obtain ⟨w, -, hw⟩ := exists_lift_diagSum_star hψ u
    obtain ⟨p₀, hp₀, hp₀_eq, hsc₀⟩ := exists_indexProj hφ hex u w hw
    have hidx0 : K0.classOfSubScalar p₀ hp₀ = 0 := by
      have hx' : indexMap hφ hψ hex (K1Unital.classOf u) = 0 := hx
      rwa [← indexMap_eq_of_lift hφ hψ hex u w hw p₀ hp₀ hp₀_eq]
    have hcls : K0Unital.classOf p₀ hp₀ =
        K0Unital.classOf (diagSum (1 : Mat n (Unitization ℂ I)) 0)
          (isStarProjection_diagSum (IsStarProjection.one (Mat n (Unitization ℂ I)))
            (IsStarProjection.zero (Mat n (Unitization ℂ I)))) := by
      have h := congrArg Subtype.val hidx0
      change K0Unital.classOf p₀ hp₀ -
        K0Unital.classOf (mapMat (n + n) (unitizationScalarHom I) p₀) _ = 0 at h
      rw [sub_eq_zero.mp h]; congr 1
    obtain ⟨k, z, hz⟩ := exists_unitary_conj_pad_diagSum hp₀ hcls
    let N := n + (k + (n + n))
    let σ := padShuffleEquiv n k
    let zSc : unitary (Mat (((n + n) + k) + ((n + n) + k)) ℂ) :=
      unitaryMapMat (unitizationProjHom I) z
    let zScI : unitary (Mat (((n + n) + k) + ((n + n) + k)) (Unitization ℂ I)) :=
      unitaryMapMat (StarAlgHom.ofId ℂ (Unitization ℂ I)) zSc
    let z₁ := star zScI * z
    let eSrc : Mat (((n + n) + k) + ((n + n) + k)) (Unitization ℂ I) :=
      diagSum (diagSum (diagSum (1 : Mat n (Unitization ℂ I)) 0) (1 : Mat k _)) 0
    have hzSc_comm : zScI.1 * eSrc * star zScI.1 = eSrc := by
      have h1 := congrArg (mapMat _ (unitizationScalarHom I)) hz
      rw [map_mul, map_mul, map_star] at h1
      have hps : mapMat _ (unitizationScalarHom I)
          (diagSum (diagSum p₀ (1 : Mat k (Unitization ℂ I))) (0 : Mat ((n + n) + k) _)) = eSrc := by
        simp [eSrc, diagSum_mapMat, hsc₀]
      have hes : mapMat _ (unitizationScalarHom I) eSrc = eSrc := by simp [eSrc, diagSum_mapMat]
      have hzs : mapMat _ (unitizationScalarHom I) z.1 = zScI.1 :=
        Matrix.ext fun i j => by
          simp [zScI, zSc, mapMat_apply, unitizationScalarHom_apply, Algebra.algebraMap_eq_smul_one,
            ← Unitization.inl_one, ← Unitization.inl_smul]
      rw [hps, hes, hzs] at h1; exact h1
    let Ppad : Mat (((n + n) + k) + ((n + n) + k)) (Unitization ℂ I) :=
      diagSum (diagSum p₀ (1 : Mat k (Unitization ℂ I))) (0 : Mat ((n + n) + k) (Unitization ℂ I))
    have hz₁_conj : z₁.1 * Ppad * star z₁.1 = eSrc := by
      change star zScI.1 * z.1 * Ppad * star (star zScI.1 * z.1) = eSrc
      rw [star_mul, star_star]
      calc star zScI.1 * z.1 * Ppad * (star z.1 * zScI.1)
          = star zScI.1 * (z.1 * Ppad * star z.1) * zScI.1 := by simp only [mul_assoc]
        _ = star zScI.1 * eSrc * zScI.1 := by rw [hz]
        _ = star zScI.1 * (zScI.1 * eSrc * star zScI.1) * zScI.1 := by rw [hzSc_comm]
        _ = (star zScI.1 * zScI.1) * eSrc * (star zScI.1 * zScI.1) := by simp only [mul_assoc]
        _ = eSrc := by rw [(Unitary.mem_iff.mp zScI.2).1, one_mul, mul_one]
    let Z : unitary (Mat (N + N) (Unitization ℂ A)) :=
      reindexUnitary σ (unitaryMapMat (Unitization.starMap φ) (unitaryDiagSum z₁ 1))
    let Wsrc : unitary (Mat ((((n + n) + k) + ((n + n) + k)) + (n + n)) (Unitization ℂ A)) :=
      unitaryDiagSum (unitaryDiagSum (unitaryDiagSum w 1) 1) 1
    let W : unitary (Mat (N + N) (Unitization ℂ A)) := reindexUnitary σ Wsrc
    let W' : unitary (Mat (N + N) (Unitization ℂ A)) := Z * W
    have hW'_comm : W'.1 * diagSum (1 : Mat N (Unitization ℂ A)) 0 * star W'.1 =
        diagSum (1 : Mat N (Unitization ℂ A)) 0 := by
      let Zsrc : Mat ((((n + n) + k) + ((n + n) + k)) + (n + n)) (Unitization ℂ A) :=
        mapMat _ (Unitization.starMap φ) (diagSum z₁.1 (1 : Mat (n + n) (Unitization ℂ I)))
      have hW'_eq : W'.1 = reindexStarAlgEquiv σ Zsrc * reindexStarAlgEquiv σ Wsrc.1 := rfl
      rw [hW'_eq, star_mul]
      calc reindexStarAlgEquiv σ Zsrc * reindexStarAlgEquiv σ Wsrc.1 *
            diagSum (1 : Mat N (Unitization ℂ A)) 0 *
            (star (reindexStarAlgEquiv σ Wsrc.1) * star (reindexStarAlgEquiv σ Zsrc))
          = reindexStarAlgEquiv σ Zsrc * (reindexStarAlgEquiv σ Wsrc.1 *
              diagSum (1 : Mat N (Unitization ℂ A)) 0 *
              star (reindexStarAlgEquiv σ Wsrc.1)) * star (reindexStarAlgEquiv σ Zsrc) := by
            simp only [mul_assoc]
        _ = diagSum 1 0 := by
          rw [← reindex_padShuffle_one_zero (R := Unitization ℂ A) (n := n) (k := k),
            ← map_star, ← map_mul, ← map_mul, ← map_star, ← map_mul, ← map_mul]
          congr 1
          have hmid : Wsrc.1 *
              diagSum (diagSum (diagSum (diagSum (1 : Mat n (Unitization ℂ A)) 0) (1 : Mat k _))
                (0 : Mat ((n + n) + k) _)) (1 : Mat (n + n) _) * star Wsrc.1 =
              mapMat _ (Unitization.starMap φ) (diagSum (diagSum (diagSum p₀ (1 : Mat k _)) 0) 1) := by
            change diagSum (diagSum (diagSum w.1 1) 1) 1 * _ *
              star (diagSum (diagSum (diagSum w.1 1) 1) 1) = _
            rw [diagSum_star, diagSum_star, diagSum_star,
              ← diagSum_mul, ← diagSum_mul, ← diagSum_mul, ← diagSum_mul, ← diagSum_mul, ← diagSum_mul]
            simp [diagSum_mapMat, hp₀_eq]
          rw [hmid]
          change mapMat _ (Unitization.starMap φ) (diagSum z₁.1 1) *
            mapMat _ (Unitization.starMap φ) (diagSum (diagSum (diagSum p₀ 1) 0) 1) *
            star (mapMat _ (Unitization.starMap φ) (diagSum z₁.1 1)) = _
          rw [← map_star, ← map_mul, ← map_mul]
          have h1 : diagSum z₁.1 (1 : Mat (n + n) (Unitization ℂ I)) *
              diagSum (diagSum (diagSum p₀ 1) 0) 1 *
              star (diagSum z₁.1 (1 : Mat (n + n) (Unitization ℂ I))) = diagSum eSrc 1 := by
            rw [diagSum_star, ← diagSum_mul, ← diagSum_mul, hz₁_conj]; simp
          rw [h1]; simp [eSrc, diagSum_mapMat]
    obtain ⟨v₁, v₂, hv⟩ := (unitary_comm_diagSum_one_zero_iff W').mp hW'_comm
    have hz₁_sc : mapMat _ (unitizationProjHom I) z₁.1 = 1 := by
      change mapMat _ _ (star zScI.1 * z.1) = 1
      rw [map_mul, map_star, show mapMat _ (unitizationProjHom I) zScI.1 = zSc.1 from
        Matrix.ext fun i j => by simp [zScI, mapMat_apply, StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one, ← Unitization.inl_one, ← Unitization.inl_smul, unitizationProjHom_apply]]
      exact (Unitary.mem_iff.mp zSc.2).1
    have hψZ : mapMat (N + N) (Unitization.starMap ψ) Z.1 = 1 := by
      change mapMat _ _ (reindexStarAlgEquiv σ (mapMat _ _ (diagSum z₁.1 1))) = 1
      rw [mapMat_reindex, mapMat_starMap_comp_of_exact hex, diagSum_mapMat, hz₁_sc, map_one,
        diagSum_one, map_one, map_one]
    have hψW' : mapMat (N + N) (Unitization.starMap ψ) W'.1 =
        diagSum (diagSum u.1 (1 : Mat (k + (n + n)) _))
          (diagSum (star u.1) (1 : Mat (k + (n + n)) _)) := by
      change mapMat _ _ (Z.1 * W.1) = _
      rw [map_mul, hψZ, one_mul]
      change mapMat _ _ (reindexStarAlgEquiv σ Wsrc.1) = _
      rw [mapMat_reindex]
      have hWs : mapMat _ (Unitization.starMap ψ) Wsrc.1 =
          diagSum (diagSum (diagSum (diagSum u.1 (star u.1)) (1 : Mat k _))
            (1 : Mat ((n + n) + k) _)) (1 : Mat (n + n) _) := by
        change mapMat _ _ (diagSum (diagSum (diagSum w.1 1) 1) 1) = _
        simp [diagSum_mapMat, show mapMat _ _ w.1 = diagSum u.1 (star u.1) from congrArg Subtype.val hw]
      rw [hWs]; exact reindex_padShuffle_unitary u.1
    have hψv₁ : unitaryMapMat (Unitization.starMap ψ) v₁ =
        unitaryDiagSum u (1 : unitary (Mat (k + (n + n)) _)) := by
      apply Subtype.ext; refine Matrix.ext fun i j => ?_
      have hEq : mapMat (N + N) (Unitization.starMap ψ) (diagSum v₁.1 v₂.1) =
          diagSum (diagSum u.1 (1 : Mat (k + (n + n)) _))
            (diagSum (star u.1) (1 : Mat (k + (n + n)) _)) := by
        rw [← show W'.1 = diagSum v₁.1 v₂.1 from congrArg Subtype.val hv]; exact hψW'
      rw [diagSum_mapMat] at hEq
      have h := congrFun (congrFun hEq (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
      rw [diagSum_inl_inl, diagSum_inl_inl] at h; exact h
    refine ⟨K1Unital.classOf v₁, ?_⟩
    change K1Unital.classOf (unitaryMapMat (Unitization.starMap ψ) v₁) = K1Unital.classOf u
    rw [hψv₁, K1Unital.classOf_diagSum_one_right]
  · rintro ⟨y, rfl⟩
    refine Quotient.inductionOn y fun ⟨n, v⟩ => ?_
    change indexMap hφ hψ hex (K1Unital.classOf (unitaryMapMat (Unitization.starMap ψ) v)) = 0
    let w := unitaryDiagSum v (star v)
    have hw : unitaryMapMat (Unitization.starMap ψ) w =
        unitaryDiagSum (unitaryMapMat (Unitization.starMap ψ) v)
          (star (unitaryMapMat (Unitization.starMap ψ) v)) :=
      Subtype.ext (by change mapMat _ _ (diagSum v.1 (star v.1)) = _; rw [diagSum_mapMat, map_star]; rfl)
    let p₀ : Mat (n + n) (Unitization ℂ I) := diagSum 1 0
    have hp₀ : IsStarProjection p₀ :=
      isStarProjection_diagSum (IsStarProjection.one _) (IsStarProjection.zero _)
    have heq : mapMat (n + n) (Unitization.starMap φ) p₀ =
        w.1 * diagSum (1 : Mat n (Unitization ℂ A)) 0 * star w.1 := by
      change mapMat _ _ (diagSum 1 0) = diagSum v.1 (star v.1) * diagSum 1 0 * star (diagSum v.1 (star v.1))
      rw [mapMat_diagSum_one_zero, diagSum_star, ← diagSum_mul, ← diagSum_mul]
      simp [(Unitary.mem_iff.mp v.2).2]
    rw [indexMap_eq_of_lift hφ hψ hex _ w hw p₀ hp₀ heq]
    apply Subtype.ext
    change K0Unital.classOf p₀ hp₀ - K0Unital.classOf (mapMat _ (unitizationScalarHom I) p₀) _ = 0
    have hsc : mapMat (n + n) (unitizationScalarHom I) p₀ = p₀ := mapMat_diagSum_one_zero _
    simp only [hsc, sub_self]

/-- **Exactness at `K₀(I)`** in the six-term left exact sequence (Rørdam Section 9.3). -/
theorem exact_indexMap_map {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ)
    (hex : Function.Exact φ ψ) :
    Function.Exact (indexMap hφ hψ hex) (K0.map φ) := by
  intro x
  constructor
  · intro hx
    obtain ⟨n, p₀, hp₀, hx_eq⟩ := K0.exists_eq_classOfSubScalar x
    rw [hx_eq] at hx ⊢
    -- Step 1: conjugate scalar part to stdProjℂ n r
    let sℂ : Mat n ℂ := mapMat n (unitizationProjHom I) p₀
    have hsℂ : IsStarProjection sℂ := IsStarProjection.map hp₀ _
    obtain ⟨r, uℂ, hr, huℂ⟩ := exists_unitary_conj_eq_stdProjℂ hsℂ
    let uI := unitaryMapMat (StarAlgHom.ofId ℂ (Unitization ℂ I)) uℂ
    let p₁ : Mat n (Unitization ℂ I) := uI.1 * p₀ * star uI.1
    have hp₁ : IsStarProjection p₁ := isStarProjection_conj_unitary hp₀ uI
    have hx₁ : K0.classOfSubScalar p₀ hp₀ = K0.classOfSubScalar p₁ hp₁ :=
      (classOfSubScalar_complex_unitary_conj uℂ p₀ hp₀).symm
    rw [hx₁] at hx ⊢
    have hp₁_sc : mapMat n (unitizationProjHom I) p₁ = stdProjℂ n r := by
      change mapMat n (unitizationProjHom I) (uI.1 * p₀ * star uI.1) = _
      rw [map_mul, map_mul, map_star,
        show mapMat n (unitizationProjHom I) uI.1 = uℂ.1 from Matrix.ext fun i j => by
          simp [uI, mapMat_apply, StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one,
            ← Unitization.inl_one, ← Unitization.inl_smul, unitizationProjHom_apply]]
      exact huℂ
    -- Step 2: pad by scalar diagSum 1_{n-r} 0_r and conjugate so scalar part is diagSum 1_n 0_n
    let sPadℂ : Mat n ℂ := castMat (Nat.sub_add_cancel hr) (diagSum (1 : Mat (n - r) ℂ) (0 : Mat r ℂ))
    have hsPadℂ : IsStarProjection sPadℂ :=
      isStarProjection_castMat (Nat.sub_add_cancel hr)
        (isStarProjection_diagSum (IsStarProjection.one _) (IsStarProjection.zero _))
    let p₂Raw : Mat (n + n) (Unitization ℂ I) :=
      diagSum p₁ (mapMat n (StarAlgHom.ofId ℂ (Unitization ℂ I)) sPadℂ)
    have hp₂Raw : IsStarProjection p₂Raw := isStarProjection_diagSum hp₁ (IsStarProjection.map hsPadℂ _)
    have hp₂_sc_raw : mapMat (n + n) (unitizationProjHom I) p₂Raw = diagSum (stdProjℂ n r) sPadℂ := by
      rw [diagSum_mapMat, hp₁_sc]
      exact congrArg (diagSum (stdProjℂ n r)) (Matrix.ext fun i j => by
        simp [mapMat_apply, StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one,
          ← Unitization.inl_one, ← Unitization.inl_smul, unitizationProjHom_apply])
    obtain ⟨r', vℂ, hr'_le, hvℂ⟩ := exists_unitary_conj_eq_stdProjℂ
      (IsStarProjection.map hp₂Raw (mapMat (n + n) (unitizationProjHom I)))
    have hr' : r' = n := by
      have htr1 := congrArg Matrix.trace hvℂ
      rw [show vℂ.1 * mapMat (n + n) (unitizationProjHom I) p₂Raw * star vℂ.1 =
          vℂ.1 * (mapMat (n + n) (unitizationProjHom I) p₂Raw * star vℂ.1) by rw [mul_assoc],
        Matrix.trace_mul_comm, mul_assoc, (Unitary.mem_iff.mp vℂ.2).1, mul_one, hp₂_sc_raw,
        trace_diagSum] at htr1
      have htL : (stdProjℂ n r).trace = (r : ℂ) := by
        rw [stdProjℂ, Matrix.trace_diagonal]
        simp [Finset.sum_boole, Fin.card_filter_val_lt, Nat.min_eq_right hr]
      have htM : sPadℂ.trace = ((n - r : ℕ) : ℂ) := by
        have htr : sPadℂ.trace = (diagSum (1 : Mat (n - r) ℂ) (0 : Mat r ℂ)).trace := by
          simp only [sPadℂ, castMat_apply, Matrix.trace, Matrix.diag]
          exact (finCongr (Nat.sub_add_cancel hr).symm).sum_comp
            (fun i => diagSum (1 : Mat (n - r) ℂ) 0 i i)
        rw [htr, trace_diagSum]; simp
      have htR : (stdProjℂ (n + n) r').trace = ((min (n + n) r' : ℕ) : ℂ) := by
        rw [stdProjℂ, Matrix.trace_diagonal]
        simp [Finset.sum_boole, Fin.card_filter_val_lt]
      rw [htL, htM, htR] at htr1
      have hmin : min (n + n) r' = n := by
        have hc : ((min (n + n) r' : ℕ) : ℂ) = (n : ℂ) := by
          calc ((min (n + n) r' : ℕ) : ℂ) = (r : ℂ) + ((n - r : ℕ) : ℂ) := htr1.symm
            _ = (n : ℂ) := by exact_mod_cast Nat.add_sub_of_le hr
        exact_mod_cast hc
      omega
    let vI := unitaryMapMat (StarAlgHom.ofId ℂ (Unitization ℂ I)) vℂ
    let p₂ : Mat (n + n) (Unitization ℂ I) := vI.1 * p₂Raw * star vI.1
    have hp₂ : IsStarProjection p₂ := isStarProjection_conj_unitary hp₂Raw vI
    have hx₂ : K0.classOfSubScalar p₁ hp₁ = K0.classOfSubScalar p₂ hp₂ :=
      (classOfSubScalar_diagSum_scalar p₁ hp₁ sPadℂ hsPadℂ).symm.trans
        (classOfSubScalar_complex_unitary_conj vℂ p₂Raw hp₂Raw).symm
    have hp₂_sc : mapMat (n + n) (unitizationScalarHom I) p₂ = diagSum 1 0 := by
      have hp₂_p : mapMat (n + n) (unitizationProjHom I) p₂ = diagSum (1 : Mat n ℂ) 0 := by
        change mapMat _ (unitizationProjHom I) (vI.1 * p₂Raw * star vI.1) = _
        rw [map_mul, map_mul, map_star,
          show mapMat _ (unitizationProjHom I) vI.1 = vℂ.1 from Matrix.ext fun i j => by
            simp [vI, mapMat_apply, StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one,
              ← Unitization.inl_one, ← Unitization.inl_smul, unitizationProjHom_apply],
          hvℂ, hr']
        refine Matrix.ext fun i j => ?_
        obtain ⟨si, rfl⟩ := (finSumFinEquiv (m := n) (n := n)).surjective i
        obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := n) (n := n)).surjective j
        cases si with
        | inl i' =>
          cases sj with
          | inl j' =>
            rw [diagSum_inl_inl]
            simp only [stdProjℂ, Matrix.diagonal_apply, Matrix.one_apply]
            by_cases hij' : i' = j'
            · subst hij'; simp [finSumFinEquiv_apply_left, i'.isLt]
            · have hne : finSumFinEquiv (m := n) (n := n) (Sum.inl i') ≠
                  finSumFinEquiv (Sum.inl j') := fun h => hij' (Sum.inl.inj (finSumFinEquiv.injective h))
              simp [hij']
          | inr j' =>
            rw [diagSum_inl_inr]
            have hne : finSumFinEquiv (m := n) (n := n) (Sum.inl i') ≠
                finSumFinEquiv (Sum.inr j') := fun h => by
              have := congrArg Fin.val h
              simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                Fin.val_castAdd, Fin.val_natAdd] at this
              omega
            simp only [stdProjℂ, Matrix.diagonal_apply, hne, ↓reduceIte]
        | inr i' =>
          cases sj with
          | inl j' =>
            rw [diagSum_inr_inl]
            have hne : finSumFinEquiv (m := n) (n := n) (Sum.inr i') ≠
                finSumFinEquiv (Sum.inl j') := fun h => by
              have := congrArg Fin.val h
              simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                Fin.val_castAdd, Fin.val_natAdd] at this
              omega
            simp only [stdProjℂ, Matrix.diagonal_apply, hne, ↓reduceIte]
          | inr j' =>
            rw [diagSum_inr_inr]
            simp only [stdProjℂ, Matrix.diagonal_apply, Matrix.zero_apply]
            split_ifs with h1 h2
            · exfalso; simp [finSumFinEquiv_apply_right] at h2
            · rfl
            · rfl
      have h1 : mapMat (n + n) (unitizationScalarHom I) p₂ =
          mapMat (n + n) (StarAlgHom.ofId ℂ (Unitization ℂ I)) (diagSum 1 0) :=
        Matrix.ext fun i j => by
          have hij := congrFun (congrFun hp₂_p i) j
          rw [mapMat_apply, mapMat_apply, unitizationScalarHom_apply]
          have hij' : unitizationProjHom I (p₂ i j) = diagSum (1 : Mat n ℂ) 0 i j := by
            simpa [mapMat_apply] using hij
          change Unitization.inl (unitizationProjHom I (p₂ i j)) = _
          rw [hij']
          simp [StarAlgHom.ofId_apply, Algebra.algebraMap_eq_smul_one, ← Unitization.inl_one,
            ← Unitization.inl_smul]
      rw [h1, diagSum_ofId_one_zero]
    rw [hx₂] at hx ⊢
    -- Step 3: K0.map φ [p₂] = 0 gives w ∈ U_{N+N}(Ã) with w (1_N ⊕ 0_N) w* = φ̃(P₀)
    have hφ_cls : K0Unital.classOf (mapMat (n + n) (Unitization.starMap φ) p₂)
        (IsStarProjection.map hp₂ _) =
        K0Unital.classOf (diagSum (1 : Mat n (Unitization ℂ A)) (0 : Mat n (Unitization ℂ A)))
          (isStarProjection_diagSum (IsStarProjection.one (Mat n (Unitization ℂ A)))
            (IsStarProjection.zero (Mat n (Unitization ℂ A)))) := by
      have h := congrArg Subtype.val hx
      rw [K0.map_classOfSubScalar] at h
      change K0Unital.classOf (mapMat _ _ p₂) _ -
        K0Unital.classOf (mapMat _ (unitizationScalarHom A) (mapMat _ _ p₂)) _ = 0 at h
      rw [sub_eq_zero.mp h]
      have hsA : mapMat (n + n) (unitizationScalarHom A) (mapMat (n + n) (Unitization.starMap φ) p₂) =
          diagSum (1 : Mat n (Unitization ℂ A)) 0 := by
        rw [← StarAlgHom.comp_apply, ← mapMat_comp, unitizationScalarHom_comp_starMap,
          mapMat_comp, StarAlgHom.comp_apply, hp₂_sc, mapMat_diagSum_one_zero]
      congr 1
    obtain ⟨k, wRaw, hwRaw⟩ := exists_unitary_conj_pad_diagSum
      (IsStarProjection.map hp₂ (mapMat (n + n) (Unitization.starMap φ))) hφ_cls
    let N := n + (k + (n + n))
    let σ := padShuffleEquiv n k
    let Wsrc : unitary (Mat ((((n + n) + k) + ((n + n) + k)) + (n + n)) (Unitization ℂ A)) :=
      unitaryDiagSum wRaw 1
    let w : unitary (Mat (N + N) (Unitization ℂ A)) := reindexUnitary σ (star Wsrc)
    let P₀ : Mat (N + N) (Unitization ℂ I) :=
      reindexStarAlgEquiv σ (diagSum (diagSum (diagSum p₂ (1 : Mat k _)) (0 : Mat ((n + n) + k) _))
        (1 : Mat (n + n) _))
    have hP₀ : IsStarProjection P₀ :=
      isStarProjection_reindex σ (isStarProjection_diagSum
        (isStarProjection_diagSum (isStarProjection_diagSum hp₂ (IsStarProjection.one _))
          (IsStarProjection.zero _)) (IsStarProjection.one _))
    have hw_conj : w.1 * diagSum (1 : Mat N (Unitization ℂ A)) 0 * star w.1 =
        mapMat (N + N) (Unitization.starMap φ) P₀ := by
      rw [show mapMat (N + N) (Unitization.starMap φ) P₀ =
          reindexStarAlgEquiv σ (diagSum (diagSum (diagSum (mapMat (n + n) (Unitization.starMap φ) p₂) 1) 0) 1) by
        change mapMat _ _ (reindexStarAlgEquiv σ _) = _
        rw [mapMat_reindex]; simp [diagSum_mapMat]]
      rw [← reindex_padShuffle_one_zero (R := Unitization ℂ A) (n := n) (k := k)]
      change reindexStarAlgEquiv σ (star Wsrc.1) * reindexStarAlgEquiv σ _ *
        star (reindexStarAlgEquiv σ (star Wsrc.1)) = _
      rw [← map_star, star_star, ← map_mul, ← map_mul]; congr 1
      have h1 : star wRaw.1 *
          diagSum (diagSum (diagSum (1 : Mat n (Unitization ℂ A)) 0) (1 : Mat k _))
            (0 : Mat ((n + n) + k) _) * wRaw.1 =
          diagSum (diagSum (mapMat _ (Unitization.starMap φ) p₂) (1 : Mat k _))
            (0 : Mat ((n + n) + k) _) := by
        calc star wRaw.1 *
              diagSum (diagSum (diagSum (1 : Mat n (Unitization ℂ A)) 0) (1 : Mat k _))
                (0 : Mat ((n + n) + k) _) * wRaw.1
            = star wRaw.1 * (wRaw.1 *
              diagSum (diagSum (mapMat (n + n) (Unitization.starMap φ) p₂) (1 : Mat k _))
                (0 : Mat ((n + n) + k) _) * star wRaw.1) * wRaw.1 := by rw [hwRaw]
          _ = (star wRaw.1 * wRaw.1) *
              diagSum (diagSum (mapMat (n + n) (Unitization.starMap φ) p₂) (1 : Mat k _))
                (0 : Mat ((n + n) + k) _) * (star wRaw.1 * wRaw.1) := by simp only [mul_assoc]
          _ = _ := by rw [(Unitary.mem_iff.mp wRaw.2).1, one_mul, mul_one]
      change star (diagSum wRaw.1 1) * _ * diagSum wRaw.1 1 = _
      rw [diagSum_star, ← diagSum_mul, ← diagSum_mul, h1]; simp
    have hP₀_sc : mapMat (N + N) (unitizationScalarHom I) P₀ = diagSum 1 0 := by
      change mapMat _ _ (reindexStarAlgEquiv σ _) = _
      rw [mapMat_reindex]
      simp only [diagSum_mapMat, hp₂_sc, map_one]
      exact reindex_padShuffle_one_zero
    have hP₀_cls : K0.classOfSubScalar P₀ hP₀ = K0.classOfSubScalar p₂ hp₂ := by
      have hP₀_raw : IsStarProjection (diagSum (diagSum (diagSum p₂ (1 : Mat k _))
          (0 : Mat ((n + n) + k) _)) (1 : Mat (n + n) _)) :=
        isStarProjection_diagSum (isStarProjection_diagSum
          (isStarProjection_diagSum hp₂ (IsStarProjection.one _)) (IsStarProjection.zero _))
          (IsStarProjection.one _)
      rw [show K0.classOfSubScalar P₀ hP₀ = K0.classOfSubScalar _ hP₀_raw from
        classOfSubScalar_reindex σ _ hP₀_raw]
      have h1 : ∀ {m d : ℕ} (q : Mat m (Unitization ℂ I)) (hq : IsStarProjection q),
          K0.classOfSubScalar (diagSum q (1 : Mat d _)) (isStarProjection_diagSum hq (IsStarProjection.one _)) =
            K0.classOfSubScalar q hq := fun {m d} q hq => by
        simpa [map_one] using classOfSubScalar_diagSum_scalar q hq (1 : Mat d ℂ) (IsStarProjection.one _)
      have h0 : ∀ {m d : ℕ} (q : Mat m (Unitization ℂ I)) (hq : IsStarProjection q),
          K0.classOfSubScalar (diagSum q (0 : Mat d _)) (isStarProjection_diagSum hq (IsStarProjection.zero _)) =
            K0.classOfSubScalar q hq := fun {m d} q hq => by
        simpa [_root_.map_zero] using classOfSubScalar_diagSum_scalar q hq (0 : Mat d ℂ) (IsStarProjection.zero _)
      rw [h1 _ (isStarProjection_diagSum (isStarProjection_diagSum hp₂ (IsStarProjection.one _)) (IsStarProjection.zero _)),
        h0 _ (isStarProjection_diagSum hp₂ (IsStarProjection.one _)), h1 _ hp₂]
    -- Step 4: ψ̃(w) commutes with 1_N ⊕ 0_N, so ψ̃(w) = u₁ ⊕ u₂
    have hψw_comm : (unitaryMapMat (Unitization.starMap ψ) w).1 *
        diagSum (1 : Mat N (Unitization ℂ B)) 0 *
        star (unitaryMapMat (Unitization.starMap ψ) w).1 = diagSum 1 0 := by
      change mapMat _ _ w.1 * diagSum 1 0 * star (mapMat _ _ w.1) = _
      rw [← mapMat_diagSum_one_zero (Unitization.starMap ψ), ← map_star, ← map_mul, ← map_mul,
        hw_conj, mapMat_starMap_comp_of_exact hex,
        ofId_proj_eq_scalar P₀ (diagSum 1 0) (by rw [hP₀_sc, diagSum_ofId_one_zero]),
        diagSum_ofId_one_zero, mapMat_diagSum_one_zero]
    obtain ⟨u₁, u₂, hu⟩ := (unitary_comm_diagSum_one_zero_iff
      (unitaryMapMat (Unitization.starMap ψ) w)).mp hψw_comm
    -- Step 5: 4-slot trick V = (w ⊕ 1_{2N}) * (1_N ⊕ (τ w* τ*) ⊕ 1_N)
    let wτ : unitary (Mat (N + N) (Unitization ℂ A)) := reindexUnitary (swapTwoEquiv N) (star w)
    let ρ := fourSlotEquiv N
    let V1 : unitary (Mat ((N + N) + (N + N)) (Unitization ℂ A)) := unitaryDiagSum w 1
    let β4 := beta4Equiv N
    let V2' : unitary (Mat ((N + N) + (N + N)) (Unitization ℂ A)) :=
      reindexUnitary β4 (unitaryDiagSum (unitaryDiagSum (1 : unitary (Mat N _)) wτ) (1 : unitary (Mat N _)))
    let V : unitary (Mat ((N + N) + (N + N)) (Unitization ℂ A)) := V1 * V2'
    let V' : unitary (Mat ((N + N) + (N + N)) (Unitization ℂ A)) := reindexUnitary ρ V
    let u' : unitary (Mat (N + N) (Unitization ℂ B)) := unitaryDiagSum u₁ 1
    have hψw_val : mapMat (N + N) (Unitization.starMap ψ) w.1 = diagSum u₁.1 u₂.1 :=
      congrArg Subtype.val hu
    have hψV2' : mapMat _ (Unitization.starMap ψ) V2'.1 =
        diagSum (diagSum (1 : Mat N (Unitization ℂ B)) (star u₂.1))
          (diagSum (star u₁.1) (1 : Mat N (Unitization ℂ B))) := by
      change mapMat _ _ (reindexStarAlgEquiv β4 (diagSum (diagSum 1 wτ.1) 1)) = _
      rw [mapMat_reindex, diagSum_mapMat, diagSum_mapMat, map_one]
      have hψwτ : mapMat _ (Unitization.starMap ψ) wτ.1 = diagSum (star u₂.1) (star u₁.1) := by
        change mapMat _ _ (reindexStarAlgEquiv (swapTwoEquiv N) (star w.1)) = _
        rw [mapMat_reindex, map_star, hψw_val, diagSum_star, reindex_swapTwo_diagSum]
      rw [hψwτ]; exact reindex_beta4_diagSum 1 (star u₂.1) (star u₁.1) 1
    have hψV' : unitaryMapMat (Unitization.starMap ψ) V' = unitaryDiagSum u' (star u') := by
      apply Subtype.ext
      change mapMat _ _ (reindexStarAlgEquiv ρ (diagSum w.1 1 * V2'.1)) =
        diagSum (diagSum u₁.1 1) (star (diagSum u₁.1 1))
      rw [mapMat_reindex, map_mul, diagSum_mapMat, map_one, hψw_val, hψV2',
        show (1 : Mat (N + N) (Unitization ℂ B)) = diagSum 1 1 from diagSum_one.symm,
        ← diagSum_mul, ← diagSum_mul, ← diagSum_mul, diagSum_star, star_one]
      simp only [mul_one, one_mul, (Unitary.mem_iff.mp u₂.2).2]
      exact reindex_fourSlot_diagSum u₁.1 1 (star u₁.1) 1
    let e4 : Mat ((N + N) + (N + N)) (Unitization ℂ A) :=
      diagSum (diagSum (1 : Mat N _) 0) (diagSum (0 : Mat N _) 1)
    have hV2'_comm : V2'.1 * e4 * star V2'.1 = e4 := by
      have he : e4 = reindexStarAlgEquiv β4
          (diagSum (diagSum (1 : Mat N (Unitization ℂ A)) (diagSum 0 0)) 1) :=
        (reindex_beta4_diagSum (1 : Mat N (Unitization ℂ A)) 0 0 1).symm
      rw [he]
      change reindexStarAlgEquiv β4 _ * reindexStarAlgEquiv β4 _ * star (reindexStarAlgEquiv β4 _) = _
      rw [← map_star, ← map_mul, ← map_mul]; congr 1
      change diagSum (diagSum 1 wτ.1) 1 * diagSum (diagSum 1 (diagSum 0 0)) 1 *
        star (diagSum (diagSum 1 wτ.1) 1) = _
      rw [diagSum_zero_zero, diagSum_star, diagSum_star, ← diagSum_mul, ← diagSum_mul,
        ← diagSum_mul, ← diagSum_mul]; simp
    let P₀' : Mat ((N + N) + (N + N)) (Unitization ℂ I) :=
      reindexStarAlgEquiv ρ (diagSum P₀ (diagSum (0 : Mat N _) 1))
    have hP₀' : IsStarProjection P₀' :=
      isStarProjection_reindex ρ (isStarProjection_diagSum hP₀
        (isStarProjection_diagSum (IsStarProjection.zero _) (IsStarProjection.one _)))
    have hP₀'_eq : mapMat _ (Unitization.starMap φ) P₀' =
        V'.1 * diagSum (1 : Mat (N + N) (Unitization ℂ A)) 0 * star V'.1 := by
      have hρe4 : diagSum (1 : Mat (N + N) (Unitization ℂ A)) 0 = reindexStarAlgEquiv ρ e4 := by
        simpa only [diagSum_one, diagSum_zero_zero] using
          (reindex_fourSlot_diagSum (1 : Mat N (Unitization ℂ A)) 0 0 1).symm
      rw [hρe4]
      change mapMat _ _ (reindexStarAlgEquiv ρ _) =
        reindexStarAlgEquiv ρ V.1 * reindexStarAlgEquiv ρ e4 * star (reindexStarAlgEquiv ρ V.1)
      rw [mapMat_reindex, diagSum_mapMat, ← map_star, ← map_mul, ← map_mul]; congr 1
      rw [diagSum_mapMat, _root_.map_zero, map_one]
      change diagSum (mapMat _ _ P₀) (diagSum 0 1) = (V1.1 * V2'.1) * e4 * star (V1.1 * V2'.1)
      rw [star_mul, show (V1.1 * V2'.1) * e4 * (star V2'.1 * star V1.1) =
          V1.1 * (V2'.1 * e4 * star V2'.1) * star V1.1 by simp only [mul_assoc], hV2'_comm]
      change _ = diagSum w.1 1 * diagSum (diagSum 1 0) (diagSum 0 1) * star (diagSum w.1 1)
      rw [diagSum_star, ← diagSum_mul, ← diagSum_mul, hw_conj]; simp
    refine ⟨K1Unital.classOf u', ?_⟩
    rw [indexMap_eq_of_lift hφ hψ hex u' V' hψV' P₀' hP₀' hP₀'_eq]
    have hP₀'_raw : IsStarProjection (diagSum P₀ (diagSum (0 : Mat N (Unitization ℂ I))
        (1 : Mat N (Unitization ℂ I)))) :=
      isStarProjection_diagSum hP₀
        (isStarProjection_diagSum (IsStarProjection.zero (Mat N (Unitization ℂ I)))
          (IsStarProjection.one (Mat N (Unitization ℂ I))))
    rw [show K0.classOfSubScalar P₀' hP₀' = K0.classOfSubScalar _ hP₀'_raw from
      classOfSubScalar_reindex ρ _ hP₀'_raw]
    have hscal : K0.classOfSubScalar (diagSum P₀ (diagSum (0 : Mat N (Unitization ℂ I))
        (1 : Mat N (Unitization ℂ I)))) hP₀'_raw = K0.classOfSubScalar P₀ hP₀ := by
      have : mapMat (N + N) (StarAlgHom.ofId ℂ (Unitization ℂ I)) (diagSum (0 : Mat N ℂ) (1 : Mat N ℂ)) =
          diagSum (0 : Mat N (Unitization ℂ I)) (1 : Mat N (Unitization ℂ I)) := by
        simp [diagSum_mapMat]
      convert classOfSubScalar_diagSum_scalar P₀ hP₀ (diagSum (0 : Mat N ℂ) (1 : Mat N ℂ))
        (isStarProjection_diagSum (IsStarProjection.zero (Mat N ℂ))
          (IsStarProjection.one (Mat N ℂ))) using 2
      rw [this]
    rw [hscal, hP₀_cls]
  · rintro ⟨y, rfl⟩
    refine Quotient.inductionOn y fun ⟨n, u⟩ => ?_
    obtain ⟨w, -, hw⟩ := exists_lift_diagSum_star hψ u
    obtain ⟨p₀, hp₀, hp₀_eq, hsc₀⟩ := exists_indexProj hφ hex u w hw
    have heq : indexMap hφ hψ hex (K1Unital.classOf u) = K0.classOfSubScalar p₀ hp₀ :=
      indexMap_eq_of_lift hφ hψ hex u w hw p₀ hp₀ hp₀_eq
    change K0.map φ (indexMap hφ hψ hex (K1Unital.classOf u)) = 0
    rw [heq, K0.map_classOfSubScalar]
    apply Subtype.ext
    change K0Unital.classOf (mapMat (n + n) (Unitization.starMap φ) p₀) _ -
      K0Unital.classOf (mapMat (n + n) (unitizationScalarHom A)
        (mapMat (n + n) (Unitization.starMap φ) p₀)) _ = 0
    have hcls : K0Unital.classOf (mapMat (n + n) (Unitization.starMap φ) p₀)
        (IsStarProjection.map hp₀ _) =
        K0Unital.classOf (diagSum (1 : Mat n (Unitization ℂ A)) (0 : Mat n (Unitization ℂ A)))
          (isStarProjection_diagSum (IsStarProjection.one (Mat n (Unitization ℂ A)))
            (IsStarProjection.zero (Mat n (Unitization ℂ A)))) := by
      have := classOf_unitary_conj w
        (diagSum (1 : Mat n (Unitization ℂ A)) (0 : Mat n (Unitization ℂ A)))
        (isStarProjection_diagSum (IsStarProjection.one (Mat n (Unitization ℂ A)))
          (IsStarProjection.zero (Mat n (Unitization ℂ A))))
      convert this using 2
    have hsc_cls : mapMat (n + n) (unitizationScalarHom A)
        (mapMat (n + n) (Unitization.starMap φ) p₀) =
        diagSum (1 : Mat n (Unitization ℂ A)) 0 := by
      rw [← StarAlgHom.comp_apply, ← mapMat_comp, unitizationScalarHom_comp_starMap,
        mapMat_comp, StarAlgHom.comp_apply, hsc₀, mapMat_diagSum_one_zero]
    rw [hcls, sub_eq_zero]; congr 1; exact hsc_cls.symm

end K1

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
