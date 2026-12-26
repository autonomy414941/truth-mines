module

public import TruthMines.Results.SharpBias.Eliminate
public import TruthMines.Results.SharpBias.Powers
public import TruthMines.Results.SharpBias.Statement

/-! Eliminating the first variables in any commutative algebra. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset MvPolynomial
noncomputable section

variable {K A I J O L : Type*} [Field K] [CommRing A] [Algebra K A]
variable [Fintype I] [Fintype J]

def form (T : I → J → K) : Poly (I ⊕ J) K :=
  ∑ i, ∑ j, C (T i j) * (X (.inl i) * X (.inr j))

theorem eval_form (T : I → J → K) (v : I ⊕ J → A) :
    aeval v (form T) = pair T (fun i => v (.inl i)) (fun j => v (.inr j)) := by
  simp [form, pair, Algebra.smul_def]

def first (I J : Type*) [Fintype I] : Finset (I ⊕ J) := univ.map .inl
def second (I J : Type*) [Fintype J] : Finset (I ⊕ J) := univ.map .inr
variable [DecidableEq I] [DecidableEq J]

abbrev bi (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :=
  wt (first I J) (second I J)

@[simp] theorem bi_inl (i : I) : bi I J (.inl i) = dx := by
  simp [bi, wt, first, second, dx, mem_map]

@[simp] theorem bi_inr (j : J) : bi I J (.inr j) = dy := by
  simp [bi, wt, first, second, dy, mem_map]

theorem form_degree (T : I → J → K) : IsWeightedHomogeneous (bi I J) (form T) xy := by
  apply IsWeightedHomogeneous.sum
  intro i _
  apply IsWeightedHomogeneous.sum
  intro j _
  apply IsWeightedHomogeneous.C_mul
  have h := (isWeightedHomogeneous_X K (bi I J) (.inl i)).mul
    (isWeightedHomogeneous_X K (bi I J) (.inr j))
  rw [bi_inl, bi_inr] at h
  exact h

theorem eval_pure {p : Poly (I ⊕ J) K} {k : ℕ} (h : IsWeightedHomogeneous (bi I J) p (0,k))
    (u : I → A) (y : J → A) : aeval (Sum.elim u y) p ∈ lin K y ^ k := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial d r hd =>
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at hd
    have hz : ∀ i, d (.inl i) = 0 := by
      simpa [dx, dy, Prod.fst_sum, sum_eq_zero_iff] using congrArg Prod.fst hd
    have hy : ∑ j, d (.inr j) = k := by
      simpa [dx, dy, Prod.snd_sum] using congrArg Prod.snd hd
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
    simp only [hz, pow_zero, prod_const_one, one_mul, Sum.elim_inr, ← Algebra.smul_def]
    apply Submodule.smul_mem
    simpa only [hy] using scale_prod (lin K y) (lin_mem y) (fun j => d (.inr j))

def Nonsingular (T : O → I → J → K) : Prop :=
  ∀ (u : I → K) (y : J → K), (∀ o, pair (T o) u y = 0) → u = 0 ∨ y = 0

theorem compress [IsAlgClosed K] [Fintype O] {T : O → I → J → K}
    (ht : Nonsingular T) {k : ℕ} (hk : Fintype.card I ≤ k+1)
    {u : I → A} {y : J → A} {z : L → A}
    (h : ∀ o, pair (T o) u y ∈ lin K z * lin K y) :
    lin K u * lin K y ^ (k+1) ≤ lin K z * lin K y ^ (k+1) := by
  classical
  let S := (univ : Finset O).image fun o => form (T o)
  have hd : ∀ p ∈ S, IsWeightedHomogeneous (bi I J) p xy := by
    intro p hp
    obtain ⟨o, _, rfl⟩ := mem_image.mp hp
    exact form_degree _
  have hn : ∀ v : I ⊕ J → K, (∀ p ∈ S, aeval v p = 0) →
      ∀ i ∈ first I J, ∀ j ∈ second I J, v i * v j = 0 := by
    intro v hv i hi j hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hj
    have hn' := ht (fun i => v (.inl i)) (fun j => v (.inr j)) fun o => by
      rw [← eval_form]
      exact hv _ (mem_image_of_mem _ (mem_univ o))
    rcases hn' with h₁ | h₂
    · exact mul_eq_zero_of_left (congrFun h₁ i) _
    · exact mul_eq_zero_of_right _ (congrFun h₂ j)
  have hdj : Disjoint (first I J) (second I J) := by
    simp [disjoint_left, first, second, mem_map]
  apply lin_mul_powers
  intro i f
  let p : Poly (I ⊕ J) K := X (.inl i) * ∏ l, X (.inr (f l))
  have hp : IsWeightedHomogeneous (bi I J) p (1,k+1) := by
    have hz := IsWeightedHomogeneous.prod (univ : Finset (Fin (k+1)))
      (fun l => (X (.inr (f l)) : Poly (I ⊕ J) K)) (fun _ => dy) (w := bi I J)
      (fun l _ => by simpa using isWeightedHomogeneous_X K (bi I J) (.inr (f l)))
    simpa [p, dx, dy] using (isWeightedHomogeneous_X K (bi I J) (.inl i)).mul hz
  have H := eliminate hdj (by simpa [first] using hk) hd hn hp
    (aeval (Sum.elim u y)) (lin K z * lin K y ^ (k+1))
  apply show (∀ q ∈ S, ∀ r, IsWeightedHomogeneous (bi I J) r (0,k) →
      aeval (Sum.elim u y) q * aeval (Sum.elim u y) r ∈ lin K z * lin K y ^ (k+1)) → _
    from fun h' => by simpa [p] using H h'
  intro q hq r hr
  obtain ⟨o, _, rfl⟩ := mem_image.mp hq
  rw [eval_form, pow_succ', ← mul_assoc]
  exact Submodule.mul_mem_mul (h o) (eval_pure hr u y)

end
end TruthMines.Results.SharpBias
