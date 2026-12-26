module

public import TruthMines.Results.HyperDeck.Statement
public import TruthMines.Results.HyperDeck.Inversion

/-!
# Recovering one group of axes at a time

Each axis is assigned to a group. All axes in the same group use the
same subset. Invert the response to each of the groups separately,
then collect the weights by the observed card.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open Finset Real

variable {n k m : ℕ}

abbrev SubsetSet (k : ℕ) := ↥((range k).powerset)
abbrev Pair (n k : ℕ) := CardSet n k × SubsetSet k

def selected (p : Pair n k) : Mask := chooseWithin p.1.val p.2.val

def Simple (f : Mask → Mask) := f = id ∨ ∃ A, f = fun _ => A

def Joint (k : ℕ) (F : (Fin m → Mask) → ℂ) :=
  ∀ V : Fin m → Mask → Mask, (∀ i, Simple (V i)) → Low k (fun I => F (fun i => V i I))

variable {F : (Fin (m+1) → Mask) → ℂ}

lemma Joint.tail (h : Joint k F) (A : Mask) : Joint k (fun U => F (Fin.cons A U)) := by
  intro V hv
  let W : Fin (m+1) → Mask → Mask := Fin.cons (fun _ => A) V
  have hh (i : Fin (m+1)) : Simple (W i) := by
    cases i using Fin.cases with
    | zero => exact Or.inr ⟨A,rfl⟩
    | succ i => exact hv i
  convert h W hh using 1
  funext I
  apply congrArg F
  funext i
  cases i using Fin.cases <;> rfl

lemma Joint.head (h : Joint k F) (A : Mask) :
    Low k (fun I => F (Fin.cons I (fun _ => A))) := by
  let W : Fin (m+1) → Mask → Mask := Fin.cons id (fun _ _ => A)
  have hh (i : Fin (m+1)) : Simple (W i) := by
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨A,rfl⟩
  convert h W hh using 1
  funext I
  apply congrArg F
  funext i
  cases i using Fin.cases <;> rfl

variable {c : Mask → ℂ}

lemma Correct.pair (hc : Correct n k c) (hk : k ≤ n) {f : Signal} (hf : Low k f) :
    ∑ p : Pair n k, c p.2.val*f (selected p) = f (range n) := by
  rw [Fintype.sum_prod_type]
  simp only [selected]
  rw [← hc.recover hk hf,← sum_coe_sort ((range n).powersetCard k)]
  apply sum_congr rfl
  intro A _
  rw [← sum_coe_sort (range k).powerset]

lemma Correct.grouped (hc : Correct n k c) (hk : k ≤ n) {G : (Fin m → Mask) → ℂ}
    (hG : Joint k G) :
    ∑ p : Fin m → Pair n k, (∏ i, c (p i).2.val)*G (fun i => selected (p i))
      = G (fun _ => range n) := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique,Fin.prod_univ_zero,one_mul]
    exact congrArg G (Subsingleton.elim _ _)
  | succ m ih =>
    rw [← (Fin.consEquiv (n := m) (fun _ => Pair n k)).sum_comp,Fintype.sum_prod_type]
    refine Eq.trans ?_ ((hc.pair hk (hG.head (range n))).trans ?_)
    · apply sum_congr rfl
      intro p _
      simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]
      rw [← mul_sum,← ih (hG.tail (selected p))]
      congr 1
      apply sum_congr rfl
      intro q _
      congr 2
      funext i
      cases i using Fin.cases <;> rfl
    apply congrArg G
    funext i
    cases i using Fin.cases <;> rfl

lemma Correct.product (hc : Correct n k c) (hk : k ≤ n) {G : (Fin m → Mask) → ℂ}
    (hG : Joint k G) :
    ∑ A : Fin m → CardSet n k, ∑ U : Fin m → SubsetSet k,
        (∏ i, c (U i).val)*G (fun i => chooseWithin (A i).val (U i).val)
      = G (fun _ => range n) := by
  rw [← hc.grouped hk hG]
  let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => CardSet n k) (fun _ => SubsetSet k)
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  rfl

end

end TruthMines.Results.HyperDeck
