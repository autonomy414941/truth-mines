module

public import TruthMines.Results.IntegralTwists.Rigidity

/-!
# Counting collisions on a line

On the chosen sides of all the integral symmetries, the only
identities come from the diagonal. Every other line contributes at
most the degree for each permitted sign.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

variable {F : ℤ[X]} {k y v : ℕ} {u : ℤ} {a b : ℚ} {S : Finset (ℤ × ℤ)}

def Cross (F : ℤ[X]) (k y v : ℕ) (u x z : ℤ) :=
  (y : ℤ)^k * F.eval z = u * (v : ℤ)^k * F.eval x

private lemma line_one_sign (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : k ≠ 0)
    (hy : 0 < y) (hv : 0 < v) (hu : Sign k u)
    (hh : ∀ i ∈ S, Side F k i.1 ∧ Side F k i.2 ∧ i.1 ≠ i.2)
    (hl : ∀ i ∈ S, (i.2 : ℚ) = a*i.1+b)
    (hc : ∀ i ∈ S, Cross F k y v u i.1 i.2) : #S ≤ F.natDegree := by
  rcases S.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  let P := (rational F).comp (C a * X + C b) - C (ratio k y v u) * rational F
  have hp : P ≠ 0 := by
    intro he
    obtain ⟨hx,hz,hd⟩ := hh i hi
    exact hd (affine_collision hF hn hk hy hv hu hx hz (hl i hi) (sub_eq_zero.mp he)).2
  have hdeg : P.natDegree ≤ F.natDegree := by
    apply (natDegree_sub_le ..).trans
    rw [natDegree_comp,natDegree_add_C,rational_degree]
    apply max_le
    · simpa only [natDegree_X, mul_one] using Nat.mul_le_mul_left F.natDegree
        (natDegree_C_mul_le a X)
    · exact (natDegree_C_mul_le ..).trans_eq (rational_degree F)
  apply le_trans _ (P.roots.toFinset_card_le.trans ((card_roots' P).trans hdeg))
  apply card_le_card_of_injOn (fun i : ℤ × ℤ => (i.1 : ℚ))
  · intro j hj
    have hu' := hc j hj
    unfold Cross at hu'
    change _ ∈ P.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
    dsimp only [P]
    rw [eval_sub,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,← hl j hj,eval_mul,
      eval_C,rational_eval,rational_eval,sub_eq_zero,ratio,div_mul_eq_mul_div,
      eq_div_iff (by positivity), mul_comm _ ((y : ℚ)^k)]
    exact_mod_cast hu'
  · intro j hj l hl' he
    apply Prod.ext (Int.cast_injective he)
    apply Int.cast_injective (α := ℚ)
    change (j.1 : ℚ) = l.1 at he
    rw [hl j hj,hl l hl',he]

lemma line_bound (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : k ≠ 0)
    (hy : 0 < y) (hv : 0 < v)
    (hh : ∀ i ∈ S, Side F k i.1 ∧ Side F k i.2 ∧ i.1 ≠ i.2)
    (hl : ∀ i ∈ S, (i.2 : ℚ) = a*i.1+b)
    (hc : ∀ i ∈ S, ∃ u, Sign k u ∧ Cross F k y v u i.1 i.2) :
    #S ≤ 2 * F.natDegree := by
  let f (i : ℤ × ℤ) := Cross F k y v 1 i.1 i.2
  rw [← card_filter_add_card_filter_not f, two_mul]
  apply Nat.add_le_add
  · exact line_one_sign hF hn hk hy hv (Or.inl rfl) (fun i h => hh i (mem_filter.mp h).1)
      (fun i h => hl i (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  by_cases ho : Odd k
  · apply line_one_sign hF hn hk hy hv (Or.inr ⟨ho,rfl⟩) (fun i h => hh i (mem_filter.mp h).1)
      (fun i h => hl i (mem_filter.mp h).1)
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨u,hu,hc'⟩ := hc i hi
    rcases hu with rfl | ⟨_,rfl⟩
    · exact (h hc').elim
    · exact hc'
  have he : S.filter (fun i => ¬f i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨u,hu,hc'⟩ := hc i hi
    rcases hu with rfl | ⟨h',_⟩
    · exact h hc'
    · exact ho h'
  simp [he]

end IntegralTwists
