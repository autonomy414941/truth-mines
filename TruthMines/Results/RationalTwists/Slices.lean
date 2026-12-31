module

public import TruthMines.Results.RationalTwists.Mesh

/-!
# Counting cells on a family of parallel lines

Only boundedly many slices can vanish identically, since the leading
coefficient is a nonzero polynomial. On all other slices each root
belongs to at most two of the closed intervals.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open scoped Polynomial.Bivariate

def cuts (p : ℝ[X]) (d : ℝ) : Finset ℤ :=
  p.roots.toFinset.biUnion fun y => {⌊y/d⌋,⌊y/d⌋-1}

private lemma card_cuts (p : ℝ[X]) (d : ℝ) : #(cuts p d) ≤ p.natDegree*2 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _y ∈ p.roots.toFinset, 2 := sum_le_sum fun _ _ => card_le_two
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' _))

private lemma mem_cuts {p : ℝ[X]} (hp : p ≠ 0) {d y : ℝ} (hd : 0 < d) {j : ℤ}
    (hy : y ∈ slot d j) (he : p.eval y = 0) : j ∈ cuts p d := by
  refine mem_biUnion.mpr ⟨y,?_,?_⟩
  · rw [Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
    exact he
  have h₁ : j ≤ ⌊y/d⌋ := Int.le_floor.mpr ((le_div_iff₀ hd).mpr hy.1)
  have h₂ : ⌊y/d⌋ ≤ j+1 := by
    exact_mod_cast (Int.floor_le _).trans ((div_le_iff₀ hd).mpr hy.2)
  rw [mem_insert,mem_singleton]
  omega

def sliceCost (P : Curve) := P.leadingCoeff.natDegree + P.natDegree*2

def slices (P : Curve) (r : Finset ℤ) (t d : ℤ → ℝ) : Finset Point :=
  ((r.filter fun i => P.leadingCoeff.eval (t i) = 0) ×ˢ r) ∪
    (r.biUnion fun i => {i} ×ˢ cuts (P.map (evalRingHom (t i))) (d i))

lemma card_slices {P : Curve} (hP : P ≠ 0) (r : Finset ℤ) {t : ℤ → ℝ}
    (ht : Function.Injective t) (d : ℤ → ℝ) : #(slices P r t d) ≤ sliceCost P * #r := by
  have hh : #(r.filter fun i => P.leadingCoeff.eval (t i) = 0) ≤ P.leadingCoeff.natDegree := by
    rw [← card_image_of_injective _ ht]
    apply le_trans _ ((Multiset.toFinset_card_le _).trans (card_roots' _))
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,mem_roots (leadingCoeff_ne_zero.mpr hP),IsRoot.def]
    exact (mem_filter.mp hi).2
  rw [slices,sliceCost,add_mul]
  apply (card_union_le ..).trans
  rw [card_product]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ hh)
  apply card_biUnion_le.trans
  rw [mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  rw [card_product,card_singleton,one_mul]
  exact (card_cuts _ _).trans (Nat.mul_le_mul_right _ natDegree_map_le)

lemma mem_slices {P : Curve} {r : Finset ℤ} {t d : ℤ → ℝ} {i j : ℤ} (hi : i ∈ r)
    (hj : j ∈ r) (hd : 0 < d i) (h : ∃ y ∈ slot (d i) j, P.evalEval (t i) y = 0) :
    (i,j) ∈ slices P r t d := by
  by_cases hh : P.leadingCoeff.eval (t i) = 0
  · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hi,hh⟩,hj⟩)
  have hp : P.map (evalRingHom (t i)) ≠ 0 := by
    intro he
    have hh' := congrArg (fun q : ℝ[X] => q.coeff P.natDegree) he
    rw [coeff_map,coeff_natDegree,coeff_zero] at hh'
    exact hh hh'
  obtain ⟨y,hy,he⟩ := h
  rw [← map_evalRingHom_eval] at he
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_product.mpr
    ⟨mem_singleton_self _,mem_cuts hp hd hy he⟩⟩)

lemma eval_swap (P : Curve) (x y : ℝ) : (Bivariate.swap P).evalEval x y = P.evalEval y x := by
  rw [← coe_aevalAeval_eq_evalEval,← coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap]

lemma swapped_slices {P : Curve} {r : Finset ℤ} {t d : ℤ → ℝ} {i j : ℤ}
    (hi : i ∈ r) (hj : j ∈ r) (hd : 0 < d j)
    (h : ∃ x ∈ slot (d j) i, P.evalEval x (t j) = 0) :
    (i,j) ∈ (slices (Bivariate.swap P) r t d).image Prod.swap := by
  apply mem_image.mpr
  refine ⟨(j,i),mem_slices hj hi hd ?_,rfl⟩
  simpa only [eval_swap] using h

end RationalTwists
