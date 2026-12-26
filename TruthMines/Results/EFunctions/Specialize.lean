module

public import TruthMines.Results.EFunctions.RationalSpan

/-!
# Specialization of independent values

A polynomial relation can be divided by common linear factors without
leaving the original power series ring. This also removes poles from
rational representations in a basis with independent values.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Polynomial Finset

variable {I : Type} [Fintype I] {v : I → Series}

private lemma remove_factor (a : ℚ) (v : I → Series) (i : I) (p : I → Poly)
    (hp : p i ≠ 0) (he : ∑ j, p j • v j = 0) :
    ∃ q : I → Poly, (∑ j, q j • v j = 0) ∧ ∃ j, (q j).eval a ≠ 0 := by
  by_cases h : ∃ j, (p j).eval a ≠ 0
  · exact ⟨p,he,h⟩
  push Not at h
  choose q hq using fun j => dvd_iff_isRoot.mpr (show IsRoot (p j) a from h j)
  have hn : q i ≠ 0 := fun h' => hp (by rw [hq, h', mul_zero])
  have he' : ∑ j, q j • v j = 0 := by
    simp_rw [hq, mul_smul, ← smul_sum] at he
    exact (smul_eq_zero.mp he).resolve_left (X_sub_C_ne_zero a)
  exact remove_factor a v i q hn he'
termination_by (p i).natDegree
decreasing_by
  rw [hq, natDegree_mul (X_sub_C_ne_zero _) hn, natDegree_X_sub_C]
  omega

lemma primitive_relation (a : ℚ) (h : ¬ LinearIndependent Poly v) :
    ∃ q : I → Poly, (∑ j, q j • v j = 0) ∧ ∃ j, (q j).eval a ≠ 0 := by
  obtain ⟨p,he,i,hp⟩ := Fintype.not_linearIndependent_iff.mp h
  exact remove_factor a v i p hp he

lemma independent_specialization (h : ∀ i, Arithmetic (v i))
    (hi : LinearIndependent ℚ (fun i => value (v i))) : LinearIndependent Poly v := by
  by_contra hn
  obtain ⟨q,he,i,hq⟩ := primitive_relation 1 hn
  apply hq
  apply Fintype.linearIndependent_iff.mp hi (fun j => (q j).eval 1) _ i
  have hh := congrArg value he
  rw [value_sum (fun j _ => (h j).smul _), show value 0 = 0 by simp [value]] at hh
  simpa only [value_smul _ (h _), Rat.smul_def] using hh

lemma regular_representation (h : ∀ i, Arithmetic (v i))
    (hi : LinearIndependent ℚ (fun i => value (v i))) {x : Series} (hx : Arithmetic x)
    (hm : x ∈ rationalSpan (Submodule.span Poly (Set.range v))) :
    ∃ p : Poly, p.eval 1 ≠ 0 ∧ p • x ∈ Submodule.span Poly (Set.range v) := by
  classical
  let f : Option I → Series := fun i => i.elim x v
  obtain ⟨r,hr,hr'⟩ := hm
  obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun Poly).mp hr'
  have hn : ¬LinearIndependent Poly f := by
    apply Fintype.not_linearIndependent_iff.mpr
    refine ⟨fun i => i.elim (-r) q,?_,none,neg_ne_zero.mpr hr⟩
    simp [Fintype.sum_option,f,hq]
  obtain ⟨p,he,i,hp⟩ := primitive_relation 1 hn
  rw [Fintype.sum_option] at he
  change p none • x + (∑ j, p (some j) • v j) = 0 at he
  refine ⟨p none,?_,?_⟩
  · intro hn'
    have hh := congrArg value he
    rw [value_add (hx.smul _) (arithmetic_sum fun j _ => (h j).smul _),
      value_smul _ hx, hn', Rat.cast_zero, zero_mul, zero_add,
      value_sum (fun j _ => (h j).smul _), show value 0 = 0 by simp [value]] at hh
    cases i with
    | none => exact hp hn'
    | some i =>
      exact hp (Fintype.linearIndependent_iff.mp hi (fun j => (p (some j)).eval 1)
        (by simpa only [value_smul _ (h _),Rat.smul_def] using hh) i)
  · rw [eq_neg_of_add_eq_zero_left he]
    exact Submodule.neg_mem _ ((Submodule.mem_span_range_iff_exists_fun Poly).mpr
      ⟨fun j => p (some j),rfl⟩)

end TruthMines.EFunctions
