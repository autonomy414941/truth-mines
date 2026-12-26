module

public import TruthMines.Results.DigitIndependence.Fractions

/-!
# Polynomial relations with denominators cleared
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open scoped Classical

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem clear_relation {R : Subalgebra F E} {x : E} (h : IsAlgebraic (fractions R) x) :
    ∃ (n : ℕ) (u : Fin n → E), (∀ i, u i ∈ R) ∧ (∃ i, u i ≠ 0) ∧
      ∑ i, u i * x ^ i.val = 0 := by
  obtain ⟨p,hp,he⟩ := h
  let n := p.natDegree + 1
  let v (i : Fin n) : E := (p.coeff i.val).1
  obtain ⟨d,hd,h0,hv⟩ := clear_list (R := R) (u := v) (fun i => (p.coeff i.val).2)
  refine ⟨n,_,hv,?_,?_⟩
  · let i : Fin n := ⟨p.natDegree,Nat.lt_succ_self _⟩
    refine ⟨i,mul_ne_zero h0 fun h => ?_⟩
    exact Polynomial.leadingCoeff_ne_zero.mpr hp (Subtype.ext h)
  · have h : ∑ i, v i * x ^ i.val = 0 := by
      rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at he
      simp only [Algebra.smul_def] at he
      exact he
    simp only [mul_assoc, ← Finset.mul_sum,h,mul_zero]

theorem algebraic_of_relation {L : IntermediateField F E} {x : E} {n : ℕ} {u : Fin n → E}
    (hu : ∀ i, u i ∈ L) (hn : ∃ i, u i ≠ 0) (he : ∑ i, u i * x ^ i.val = 0) :
    IsAlgebraic L x := by
  let v (i : Fin n) : L := ⟨_,hu i⟩
  refine ⟨∑ i, Polynomial.monomial i.val (v i),?_,?_⟩
  · obtain ⟨i,hi⟩ := hn
    intro h
    have hc := congrArg (fun p : Polynomial L => p.coeff i.val) h
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Polynomial.coeff_zero] at hc
    exact hi (congrArg Subtype.val hc)
  · simp only [map_sum,Polynomial.aeval_monomial]
    exact he

end TruthMines.DigitIndependence
