module

public import TruthMines.Results.DigitIndependence.Fractions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Independent tables and one common denominator
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open scoped Classical

variable {E I A : Type} [Field E] [CharZero E] [Fintype I] [Fintype A]
  {R : Subalgebra ℚ E} {x : I → E}

/-- Independence in terms of coefficients in the ambient field. -/
def IndependentOver (R : Subalgebra ℚ E) (x : I → E) :=
  ∀ c : I → E, (∀ i, c i ∈ R) → ∑ i, x i * c i = 0 → ∀ i, c i = 0

theorem independent_iff :
    IndependentOver R x ↔ LinearIndependent (fractions R) x := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c he
    obtain ⟨d,hd,h0,hc⟩ := clear_list (R := R) (u := fun i => (c i).1) (fun i => (c i).2)
    have ht (i : I) := h _ hc (by
      simp only [IntermediateField.smul_def, smul_eq_mul] at he
      simp_rw [mul_left_comm (x _) d, mul_comm (x _)]
      rw [← Finset.mul_sum,he,mul_zero]) i
    exact fun i => Subtype.ext ((mul_eq_zero.mp (ht i)).resolve_left h0)
  · intro h c hc he i
    let a (j : I) : fractions R := ⟨c j,in_fractions (hc j)⟩
    exact congrArg Subtype.val (h a (by
      simp only [IntermediateField.smul_def, smul_eq_mul, a, mul_comm (c _)]
      exact he) i)

theorem independent_table (R : Subalgebra ℚ E) (x : A → E) :
    ∃ (I : Type) (_ : Fintype I) (z : I → E) (d : E) (m : A → I → E),
      (∀ i, z i ∈ Set.range x) ∧ IndependentOver R z ∧ d ∈ R ∧ d ≠ 0 ∧
        (∀ a i, m a i ∈ R) ∧ ∀ a, d * x a = ∑ i, z i * m a i := by
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent (fractions R) (Set.range x)
  let : Fintype b := ((Set.finite_range x).subset hb).fintype
  let z : b → E := Subtype.val
  have he (a : A) : x a ∈ Submodule.span (fractions R) (Set.range z) := by
    rw [show Set.range z = b from Subtype.range_coe,hs]
    exact Submodule.subset_span (Set.mem_range_self a)
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun _).mp (he a)
  let v (i : A × b) := (c i.1 i.2).1
  obtain ⟨d,hd,h0,hv⟩ := clear_list (R := R) (u := v) (fun i => (c i.1 i.2).2)
  refine ⟨b,inferInstance,z,d,fun a i => d * v (a,i),fun i => hb i.2,
    independent_iff.mpr hi,hd,h0,fun a i => hv (a,i),fun a => ?_⟩
  rw [← hc a,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [IntermediateField.smul_def,smul_eq_mul]
    change d * (v (a,i) * z i) = _
    ring

end TruthMines.DigitIndependence
