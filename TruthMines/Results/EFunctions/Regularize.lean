module

public import TruthMines.Results.EFunctions.Independence

/-!
# Removing singularities without changing the rational differential space

After adjoining the constant function we can choose a basis of
derivatives with independent values. The equations for this new basis
and all representations of arithmetic members are regular at 1.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Module Finset PowerSeries

variable {I : Type} [Fintype I] {F : I → Series}

private lemma choose_equations (P : Poly → Prop)
    (h₁ : P 1) (hm : ∀ p q, P p → P q → P (p*q))
    (h : ∀ i, ∃ p : Poly, P p ∧ p • derivative (F i) ∈ Submodule.span Poly (Set.range F)) :
    ∃ (g : Poly) (A : Matrix I I Poly), P g ∧ Solution g A F := by
  obtain ⟨g,hg,h'⟩ := common_polynomial (fun i => derivative (F i)) P h₁ hm h
  choose q hq using fun i => (Submodule.mem_span_range_iff_exists_fun Poly).mp (h' i)
  exact ⟨g, Matrix.of q,hg,fun i => (hq i).symm⟩

lemma specialize_value (hf : ∀ i, Arithmetic (F i))
    (hi : LinearIndependent ℚ (fun i => value (F i))) {x : Series} (hx : Arithmetic x)
    (hm : x ∈ rationalSpan (Submodule.span Poly (Set.range F))) :
    ∃ c : I → ℚ, value x = ∑ i, (c i : ℂ) * value (F i) := by
  obtain ⟨p,hp,h⟩ := regular_representation hf hi hx hm
  obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun Poly).mp h
  refine ⟨fun i => (q i).eval 1 / p.eval 1,?_⟩
  apply mul_left_cancel₀ (show (↑(p.eval 1) : ℂ) ≠ 0 by exact_mod_cast hp)
  rw [← value_smul _ hx,← hq,value_sum (fun i _ => (hf i).smul _),mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [value_smul _ (hf i), Rat.cast_div,← mul_assoc, mul_div_cancel₀ _
      (by exact_mod_cast hp)]

namespace Family

variable (V : Family)

def dim := finrank Poly V.space

instance : Module.Free Poly V.space := Module.free_of_finite_type_torsion_free'

def basis (i : Fin V.dim) : Series := Module.finBasis Poly V.space i

lemma basis_mem (i : Fin V.dim) : V.basis i ∈ V.space :=
  (Module.finBasis Poly V.space i).property

lemma basis_independent : LinearIndependent Poly V.basis :=
  (Module.finBasis Poly V.space).linearIndependent.map' V.space.subtype (Submodule.ker_subtype _)

lemma span_basis : Submodule.span Poly (Set.range V.basis) = V.space := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩; exact V.basis_mem i
  · intro y hy
    let B := Module.finBasis Poly V.space
    have h := congrArg Subtype.val (B.sum_repr ⟨y,hy⟩)
    rw [Submodule.coe_sum] at h
    exact (Submodule.mem_span_range_iff_exists_fun Poly).mpr ⟨fun i => B.repr ⟨y,hy⟩ i,h⟩

lemma exists_equations :
    ∃ (g : Poly) (A : Matrix (Fin V.dim) (Fin V.dim) Poly), g ≠ 0 ∧ Solution g A V.basis := by
  apply choose_equations (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
  intro i
  rw [V.span_basis]
  exact V.diff (V.basis_mem i)

theorem independent_values (ho : 1 ∈ V.space) :
    ∃ f : Fin V.dim → Series, (∀ i, Arithmetic (f i)) ∧ (∀ i, f i ∈ rationalSpan V.space) ∧
      LinearIndependent ℚ (fun i => value (f i)) := by
  obtain ⟨g,A,hg,hs⟩ := V.exists_equations
  have hf (i) := V.arithmetic (V.basis_mem i)
  have he : ∃ p, testRow V.basis p = 1 :=
    (Submodule.mem_span_range_iff_exists_fun Poly).mp (by rwa [V.span_basis])
  obtain ⟨j,hj⟩ := derivative_independence hg hs hf V.basis_independent he
  refine ⟨fun i => derivative^[(j i).2] (V.basis (j i).1),
    fun _ => iter_deriv_arithmetic (hf _) _,fun i => ?_,hj⟩
  change derivative^[(j i).2] (V.basis (j i).1) ∈ rationalSpan V.space
  generalize (j i).2 = n
  induction n with
  | zero => exact le_rationalSpan (V.basis_mem _)
  | succ n ih => rw [Function.iterate_succ_apply']; exact V.stable ih

/-- All arithmetic elements of a fixed rational differential space
specialize in one common ordinary system of the original rank. -/
theorem regularize (ho : 1 ∈ V.space) :
    ∃ (g : Poly) (A : Matrix (Fin V.dim) (Fin V.dim) Poly) (F : Fin V.dim → Series),
      g.eval 1 ≠ 0 ∧ Solution g A F ∧ (∀ i, Arithmetic (F i)) ∧
      LinearIndependent ℚ (fun i => value (F i)) ∧
      ∀ x ∈ rationalSpan V.space, Arithmetic x →
        ∃ c : Fin V.dim → ℚ, value x = ∑ i, (c i : ℂ) * value (F i) := by
  obtain ⟨F,hf,hm,hi⟩ := V.independent_values ho
  have hspan := full_span (W := V.space) rfl (independent_specialization hf hi) hm
  obtain ⟨g,A,hg,hs⟩ := choose_equations (F := F) (fun p => p.eval 1 ≠ 0)
    (by simp) (fun p q hp hq => by rw [Polynomial.eval_mul]; exact mul_ne_zero hp hq)
    (fun i => regular_representation hf hi (hf i).deriv (hspan (V.stable (hm i))))
  exact ⟨g,A,F,hg,hs,hf,hi,fun _ hx ha => specialize_value hf hi ha (hspan hx)⟩

end Family
end TruthMines.EFunctions
