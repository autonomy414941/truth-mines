module

public import TruthMines.Results.LacunarySeries.Representatives

/-!
# Projection to the value coordinate

On the space of records the value already determines the entire germ
of prefixes. This follows by choosing a basis extending the constant
and using algebraic independence of the projected basis elements.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {ι : Type} {G : Filter ℝ}

open MvPolynomial

private theorem one_notMem_span {y : ι → ℂ} (h : AlgebraicIndependent PeriodComplex y) :
    (1 : ℂ) ∉ Submodule.span PeriodComplex (Set.range y) := by
  intro he
  have hp : ∃ p : MvPolynomial ι PeriodComplex, aeval y p = (1 : ℂ) ∧ constantCoeff p = 0 := by
    generalize h₁ : (1 : ℂ) = a at he ⊢
    clear h₁
    induction he using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨X i,aeval_X _ _,constantCoeff_X _ _⟩
    | zero => exact ⟨0,map_zero _,map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨p,hp,hp'⟩ := ha
      obtain ⟨q,hq,hq'⟩ := hb
      exact ⟨p+q, by rw [map_add,hp,hq], by rw [map_add,hp',hq',zero_add]⟩
    | smul a b _ hb =>
      obtain ⟨p,hp,hp'⟩ := hb
      exact ⟨a • p, by rw [map_smul,hp], by rw [constantCoeff_smul,hp',smul_zero]⟩
  obtain ⟨p,hp,hc⟩ := hp
  have heq : p = 1 := (algebraicIndependent_iff_injective_aeval.mp h)
    (hp.trans (map_one _).symm)
  exact one_ne_zero (by rwa [heq,map_one] at hc : (1 : PeriodComplex) = 0)

theorem independent_with_one {y : ι → ℂ} (h : AlgebraicIndependent PeriodComplex y) :
    LinearIndependent PeriodComplex (fun i : Option ι => i.elim 1 y) :=
  linearIndependent_option.mpr ⟨h.linearIndependent, one_notMem_span h⟩

/-- A spanning family of records with independent first coordinates
away from the constant. -/
def IndependentSpan (V : Submodule PeriodComplex (Records G)) : Prop :=
  ∃ (J : Type) (b : J → Records G),
    AlgebraicIndependent PeriodComplex (fun i => (b i).1) ∧
    V ≤ Submodule.span PeriodComplex (Set.range (withOne b))

variable {V : Submodule PeriodComplex (Records G)}

theorem IndependentSpan.injective (h : IndependentSpan V) :
    Set.InjOn Prod.fst (V : Set (Records G)) := by
  obtain ⟨J,b,hb,hspan⟩ := h
  intro x hx y hy he
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hspan (V.sub_mem hx hy))
  have hz : (Finsupp.linearCombination PeriodComplex (fun i => (withOne b i).1)) c = 0 := by
    have hh := congrArg Prod.fst hc
    rw [Prod.fst_sub,he,sub_self] at hh
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum,Prod.fst_sum,Prod.smul_fst] using hh
  have hi : LinearIndependent PeriodComplex (fun i => (withOne b i).1) := by
    convert independent_with_one hb using 1
    funext i
    cases i <;> rfl
  have hc' := linearIndependent_iff.mp hi _ hz
  rw [hc', Finsupp.sum_zero_index] at hc
  exact sub_eq_zero.mp hc.symm

theorem IndependentSpan.projected (h : IndependentSpan V) :
    ∃ (J : Type) (x : J → ℂ), AlgebraicIndependent PeriodComplex x ∧
      ∀ a ∈ V, a.1 ∈ Submodule.span PeriodComplex (insert 1 (Set.range x)) := by
  obtain ⟨J,b,hb,hspan⟩ := h
  refine ⟨J,_,hb,?_⟩
  intro a ha
  have hf : (LinearMap.fst PeriodComplex ℂ (Germ G ℂ)) a ∈
      (Submodule.span PeriodComplex (Set.range (withOne b))).map
        (LinearMap.fst PeriodComplex ℂ (Germ G ℂ)) := ⟨a,hspan ha,rfl⟩
  rw [Submodule.map_span] at hf
  refine Submodule.span_mono ?_ hf
  rintro _ ⟨_,⟨(_|i),rfl⟩,rfl⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_range_self i)

theorem projection_injective (hG : G ≤ atTop) :
    Set.InjOn Prod.fst (recordSpace G : Set (Records G)) :=
  IndependentSpan.injective (record_basis hG)

theorem projected_span (hG : G ≤ atTop) :
    ∃ (J : Type) (x : J → ℂ), AlgebraicIndependent PeriodComplex x ∧
      ∀ a ∈ recordSpace G, a.1 ∈ Submodule.span PeriodComplex (insert 1 (Set.range x)) :=
  IndependentSpan.projected (record_basis hG)

end TruthMines.LacunarySeries
