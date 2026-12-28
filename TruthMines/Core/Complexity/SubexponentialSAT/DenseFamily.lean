module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterDense
public import TruthMines.Core.Complexity.SubexponentialSAT.SpanLayoutProperties

/-! From the actual distinct-label array to the finite signed-literal
family consumed by the sparsification/counting algorithm. Clause
fibers preserve empty clauses and repeated occurrences. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin Sparsification Finset
open FiniteStackTM2.Structured
open FiniteStackTM2.Structured.RegisterSlice (span)

def occurrenceRecords (φ : CNF) : List (LiteralSpan × Lit) :=
  (formulaSpans φ 0 0).reverse

abbrev Occurrence (φ : CNF) := Fin (occurrenceRecords φ).length

def occurrence (φ : CNF) (i : Occurrence φ) : LiteralSpan × Lit :=
  (occurrenceRecords φ)[i.val]

private theorem occurrence_mem (φ : CNF) (i : Occurrence φ) :
    occurrence φ i ∈ formulaSpans φ 0 0 := by
  have h : occurrence φ i ∈ occurrenceRecords φ := List.getElem_mem i.isLt
  simpa [occurrenceRecords] using h

private theorem occurrence_lit_mem (φ : CNF) (i : Occurrence φ) :
    ∃ c ∈ φ, (occurrence φ i).2 ∈ c := by
  have hm : (occurrence φ i).2 ∈ (formulaSpans φ 0 0).map Prod.snd :=
    List.mem_map.mpr ⟨_,occurrence_mem φ i,rfl⟩
  rw [formulaSpans_lits] at hm
  exact List.mem_flatMap.mp hm

theorem occurrence_var_mem (φ : CNF) (i : Occurrence φ) :
    (occurrence φ i).2.var ∈ usedVariables φ := by
  obtain ⟨c,hc,hl⟩ := occurrence_lit_mem φ i
  exact var_mem_usedVariables hc hl

theorem exists_occurrence_of_var (φ : CNF) (v : NativeVariables φ) :
    ∃ i : Occurrence φ, (occurrence φ i).2.var = v.val := by
  obtain ⟨c,hc,l,hl,he⟩ := mem_usedVariables_iff.mp v.prop
  have hm : l ∈ (formulaSpans φ 0 0).map Prod.snd := by
    rw [formulaSpans_lits]
    exact List.mem_flatMap.mpr ⟨c,hc,hl⟩
  obtain ⟨p,hp,hpl⟩ := List.mem_map.mp hm
  have hr : p ∈ occurrenceRecords φ := by simpa [occurrenceRecords]
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hr
  exact ⟨⟨i,hi⟩,by simp [occurrence,hei,hpl,he]⟩

theorem occurrence_clause_mem (φ : CNF) (j : Fin φ.length) (i : Occurrence φ)
    (h : (occurrence φ i).1.clause = j.val) :
    (occurrence φ i).2 ∈ φ[j.val] := by
  rw [← formulaSpans_filter_clause φ 0 0 j.val j.isLt]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨occurrence_mem φ i,by simpa using h⟩,rfl⟩

theorem exists_occurrence_in_clause (φ : CNF) (j : Fin φ.length)
    (l : Lit) (hl : l ∈ φ[j.val]) :
    ∃ i : Occurrence φ, (occurrence φ i).1.clause = j.val ∧ (occurrence φ i).2 = l := by
  rw [← formulaSpans_filter_clause φ 0 0 j.val j.isLt] at hl
  obtain ⟨p,hp,hpl⟩ := List.mem_map.mp hl
  obtain ⟨hm,hcl⟩ := List.mem_filter.mp hp
  have hr : p ∈ occurrenceRecords φ := by simpa [occurrenceRecords]
  obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hr
  exact ⟨⟨i,hi⟩,by simpa [occurrence,hei] using hcl,by simpa [occurrence,hei] using hpl⟩

/-- Exact dense name-class labeling of the native literal
occurrences. This is the invariant established by the actual
register renaming algorithm. -/
structure Labeling (φ : CNF) (d : ℕ) where
  label : Occurrence φ → Fin d
  equal_iff : ∀ i j, label i = label j ↔ (occurrence φ i).2.var = (occurrence φ j).2.var
  onto : Function.Surjective label

noncomputable def Labeling.representative {φ : CNF} {d : ℕ} (L : Labeling φ d) (v : Fin d) :
    Occurrence φ := Classical.choose (L.onto v)

theorem Labeling.representative_spec {φ : CNF} {d : ℕ} (L : Labeling φ d) (v : Fin d) :
    L.label (L.representative v) = v := Classical.choose_spec (L.onto v)

noncomputable def Labeling.name {φ : CNF} {d : ℕ} (L : Labeling φ d) (v : Fin d) :
    NativeVariables φ := ⟨(occurrence φ (L.representative v)).2.var,
      occurrence_var_mem φ (L.representative v)⟩

theorem Labeling.name_label {φ : CNF} {d : ℕ} (L : Labeling φ d) (i : Occurrence φ) :
    (L.name (L.label i)).val = (occurrence φ i).2.var :=
  (L.equal_iff _ _).mp (L.representative_spec (L.label i))

theorem Labeling.name_bijective {φ : CNF} {d : ℕ} (L : Labeling φ d) :
    Function.Bijective L.name := by
  constructor
  · intro v w h
    have he : (occurrence φ (L.representative v)).2.var =
        (occurrence φ (L.representative w)).2.var := congrArg Subtype.val h
    have hh := (L.equal_iff _ _).mpr he
    rwa [L.representative_spec,L.representative_spec] at hh
  · intro v
    obtain ⟨i,hi⟩ := exists_occurrence_of_var φ v
    exact ⟨L.label i,Subtype.ext ((L.name_label i).trans hi)⟩

noncomputable def Labeling.equiv {φ : CNF} {d : ℕ} (L : Labeling φ d) :
    Fin d ≃ NativeVariables φ := Equiv.ofBijective L.name L.name_bijective

theorem Labeling.card_eq {φ : CNF} {d : ℕ} (L : Labeling φ d) :
    d = (usedVariables φ).card := by
  simpa using Fintype.card_congr L.equiv

/-- One clause's set of signed dense literals, including empty
clauses when no occurrence lies in its fiber. -/
noncomputable def Labeling.clause {φ : CNF} {d : ℕ} (L : Labeling φ d) (j : Fin φ.length) :
    Finset (Fin d × Bool) :=
  (univ.filter fun i : Occurrence φ => (occurrence φ i).1.clause = j.val).image
    (fun i => (L.label i,(occurrence φ i).2.pos))

noncomputable def Labeling.family {φ : CNF} {d : ℕ} (L : Labeling φ d) :
    ClauseFamily (Fin d × Bool) := univ.image L.clause

theorem Labeling.label_eq {φ : CNF} {d : ℕ} (L : Labeling φ d) (i : Occurrence φ) :
    L.label i = L.equiv.symm ⟨(occurrence φ i).2.var,occurrence_var_mem φ i⟩ := by
  apply L.equiv.injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (L.name_label i)

theorem Labeling.clause_width {φ : CNF} {d : ℕ} (L : Labeling φ d) (j : Fin φ.length) :
    (L.clause j).card ≤ (φ[j.val]).length := by
  let C := (φ[j.val]).toFinset
  let f : ↥C → Fin d × Bool := fun l =>
    (L.equiv.symm ⟨l.val.var,var_mem_usedVariables (List.getElem_mem j.isLt)
      (List.mem_toFinset.mp l.prop)⟩,l.val.pos)
  have hsub : L.clause j ⊆ C.attach.image f := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hcl := (mem_filter.mp hi).2
    let l : ↥C := ⟨(occurrence φ i).2,List.mem_toFinset.mpr (occurrence_clause_mem φ j i hcl)⟩
    refine mem_image.mpr ⟨l,mem_attach _ _,?_⟩
    exact Prod.ext (L.label_eq i).symm rfl
  exact (card_le_card hsub).trans (card_image_le.trans (by simpa [C] using
    (List.toFinset_card_le (φ[j.val]))))

theorem Labeling.family_width {φ : CNF} {d k : ℕ} (L : Labeling φ d)
    (hw : ∀ c ∈ φ, c.length ≤ k) :
    ∀ C ∈ L.family, C.card ≤ k := by
  intro C hC
  obtain ⟨j,_,rfl⟩ := mem_image.mp hC
  exact (L.clause_width j).trans (hw _ (List.getElem_mem j.isLt))

noncomputable def Labeling.assignment {φ : CNF} {d : ℕ} (L : Labeling φ d)
    (β : Fin d → Bool) (v : ℕ) : Bool :=
  if h : v ∈ usedVariables φ then β (L.equiv.symm ⟨v,h⟩) else false

theorem Labeling.literal_eval {φ : CNF} {d : ℕ} (L : Labeling φ d)
    (β : Fin d → Bool) (i : Occurrence φ) :
    (occurrence φ i).2.eval (L.assignment β) = true ↔ β (L.label i) = (occurrence φ i).2.pos := by
  have hval : L.assignment β (occurrence φ i).2.var = β (L.label i) := by
    rw [Labeling.assignment,dite_eq_left (occurrence_var_mem φ i),← L.label_eq i]
  unfold Lit.eval
  rw [hval]
  cases (occurrence φ i).2.pos <;> cases (β (L.label i)) <;> decide

theorem Labeling.covers_iff {φ : CNF} {d : ℕ} (L : Labeling φ d)
    (β : Fin d → Bool) :
    Covers L.family (trueLiterals β) ↔ φ.eval (L.assignment β) = true := by
  constructor
  · intro h
    rw [CNF.eval,List.all_eq_true]
    intro c hc
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hc
    let J : Fin φ.length := ⟨j,hj⟩
    obtain ⟨l,hl,htrue⟩ := h (L.clause J) (mem_image.mpr ⟨J,mem_univ _,rfl⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    have hcl := (mem_filter.mp hi).2
    have hmem := occurrence_clause_mem φ J i hcl
    rw [he] at hmem
    rw [Clause.eval,List.any_eq_true]
    exact ⟨_,hmem,(L.literal_eval β i).mpr (mem_filter.mp htrue).2⟩
  · intro h C hC
    obtain ⟨j,_,rfl⟩ := mem_image.mp hC
    have hsat := List.all_eq_true.mp h _ (List.getElem_mem j.isLt)
    obtain ⟨l,hl,hval⟩ := List.any_eq_true.mp hsat
    obtain ⟨i,hcl,he⟩ := exists_occurrence_in_clause φ j l hl
    have hli : (occurrence φ i).2.eval (L.assignment β) = true := by rw [he]; exact hval
    exact ⟨(L.label i,(occurrence φ i).2.pos),
      mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hcl⟩,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,(L.literal_eval β i).mp hli⟩⟩

theorem Labeling.satisfiable_iff {φ : CNF} {d : ℕ} (L : Labeling φ d) :
    φ.Satisfiable ↔ ∃ β : Fin d → Bool, Covers L.family (trueLiterals β) := by
  constructor
  · rintro ⟨α,hα⟩
    let β : Fin d → Bool := fun v => α (L.name v).val
    refine ⟨β,?_⟩
    apply (L.covers_iff β).mpr
    rw [CNF.eval,List.all_eq_true] at hα ⊢
    intro c hc
    obtain ⟨l,hl,htrue⟩ := List.any_eq_true.mp (hα c hc)
    have hval : L.assignment β l.var = α l.var := by
      rw [Labeling.assignment,dite_eq_left (var_mem_usedVariables hc hl)]
      change α (L.equiv (L.equiv.symm _)).val = _
      rw [Equiv.apply_symm_apply]
    exact List.any_eq_true.mpr ⟨l,hl,by simpa [Lit.eval,hval] using htrue⟩
  · rintro ⟨β,hβ⟩
    exact ⟨L.assignment β,(L.covers_iff β).mp hβ⟩

end TruthMines.Core.Complexity.SubexponentialSAT

