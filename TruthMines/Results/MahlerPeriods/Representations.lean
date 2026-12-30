module

public import TruthMines.Results.MahlerPeriods.Transfer

/-!
# Simultaneous approximation and closure under ring operations

Different values can use unrelated rational coordinate sequences and
different degree bounds. For a finite collection we concatenate the
lists of coordinates and take the largest of the bounds.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence

variable [Sampling]

/-- A number admits bounded-degree approximations in a finite system of
rational coordinates of at most exponential height, allowing arbitrary
shifts in a fixed finite set of bases. All precisions use the same
coefficient field F, by default the algebraic numbers. -/
def Representable (a : ℂ) (F : IntermediateField ℚ ℂ := qbar) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, LinearHeight (x i)) ∧
    ∃ B k, ShiftApprox F B x k a

variable {F : IntermediateField ℚ ℂ} {a b : ℂ} {I : Type} [Fintype I] {y : I → ℂ}

theorem Representable.of_field (a : F) : Representable a F :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, ∅, 0, ShiftApprox.algebraic _ a⟩

private theorem combine (ha : Representable a F) (hb : Representable b F) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, LinearHeight (x i)) ∧
      ∃ B k l, ShiftApprox F B x k a ∧ ShiftApprox F B x l b := by
  obtain ⟨ι, _, x, hx, B, k, hk⟩ := ha
  obtain ⟨κ, _, z, hz, C, l, hl⟩ := hb
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim x z, ?_, B ∪ C, k, l,
    hk.mono Finset.subset_union_left ?_ le_rfl, hl.mono Finset.subset_union_right ?_ le_rfl⟩
  · rintro (i | j)
    · exact hx i
    · exact hz j
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inr i, rfl⟩

theorem Representable.add (ha : Representable a F) (hb : Representable b F) :
    Representable (a + b) F := by
  obtain ⟨ι, fi, x, hx, B, k, l, hk, hl⟩ := combine ha hb
  exact ⟨ι, fi, x, hx, B, max k l, hk.add hl⟩

theorem Representable.mul (ha : Representable a F) (hb : Representable b F) :
    Representable (a * b) F := by
  obtain ⟨ι, fi, x, hx, B, k, l, hk, hl⟩ := combine ha hb
  exact ⟨ι, fi, x, hx, B, k + l, hk.mul hl⟩

/-- All numbers obtainable by these approximations form an algebra. -/
def represented : Subalgebra qbar ℂ where
  carrier := {a | Representable a}
  add_mem' := fun ha hb => Representable.add ha hb
  mul_mem' := fun ha hb => Representable.mul ha hb
  algebraMap_mem' := Representable.of_field (F := qbar)
  zero_mem' := Representable.of_field (F := qbar) 0
  one_mem' := Representable.of_field (F := qbar) 1

private theorem common_data (h : ∀ i, Representable (y i) F) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, LinearHeight (x i)) ∧
      ∃ B d, ∀ i, ShiftApprox F B x d (y i) := by
  unfold Representable at h
  choose ι fi x hx B k ha using h
  let _ : ∀ i, Fintype (ι i) := fi
  refine ⟨Σ i, ι i, inferInstance, fun p => x p.1 p.2, fun p => hx p.1 p.2,
    Finset.univ.biUnion B, Finset.univ.sup k, fun i => ?_⟩
  apply (ha i).mono (Finset.subset_biUnion_of_mem B (Finset.mem_univ _)) _
    (Finset.le_sup (Finset.mem_univ _))
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨i, j⟩, rfl⟩

theorem independent_of_representable (h : ∀ i, Representable (y i))
    (hy : LinearIndependent qbar y) : LinearIndependent Curves.periodField y := by
  obtain ⟨ι, _, x, hx, B, d, ha⟩ := common_data h
  exact independent_of_approximates hx ha hy

theorem independent_of_finite_representable [Module.Finite ℚ F]
    {E : Type} [Field E] [CharZero E] [Algebra E ℂ] (hsub : ProductBound E)
    (h : ∀ i, Representable (y i) F) (hy : LinearIndependent qbar y) :
    LinearIndependent E y := by
  obtain ⟨ι, _, x, hx, B, d, ha⟩ := common_data h
  exact independent_of_finite_approximates hsub hx ha hy

end TruthMines.MahlerPeriods
