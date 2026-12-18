module

public import TruthMines.MahlerPeriods.PrefixErrors
public import TruthMines.MahlerPeriods.FiniteCoefficients
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Disjointness for a class with logarithmic prefix errors

The word approximating a number may change with the prefix length.
Every finite set of generators lies in one approximation field. We
can choose a different sampling for each such finite set.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Finset Module

namespace Digits

/-- At every sufficiently large prefix length N some word of linear
complexity agrees with the digits up to at most R log N changes. -/
def LogErrors (b : ℕ) (x : ℝ) (K R : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ d : ℕ → ℤ, (∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) ∧
    PrefixBound d N K ∧ (distance b x d N : ℝ) ≤ R * Real.log N

/-- A generator of the field allowing logarithmic changes. -/
def approximated (z : ℂ) : Prop :=
  ∃ (b K R : ℕ) (x : ℝ), 1 < b ∧ LogErrors b x K R ∧ (x : ℂ) = z

theorem LogErrors.comparison {b K R : ℕ} {x : ℝ} (h : LogErrors b x K R) (hb : 1 < b) :
    ∀ᶠ N in atTop, ∃ y : ℝ, LinearBound b y (K + 1) ∧
      (hamming b x y N : ℝ) ≤ R * Real.log N := by
  filter_upwards [h] with N hN
  obtain ⟨d,hd,hc,he⟩ := hN
  obtain ⟨y,hy,he'⟩ := PrefixBound.realize hc hb hd x
  exact ⟨y,hy,by rw [he']; exact he⟩

theorem finite_sampling_over (s : Finset ℂ) (hs : ∀ z ∈ s, approximated z) :
    ∃ _ : Sampling, ∀ z ∈ s, z ∈ finiteApproximationField := by
  classical
  have hh (i : s) := hs i.val i.property
  unfold approximated at hh
  choose b K R x hb h he using hh
  have hg : ∃ᶠ N in atTop, ∃ y : s → ℝ, (∀ i, LinearBound (b i) (y i) (K i + 1)) ∧
      ((∑ i, hamming (b i) (x i) (y i) N : ℕ) : ℝ) ≤ (∑ i, R i : ℕ) * Real.log N := by
    apply Eventually.frequently
    filter_upwards [eventually_all.mpr (fun i => (h i).comparison (hb i))] with N hN
    choose y hy hy' using hN
    refine ⟨y, hy, ?_⟩
    rw [Nat.cast_sum, Nat.cast_sum, sum_mul]
    exact sum_le_sum fun i _ => hy' i
  obtain ⟨σ, hσ⟩ := simultaneous_over ⊥ (K := fun i => K i + 1) hb hg
  refine ⟨σ, fun z hz => ?_⟩
  let i : s := ⟨z, hz⟩
  rw [← show (x i : ℂ) = z from he i]
  exact FiniteRep.mem ⟨⊥, inferInstance, (hσ i).1⟩

theorem finite_sampling (s : Finset ℂ) (hs : ∀ z ∈ s, approximated z) :
    ∃ _ : Sampling, ∀ z ∈ s, z ∈ approximationField := by
  obtain ⟨σ, hσ⟩ := finite_sampling_over s hs
  exact ⟨σ, fun z hz => finiteApproximationField_le (hσ z hz)⟩

end Digits

/-- Adjoin all expansions within logarithmic distance of linear
complexity in at least one base. -/
def logErrorsField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | Digits.approximated z}

private theorem generators_sampling {A : IntermediateField qbar ℂ}
    (s : Finset ℂ) (hs : (s : Set ℂ) ⊆ (A : Set ℂ) ∪ {z | Digits.approximated z}) :
    ∃ _ : Sampling, ∀ z ∈ s, z ∈ A ⊔ finiteApproximationField := by
  classical
  obtain ⟨σ, hσ⟩ := Digits.finite_sampling_over (s.filter Digits.approximated)
    fun _ hz => (mem_filter.mp hz).2
  refine ⟨σ, fun z hz => ?_⟩
  rcases hs hz with h | h
  · exact (show A ≤ A ⊔ finiteApproximationField from le_sup_left) h
  · exact (show finiteApproximationField ≤ A ⊔ finiteApproximationField from le_sup_right)
      (hσ _ (mem_filter.mpr ⟨hz, h⟩))

/-- To sample finitely many elements of a generated field together, it
suffices to sample finitely many generators together. -/
theorem sampling_adjoin {S : Set ℂ} (M : Sampling → IntermediateField qbar ℂ)
    (h : ∀ s : Finset ℂ, (s : Set ℂ) ⊆ S → ∃ σ : Sampling, ∀ z ∈ s, z ∈ M σ)
    {I : Type} [Fintype I] (v : I → ℂ) (hv : ∀ i, v i ∈ IntermediateField.adjoin qbar S) :
    ∃ σ : Sampling, ∀ i, v i ∈ M σ := by
  classical
  choose T hT he using fun i => IntermediateField.exists_finset_of_mem_adjoin (hv i)
  let s := univ.biUnion T
  have hs : (s : Set ℂ) ⊆ S := by
    intro z hz
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hz
    exact hT i hi
  obtain ⟨σ, hσ⟩ := h s hs
  refine ⟨σ, fun i => ?_⟩
  apply IntermediateField.adjoin_le_iff.mpr _ (he i)
  exact fun z hz => hσ _ (mem_biUnion.mpr ⟨i, mem_univ i, hz⟩)

theorem values_sampling {A : IntermediateField qbar ℂ}
    {I : Type} [Fintype I] (v : I → ℂ)
    (hv : ∀ i, v i ∈ A ⊔ logErrorsField) :
    ∃ _ : Sampling, ∀ i, v i ∈ A ⊔ finiteApproximationField := by
  classical
  let S : Set ℂ := (A : Set ℂ) ∪ {z | Digits.approximated z}
  have hl : A ⊔ logErrorsField = IntermediateField.adjoin qbar S := by
    unfold S
    rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self]
    rfl
  simp only [hl] at hv
  exact sampling_adjoin (fun σ => A ⊔ @finiteApproximationField σ)
    (generators_sampling (A := A)) v hv

/-- The prefix-error field can be adjoined to any field lying in
every approximation field, preserving disjointness from periods. -/
theorem with_logErrorsField {A : IntermediateField qbar ℂ}
    (hA : ∀ _ : Sampling, A ≤ approximationField) :
    (A ⊔ logErrorsField).LinearDisjoint Curves.periodField := by
  let L := A ⊔ logErrorsField
  let e := Free.chooseBasis qbar L
  apply IntermediateField.LinearDisjoint.of_basis_left e
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let v (i : s) : ℂ := (e i.val : ℂ)
  obtain ⟨σ, hσ⟩ := values_sampling (A := A) v (fun i => (e i.val).property)
  apply period_linearIndependent (fun i => sup_le (hA σ) finiteApproximationField_le (hσ i))
  exact (e.linearIndependent.map' L.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).comp (fun i : s => i.val) Subtype.val_injective

end TruthMines.MahlerPeriods
