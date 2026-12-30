module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Sequences

/-!
# Finite sums of shifted blocks

A table of blocks is fixed once and for all, while the number of shifts
and the marked places are allowed to depend on the precision. Extract
one finite set of shifts for all approximants at a given precision.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Filter
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable {K A B D : Type} [Field K] [NumberField K] [Sampling]

def shiftedBy (S : Submonoid (ℕ → K)) (x : A → ℕ → K) : Submodule K (ℕ → K) :=
  Submodule.span K {y | ∃ a t, t ∈ S ∧ x a * t = y}

omit [NumberField K] [Sampling] in
theorem mem_shiftedBy {S : Submonoid (ℕ → K)} (x : A → ℕ → K) (a : A)
    {t : ℕ → K} (ht : t ∈ S) : x a * t ∈ shiftedBy S x :=
  Submodule.subset_span ⟨a,t,ht,rfl⟩

def shifted (x : A → ℕ → K) : Submodule K (ℕ → K) := shiftedBy (shifts K) x

theorem shiftedBy_le {S : Submonoid (ℕ → K)} (hS : S ≤ shifts K) (x : A → ℕ → K) :
    shiftedBy S x ≤ shifted x := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,t,ht,rfl⟩
  exact mem_shiftedBy x a (hS ht)

theorem mem_shifted (x : A → ℕ → K) (a : A) {t : ℕ → K} (ht : t ∈ shifts K) :
    x a * t ∈ shifted x := Submodule.subset_span ⟨a,t,ht,rfl⟩

theorem block_mem (x : A → ℕ → K) (a : A) : x a ∈ shifted x := by
  simpa using mem_shifted x a (shifts K).one_mem

theorem shifted_mono {x : A → ℕ → K} {y : B → ℕ → K} (h : ∀ a, ∃ b, y b = x a) :
    shifted x ≤ shifted y := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,t,ht,rfl⟩
  obtain ⟨b,hb⟩ := h a
  rw [← hb]
  exact mem_shifted y b ht

theorem shifted_mul {x : A → ℕ → K} {y : B → ℕ → K} {p q : ℕ → K}
    (hp : p ∈ shifted x) (hq : q ∈ shifted y) :
    p * q ∈ shifted (fun i : A × B => x i.1 * y i.2) := by
  let W := shifted (fun i : A × B => x i.1 * y i.2)
  change p * q ∈ W
  induction hp using Submodule.span_induction with
  | zero => rw [zero_mul]; exact W.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact W.add_mem ha hb
  | smul a b _ h => rw [smul_mul_assoc]; exact W.smul_mem a h
  | mem _ h =>
    obtain ⟨a,u,hu,rfl⟩ := h
    induction hq using Submodule.span_induction with
    | zero => rw [mul_zero]; exact W.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact W.add_mem ha hb
    | smul a b _ h => rw [mul_smul_comm]; exact W.smul_mem a h
    | mem _ h =>
      obtain ⟨b,v,hv,rfl⟩ := h
      rw [mul_mul_mul_comm]
      exact mem_shifted _ (a,b) ((shifts K).mul_mem hu hv)

omit [NumberField K] [Sampling] in
theorem finite_shifts {S : Submonoid (ℕ → K)} [Fintype D] (x : A → ℕ → K) (p : D → ℕ → K)
    (hp : ∀ k, p k ∈ shiftedBy S x) :
    ∃ (R : Type) (_ : Fintype R) (s : R → ℕ → K), (∀ r, s r ∈ S) ∧
      ∀ k, p k ∈ Submodule.span K (Set.range fun i : A × R => x i.1 * s i.2) := by
  choose T hT hm using fun k => Submodule.mem_span_finite_of_mem_span (hp k)
  let R := (k : D) × T k
  choose a t ht h using fun i : R => hT i.1 i.2.property
  refine ⟨R,inferInstance,t,ht,fun k => Submodule.span_mono ?_ (hm k)⟩
  intro y hy
  let i : R := ⟨k,y,hy⟩
  exact ⟨(a i,i),h i⟩

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
