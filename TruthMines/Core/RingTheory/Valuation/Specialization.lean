-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702ba), Transcendence/Deep/RZ/Cut.lean.
-- Applied the coefficient normalization to specialization in a residue field.
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Eval.Algebra

/-!
# Specializing algebraic relations in a valuation ring

An equation can reduce to the zero polynomial. Normalize by one coefficient
of maximal valuation size before specializing. No integrality assumption on
the coefficients of the given equation is needed.
-/

public section
noncomputable section

namespace TruthMines.Core.Valuation

open Polynomial IsLocalRing
variable {K L : Type*} [Field K] [Field L]

lemma normalize_family (V : ValuationSubring K) {ι : Type*} (s : Finset ι)
    (f : ι → K) (h : ∃ i ∈ s, f i ≠ 0) :
    ∃ c : K, (∀ i ∈ s, c * f i ∈ V) ∧ ∃ i ∈ s, c * f i = 1 := by
  obtain ⟨i, hi, h0⟩ := h
  obtain ⟨j, hj, g⟩ := s.exists_max_image (fun k => V.valuation (f k)) ⟨i, hi⟩
  have hn : f j ≠ 0 := by
    obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (g i hi)
    intro e
    exact h0 (by rw [← ha, e, mul_zero])
  refine ⟨_, ?_, j, hj, inv_mul_cancel₀ hn⟩
  intro k hk
  obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (g k hk)
  rw [← ha, mul_left_comm, inv_mul_cancel₀ hn, mul_one]
  exact a.2

theorem algebraic_residue [Algebra K L] (V : ValuationSubring L)
    (F : Subfield (ResidueField V))
    (hf : ∀ a : K, ∀ h : algebraMap K L a ∈ V, residue V ⟨_,h⟩ ∈ F)
    {x : V} (hx : IsAlgebraic K (x : L)) :
    IsAlgebraic F (residue V x) := by
  obtain ⟨p,hp,e⟩ := hx
  rw [aeval_eq_sum_range] at e
  let s := Finset.range (p.natDegree + 1)
  obtain ⟨a,ha,i,hi,hi'⟩ := normalize_family (V.comap (algebraMap K L)) s p.coeff
    ⟨p.natDegree, by simp [s], leadingCoeff_ne_zero.mpr hp⟩
  let b (j : s) : V := ⟨_,ValuationSubring.mem_comap.mp (ha j j.2)⟩
  have hb : ∑ j : s, b j * x ^ (j : ℕ) = 0 := by
    apply Subtype.ext
    change V.subtype (∑ j : s, b j * x ^ (j : ℕ)) = V.subtype 0
    simp only [map_sum,map_mul,map_pow,map_zero]
    have he (j : s) : V.subtype (b j) = algebraMap K L (a * p.coeff j) := rfl
    have he' : V.subtype x = (x : L) := rfl
    simp only [he, he', map_mul]
    simp only [Algebra.smul_def] at e
    rw [← Finset.sum_attach s (fun j => algebraMap K L (p.coeff j) * (x : L) ^ j)] at e
    simp only [Finset.attach_eq_univ] at e
    simp only [mul_assoc, ← Finset.mul_sum,e,mul_zero]
  let d (j : s) : F := ⟨_,hf _ (ValuationSubring.mem_comap.mp (ha j j.2))⟩
  refine ⟨∑ j : s, C (d j) * X ^ (j : ℕ),?_,?_⟩
  · have hi'' : d ⟨i,hi⟩ = 1 := by
      have hb' : b ⟨i,hi⟩ = 1 := Subtype.ext (by
        change algebraMap K L (a * p.coeff i) = 1
        rw [hi',map_one])
      apply Subtype.ext
      change residue V (b ⟨i,hi⟩) = 1
      rw [hb',map_one]
    intro he
    have hc := congrArg (fun q : F[X] => q.coeff i) he
    have heq (j : s) : i = j.val ↔ (⟨i,hi⟩ : s) = j := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    simp [finsetSum_coeff,heq,hi''] at hc
  · have hd (j : s) : algebraMap F (ResidueField V) (d j) = residue V (b j) := rfl
    simpa only [map_sum,map_mul,map_pow,map_zero,aeval_C,aeval_X,hd] using congrArg (residue V) hb

end TruthMines.Core.Valuation
