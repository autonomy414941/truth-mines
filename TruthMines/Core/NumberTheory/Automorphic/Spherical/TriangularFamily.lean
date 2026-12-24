/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Finset.Max

/-!
# Triangular basis extraction for the Cartan monomials

This serves the native Satake proof: lower labels need only have a strictly
smaller natural height. The label set itself is not assumed to be finite.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators

noncomputable section

variable {F L : Type*} [Field F] (p : L → L →₀ F) (height : L → ℕ)

theorem triangular_linearIndependent (hdiag : ∀ i, p i i ≠ 0)
    (hlt : ∀ i j, j ≠ i → p i j ≠ 0 → height j < height i) :
    LinearIndependent F p := by
  classical
  rw [linearIndependent_iff]
  intro l h
  by_contra hn
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image l.support height (Finsupp.support_nonempty_iff.mpr hn)
  have hc := congrArg (fun f : L →₀ F => f i) h
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply] at hc
  have eAll : (∑ j ∈ l.support, (l j • p j) i) = l i * p i i := by
    rw [Finset.sum_eq_single i]
    · rfl
    · intro j hj hji
      have hz : p j i = 0 := by
        by_contra hnonzero
        exact (not_lt_of_ge (hmax j hj)) (hlt j i hji.symm hnonzero)
      simp [hz]
    · exact fun hn => (hn hi).elim
  rw [eAll] at hc
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) (hdiag i) hc

theorem triangular_span_eq_top (hdiag : ∀ i, p i i ≠ 0)
    (hlt : ∀ i j, j ≠ i → p i j ≠ 0 → height j < height i) :
    Submodule.span F (Set.range p) = ⊤ := by
  classical
  let S := Submodule.span F (Set.range p)
  have easy (i : L) (a : F) (h : Finsupp.single i 1 ∈ S) : Finsupp.single i a ∈ S := by
    simpa [Finsupp.smul_single] using S.smul_mem a h
  have oneMem (m : ℕ) : ∀ i : L, height i = m → Finsupp.single i 1 ∈ S := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi
      have hp : p i ∈ S := Submodule.subset_span ⟨i,rfl⟩
      have hsi : i ∈ (p i).support := Finsupp.mem_support_iff.mpr (hdiag i)
      let T := (p i).support.erase i
      let q := ∑ j ∈ T, Finsupp.single j (p i j)
      have hq : q ∈ S := by
        refine Submodule.sum_mem S (fun j hj => ?_)
        obtain ⟨hj',hjS⟩ := Finset.mem_erase.mp hj
        have ht : height j < m := by
          rw [← hi]
          exact hlt i j hj' (Finsupp.mem_support_iff.mp hjS)
        exact easy j (p i j) (ih (height j) ht j rfl)
      have he : q + Finsupp.single i (p i i) = p i :=
        (Finset.sum_erase_add _ _ hsi).trans (Finsupp.sum_single (p i))
      have hfi : Finsupp.single i (p i i) ∈ S := by
        have eh : Finsupp.single i (p i i) = p i - q :=
          eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using he)
        rw [eh]
        exact S.sub_mem hp hq
      simpa [Finsupp.smul_single,inv_mul_cancel₀ (hdiag i)] using S.smul_mem (p i i)⁻¹ hfi
  change S = ⊤
  apply eq_top_iff.mpr
  intro f _
  rw [← Finsupp.sum_single f,Finsupp.sum]
  exact Submodule.sum_mem S (fun i _ => easy i (f i) (oneMem (height i) i rfl))

/-- The triangular family has no hidden finite-rank hypothesis. -/
def triangularBasis (hdiag : ∀ i, p i i ≠ 0)
    (hlt : ∀ i j, j ≠ i → p i j ≠ 0 → height j < height i) :
    Module.Basis L F (L →₀ F) :=
  Module.Basis.mk (triangular_linearIndependent p height hdiag hlt)
    (by rw [triangular_span_eq_top p height hdiag hlt])

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
