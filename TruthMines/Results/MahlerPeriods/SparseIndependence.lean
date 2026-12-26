module

public import TruthMines.Results.MahlerPeriods.SparsePolynomials
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Independence of arbitrary disjoint subseries

Pass the integer lower bound to the limit before extending scalars
and removing the finiteness hypothesis.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Gaps

open Core.NumberTheory.Transcendence Finset Filter Topology MvPolynomial

variable {I : Type} {A : I → Set ℕ} {q b : ℕ}

private theorem finite_independent [Fintype I] (hq : 1 < q) (hb : 1 < b)
    (hi : ∀ i, (A i).Infinite) (ha : Pairwise fun i j => Disjoint (A i) (A j)) :
    AlgebraicIndependent ℤ (fun i => sparseValue q b (A i)) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  have ht := nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hne)
  obtain ⟨S, hS⟩ := eventual_bound hq hb hi ha ht p.coeff (fun _ hm => mem_support_iff.mp hm)
  have he : (∑ l ∈ p.support, (p.coeff l : ℂ) *
      (l.prod fun i n => sparseValue q b (A i) ^ n)) = 0 := by
    rw [p.as_sum] at hp
    simpa only [map_sum, aeval_monomial, algebraMap_int_eq, Int.coe_castRingHom] using hp
  have hl : Tendsto (fun H => ∑ l ∈ p.support, (p.coeff l : ℂ) *
        (l.prod fun i n => partialSum q b (A i) H ^ n)) atTop (𝓝 (0 : ℂ)) := by
    rw [← he]
    apply tendsto_finsetSum
    intro l _
    apply Tendsto.const_mul
    apply tendsto_finsetProd
    intro i _
    exact (tendsto_partialSum hq hb (A i)).pow _
  have := ge_of_tendsto (hl.const_mul ((b : ℂ) ^ S)).norm hS
  norm_num at this

theorem independent (hq : 1 < q) (hb : 1 < b)
    (hi : ∀ i, (A i).Infinite) (ha : Pairwise fun i j => Disjoint (A i) (A j)) :
    AlgebraicIndependent qbar (fun i => sparseValue q b (A i)) := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  apply AlgebraicIndependent.extendScalars (R := ℚ)
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  apply algebraicIndependent_of_finite_type
  intro t ht
  let _ := ht.fintype
  exact finite_independent hq hb (A := fun i : t => A i.val) (fun i => hi i.val)
    (fun _ _ hij => ha (mt Subtype.ext hij))

end TruthMines.MahlerPeriods.Gaps
