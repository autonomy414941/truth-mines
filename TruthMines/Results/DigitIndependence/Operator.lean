module

public import TruthMines.Results.DigitIndependence.Laurent
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Common differential equations over finite Hahn sums

The iterates of a finite tuple in an algebraic extension of the base
field lie in a space of finite dimension over that base. A single
dependence, with denominators cleared, works on the whole tuple.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence.Series

open HahnSeries
open scoped Classical

variable {K : Type} [Field K] [Algebra ℝ K]

/-- A nonzero differential operator in the Euler derivative. -/
structure Op (K : Type) [Field K] where
  n : ℕ
  p : Fin n → K⟦ℝ⟧
  finite : ∀ i, (p i).support.Finite
  nonzero : ∃ i, p i ≠ 0

def Op.act (A : Op K) : K⟦ℝ⟧ →ₗ[K] K⟦ℝ⟧ :=
  ∑ i, A.p i • iter i.val

theorem Op.apply (A : Op K) (x : K⟦ℝ⟧) :
    A.act x = ∑ i, A.p i * iter i.val x := by
  simp only [act, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

variable [CharZero K] (L : IntermediateField (base K) K⟦ℝ⟧) [FiniteDimensional (base K) L]

theorem annihilator {ι : Type} [Fintype ι] (f : ι → K⟦ℝ⟧) (hf : ∀ j, f j ∈ L) :
    ∃ A : Op K, ∀ j, A.act (f j) = 0 := by
  let m := Module.finrank (base K) (ι → L) + 1
  let v (i : Fin m) (j : ι) : L := ⟨_, iter_mem L (hf j) i.val⟩
  have hn : ¬ LinearIndependent (base K) v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact (Nat.not_succ_le_self _) this
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨d,hd,h0,hm⟩ := clear_list (R := finiteSums K)
    (u := fun i => (g i).1) (fun i => (g i).2)
  have hi' : (g i).1 ≠ 0 := fun h => hi (Subtype.ext h)
  let A : Op K := ⟨m,fun i => d * (g i).1, hm, i, mul_ne_zero h0 hi'⟩
  refine ⟨A, fun j => ?_⟩
  have h := congrArg (fun w : ι → L => L.val (w j)) hg
  simp only [Finset.sum_apply, map_sum, Pi.zero_apply, map_zero,
    Algebra.smul_def] at h
  rw [A.apply]
  change ∑ i, d * (g i).1 * iter i.val (f j) = _
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ h

end TruthMines.DigitIndependence.Series
