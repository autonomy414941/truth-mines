/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Ordered diagonal exponents and the finite-intersection argument -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix
open scoped Classical BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {n : ℕ}

/-- Telescoping an adjacent upper bound only across the specified interval. -/
theorem chamber_adjacent_bound (f : Fin n→ℝ) (C : ℝ) (i j : Fin n) (hij : i ≤ j)
    (h : ∀ a b : Fin n, i ≤ a → b ≤ j → a.val+1=b.val → f a-f b ≤ C) :
    f i-f j ≤ (↑(j.val-i.val):ℝ)*C := by
  generalize he : j.val-i.val=k
  induction k generalizing i j with
  | zero =>
    have e : i=j := by omega
    subst j
    simp
  | succ k ih =>
    let b : Fin n := ⟨j.val-1,by omega⟩
    have hb : i ≤ b := by change i.val ≤ j.val-1; omega
    have hbj : b ≤ j := by change j.val-1 ≤ j.val; omega
    have hb' : b.val+1=j.val := by change j.val-1+1=j.val; omega
    have hdiff : b.val-i.val=k := by change j.val-1-i.val=k; omega
    have hI := ih i b hb (fun a e hia heb hstep=>h a e hia (heb.trans hbj) hstep) hdiff
    have hII := h b j hb le_rfl hb'
    push_cast
    linarith

/-- A chamber has only the fixed amount of reverse variation even
when its allowed lower adjacent bound is negative. -/
theorem chamber_reverse_bound (s : Fin n→ℝ) (c A : ℝ) (hA : 0 ≤ A) (hc : -c ≤ A)
    (hs : ∀ i j : Fin n, i.val+1=j.val → c ≤ s i-s j)
    {i j : Fin n} (hij : i ≤ j) : s j-s i ≤ (n:ℝ)*A := by
  have h := chamber_adjacent_bound (fun i=>-s i) A i j hij
    (fun a b _ _ hab=>by linarith [hs a b hab])
  have hv : (↑(j.val-i.val):ℝ) ≤ n := by exact_mod_cast (show j.val-i.val ≤ n by omega)
  exact (by linarith [h,mul_le_mul_of_nonneg_right hv hA])

private theorem perm_crosses_cut (p : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ a : Fin n, i ≤ a ∧ p a ≤ i := by
  by_contra hn
  push Not at hn
  have hcard := Finset.card_le_card_of_injOn p
    (s:=Finset.Ici i) (t:=Finset.Ioi i)
    (fun a ha=>Finset.mem_Ioi.mpr (hn a (Finset.mem_Ici.mp ha)))
    p.injective.injOn
  rw [Fin.card_Ici,Fin.card_Ioi] at hcard
  omega

/-- An invertible matrix has a nonzero entry matching every row and
column. The statement works over any commutative field. -/
theorem matrix_exists_nonzero_matching {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) (hdet : M.det ≠ 0) :
    ∃ p : Equiv.Perm (Fin n),∀ i,M i (p i) ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hdet
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun p _=>?_
  obtain ⟨i,hi⟩ := hn p.symm
  have h : (∏ j : Fin n,M (p j) j)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ (p.symm i)) (by simpa using hi)
  rw [h,smul_zero]

/-- Comparison of the successive ordered logarithmic modules using a
single nonzero determinant matching. -/
theorem chamber_matching_bound (s t : Fin n→ℝ) (A L : ℝ)
    (hs : ∀ i j : Fin n, i ≤ j → s j-s i ≤ A)
    (ht : ∀ i j : Fin n, i ≤ j → t j-t i ≤ A)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i,-L ≤ t i-s (p i)) :
    ∀ i,s i-t i ≤ L+2*A := by
  intro i
  obtain ⟨a,hia,hai⟩ := perm_crosses_cut p i
  linarith [ht i a hia,hs (p a) i hai,hp a]

/-- Across a large gap, any entry allowed by the cross-chamber
lower bound must be in the upper block. -/
theorem chamber_largeGap_zero {F : Type*} [Zero F]
    (M : Matrix (Fin n) (Fin n) F) (s t : Fin n→ℝ) (A L B : ℝ)
    (hs : ∀ i j : Fin n, i ≤ j → s j-s i ≤ A)
    (hmatch : ∀ i,t i-s i ≤ B)
    (hentry : ∀ i j,M i j ≠ 0 → -L ≤ t i-s j)
    (a b : Fin n) (hgap : L+B+2*A < s a-s b)
    (i j : Fin n) (hi : b ≤ i) (hj : j ≤ a) :
    M i j=0 := by
  by_contra h
  linarith [hs b i hi,hs j a hj,hmatch i,hentry i j h]

/-- A nonzero matrix entry in a block-diagonal unitary across every
large-gap cut has bounded exponent difference. -/
theorem chamber_entry_exponent_bound {F : Type*} [Zero F]
    (W : Matrix (Fin n) (Fin n) F) (s t : Fin n→ℝ) (A B T : ℝ)
    (hT : 0 ≤ T)
    (hs : ∀ i j : Fin n, i ≤ j → s j-s i ≤ A)
    (ht : ∀ i,t i-s i ≤ B)
    (hgap : ∀ a b : Fin n, a.val+1=b.val → T<s a-s b →
      ∀ i j : Fin n, i ≤ a → b ≤ j → W i j=0)
    (i j : Fin n) (hW : W i j ≠ 0) :
    t i-s j ≤ B+max A ((n:ℝ)*T) := by
  by_cases hij : i ≤ j
  · have hdiff := chamber_adjacent_bound s T i j hij fun a b ha hb hab => by
      by_contra h
      exact hW (hgap a b hab (lt_of_not_ge h) i j ha hb)
    have hv : (↑(j.val-i.val):ℝ) ≤ n := by exact_mod_cast (show j.val-i.val ≤ n by omega)
    linarith [ht i, mul_le_mul_of_nonneg_right hv hT, le_max_right A ((n:ℝ)*T)]
  · linarith [ht i, hs j i (le_of_not_ge hij), le_max_left A ((n:ℝ)*T)]

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
