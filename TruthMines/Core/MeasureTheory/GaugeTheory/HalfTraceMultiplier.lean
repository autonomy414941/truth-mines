module

public import TruthMines.Core.MeasureTheory.GaugeTheory.HalfTraceInsert
import Mathlib.Tactic

/-!
# Signed spectral multipliers in a thermal word

The diagonal multiplier may change from face to face and from one
layer to the next. Use one dual trace and a sign replacement to
remove a contraction without assuming positivity of a mixed trace.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace

open Matrix Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem maximize (X R : Matrix ι ι ℝ) (d : ι → ℝ)
    (h : ∀ i, |d i| ≤ 1) :
    ∃ e : ι → ℝ, (∀ i, e i * e i = 1) ∧
      trace (X * diagonal d * R) ≤ trace (X * diagonal e * R) := by
  let e := fun i => if 0 ≤ (R*X) i i then (1:ℝ) else -1
  refine ⟨e,fun i => ?_,?_⟩
  · unfold e
    split <;> norm_num
  rw [trace_mul_cycle,trace_mul_cycle X (diagonal e)]
  simp only [trace,diag_apply,mul_diagonal]
  apply sum_le_sum
  intro i _
  unfold e
  split
  next h₁ => exact mul_le_mul_of_nonneg_left (abs_le.mp (h i)).2 h₁
  next h₁ => exact mul_le_mul_of_nonpos_left (abs_le.mp (h i)).1 (le_of_not_ge h₁)

theorem price_sign (m : ℕ) (X : Matrix ι ι ℝ) (e : ι → ℝ)
    (h : ∀ i, e i * e i = 1) :
    price m (X * diagonal e) = price m X := by
  have hh : diagonal e * diagonal e = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [h,diagonal_one]
  unfold price
  rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc X,hh,
    Matrix.mul_one]

theorem contract (m : ℕ) [NeZero m] (X : Matrix ι ι ℝ) (d : ι → ℝ)
    (h : ∀ i, |d i| ≤ 1) :
    price m (X * diagonal d) ≤ price m X := by
  obtain ⟨e,he,ht⟩ := maximize X (remainder m (X*diagonal d)) d h
  exact (replacement ((cost_rem _).trans_le ht)).trans_eq (price_sign _ _ _ he)

theorem fold_steps (u : ℕ → Matrix ι ι ℝ) (k : ℕ) :
    chain u (2*k) = chain (fun i => u (2*i) * u (2*i+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,chain_succ,chain_succ,ih,chain_succ _ k,
      Matrix.mul_assoc]

def letters (m : ℕ) [NeZero m] (X : ℕ → Matrix ι ι ℝ) (d : ℕ → ι → ℝ)
    (t : ZMod (2*m)) :=
  if t.val%2=0 then X (t.val/2) * diagonal (d (t.val/2)) else (X (t.val/2+1))ᵀ

theorem thermal (m : ℕ) [NeZero m] (X : ℕ → Matrix ι ι ℝ) (d : ℕ → ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hX : ∀ i ≤ m, price m (X i) ≤ c)
    (h : ∀ i < m, ∀ j, |d i j| ≤ 1) :
    |trace (chain (fun i => X i * diagonal (d i) * (X (i+1))ᵀ) m)| ≤ c := by
  have hb (t : ZMod (2*m)) : price m (letters m X d t) ≤ c := by
    have ht := ZMod.val_lt t
    rw [letters]
    split
    · exact (contract _ _ _ (h _ (by omega))).trans (hX _ (by omega))
    rw [price_flip]
    exact hX _ (by omega)
  have hh := cap (letters m X d) hc hb
  rw [cycle,fold_steps] at hh
  have he : chain (fun i => X i * diagonal (d i) * (X (i+1))ᵀ) m =
      chain (fun i => atNat (letters m X d) (2*i) *
        atNat (letters m X d) (2*i+1)) m := by
    apply congr_chain
    intro i hi
    simp only [atNat,letters,ZMod.val_natCast_of_lt (show 2*i < 2*m by omega),
      ZMod.val_natCast_of_lt (show 2*i+1 < 2*m by omega),
      ite_eq_left (show (2*i)%2=0 by omega),ite_eq_right (show ¬(2*i+1)%2=0 by omega),
      show (2*i)/2=i by omega,show (2*i+1)/2=i by omega]
  rwa [he]

end TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace
