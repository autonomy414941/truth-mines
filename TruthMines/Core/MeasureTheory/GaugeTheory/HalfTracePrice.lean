module

public import TruthMines.Core.MeasureTheory.GaugeTheory.HalfTraceReflection
import Mathlib.Tactic

/-!
# Even trace Hölder by periodic reflection

Each real matrix contributes a power trace of its Gram matrix.
No operator positivity of a half-factor is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace

open Matrix Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def price (m : ℕ) (A : Matrix ι ι ℝ) := trace ((A*Aᵀ)^m)

theorem price_nonneg (m : ℕ) (A : Matrix ι ι ℝ) : 0 ≤ price m A := by
  unfold price
  have ht (k : ℕ) : ((A*Aᵀ)^k)ᵀ = (A*Aᵀ)^k := by simp
  rcases Nat.even_or_odd m with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,pow_add]
    simpa only [ht] using hs_pos ((A*Aᵀ)^k)
  · rw [hk, two_mul, show k+k+1 = k+1+k by omega, pow_add _ (k+1), pow_succ]
    simpa only [transpose_mul, ht, Matrix.mul_assoc] using hs_pos ((A*Aᵀ)^k * A)

theorem price_flip (m : ℕ) (A : Matrix ι ι ℝ) : price m Aᵀ = price m A := by
  have h (k : ℕ) : (Aᵀ*A)^k*Aᵀ = Aᵀ*(A*Aᵀ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ Aᵀ, ih, pow_succ, Matrix.mul_assoc]
  unfold price
  rw [transpose_transpose]
  cases m with
  | zero => rfl
  | succ m =>
    rw [pow_succ, ← Matrix.mul_assoc, h, trace_mul_cycle, pow_succ']

theorem repeat_pair {u : ℕ → Matrix ι ι ℝ} {A B : Matrix ι ι ℝ} (m : ℕ)
    (he : ∀ i < m, u (2*i) = A) (ho : ∀ i < m, u (2*i+1) = B) :
    chain u (2*m) = (A*B)^m := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,chain_succ,chain_succ,
      he m (by omega), ho m (by omega),
      ih (fun i hi => he i (by omega)) (fun i hi => ho i (by omega)),
      pow_succ,Matrix.mul_assoc]

variable {m : ℕ} [NeZero m]

theorem uniform (A : Matrix ι ι ℝ) :
    cycle (homAltWord (M := m) Matrix.transpose A) = price m A := by
  unfold cycle price
  apply congrArg Matrix.trace
  apply repeat_pair
  · intro i hi
    simp only [atNat,homAltWord,ZMod.val_natCast_of_lt (show 2*i < 2*m by omega),
      ite_eq_left (show (2*i)%2=0 by omega)]
  · intro i hi
    simp only [atNat,homAltWord,ZMod.val_natCast_of_lt (show 2*i+1 < 2*m by omega),
      ite_eq_right (show ¬(2*i+1)%2=0 by omega)]

theorem holder (u : ZMod (2*m) → Matrix ι ι ℝ) :
    |cycle u| ^ (2*m) ≤ ∏ i, price m (u i) := by
  simpa only [uniform] using periodic u

theorem cap (u : ZMod (2*m) → Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, price m (u i) ≤ c) : |cycle u| ≤ c := by
  have hm := NeZero.pos m
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hc (show 2*m ≠ 0 by omega)).mp
  have hx := prod_le_prod₀ (s := univ) (fun i _ => price_nonneg m (u i))
    (fun i _ => h i)
  rw [prod_const, card_univ, ZMod.card] at hx
  exact (holder u).trans hx

end TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace
