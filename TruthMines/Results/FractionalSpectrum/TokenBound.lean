module

public import TruthMines.Results.FractionalSpectrum.Sparse
public import TruthMines.Results.FractionalSpectrum.Exceptions
public import TruthMines.Results.FractionalSpectrum.InputBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The third moment, replacing output distances by input
distances. The marked kernel, its sparse majorant and the bound on
exceptional projections together give a strict exponential saving. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n a b q : ℕ} {f : Input d a n → Output d b n}

def tokenTerm (f : Input d a n → Output d b n) : Mat (Input d a n) :=
  of fun x y => if Compatible (f x) (f y) then tilt (beta/d) (outer x) (outer y) else 0

def markedTest (f : Input d a n → Output d b n) : Mat (Input d a n) :=
  (blocked a (tensor (test d) n)).submatrix (embed f) (embed f)

theorem token_nonneg (f : Input d a n → Output d b n) (x y : Input d a n) :
    0 ≤ tokenTerm f x y := by
  simp only [tokenTerm,of_apply]
  split
  · unfold tilt
    apply prod_nonneg
    intro i _
    split
    · exact zero_le_one
    · exact div_nonneg beta_pos.le (Nat.cast_nonneg _)
  · exact le_rfl

theorem marked_entry (hf : Reflects f) (x y : Input d a n) :
    tokenTerm f x y ≤ weight f x * markedTest f x y * weight f y := by
  simp only [tokenTerm, markedTest, submatrix_apply, embed, blocked_apply, of_apply, tensor_apply]
  split
  next hc =>
    rw [ite_eq_left (hf x y hc).1]
    unfold weight fine tilt
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod₀ _ (fun i _ => matching_letters f hf hc i)
    intro i _
    split
    · exact zero_le_one
    · exact div_nonneg beta_pos.le (Nat.cast_nonneg _)
  next =>
    have h := zero_le_one.trans (weight_ge f x)
    have h' := zero_le_one.trans (weight_ge f y)
    apply mul_nonneg _ h'
    apply mul_nonneg h
    split
    · exact prod_nonneg fun _ _ => test_nonneg _ _
    · exact le_rfl

theorem marked_bound (hd : 0 < d) (hf : Reflects f) :
    total (tokenTerm f) ≤ (2 * price d)^n * ∑ x, weight f x ^ 2 := by
  have p := blocked_sub ((test_bound hd).power n).1 a
  have h : (sparse f - markedTest f).PosSemidef := p.submatrix (embed f)
  refine le_trans ?_ ((form_le h (weight f)).trans
    (form_row (sparse_symm f) (sparse_nonneg f) (sparse_row f hd) _))
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => marked_entry hf x y

def rate (d : ℕ) : ℝ := width d * rowWeight beta

theorem rate_pos (hd : 0 < d) : 0 < rate d :=
  mul_pos (Nat.cast_pos.mpr (width_pos hd)) (rowWeight_pos beta_pos.le)

theorem saving (hd : 100 ≤ d) : 2*price d*(101/100) ≤ 99/100*rate d := by
  have he : (100 : ℝ) ≤ d := by exact_mod_cast hd
  rw [price, rate, width, rowWeight, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2*d)]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr beta_lb.le) (show (0 : ℝ) ≤ 2*d-1 by linarith)]

theorem token_bound (h : Large d q) (ha : 0 < a) (hf : Reflects f) :
    total (tokenTerm f) ≤ (1+b/(a : ℝ)) * vol d a n * (99/100*rate d)^n := by
  have hp := price_pos h.pos
  refine (marked_bound h.pos hf).trans
    ((mul_le_mul_of_nonneg_left (weight_bound h ha hf) (by positivity)).trans ?_)
  have hv := vol_pos h.pos ha n
  have e := pow_le_pow_left₀ (by positivity) (saving h.size) n
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e
    (by positivity : 0 ≤ (1+b/(a : ℝ))*vol d a n))
  simp only [mul_pow]
  ring

end TruthMines.Results.FractionalSpectrum
