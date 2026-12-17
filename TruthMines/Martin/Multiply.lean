module

public import TruthMines.Martin.Relative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Multiplication of binary series and reduction to finite prefixes -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin

variable {n : ℕ}


abbrev Stream := ℕ → Bit

def cut (n : ℕ) (x : Stream) : Word n := fun i => x i.val

def shift (r : ℕ) (x : Stream) : Stream := fun k => if r ≤ k then x (k-r) else 0
def monomial (r : ℕ) : Stream := fun k => if k = r then 1 else 0

def conv (a x : Word n) : Word n := fun k => ∑ i, a i * lag i.val x k
def mult (a x : Stream) : Stream := fun k => ∑ i ∈ Finset.range (k+1), a i * x (k-i)

theorem cut_shift (n t : ℕ) (x : Stream) : cut n (shift t x) = lag t (cut n x) := by
  ext i
  simp [cut,shift,lag]

theorem cut_mult (n : ℕ) (a x : Stream) : cut n (mult a x) = conv (cut n a) (cut n x) := by
  funext k
  let f (i : ℕ) := if i ≤ k.val then a i * x (k.val-i) else (0 : Bit)
  have he : ∑ i ∈ Finset.range (k.val+1), a i * x (k.val-i) = ∑ i ∈ Finset.range n, f i := by
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono k.isLt) ?_)
    · exact Finset.sum_congr rfl fun i hi => by
        simp [f,Nat.le_of_lt_succ (Finset.mem_range.mp hi)]
    · intro i _ hi
      simp only [Finset.mem_range] at hi
      simp [f,show ¬i ≤ k.val by omega]
  change ∑ i ∈ Finset.range (k.val+1), a i * x (k.val-i) = _
  rw [he, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val ≤ k.val <;> simp [lag,cut,h,f]

theorem lag_add (t : ℕ) (x y : Word n) : lag t (x+y) = lag t x + lag t y := by
  funext i
  by_cases h : t ≤ i.val <;> simp [lag,h]

theorem conv_zero (x : Word n) : conv 0 x = 0 := by ext; simp [conv]

theorem conv_add (a b x : Word n) : conv (a+b) x = conv a x + conv b x := by
  ext
  simp [conv,add_mul,Finset.sum_add_distrib]

theorem conv_unit (x : Word n) (r : ℕ) : conv (unitWord n r) x = lag r x := by
  funext k
  by_cases h : r < n
  · rw [conv, Finset.sum_eq_single (⟨r,h⟩ : Fin n)]
    · simp [unitWord]
    · intro i _ hi
      simp [unitWord,show i.val ≠ r from fun e => hi (Fin.ext e)]
    · simp
  · simp [conv,unitWord,lag,show ∀ i : Fin n, i.val ≠ r by intro i; omega,
      show ¬r ≤ k.val by omega]

theorem conv_one (a : Word n) : conv a (unitWord n 0) = a := by
  funext k
  rw [conv,Finset.sum_eq_single k]
  · simp [lag,unitWord]
  · intro j _ hj
    unfold lag
    split
    · simp [unitWord, show k.val-j.val ≠ 0 by omega]
    · simp
  · simp

theorem conv_lag (a x : Word n) (t : ℕ) : conv (lag t a) x = lag t (conv a x) := by
  funext k
  let d : Word n := fun i => lag i.val x k
  have hh : conv (lag t a) x k = ∑ i, adv t d i * a i := by
    rw [← lag_adj]
    simp only [conv,d,mul_comm]
  rw [hh]
  conv_rhs => unfold lag
  split
  next h =>
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    congr 1
    unfold d adv lag
    simp only
    split_ifs <;> try rfl
    all_goals try omega
    exact congrArg x (Fin.ext (by simp; omega))
  next h =>
    apply Finset.sum_eq_zero
    intro i _
    have hz : adv t d i = 0 := by
      unfold d adv lag
      simp only
      split_ifs <;> try rfl
      all_goals try omega
    rw [hz,zero_mul]

end TruthMines.Martin
