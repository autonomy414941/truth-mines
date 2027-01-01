module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Weighted
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiate the pair count. The term for a marked coordinate
counts every rectangle forced at that coordinate, with the original
weight on the remaining coordinates. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.StrictCircle

variable {n : ℕ} {z : ℝ}

def marked (s t : Finset (Vec n)) (f g : Scores n) (z : ℝ) (i : Fin n) (x y : Vec n) :=
  event s t x y * ((∏ j ∈ univ.erase i, weight z (x j) (y j) (f x j) (g y j)) *
    flag (Miss (x i) (y i) (f x i) (g y i)))

def contribution (s t : Finset (Vec n)) (f g : Scores n) (z : ℝ) (i : Fin n) :=
  totalPairs (marked s t f g z i)

theorem marked_nonneg (s t : Finset (Vec n)) (f g : Scores n) (hz : 0 ≤ z)
    (i : Fin n) (x y : Vec n) : 0 ≤ marked s t f g z i x y :=
  mul_nonneg (event_nonneg _ _ _ _)
    (mul_nonneg (prod_nonneg fun _ _ => weight_nonneg hz _ _ _ _) (flag_nonneg _))

private theorem weight_deriv (a b : Site) (u v z : ℝ) :
    HasDerivAt (fun w => weight w a b u v) (flag (Miss a b u v)) z := by
  simpa only [one_mul,weight] using
    (((hasDerivAt_id' z).mul_const (flag (Miss a b u v))).const_add (flag (Close a b)))

private theorem term_deriv (s t : Finset (Vec n)) (f g : Scores n) (z : ℝ) (x y : Vec n) :
    HasDerivAt (fun w => term s t f g w x y) (∑ i, marked s t f g z i x y) z := by
  have p := HasDerivAt.fun_finsetProd (u := univ)
    (f := fun i w => weight w (x i) (y i) (f x i) (g y i))
    (f' := fun i => flag (Miss (x i) (y i) (f x i) (g y i)))
    (fun _ _ => weight_deriv _ _ _ _ z)
  simpa only [term,marked,smul_eq_mul,mul_sum] using p.const_mul (event s t x y)

theorem pair_deriv (s t : Finset (Vec n)) (f g : Scores n) (z : ℝ) :
    HasDerivAt (pairsAt s t f g) (∑ i, contribution s t f g z i) z := by
  unfold contribution
  rw [← totalPairs_sum]
  exact (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
    term_deriv s t f g z x y).div_const _

private theorem skipped (i : Fin (n+1)) (h : Fin (n+1) → ℝ) :
    ∏ j ∈ univ.erase i, h j = ∏ j, h (i.succAbove j) := by
  let k := fun j => if i = j then (1 : ℝ) else h j
  have p : ∏ j ∈ univ.erase i, h j = ∏ j, k j := by
    rw [← mul_prod_erase univ k (mem_univ i),show k i = 1 by simp [k],one_mul]
    exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1.symm).symm
  rw [p,Fin.prod_univ_succAbove _ i]
  simp [k,Ne.symm (Fin.succAbove_ne _ _)]

variable {s t : Finset (Vec (n+1))} {f g : Scores (n+1)} {i : Fin (n+1)}
    {a b : Site} {u v : Finset (Vec n)}

private theorem drop_one (hz : 0 ≤ z) (h : Forced s t f g i a b u v) (x y : Vec n) :
    term u v (trim f i a) (trim g i b) z x y ≤
      marked s t f g z i (ins i a x) (ins i b y) := by
  by_cases hx : x ∈ u
  · by_cases hy : y ∈ v
    · have p := h.2.2 x hx y hy
      unfold score at p
      rw [marked, skipped]
      simp only [ins_at,ins_off,term,event,bit_slice,trim]
      simp [bit,hx,hy,h.1 hx,h.2.1 hy,flag,p]
    simpa [term,event,bit,hy] using marked_nonneg s t f g hz i (ins i a x) (ins i b y)
  simpa [term,event,bit,hx] using marked_nonneg s t f g hz i (ins i a x) (ins i b y)

theorem forced_le (hz : 0 ≤ z) (h : Forced s t f g i a b u v) :
    pairsAt u v (trim f i a) (trim g i b) z ≤ 15 * contribution s t f g z i := by
  rw [contribution,totalPairs_ins _ i, mul_div_cancel₀ _ (by norm_num : (15 : ℝ) ≠ 0)]
  let H := fun c d => totalPairs fun x y => marked s t f g z i (ins i c x) (ins i d y)
  have nn (c d) : 0 ≤ H c d := totalPairs_nonneg fun _ _ => marked_nonneg _ _ _ _ hz _ _ _
  have p := single_le_sum (f := H a) (fun d _ => nn a d) (mem_univ b)
  have q := single_le_sum (f := fun c => ∑ d, H c d)
    (fun c _ => sum_nonneg fun _ _ => nn c _) (mem_univ a)
  exact (totalPairs_le (drop_one hz h)).trans (p.trans q)

end TruthMines.Results.StrictCircle
