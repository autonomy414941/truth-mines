module

public import TruthMines.Results.GraphMean.Model

/-!
# A generating function with one variable for each of the three gaps
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

def row (G : Graph n) (a : ℕ) (v w : ℂ) : Vertices → ℂ
  | [] => 0
  | b::x => adjacency G a b * w^x.length + v*row G a v w x

def edges (G : Graph n) (z v w : ℂ) : Vertices → ℂ
  | [] => 0
  | a::x => row G a v w x + z*edges G z v w x

def lookup (G : Graph n) (a : ℕ) (x : Vertices) (j : ℕ) :=
  match x[j]? with
  | some b => adjacency G a b
  | none => 0

lemma entry_head (G : Graph n) (a : ℕ) (x : Vertices) (j : ℕ) :
    entry G (a::x) 0 j = lookup G a x j := by
  simp [entry,lookup]
  cases x[j]? <;> rfl

lemma entry_tail (G : Graph n) (a : ℕ) (x : Vertices) (i j : ℕ) :
    entry G (a::x) (i+1) j = entry G x i j := by
  simp [entry,show i+1+j+1 = i+j+1+1 by omega]

lemma row_expansion (G : Graph n) (a : ℕ) (v w : ℂ) (hx : x.length ≤ N) :
    row G a v w x = ∑ j ∈ range N, (lookup G a x j:ℂ)*v^j*w^(x.length-(j+1)) := by
  induction x generalizing N with
  | nil => simp [row,lookup]
  | cons b x ih =>
    cases N with
    | zero => simp at hx
    | succ N =>
      rw [row,ih (by simpa using hx : x.length ≤ N),sum_range_succ',mul_sum,add_comm]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        simp only [lookup,List.getElem?_cons_succ,List.length_cons,Nat.add_sub_add_right,pow_succ]
        ring
      simp [lookup]

lemma edge_expansion (G : Graph n) (z v w : ℂ) (hx : x.length ≤ N) :
    edges G z v w x = ∑ i ∈ range N, ∑ j ∈ range N,
      (entry G x i j:ℂ)*z^i*v^j*w^(x.length-(i+j+2)) := by
  induction x generalizing N with
  | nil => simp [edges,entry]
  | cons a x ih =>
    cases N with
    | zero => simp at hx
    | succ N =>
      have hh : x.length ≤ N := by simpa using hx
      rw [edges,sum_range_succ',row_expansion G a v w (hh.trans (Nat.le_succ _)),ih hh,
        mul_sum,add_comm]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_range_succ (n := N) (f := fun j =>
          (entry G (a::x) (i+1) j:ℂ)*z^(i+1)*v^j*w^((a::x).length-(i+1+j+2))),
          entry_zero (by rw [List.length_cons]; omega : (a::x).length ≤ i+1+N+1),
          Complex.ofReal_zero,zero_mul,zero_mul,zero_mul,add_zero,mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [entry_tail,List.length_cons,show i+1+j+2 = i+j+2+1 by omega,
          Nat.add_sub_add_right,pow_succ]
        ring
      refine sum_congr rfl fun j _ => ?_
      rw [entry_head,pow_zero,mul_one,List.length_cons,zero_add,Nat.add_sub_add_right]

def surface (G : Graph n) (z v w : ℂ) :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    (bit (G.edge i j):ℂ)*z^i*v^j*w^(n-(i+j+2))

lemma full_edges (G : Graph n) (z v w : ℂ) :
    edges G z v w (List.range n) = surface G z v w := by
  rw [edge_expansion G z v w (List.length_range (n := n)).le]
  simp only [entry_full,List.length_range,surface]

end

end TruthMines.Results.GraphMean
