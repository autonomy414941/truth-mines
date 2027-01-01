module

public import TruthMines.Results.AverageTrace.Score
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Summing polynomial weights over distinct choices

Moment matching controls sums over ordered samples without replacement.
Multiplication by one power sum creates exactly one new position or a
collision with one of the existing positions.
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

open Polynomial

abbrev Poly := Polynomial ℝ
abbrev Factors := List Poly

/-- Power sum equality includes the constant moment. -/
def Match (S T : Finset ℕ) (d : ℕ) :=
  ∀ j ≤ d, ∑ a ∈ S, a^j = ∑ a ∈ T, a^j

lemma Match.poly (h : Match S T d) (P : Poly) (hP : P.natDegree ≤ d) :
    ∑ a ∈ S, P.eval (a:ℝ) = ∑ a ∈ T, P.eval (a:ℝ) := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP)]
  rw [sum_comm,sum_comm (s := T)]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum,← mul_sum]
  congr 1
  exact_mod_cast h j (Nat.lt_succ_iff.mp (mem_range.mp hj))

def injections (S : Finset ℕ) : Factors → ℝ
  | [] => 1
  | f::fs => ∑ a ∈ S, f.eval (a:ℝ)*injections (S.erase a) fs

/-- One new factor lands at one of the already occupied positions. -/
def collisions (S : Finset ℕ) (f : Poly) (pre : Factors) : Factors → ℝ
  | [] => 0
  | g::gs => injections S (pre ++ (f*g)::gs) + collisions S f (pre ++ [g]) gs

lemma swap_first (S : Finset ℕ) (f g : Poly) (fs : Factors) :
    injections S (f::g::fs) = injections S (g::f::fs) := by
  have er (s : Finset ℕ) (u : ℕ) : s.erase u = s.filter (· ≠ u) := by
    ext x
    simp [and_comm]
  simp only [injections,mul_sum,er,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases he : a = b
  · simp [he]
  have hu : (S.filter fun i => i ≠ b).filter (fun i => i ≠ a) =
      (S.filter fun i => i ≠ a).filter (fun i => i ≠ b) := by
    ext i
    simp [and_comm,and_left_comm]
  simp [he,Ne.symm he,hu,mul_left_comm]

lemma collisions_head (S : Finset ℕ) (f g : Poly) (pre fs : Factors) :
    collisions S f (g::pre) fs =
      ∑ a ∈ S, g.eval (a:ℝ)*collisions (S.erase a) f pre fs := by
  induction fs generalizing pre with
  | nil => simp [collisions]
  | cons h hs ih =>
    simp only [collisions,List.cons_append,injections,mul_add,sum_add_distrib]
    rw [ih]

lemma separate_first (S : Finset ℕ) (f : Poly) (fs : Factors) :
    (∑ a ∈ S, f.eval (a:ℝ))*injections S fs =
      injections S (f::fs) + collisions S f [] fs := by
  induction fs generalizing S with
  | nil => simp [collisions,injections]
  | cons g gs ih =>
    rw [swap_first S f g,collisions,List.nil_append,List.nil_append,
      collisions_head S f g [] gs]
    simp only [injections,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have he := ih (S.erase a)
    rw [sum_erase_eq_sub ha] at he
    rw [eval_mul,← mul_sum (S.erase a)]
    rw [injections] at he
    linear_combination g.eval (a:ℝ) * he

def cost (fs : Factors) := (fs.map natDegree).sum

lemma cost_cons (f : Poly) (fs : Factors) :
    cost (f::fs) = f.natDegree + cost fs := by simp [cost]

lemma cost_append (f g : Factors) : cost (f++g) = cost f + cost g := by simp [cost]

end

end TruthMines.Results.DegreeTrace
