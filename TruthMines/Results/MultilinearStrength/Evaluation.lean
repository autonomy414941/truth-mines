module

public import TruthMines.Results.MultilinearStrength.Coordinates

/-! Evaluate the established definition of the polynomial associated
to a four-tensor, using four blocks of independent coordinates. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Finset MvPolynomial TruthMines.Core.Algebra.PartitionRank
noncomputable section

abbrev Vars (I : Type) := Variables 3 (Idx I) (Idx I)
abbrev Poly (I K : Type) [Field K] := MvPolynomial (Vars I) K

def input {I R : Type} (a : Vars I → R) (j : Fin 3) : Space I R :=
  fun i => (fun k => a (.inl (j,i,.inl k)),fun k => a (.inl (j,i,.inr k)))

def output {I R : Type} (a : Vars I → R) : Space I R :=
  fun i => (fun k => a (.inr (i,.inl k)),fun k => a (.inr (i,.inr k)))

private def words (A : Type) : A × A × A ≃ (Fin 3 → A) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun v := (v 0,v 1,v 2)
  left_inv := fun _ => rfl
  right_inv v := by ext i; fin_cases i <;> rfl

variable {K I : Type} [Field K] [Fintype I]

omit [Fintype I] in
theorem coord_input (a : Vars I → K) (j : Fin 3) (i : Idx I) :
    coord (input a j) i = a (.inl (j,i)) := by rcases i with ⟨i,k|k⟩ <;> rfl

omit [Fintype I] in
theorem coord_output (a : Vars I → K) (i : Idx I) :
    coord (output a) i = a (.inr i) := by rcases i with ⟨i,k|k⟩ <;> rfl

theorem polynomial_eval (a : Vars I → K) (T : Array4 I K) :
    eval a (multilinear T) = value T (input a 0) (input a 1) (input a 2) (output a) := by
  simp only [multilinear,polynomial,shift,Pi.zero_apply,map_zero,add_zero,map_sum,map_mul,
    map_prod,eval_C,eval_X,mul_sum]
  rw [sum_comm]
  change (∑ f : Fin 3 → Idx I, ∑ l, a (.inr l) *
    (T f l * ∏ i, a (.inl (i,f i)))) = _
  rw [← (words (Idx I)).sum_comp]
  rw [Fintype.sum_prod_type]
  unfold value
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [show words _ (i,j,k) = ![i,j,k] from rfl]
  simp [coord_input,coord_output,Fin.prod_univ_succ]
  ring

theorem table_eval (a : Vars I → K) :
    eval a (multilinear (table I K)) = tensor (input a 0) (input a 1) (input a 2) (output a) := by
  rw [polynomial_eval,eval_table]

end
end TruthMines.Results.MultilinearStrength
