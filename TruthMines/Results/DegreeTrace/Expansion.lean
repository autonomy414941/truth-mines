module

public import TruthMines.Results.DegreeTrace.Offsets
public import TruthMines.Results.DegreeTrace.Taylor

/-!
# Truncation by total difference order

A word assigns one order to each component. Summing the weights over
all possible orderings of the original clique sizes removes the unknown
component names. The expansion is scaled by the number of orderings.
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

def mixed (p : Parameter) (B : ℕ) : Word k → Test → ℝ
  | [], f => f 0
  | j::w, f => kernel p B j.val (fun i => mixed p B w (translate i f))

def cutoff (S : Finset ℕ) (d : ℕ) (w : Word k) :=
  if order w < d then weight S w else 0

def expansion (p : Parameter) (B k d : ℕ) (S : Finset ℕ) (f : Test) :=
  ∑ w ∈ words k S.card, cutoff S d w * mixed p B w f

lemma Match.expansion_eq (h : Match S T d) (p : Parameter) (B k : ℕ) (f : Test) :
    expansion p B k d S f = expansion p B k d T f := by
  rw [expansion,expansion,h.size]
  refine sum_congr rfl fun w _ => ?_
  unfold cutoff
  split
  · next hw => rw [h.weight_eq w hw.le]
  rfl

lemma cutoff_cons (S : Finset ℕ) (d : ℕ) (j : Fin k) (w : Word k) :
    cutoff S d (j::w) = ∑ a ∈ S, (a.choose j.val:ℝ) * cutoff (S.erase a) (d-j.val) w := by
  by_cases hh : j.val+order w < d
  · simp only [cutoff,order_cons,ite_eq_left hh,ite_eq_left (show order w < d-j.val by omega),
      weight_cons]
  simp [cutoff,order_cons,hh,show ¬ order w < d-j.val by omega]

lemma expansion_slice (hS : S.card = m+1) (p : Parameter) (B d : ℕ)
    (j : Fin k) (f : Test) :
    (∑ w ∈ words k m, cutoff S d (j::w) * mixed p B (j::w) f) =
      ∑ a ∈ S, (a.choose j.val:ℝ) * kernel p B j.val
        (fun i => expansion p B k (d-j.val) (S.erase a) (translate i f)) := by
  simp only [cutoff_cons,mixed,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have he : (S.erase a).card = m := by rw [card_erase_of_mem ha,hS]; omega
  simp only [expansion,he,kernel_sum,kernel_mul,mul_sum,mul_assoc]

lemma expansion_step (hS : S.card = m+1) (hd : d ≤ k) (p : Parameter) (B : ℕ) (f : Test) :
    expansion p B k d S f =
      ∑ a ∈ S, ∑ j ∈ range d, (a.choose j:ℝ) * kernel p B j
        (fun i => expansion p B k (d-j) (S.erase a) (translate i f)) := by
  rw [expansion,hS,words_sum]
  simp_rw [expansion_slice hS]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => (a.choose j:ℝ) * kernel p B j
    (fun i => expansion p B k (d-j) (S.erase a) (translate i f)))]
  symm
  refine sum_subset (range_mono hd) fun j _ hj => ?_
  have hu : d-j = 0 := by simp at hj; omega
  rw [hu]
  have zero (j : ℕ) : kernel p B j (fun _ => 0) = 0 := by
    simpa using kernel_mul p B j (fun _ => 0) 0
  simp [expansion,cutoff,zero]

end

end TruthMines.Results.DegreeTrace
