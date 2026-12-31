module

public import TruthMines.Results.DegreeTrace.Cliques
public import TruthMines.Results.DegreeTrace.Matching

/-!
# Clique sizes with a common baseline
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

def components (B : ℕ) (S : Finset ℕ) := S.toList.map (B+·)

def translate (j : ℕ) (f : Test) : Test := fun q => f (contribution j + q)

lemma translate_bounded {f : Test} (hf : bounded f) (j : ℕ) : bounded (translate j f) :=
  fun _ => hf _

lemma law_perm (p : Parameter) (h : x.Perm y) (f : Test) :
    (law p x).E f = (law p y).E f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih => simp only [law_cons,ih]
  | swap a b u =>
    simp only [law_cons]
    rw [switch]
    simp only [add_left_comm]
  | trans _ _ h₁ h₂ => exact (h₁ f).trans (h₂ f)

def observe (p : Parameter) (B : ℕ) (S : Finset ℕ) (f : Test) :=
  (law p (components B S)).E f

lemma observe_pick (ha : a ∈ S) (p : Parameter) (B : ℕ) (f : Test) :
    observe p B S f =
      (bin p (B+a)).E fun i => observe p B (S.erase a) (translate i f) := by
  have hh := toList_insert (notMem_erase a S)
  rw [insert_erase ha] at hh
  exact law_perm p (hh.map (B+·)) f

lemma Match.size (h : Match S T d) : S.card = T.card := by
  simpa using h 0 (Nat.zero_le d)

lemma components_sum (S : Finset ℕ) (B : ℕ) :
    (components B S).sum = S.card*B + ∑ a ∈ S, a := by
  rw [components,← List.sum_toFinset _ S.nodup_toList,toList_toFinset,sum_add_distrib]
  simp

lemma Match.vertices (h : Match S T d) (hd : 1 ≤ d) (B : ℕ) :
    (components B S).sum = (components B T).sum := by
  have hh := h 1 hd
  simp only [pow_one] at hh
  rw [components_sum,components_sum,h.size,hh]

lemma components_bound (hs : S ⊆ range k) (B : ℕ) :
    (components B S).sum ≤ k*(B+k) := by
  have hu := card_le_card hs
  rw [card_range] at hu
  rw [components_sum,mul_add]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ hu) ?_
  trans ∑ _ ∈ S, k
  · exact sum_le_sum fun i hi => (mem_range.mp (hs hi)).le
  simpa using Nat.mul_le_mul_right k hu

lemma size_coordinate (hB : 0 < B) (S : Finset ℕ) (a : ℕ) :
    ((components B S).map contribution).sum (B+a-1) = if a ∈ S then B+a else 0 := by
  rw [components,List.map_map,← List.sum_toFinset _ S.nodup_toList,toList_toFinset,Finset.sum_apply]
  have hh (i : ℕ) : contribution (B+i) (B+a-1) = if i=a then B+a else 0 := by
    unfold contribution
    split <;> split <;> omega
  simp only [Function.comp_apply,hh,sum_ite_eq']

lemma components_differ (hB : 0 < B) (hne : S ≠ T) :
    ((components B S).map contribution).sum ≠ ((components B T).map contribution).sum := by
  intro he
  apply hne
  ext a
  have hh := congrFun he (B+a-1)
  rw [size_coordinate hB,size_coordinate hB] at hh
  split at hh <;> split at hh <;> first | tauto | omega

end

end TruthMines.Results.DegreeTrace
