module

public import TruthMines.Results.AverageTrace.Scan

/-!
# Typical prefixes have a small probability of missing the marker
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind)

namespace Marker

variable {p : Parameter} (b : Marker p) {k : ℕ}

def tailBlock (k : ℕ) (u : Bits) := u.drop (u.length - k*b.C)

lemma tailBlock_append (u : Bits) {x : Bits} (hx : x.length = k*b.C) :
    b.tailBlock k (u ++ x) = x := by simp [tailBlock,hx]

def miss (k : ℕ) (u : Bits) :=
  prob (trace p u) fun y => ¬ b.locked k (b.tailBlock k u) y

def missBound (k n : ℕ) := b.maskError k + (((n:ℝ)+2) * b.scoreError k)

lemma miss_fixed {v : List Bool} (hv : v.length = k*b.C) (h : b.inside k v) (y : Bits) :
    prob (source (k*b.C)) (fun x => ¬ b.locked k x (y ++ selectBits v x)) ≤
      ((y.length:ℝ)+2) * b.scoreError k := by
  have he := prob_union (source (k*b.C)) (range (y.length+1))
    (fun i x => b.passes k x (y.drop i)) (fun _ _ => b.false_positive _ _)
  rw [card_range,Nat.cast_succ] at he
  refine (prob_mono ?_).trans ((prob_or _ _ _).trans
    ((add_le_add (b.missed_marker hv h) he).trans (by linarith)))
  intro x hx hn
  by_contra! h'
  have hl := select_length (hv.trans (source_len hx).symm)
  exact hn (b.locked_of_match (hl.le.trans (List.count_le_length.trans hv.le))
    (by intro i hi; rw [hl]; exact b.final_count h i hi) h'.1
    (fun i hi => h'.2 i (mem_range.mpr (by omega))))

lemma miss_read (hk : 0 < k) {y : Bits} {n : ℕ} (hy : y.length ≤ n) :
    (source (k*b.C)).E (fun x => (trace p x).E fun z =>
      ind (¬ b.locked k x (y ++ z))) ≤ b.missBound k n := by
  let F := fun (x : Bits) (v : List Bool) => ind (¬ b.locked k x (y ++ selectBits v x))
  let P := sample (toss p) (k*b.C)
  let a := ((n:ℝ)+2)*b.scoreError k
  calc
    _ = (source (k*b.C)).E (fun x => P.E (F x)) := by
      apply econgr
      intro x hx
      rw [trace,eval_push,source_len hx]
    _ = P.E (fun v => (source (k*b.C)).E (fun x => F x v)) := switch _ _ _
    _ ≤ P.E (fun v => ind (¬ b.inside k v) + a) := by
      apply P.mono_mass
      intro v hv
      by_cases h : b.inside k v
      · simp only [ind,h,not_true_eq_false,ite_false,zero_add]
        have hn : (y.length:ℝ) ≤ n := by exact_mod_cast hy
        refine (b.miss_fixed (sample_len hv) h y).trans ?_
        unfold a
        exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      rw [ind,ite_eq_left h]
      exact (prob_le _ (fun x => ¬ b.locked k x (y ++ selectBits v x))).trans
        (le_add_of_nonneg_right (by unfold a scoreError; positivity))
    _ ≤ _ := by
      rw [P.add,P.const]
      exact add_le_add_left (b.crossing hk) _

lemma miss_prefix {n : ℕ} (hk : 0 < k) (hn : k*b.C ≤ n) :
    (source n).E (b.miss k) ≤ b.missBound k n := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm] at hj
  rw [hj, source_split]
  refine le_trans ?_ ((source j).const (b.missBound k (j+k*b.C))).le
  apply Experiment.mono_mass
  intro u hu
  let F := fun (x y : Bits) => (trace p x).E fun z => ind (¬ b.locked k x (y ++ z))
  calc
    _ = (source (k*b.C)).E (fun x => (trace p u).E (F x)) := by
      apply econgr
      intro x hx
      rw [miss,prob,trace_append,b.tailBlock_append u (source_len hx)]
    _ = (trace p u).E (fun y => (source (k*b.C)).E fun x => F x y) := switch _ _ _
    _ ≤ _ := by
      refine le_trans ?_ ((trace p u).const _).le
      exact Experiment.mono_mass _ fun y hy => b.miss_read hk
        ((trace_le hy).trans ((source_len hu).le.trans (by omega)))

end Marker

end

end TruthMines.Results.AverageTrace
