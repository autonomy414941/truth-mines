module

public import TruthMines.Results.MultiTrace.Detect

/-!
# Uniform bounds on the chance of a bad segment
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

open scoped Classical in
def fault (u : Word q) (s : Finset (Fin q)) : ℝ := if clean u s then 0 else 1

lemma fault_cons (c : Fin q) (u : Word q) (s : Finset (Fin q)) :
    fault (c::u) s ≤ fault u s + if c ∈ u.toFinset ∪ s then 1 else 0 := by
  classical
  by_cases h : c ∈ u.toFinset ∪ s
  · rw [ite_eq_left h]
    unfold fault
    split <;> split <;> norm_num
  have hc : c ∉ u ∧ c ∉ s := by simpa using h
  have he : clean (c::u) s ↔ clean u s := by simp [clean,hc.1,hc.2]
  unfold fault
  rw [ite_eq_right h,add_zero]
  simp only [he, le_refl]

lemma letter_event (hq : 0 < q) (s : Finset (Fin q)) :
    (letter hq).E (fun c => if c ∈ s then 1 else 0) = (s.card:ℝ) / q := by
  change (∑ c : Fin q, (Fintype.card (Fin q):ℝ)⁻¹ * if c ∈ s then 1 else 0) = _
  rw [← mul_sum]
  simp [div_eq_mul_inv,mul_comm]

lemma fault_bound (hq : 0 < q) (s : Finset (Fin q)) (n : ℕ) :
    (sample (letter hq) n).E (fun x => fault x s) ≤ (n:ℝ) * (n + (s.card:ℝ)) / q := by
  induction n with
  | zero => simp [fault,clean]
  | succ n ih =>
    rw [sample_succ,switch]
    let P := sample (letter hq) n
    have hu : P.E (fun u => (letter hq).E (fun c => fault (c::u) s)) ≤
        P.E (fun u => fault u s + (n + (s.card:ℝ)) / q) := by
      apply P.mono_mass
      intro u h
      apply ((letter hq).mono (fun c => fault_cons c u s)).trans
      rw [Experiment.add,Experiment.const,letter_event]
      gcongr
      exact_mod_cast (card_union_le u.toFinset s).trans
        (Nat.add_le_add_right ((List.toFinset_card_le _).trans (sample_len h).le) _)
    apply hu.trans
    rw [Experiment.add, Experiment.const,Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    rw [← add_div]
    gcongr
    nlinarith

lemma window_card (n : ℕ) (v : Views t (Fin q)) : (window n v).card ≤ t * n := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => n) (fun i _ =>
    (List.toFinset_card_le _).trans (List.length_take_le _ _))).trans
  simp

lemma fault_window (hq : 0 < q) (n : ℕ) (v : Views t (Fin q)) :
    (sample (letter hq) n).E (fun x => fault x (window n v)) ≤
      ((t:ℝ)+1) * n^2 / q := by
  apply (fault_bound hq _ _).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : ((window n v).card:ℝ) ≤ t * (n:ℝ) := by exact_mod_cast window_card n v
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)]

end

end TruthMines.Results.MultiTrace
