module

public import TruthMines.Results.CircularTrace.Statement
public import TruthMines.Results.CircularTrace.Transfer

/-!
# Uniformly rotating the observed subsequence
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

lemma spin_eval (x : Bits) (F : Test) (h : ∀ i, F (x.rotate i) = F x) :
    (spin x).E F = F x := by
  unfold spin
  split
  · rw [eval_push]
    simp_rw [h,Experiment.const]
  rfl

lemma spin_length (h : 0 < (spin x).mass u) : u.length = x.length := by
  unfold spin at h
  split at h
  · obtain ⟨i,_,rfl⟩ := from_push h
    exact List.length_rotate _ _
  by_cases hu : u = x
  · rw [hu]
  simp [Experiment.mass,hu] at h

lemma circular_length (h : 0 < (circular p x).mass u) : u.length ≤ x.length := by
  obtain ⟨v,hv,hu⟩ := from_bind h
  rw [spin_length hu]
  exact trace_le hv

/-- Sum over all cuts, counting one term for each position. -/
def cuts (f : Signal) (x : Bits) := ∑ i ∈ range x.length, f (x.rotate i)

lemma cuts_one (f : Signal) (x : Bits) : cuts f (x.rotate 1) = cuts f x := by
  simp only [cuts,List.length_rotate,List.rotate_rotate]
  have h := sum_range_succ' (fun i => f (x.rotate i)) x.length
  rw [sum_range_succ,List.rotate_zero,List.rotate_length] at h
  simp_rw [add_comm 1]
  exact add_right_cancel h.symm

lemma cuts_rotate (f : Signal) (x : Bits) (i : ℕ) :
    cuts f (x.rotate i) = cuts f x := by
  induction i with
  | zero => simp
  | succ i ih => rw [← List.rotate_rotate,cuts_one,ih]

lemma circular_cuts (p : Parameter) (x : Bits) (f : Signal) :
    cm (circular p x) (cuts f) = score p (cuts f) x := by
  have hr (u : Bits) : (spin u).E (fun w => (cuts f w).re) = (cuts f u).re :=
    spin_eval u _ (fun i => by rw [cuts_rotate])
  have hi (u : Bits) : (spin u).E (fun w => (cuts f w).im) = (cuts f u).im :=
    spin_eval u _ (fun i => by rw [cuts_rotate])
  simp only [score,cm,circular,Experiment.bind_eval,hr,hi]

lemma cuts_le (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ B) (hB : 0 ≤ B)
    (hx : x.length ≤ n) : ‖cuts f x‖ ≤ n*B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun i _ => hf (x.rotate i) (by simpa))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  gcongr

end

end TruthMines.Results.CircularTrace
