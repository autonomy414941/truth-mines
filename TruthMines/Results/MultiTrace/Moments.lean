module

public import TruthMines.Results.MultiTrace.Budget

/-!
# A uniform moment bound for the common-column waiting time
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {q t n : ℕ}

namespace Parameter

variable (p : Parameter)

def hitRate (t : ℕ) := ((Parameter.column p) t).mass (full t)

lemma hitRate_pos (t : ℕ) : 0 < (Parameter.hitRate p) t := by
  rw [hitRate,column_mass]
  exact (Parameter.weight_pos p) _

lemma hitRate_le (t : ℕ) : (Parameter.hitRate p) t ≤ 1 := ((Parameter.column p) t).mass_le_one _

lemma shift (t n : ℕ) (f : ℝ → ℝ) :
    ((Parameter.masks p) t (n+1)).E (fun w => f (span w)) =
      (1-(Parameter.hitRate p) t) * ((Parameter.masks p) t n).E (fun w => f ((span w:ℝ)+1)) +
        (Parameter.hitRate p) t * f 1 := by
  classical
  rw [masks,sample_succ,switch,← Experiment.mul,
    ← ((Parameter.masks p) t n).const ((Parameter.hitRate p) t * f 1),masks,← Experiment.add]
  apply congrArg (sample ((Parameter.column p) t) n).E
  funext w
  have he (a : Mark t) : f (span (a::w)) = f ((span w:ℝ)+1) +
      (if full t = a then 1 else 0) * (f 1 - f ((span w:ℝ)+1)) := by
    by_cases h : a = full t
    · simp [span,h]
    simp [span,h,Ne.symm h]
  simp_rw [he]
  rw [Experiment.add,Experiment.const,emul_right]
  have hh : ((Parameter.column p) t).E (fun a => if full t = a then 1 else 0) = (Parameter.hitRate p) t := by
    unfold hitRate Experiment.mass
    congr 1
    funext a
    by_cases h : full t = a <;> simp [h]
  rw [hh]
  ring

def waitOne (t : ℕ) := 1 / (Parameter.hitRate p) t

def waitTwo (t : ℕ) := (1 + 2*(Parameter.waitOne p) t) / (Parameter.hitRate p) t

def waitThree (t : ℕ) := (1 + 3*(Parameter.waitOne p) t + 3*(Parameter.waitTwo p) t) / (Parameter.hitRate p) t

lemma moments (t n : ℕ) :
    ((Parameter.masks p) t n).E (fun w => span w) ≤ (Parameter.waitOne p) t ∧
    ((Parameter.masks p) t n).E (fun w => (span w:ℝ)^2) ≤ (Parameter.waitTwo p) t ∧
    ((Parameter.masks p) t n).E (fun w => (span w:ℝ)^3) ≤ (Parameter.waitThree p) t := by
  have hp := (Parameter.hitRate_pos p) t
  have hh := sub_nonneg.mpr ((Parameter.hitRate_le p) t)
  have hc : 0 ≤ (Parameter.waitOne p) t := by unfold waitOne; positivity
  have hd : 0 ≤ (Parameter.waitTwo p) t := by unfold waitTwo; positivity
  have he : 0 ≤ (Parameter.waitThree p) t := by unfold waitThree; positivity
  induction n with
  | zero => simpa [masks,span] using And.intro hc (And.intro hd he)
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have hu : (Parameter.hitRate p) t * (Parameter.waitOne p) t = 1 := mul_div_cancel₀ _ hp.ne'
    have hv : (Parameter.hitRate p) t * (Parameter.waitTwo p) t = 1 + 2*(Parameter.waitOne p) t := mul_div_cancel₀ _ hp.ne'
    have hw : (Parameter.hitRate p) t * (Parameter.waitThree p) t = 1 + 3*(Parameter.waitOne p) t + 3*(Parameter.waitTwo p) t :=
      mul_div_cancel₀ _ hp.ne'
    refine ⟨?_,?_,?_⟩
    · rw [(Parameter.shift p) t n (fun x => x),Experiment.add,Experiment.const]
      linarith only [hu,mul_le_mul_of_nonneg_left h₁ hh]
    · rw [(Parameter.shift p) t n (fun x => x^2)]
      simp only [add_sq,one_pow,mul_one,Experiment.add,Experiment.mul,Experiment.point_const]
      linarith only [hv,hu,mul_le_mul_of_nonneg_left h₂ hh,mul_le_mul_of_nonneg_left h₁ hh]
    rw [(Parameter.shift p) t n (fun x => x^3)]
    have cube (x : ℝ) : (x+1)^3 = x^3+3*x^2+3*x+1 := by ring
    simp only [cube,one_pow,mul_one,Experiment.add,Experiment.mul,Experiment.point_const]
    linarith only [hw,hu,hv,hc,mul_le_mul_of_nonneg_left h₂ hh,
      mul_le_mul_of_nonneg_left h₁ hh,mul_le_mul_of_nonneg_left h₃ hh]

lemma mean_budget (t n : ℕ) : ((Parameter.masks p) t n).E budget ≤ n * (Parameter.waitThree p) t := by
  induction n with
  | zero => simp [masks,budget]
  | succ n ih =>
    have hh := add_le_add ((Parameter.moments p) t (n+1)).2.2 ih
    rw [masks,sample_succ] at hh ⊢
    simp only [budget,Experiment.add,Experiment.point_const,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm _ ((Parameter.waitThree p) t)]
    exact hh

end Parameter

end

end TruthMines.Results.MultiTrace
