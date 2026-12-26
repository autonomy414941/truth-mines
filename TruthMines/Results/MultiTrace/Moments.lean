module

public import TruthMines.Results.MultiTrace.Budget

/-!
# A uniform moment bound for the common-column waiting time
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {q t n : ℕ}

namespace Parameter

variable (p : Parameter)

def hitRate (t : ℕ) := (p.column t).mass (full t)

lemma hitRate_pos (t : ℕ) : 0 < p.hitRate t := by
  rw [hitRate,column_mass]
  exact p.weight_pos _

lemma hitRate_le (t : ℕ) : p.hitRate t ≤ 1 := (p.column t).mass_le_one _

lemma shift (t n : ℕ) (f : ℝ → ℝ) :
    (p.masks t (n+1)).E (fun w => f (span w)) =
      (1-p.hitRate t) * (p.masks t n).E (fun w => f ((span w:ℝ)+1)) +
        p.hitRate t * f 1 := by
  classical
  rw [masks,sample_succ,switch,← Experiment.mul,
    ← (p.masks t n).const (p.hitRate t * f 1),masks,← Experiment.add]
  apply congrArg (sample (p.column t) n).E
  funext w
  have he (a : Mark t) : f (span (a::w)) = f ((span w:ℝ)+1) +
      (if full t = a then 1 else 0) * (f 1 - f ((span w:ℝ)+1)) := by
    by_cases h : a = full t
    · simp [span,h]
    simp [span,h,Ne.symm h]
  simp_rw [he]
  rw [Experiment.add,Experiment.const,emul_right]
  have hh : (p.column t).E (fun a => if full t = a then 1 else 0) = p.hitRate t := by
    unfold hitRate Experiment.mass
    congr 1
    funext a
    by_cases h : full t = a <;> simp [h]
  rw [hh]
  ring

def waitOne (t : ℕ) := 1 / p.hitRate t

def waitTwo (t : ℕ) := (1 + 2*p.waitOne t) / p.hitRate t

def waitThree (t : ℕ) := (1 + 3*p.waitOne t + 3*p.waitTwo t) / p.hitRate t

lemma moments (t n : ℕ) :
    (p.masks t n).E (fun w => span w) ≤ p.waitOne t ∧
    (p.masks t n).E (fun w => (span w:ℝ)^2) ≤ p.waitTwo t ∧
    (p.masks t n).E (fun w => (span w:ℝ)^3) ≤ p.waitThree t := by
  have hp := p.hitRate_pos t
  have hh := sub_nonneg.mpr (p.hitRate_le t)
  have hc : 0 ≤ p.waitOne t := by unfold waitOne; positivity
  have hd : 0 ≤ p.waitTwo t := by unfold waitTwo; positivity
  have he : 0 ≤ p.waitThree t := by unfold waitThree; positivity
  induction n with
  | zero => simpa [masks,span] using And.intro hc (And.intro hd he)
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    have hu : p.hitRate t * p.waitOne t = 1 := mul_div_cancel₀ _ hp.ne'
    have hv : p.hitRate t * p.waitTwo t = 1 + 2*p.waitOne t := mul_div_cancel₀ _ hp.ne'
    have hw : p.hitRate t * p.waitThree t = 1 + 3*p.waitOne t + 3*p.waitTwo t :=
      mul_div_cancel₀ _ hp.ne'
    refine ⟨?_,?_,?_⟩
    · rw [p.shift t n (fun x => x),Experiment.add,Experiment.const]
      linarith only [hu,mul_le_mul_of_nonneg_left h₁ hh]
    · rw [p.shift t n (fun x => x^2)]
      simp only [add_sq,one_pow,mul_one,Experiment.add,Experiment.mul,Experiment.point_const]
      linarith only [hv,hu,mul_le_mul_of_nonneg_left h₂ hh,mul_le_mul_of_nonneg_left h₁ hh]
    rw [p.shift t n (fun x => x^3)]
    have cube (x : ℝ) : (x+1)^3 = x^3+3*x^2+3*x+1 := by ring
    simp only [cube,one_pow,mul_one,Experiment.add,Experiment.mul,Experiment.point_const]
    linarith only [hw,hu,hv,hc,mul_le_mul_of_nonneg_left h₂ hh,
      mul_le_mul_of_nonneg_left h₁ hh,mul_le_mul_of_nonneg_left h₃ hh]

lemma mean_budget (t n : ℕ) : (p.masks t n).E budget ≤ n * p.waitThree t := by
  induction n with
  | zero => simp [masks,budget]
  | succ n ih =>
    have hh := add_le_add (p.moments t (n+1)).2.2 ih
    rw [masks,sample_succ] at hh ⊢
    simp only [budget,Experiment.add,Experiment.point_const,Nat.cast_succ,add_mul,one_mul]
    rw [add_comm _ (p.waitThree t)]
    exact hh

end Parameter

end

end TruthMines.Results.MultiTrace
