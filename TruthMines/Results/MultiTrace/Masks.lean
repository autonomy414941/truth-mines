module

public import TruthMines.Results.MultiTrace.Statement
public import TruthMines.Results.MultiTrace.Entropy

/-!
# Independent deletion masks for a finite set of readers
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion
open TruthMines.Core.InformationTheory.DeletionChannel.Trace.Parameter (bit bit_pos bit_sum)

/-- Common deletion probability, in the nondegenerate range. -/
def blank (t : ℕ) : Mark t := fun _ => false

variable {t n : ℕ}

namespace Parameter

variable (p : Parameter)

lemma column_mass (a : Mark t) : ((Parameter.column p) t).mass a = (Parameter.weight p) a := law_mass a

lemma column_product (f : Fin t → Bool → ℝ) :
    ((Parameter.column p) t).E (fun a => ∏ i, f i (a i)) =
      ∏ i, (p.d * f i false + (1-p.d)*f i true) := by
  have he := Fintype.prod_sum (κ := fun _ : Fin t => Bool)
    (fun i b => p.bit b * f i b)
  rw [show ((Parameter.column p) t).E (fun a => ∏ i, f i (a i)) =
    ∑ a : Mark t, (∏ i, p.bit (a i)) * ∏ i, f i (a i) from rfl]
  simp only [← prod_mul_distrib]
  rw [← he]
  apply prod_congr rfl
  intro i _
  simp [bit,add_comm]

lemma column_bit (i : Fin t) (f : Bool → ℝ) :
    ((Parameter.column p) t).E (fun a => f (a i)) = p.d*f false + (1-p.d)*f true := by
  let g (j : Fin t) (b : Bool) := if i = j then f b else 1
  have ht (a : Mark t) : (∏ j, g j (a j)) = f (a i) := by simp [g]
  have hv (j : Fin t) : p.d*g j false + (1-p.d)*g j true =
      if i = j then p.d*f false + (1-p.d)*f true else 1 := by
    unfold g
    split <;> ring
  simpa only [ht,hv,Fintype.prod_ite_eq] using (Parameter.column_product p) g

lemma blank_mass (t : ℕ) : ((Parameter.column p) t).mass (blank t) = p.d^t := by
  rw [column_mass]
  simp [weight,bit,blank]

lemma column_entropy (t : ℕ) : entropy ((Parameter.column p) t) = -(t:ℝ) * noise p.d := by
  have he (a : Mark t) : -log (((Parameter.column p) t).mass a) = ∑ i, -log (p.bit (a i)) := by
    rw [column_mass, weight, log_prod (fun i _ => (p.bit_pos _).ne'), sum_neg_distrib]
  unfold entropy
  simp_rw [he]
  rw [Experiment.sum]
  have hs (i : Fin t) : ((Parameter.column p) t).E (fun a => -log (p.bit (a i))) = -noise p.d := by
    rw [(Parameter.column_bit p) i (fun b => -log (p.bit b))]
    simp only [bit, Bool.false_eq_true, ite_false, ite_true,noise,phi]
    ring
  simp_rw [hs]
  simp

end Parameter

/-- Number of input positions present in the union. -/
def live : Frames t → ℕ
  | [] => 0
  | a::w => (if a = blank t then 0 else 1) + live w

lemma expected_live (p : Parameter) (t n : ℕ) :
    ((Parameter.masks p) t n).E (fun w => live w) = n * (1-p.d^t) := by
  classical
  unfold Parameter.masks
  induction n with
  | zero => simp [live]
  | succ n ih =>
    rw [sample_succ]
    have he (a : Mark t) (w : Frames t) :
        (live (a::w):ℝ) = (1 - if blank t = a then 1 else 0) + live w := by
      by_cases h : a = blank t
      · subst a
        simp [live]
      simp [live,h,Ne.symm h]
    simp_rw [he, Experiment.add, Experiment.sub, Experiment.point_const,ih]
    have hx : ((Parameter.column p) t).E (fun a => if blank t = a then 1 else 0) = p.d^t := by
      rw [← (Parameter.blank_mass p)]
      unfold Experiment.mass
      congr 1
      funext a
      by_cases h : blank t = a <;> simp [h]
    rw [hx,Nat.cast_add,Nat.cast_one]
    ring

end

end TruthMines.Results.MultiTrace
