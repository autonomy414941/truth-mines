module

public import TruthMines.Results.MultiTrace.ChoiceMean

/-!
# Thinning to the nonempty survivor sets
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {t : ℕ}

namespace Parameter

variable (p : Parameter)

lemma survives (p : Parameter) {t : ℕ} (ht : 0 < t) : 0 < 1-p.d^t :=
  sub_pos.mpr (pow_lt_one₀ p.pos.le p.lt ht.ne')

def activeWeight (a : Mark t) := if a = blank t then 0 else (Parameter.weight p) a / (1-p.d^t)

lemma active_formula (ht : 0 < t) (f : Mark t → ℝ) :
    ((Parameter.column p) t).E f = p.d^t * f (blank t) +
      (1-p.d^t) * ∑ a, (Parameter.activeWeight p) a * f a := by
  have he (a : Mark t) : ((Parameter.column p) t).mass a * f a =
      (if a = blank t then p.d^t * f (blank t) else 0) +
      (1-p.d^t) * ((Parameter.activeWeight p) a * f a) := by
    by_cases h : a = blank t
    · subst a
      simp [blank_mass,activeWeight]
    rw [column_mass,activeWeight,ite_eq_right h,ite_eq_right h,zero_add,← mul_assoc,
      mul_div_cancel₀ _ ((Parameter.survives p) ht).ne']
  rw [full_sum]
  simp only [he,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true]

def active (ht : 0 < t) : Experiment (Mark t) :=
  law (Parameter.activeWeight p) (by
    intro a
    unfold activeWeight
    split
    · exact le_rfl
    exact (div_pos ((Parameter.weight_pos p) _) ((Parameter.survives p) ht)).le) (by
      have hh := (Parameter.active_formula p) ht (fun _ => 1)
      simp only [Experiment.point_const,mul_one] at hh
      apply mul_left_cancel₀ ((Parameter.survives p) ht).ne'
      linarith only [hh])

lemma column_split (ht : 0 < t) (f : Mark t → ℝ) :
    ((Parameter.column p) t).E f = p.d^t * f (blank t) + (1-p.d^t) * ((Parameter.active p) ht).E f :=
  (Parameter.active_formula p) ht f

lemma active_blank (ht : 0 < t) : ((Parameter.active p) ht).mass (blank t) = 0 := by
  simp [active,activeWeight]

lemma active_support (ht : 0 < t) {a : Mark t} (ha : 0 < ((Parameter.active p) ht).mass a) :
    a ≠ blank t := by
  rintro rfl
  rw [active_blank] at ha
  exact ha.false

lemma active_entropy (ht : 0 < t) :
    (1-p.d^t) * entropy ((Parameter.active p) ht) = -(t:ℝ) * noise p.d + noise (p.d^t) := by
  have he : ((Parameter.active p) ht).E (fun a => -log (((Parameter.active p) ht).mass a)) =
      ((Parameter.active p) ht).E (fun a => -log (((Parameter.column p) t).mass a) + log (1-p.d^t)) := by
    apply econgr
    intro a ha
    have hh := (Parameter.active_support p) ht ha
    rw [active,law_mass,activeWeight,ite_eq_right hh,column_mass,
      log_div ((Parameter.weight_pos p) a).ne' ((Parameter.survives p) ht).ne']
    ring
  have hh := (Parameter.column_entropy p) t
  rw [entropy,column_split p ht,blank_mass] at hh
  rw [entropy,he,Experiment.add,Experiment.const]
  conv_rhs => rhs; rw [noise,phi,phi]
  linarith only [hh]

lemma skeleton_mixture (ht : 0 < t) (n : ℕ) (f : Skeleton t → ℝ) :
    ((Parameter.skeleton p) t n).E f = ((Parameter.masks p) t n).E
      (fun w => (shapes ((Parameter.active p) ht) (live w)).E f) := by
  unfold skeleton masks
  rw [eval_push]
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sample_succ,sample_succ,(Parameter.column_split p) ht,(Parameter.column_split p) ht]
    simp only [shape_blank,live,ite_true,zero_add]
    rw [ih]
    congr 2
    have he (a : Mark t) (ha : 0 < ((Parameter.active p) ht).mass a) :
        (if a = blank t then (0:ℕ) else 1) = 1 := ite_eq_right ((Parameter.active_support p) ht ha)
    apply Eq.trans _ (econgr (P := (Parameter.active p) ht) (f := fun _ => (sample ((Parameter.column p) t) n).E
      (fun x => (shapes ((Parameter.active p) ht) (live x + 1)).E f)) (fun a ha => by
        simp only [he a ha,Nat.add_comm 1]))
    rw [Experiment.const]
    simp only [shape_cons,shapes_succ,eval_push,eval_joint]
    rw [switch (sample ((Parameter.column p) t) n) ((Parameter.active p) ht)]
    apply congrArg ((Parameter.active p) ht).E
    funext a
    exact ih (fun s => f (prepend (a,s)))

end Parameter

end

end TruthMines.Results.MultiTrace
