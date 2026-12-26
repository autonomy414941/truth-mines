module

public import TruthMines.Results.MultiTrace.ChoiceMean

/-!
# Thinning to the nonempty survivor sets
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {t : ℕ}

namespace Parameter

variable (p : Parameter)

lemma survives (p : Parameter) {t : ℕ} (ht : 0 < t) : 0 < 1-p.d^t :=
  sub_pos.mpr (pow_lt_one₀ p.pos.le p.lt ht.ne')

def activeWeight (a : Mark t) := if a = blank t then 0 else p.weight a / (1-p.d^t)

lemma active_formula (ht : 0 < t) (f : Mark t → ℝ) :
    (p.column t).E f = p.d^t * f (blank t) +
      (1-p.d^t) * ∑ a, p.activeWeight a * f a := by
  have he (a : Mark t) : (p.column t).mass a * f a =
      (if a = blank t then p.d^t * f (blank t) else 0) +
      (1-p.d^t) * (p.activeWeight a * f a) := by
    by_cases h : a = blank t
    · subst a
      simp [blank_mass,activeWeight]
    rw [column_mass,activeWeight,ite_eq_right h,ite_eq_right h,zero_add,← mul_assoc,
      mul_div_cancel₀ _ (p.survives ht).ne']
  rw [full_sum]
  simp only [he,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true]

def active (ht : 0 < t) : Experiment (Mark t) :=
  law p.activeWeight (by
    intro a
    unfold activeWeight
    split
    · exact le_rfl
    exact (div_pos (p.weight_pos _) (p.survives ht)).le) (by
      have hh := p.active_formula ht (fun _ => 1)
      simp only [Experiment.point_const,mul_one] at hh
      apply mul_left_cancel₀ (p.survives ht).ne'
      linarith only [hh])

lemma column_split (ht : 0 < t) (f : Mark t → ℝ) :
    (p.column t).E f = p.d^t * f (blank t) + (1-p.d^t) * (p.active ht).E f :=
  p.active_formula ht f

lemma active_blank (ht : 0 < t) : (p.active ht).mass (blank t) = 0 := by
  simp [active,activeWeight]

lemma active_support (ht : 0 < t) {a : Mark t} (ha : 0 < (p.active ht).mass a) :
    a ≠ blank t := by
  rintro rfl
  rw [active_blank] at ha
  exact ha.false

lemma active_entropy (ht : 0 < t) :
    (1-p.d^t) * entropy (p.active ht) = -(t:ℝ) * noise p.d + noise (p.d^t) := by
  have he : (p.active ht).E (fun a => -log ((p.active ht).mass a)) =
      (p.active ht).E (fun a => -log ((p.column t).mass a) + log (1-p.d^t)) := by
    apply econgr
    intro a ha
    have hh := p.active_support ht ha
    rw [active,law_mass,activeWeight,ite_eq_right hh,column_mass,
      log_div (p.weight_pos a).ne' (p.survives ht).ne']
    ring
  have hh := p.column_entropy t
  rw [entropy,column_split p ht,blank_mass] at hh
  rw [entropy,he,Experiment.add,Experiment.const]
  conv_rhs => rhs; rw [noise,phi,phi]
  linarith only [hh]

lemma skeleton_mixture (ht : 0 < t) (n : ℕ) (f : Skeleton t → ℝ) :
    (p.skeleton t n).E f = (p.masks t n).E
      (fun w => (shapes (p.active ht) (live w)).E f) := by
  unfold skeleton masks
  rw [eval_push]
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sample_succ,sample_succ,p.column_split ht,p.column_split ht]
    simp only [shape_blank,live,ite_true,zero_add]
    rw [ih]
    congr 2
    have he (a : Mark t) (ha : 0 < (p.active ht).mass a) :
        (if a = blank t then (0:ℕ) else 1) = 1 := ite_eq_right (p.active_support ht ha)
    apply Eq.trans _ (econgr (P := p.active ht) (f := fun _ => (sample (p.column t) n).E
      (fun x => (shapes (p.active ht) (live x + 1)).E f)) (fun a ha => by
        simp only [he a ha,Nat.add_comm 1]))
    rw [Experiment.const]
    simp only [shape_cons,shapes_succ,eval_push,eval_joint]
    rw [switch (sample (p.column t) n) (p.active ht)]
    apply congrArg (p.active ht).E
    funext a
    exact ih (fun s => f (prepend (a,s)))


end Parameter

end

end TruthMines.Results.MultiTrace
