module

public import TruthMines.MultiTrace.Sample

/-!
# Independent deletion masks for a finite set of readers
-/

@[expose] public section

namespace TruthMines.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

/-- Common deletion probability, in the nondegenerate range. -/
structure Parameter where
  d : ℝ
  pos : 0 < d
  lt : d < 1

abbrev Mark (t : ℕ) := Fin t → Bool
abbrev Frames (t : ℕ) := List (Mark t)
abbrev Views (t : ℕ) (α : Type) := Fin t → List α

def blank (t : ℕ) : Mark t := fun _ => false

variable {t n : ℕ}

namespace Parameter

variable (p : Parameter)

def bit (b : Bool) : ℝ := if b then 1-p.d else p.d

lemma bit_pos (b : Bool) : 0 < p.bit b := by
  cases b
  · exact p.pos
  exact sub_pos.mpr p.lt

lemma bit_sum : ∑ b : Bool, p.bit b = 1 := by simp [bit]

def weight (a : Mark t) := ∏ i : Fin t, p.bit (a i)

lemma weight_pos (a : Mark t) : 0 < p.weight a :=
  prod_pos fun _ _ => p.bit_pos _

lemma weight_sum (t : ℕ) : ∑ a : Mark t, p.weight a = 1 := by
  have he := Fintype.prod_sum (κ := fun _ : Fin t => Bool)
    (fun _ b => p.bit b)
  rw [← show (∏ _i : Fin t, ∑ b : Bool, p.bit b) = ∑ a : Mark t, p.weight a from he]
  simp only [bit_sum,prod_const_one]

def column (t : ℕ) : Experiment (Mark t) :=
  law p.weight (fun a => (p.weight_pos a).le) (p.weight_sum t)

lemma column_mass (a : Mark t) : (p.column t).mass a = p.weight a := law_mass a

lemma column_product (f : Fin t → Bool → ℝ) :
    (p.column t).E (fun a => ∏ i, f i (a i)) =
      ∏ i, (p.d * f i false + (1-p.d)*f i true) := by
  have he := Fintype.prod_sum (κ := fun _ : Fin t => Bool)
    (fun i b => p.bit b * f i b)
  rw [show (p.column t).E (fun a => ∏ i, f i (a i)) =
    ∑ a : Mark t, (∏ i, p.bit (a i)) * ∏ i, f i (a i) from rfl]
  simp only [← prod_mul_distrib]
  rw [← he]
  apply prod_congr rfl
  intro i _
  simp [bit,add_comm]

lemma column_bit (i : Fin t) (f : Bool → ℝ) :
    (p.column t).E (fun a => f (a i)) = p.d*f false + (1-p.d)*f true := by
  let g (j : Fin t) (b : Bool) := if i = j then f b else 1
  have ht (a : Mark t) : (∏ j, g j (a j)) = f (a i) := by simp [g]
  have hv (j : Fin t) : p.d*g j false + (1-p.d)*g j true =
      if i = j then p.d*f false + (1-p.d)*f true else 1 := by
    unfold g
    split <;> ring
  simpa only [ht,hv,Fintype.prod_ite_eq] using p.column_product g

lemma blank_mass (t : ℕ) : (p.column t).mass (blank t) = p.d^t := by
  rw [column_mass]
  simp [weight,bit,blank]

lemma column_entropy (t : ℕ) : entropy (p.column t) = -(t:ℝ) * noise p.d := by
  have he (a : Mark t) : -log ((p.column t).mass a) = ∑ i, -log (p.bit (a i)) := by
    rw [column_mass, weight, log_prod (fun i _ => (p.bit_pos _).ne'), sum_neg_distrib]
  unfold entropy
  simp_rw [he]
  rw [Experiment.sum]
  have hs (i : Fin t) : (p.column t).E (fun a => -log (p.bit (a i))) = -noise p.d := by
    rw [p.column_bit i (fun b => -log (p.bit b))]
    simp only [bit, Bool.false_eq_true, ite_false, ite_true,noise,phi]
    ring
  simp_rw [hs]
  simp

def masks (t n : ℕ) := sample (p.column t) n

end Parameter

/-- Number of input positions present in the union. -/
def live : Frames t → ℕ
  | [] => 0
  | a::w => (if a = blank t then 0 else 1) + live w

lemma expected_live (p : Parameter) (t n : ℕ) :
    (p.masks t n).E (fun w => live w) = n * (1-p.d^t) := by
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
    have hx : (p.column t).E (fun a => if blank t = a then 1 else 0) = p.d^t := by
      rw [← p.blank_mass]
      unfold Experiment.mass
      congr 1
      funext a
      by_cases h : blank t = a <;> simp [h]
    rw [hx,Nat.cast_add,Nat.cast_one]
    ring

end

end TruthMines.MultiTrace
