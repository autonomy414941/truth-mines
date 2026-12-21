module

public import TruthMines.MultiTrace.Read

/-!
# Conditional independence and the single-read ambiguity bound
-/

@[expose] public section

namespace TruthMines.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

variable {q t n : ℕ}

namespace Parameter

variable (p : Parameter)

/-- Conditional distribution of all t reads of x. -/
def given (t : ℕ) (x : Word q) :=
  push (p.masks t x.length) (fun w => read w x)

lemma given_product (x : Word q) (f : Fin t → Word q → ℝ) :
    (p.given t x).E (fun y => ∏ i, f i (y i)) = ∏ i, avg p.d x (f i) := by
  induction x generalizing f with
  | nil => simp [given,eval_push,masks,read]
  | cons a x ih =>
    rw [given,eval_push,masks,List.length_cons,sample_succ]
    have he (b : Mark t) :
        (sample (p.column t) x.length).E (fun w => ∏ i, f i (read (b::w) (a::x) i)) =
          ∏ i, avg p.d x (fun y => f i (front (b i) a y)) :=
      ih (fun i y => f i (front (b i) a y))
    simp_rw [he]
    rw [p.column_product (fun i b => avg p.d x (fun y => f i (front b a y)))]
    exact prod_congr rfl fun i _ => (avg_cons a x (f i)).symm

lemma given_one (i : Fin t) (x : Word q) (f : Word q → ℝ) :
    (p.given t x).E (fun y => f (y i)) = avg p.d x f := by
  let g (j : Fin t) (y : Word q) := if i = j then f y else 1
  have ht (y : Views t (Fin q)) : (∏ j, g j (y j)) = f (y i) := by simp [g]
  have hv (j : Fin t) : avg p.d x (g j) = if i = j then avg p.d x f else 1 := by
    by_cases h : i = j
    · rw [show g j = f by funext y; simp [g,h],ite_eq_left h]
    rw [show g j = fun _ => 1 by funext y; simp [g,h],ite_eq_right h,avg_const]
  simpa only [ht,hv,Fintype.prod_ite_eq] using p.given_product x g

lemma given_mass (x : Word q) (y : Views t (Fin q)) :
    (p.given t x).mass y = ∏ i, channel p.d x (y i) := by
  let f (i : Fin t) (z : Word q) : ℝ := if y i = z then 1 else 0
  have he (i : Fin t) : avg p.d x (f i) = channel p.d x (y i) := by
    by_cases h : (y i).length ≤ x.length
    · simp [avg,f,mul_ite,h]
    simp [avg,f,mul_ite,h,channel_zero (not_le.mp h)]
  have ht : (p.given t x).mass y = (p.given t x).E (fun z => ∏ i, f i (z i)) := by
    unfold Experiment.mass
    apply congrArg (p.given t x).E
    funext z
    by_cases h : y = z
    · subst z
      simp [f]
    have hx : ¬∀ i, y i = z i := fun hh => h (funext hh)
    simp [f,prod_ite_zero,h,hx]
  rw [ht, given_product]
  simp_rw [he]

lemma given_entropy (t : ℕ) (x : Word q) :
    entropy (p.given t x) = -(t:ℝ)*row p.d x := by
  have he (y : Views t (Fin q)) (hy : 0 < (p.given t x).mass y) :
      -log ((p.given t x).mass y) = -∑ i, log (channel p.d x (y i)) := by
    rw [given_mass] at hy ⊢
    rw [log_prod]
    intro i hi hz
    exact hy.ne' (prod_eq_zero hi hz)
  rw [entropy,econgr he,eneg,Experiment.sum]
  have ht (i : Fin t) := p.given_one i x (fun z => log (channel p.d x z))
  simp_rw [ht]
  simp [row]

lemma given_upper (t : ℕ) (x : Word q) :
    entropy (p.given t x) ≤ -(x.length:ℝ)*t*noise p.d := by
  apply (entropy_push _ _).trans
  rw [masks,sample_entropy,column_entropy]
  exact le_of_eq (by ring)

lemma given_lower (i : Fin t) (x : Word q) :
    -(x.length:ℝ)*t*noise p.d ≤
      entropy (p.given t x) + (p.given t x).E (fun y => t * energy p.d (y i)) := by
  rw [given_entropy,Experiment.mul,given_one]
  linarith only [mul_le_mul_of_nonneg_left (row_le p.pos p.lt x) (Nat.cast_nonneg (α := ℝ) t)]

end Parameter

end

end TruthMines.MultiTrace
