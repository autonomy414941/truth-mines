module

public import TruthMines.Results.CircularTrace.OrbitGap

/-!
# A nonvanishing arc inside the accessible frequency disk
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

open Polynomial

def rotationPoly (w : Bits) (f : Signal) (x : Bits) : Polynomial ℂ :=
  ∑ i ∈ range x.length, embed f w (x.rotate i)

lemma rotation_eval (w : Bits) (f : Signal) (x : Bits) (z : ℂ) :
    (rotationPoly w f x).eval z = cuts (pull z w f) x := by
  simp only [rotationPoly,cuts,pull,eval_finsetSum]

def readTest (p : Parameter) (z : ℂ) (w : Bits) (f : Signal) :=
  cuts (reroot p (pull z w f))

lemma read_expectation (p : Parameter) (z : ℂ) (w : Bits) (f : Signal) (x : Bits) :
    cm (circular p x) (readTest p z w f) =
      (rate p:ℂ)^w.length * (rotationPoly w (score p f) x).eval (p.d+rate p*z) := by
  rw [readTest,transfer_cuts,rotation_eval,cuts,cuts,mul_sum]
  exact sum_congr rfl fun _ _ => score_pull _ _ _ _ _

lemma uniform_pull (hz : ‖z‖ ≤ 1) (hB : 0 ≤ B)
    (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ B) (hx : x.length ≤ n) (w : Bits) :
    ‖pull z w f x‖ ≤ (↑n+1)^w.length*B :=
  (pull_bound hz hB hf hx w).trans (by gcongr)

lemma polynomial_bound (hz : ‖z‖ ≤ 1) (hB : 0 ≤ B)
    (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ B) (hx : x.length ≤ n) (w : Bits) :
    ‖(rotationPoly w (score p f) x).eval z‖ ≤ n*((↑n+1)^w.length*B) := by
  rw [rotation_eval]
  exact cuts_le (fun _ hu => uniform_pull hz hB (fun _ hv => score_bound hf hv) hu w)
    (by positivity) hx

lemma reroot_bound
    (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ B) (hx : x.length ≤ n) :
    ‖reroot p f x‖ ≤ B/rate p := by
  refine (norm_add_le _ _).trans ?_
  have hp := rate_pos p
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.pos,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  refine (add_le_add (hf _ hx) (mul_le_mul_of_nonneg_left (hf _
    (by rw [List.length_tail]; omega)) (div_nonneg p.pos.le hp.le))).trans_eq ?_
  field_simp
  unfold rate
  ring

lemma read_bound (hz : ‖z‖ ≤ 1) (hB : 0 ≤ B)
    (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ B) (hx : x.length ≤ n) (w : Bits) :
    ‖readTest p z w f x‖ ≤ n*(((↑n+1)^w.length*B)/rate p) := by
  have hp := rate_pos p
  exact cuts_le (fun _ hu => reroot_bound
    (fun _ hv => uniform_pull hz hB hf hv w) hu) (by positivity) hx

lemma witness (hx : x.length = n) (hy : y.length = n) (hE : 1 ≤ E) (hB : 0 ≤ B)
    (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ B)
    (hcost : 2*(n*((↑n+1)^w.length*B)) ≤ exp E)
    (hg : exp (-E) ≤ ‖cuts (pull 0 w (score p f)) x - cuts (pull 0 w (score p f)) y‖) :
    ∃ g, (∀ u : Bits, u.length ≤ n → ‖g u‖ ≤ n*(((↑n+1)^w.length*B)/rate p)) ∧
      rate p^w.length * exp (-(2000*E/rate p)) ≤ ‖cm (circular p x) g - cm (circular p y) g‖ := by
  let Q := rotationPoly w (score p f) x - rotationPoly w (score p f) y
  have he : exp (-E) ≤ ‖Q.eval 0‖ := by
    simpa only [Q,eval_sub,rotation_eval] using hg
  have hh (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖Q.eval z‖ ≤ exp E := by
    unfold Q
    rw [eval_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (polynomial_bound hz hB hf hx.le w)
      (polynomial_bound hz hB hf hy.le w)).trans ?_)
    rwa [← two_mul]
  obtain ⟨z,hz,hg'⟩ := extract_arc p hE Q hh he
  refine ⟨readTest p z w f,fun _ hu => read_bound hz hB hf hu w,?_⟩
  rw [read_expectation,read_expectation,← mul_sub,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (rate_pos p)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (rate_pos p).le _)
  simpa only [Q,eval_sub] using hg'

end

end TruthMines.Results.CircularTrace
