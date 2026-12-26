module

public import TruthMines.Results.CircularTrace.Prefix

/-!
# Observable values of the prefix polynomial
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

def score (p : Parameter) (f : Signal) (x : Bits) := cm (trace p x) f

lemma score_cons (p : Parameter) (f : Signal) (a : Sym) (x : Bits) :
    score p f (a::x) = p.d*score p f x +
      rate p*score p (fun y => f (a::y)) x := by
  apply Complex.ext <;> simp only [score,cm,trace_cons,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]

lemma score_bound (hf : ∀ u : Bits, u.length ≤ n → ‖f u‖ ≤ B)
    (hx : x.length ≤ n) : ‖score p f x‖ ≤ B :=
  cm_bound fun u hu => hf u ((trace_le hu).trans hx)

lemma score_pull (p : Parameter) (z : ℂ) (w : Bits) (f : Signal) (x : Bits) :
    score p (pull z w f) x = (rate p:ℂ)^w.length *
      pull (p.d+rate p*z) w (score p f) x := by
  induction x generalizing w with
  | nil =>
    cases w <;> simp [score,cm,trace_empty]
    rfl
  | cons a x ih =>
    cases w with
    | nil => simp [show pull z [] f = f by funext l; simp]
    | cons b w =>
      rw [score_cons,ih,pull_cons]
      by_cases he : a = b
      · have hh : (fun y => pull z (b::w) f (a::y)) =
            fun y => z*pull z (b::w) f y + pull z w f y := by
          funext y
          simp [pull_cons,he]
        rw [hh,show score p (fun y => z*pull z (b::w) f y + pull z w f y) x =
            z*score p (pull z (b::w) f) x + score p (pull z w f) x by
              simp only [score,cm_add,cm_mul],ih,ih,ite_eq_left he,List.length_cons,pow_succ]
        ring
      have hh : (fun y => pull z (b::w) f (a::y)) = fun y => z*pull z (b::w) f y := by
        funext y
        simp [pull_cons,he]
      rw [hh,show score p (fun y => z*pull z (b::w) f y) x =
          z*score p (pull z (b::w) f) x by simp only [score,cm_mul],ih,ite_eq_right he]
      ring

lemma extract_arc (p : Parameter) (hE : 1 ≤ E) (P : Polynomial ℂ)
    (hh : ∀ v, ‖v‖ ≤ 1 → ‖P.eval v‖ ≤ exp E) (he : exp (-E) ≤ ‖P.eval 0‖) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ exp (-(2000*E/rate p)) ≤ ‖P.eval (p.d+rate p*z)‖ := by
  have hp := rate_pos p
  let Q := P.comp (Polynomial.C (p.d:ℂ)*Polynomial.X)
  have heq (v : ℂ) : Q.eval v = P.eval (p.d*v) := by simp [Q,Polynomial.eval_comp]
  have hu (v : ℂ) (hv : ‖v‖ = 1) : ‖Q.eval v‖ ≤ exp E := by
    rw [heq]
    apply hh
    rw [norm_rmul _ p.pos.le,hv,mul_one]
    exact p.lt.le
  obtain ⟨v,hv,hv',hg⟩ := arc_base (show 0 < rate p/5 by positivity)
    (by linarith [rate_lt p]) hE Q hu (by simpa only [heq,mul_zero])
  have ht : (rate p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨p.d*(v-1)/(rate p:ℂ),?_,?_⟩
  · rw [norm_div,norm_rmul _ p.pos.le,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_le_one hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.lt.le).trans (by linarith)
  rw [mul_div_cancel₀ _ ht,show (p.d:ℂ) + p.d*(v-1) = p.d*v by ring]
  rwa [heq,show 400*E/(rate p/5) = 2000*E/rate p by ring] at hg

end

end TruthMines.Results.CircularTrace
