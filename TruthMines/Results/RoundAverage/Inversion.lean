module

public import TruthMines.Results.RoundAverage.Evaluation

/-!
# Stable inversion of prefix probabilities on arbitrary populations
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind)
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open Polynomial

lemma inside_bound (hz : ‖z‖ ≤ p.d) (w x : Bits) :
    ‖pull z w (fun _ => 1) x‖ ≤ (rate p)⁻¹ ^ w.length := by
  have hp := rate_pos p
  induction x generalizing w with
  | nil => cases w <;> simp; positivity
  | cons a x ih =>
    cases w with
    | nil => simp
    | cons b w =>
      rw [pull_cons]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have h : ‖if a = b then pull z w (fun _ => 1) x else 0‖ ≤ (rate p)⁻¹ ^ w.length := by
        split
        · exact ih _
        rw [norm_zero]
        positivity
      refine (add_le_add (mul_le_mul hz (ih (b::w)) (norm_nonneg _) p.pos.le) h).trans_eq ?_
      rw [List.length_cons,pow_succ]
      field_simp
      unfold rate
      ring

lemma value_bound (P : Experiment Bits) (hz : ‖z‖ ≤ p.d) (w : Bits) :
    ‖value P w z‖ ≤ (rate p)⁻¹ ^ w.length :=
  cm_bound fun _ _ => inside_bound hz _ _

def startsWith (w : Bits) (x : Bits) := x.take w.length = w

lemma value_zero (P : Experiment Bits) (w : Bits) :
    value P w 0 = (prob P (startsWith w):ℂ) := by
  rw [value,prob,← cm_real]
  apply congrArg (cm P)
  funext x
  by_cases h : x.take w.length = w <;> simp [pull_zero,ind,startsWith,h]

lemma read_arc (hE : 1 ≤ E) (hb : 2*((rate p)⁻¹ ^ w.length) ≤ exp E)
    (hg : exp (-E) ≤ |prob P (startsWith w) - prob Q (startsWith w)|) :
    ∃ z, ‖z‖ ≤ 1/4 ∧ rate p ^ w.length * exp (-(8000*E/rate p)) ≤
      ‖value (P.bind (trace p)) w z - value (Q.bind (trace p)) w z‖ := by
  obtain ⟨F,hF⟩ := poly_value P w
  obtain ⟨G,hG⟩ := poly_value Q w
  let D := (F-G).comp (C (p.d:ℂ)*Polynomial.X)
  have he (v : ℂ) : D.eval v = value P w (p.d*v) - value Q w (p.d*v) := by
    simp [D,eval_comp,hF,hG]
  have hu (v : ℂ) (hv : ‖v‖ = 1) : ‖D.eval v‖ ≤ exp E := by
    have hl : ‖(p.d:ℂ)*v‖ ≤ p.d := by rw [norm_rmul _ p.pos.le,hv,mul_one]
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (value_bound P hl w)
      (value_bound Q hl w)).trans (by rwa [← two_mul]))
  have h₀ : exp (-E) ≤ ‖D.eval 0‖ := by
    rwa [he,mul_zero,value_zero,value_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hp := rate_pos p
  obtain ⟨v,_,hv,hv'⟩ := arc_base (show 0 < rate p/20 by positivity)
    (by linarith [rate_lt p]) hE D hu h₀
  refine ⟨p.d*(v-1)/(rate p:ℂ),?_,?_⟩
  · rw [norm_div,norm_rmul _ p.pos.le,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_le_iff₀ hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.lt.le).trans (by linarith)
  rw [through_trace,through_trace,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
    show (p.d:ℂ)+p.d*(v-1) = p.d*v by ring,← mul_sub,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [he,show 400*E/(rate p/20) = 8000*E/rate p by ring] at hv'
  exact mul_le_mul_of_nonneg_left hv' (by positivity)

/-- Precision at which the bounded count tests recover any length-l prefix
probability, without knowing anything about the suffix distribution. -/
structure Accuracy (p : Parameter) (l : ℕ) (E ε : ℝ) : Prop where
  pos : 0 ≤ ε
  size : 1 ≤ E
  bound : 2*((rate p)⁻¹ ^ l) ≤ exp E
  cost : 2^l * 2 * ε < rate p ^ l * exp (-(8000*E/rate p))

lemma Accuracy.recover (h : Accuracy p l E ε) (hp : within P n) (hq : within Q n)
    (hw : w.length = l) (ht : ∀ i ≤ n,
      |(P.bind (trace p)).E (tally w i) - (Q.bind (trace p)).E (tally w i)| ≤ ε) :
    |prob P (startsWith w) - prob Q (startsWith w)| ≤ exp (-E) := by
  subst l
  by_contra! hh
  obtain ⟨z,hz,hg⟩ := read_arc h.size h.bound hh.le
  exact h.cost.not_ge (hg.trans (value_close (hp.trace p) (hq.trace p) hz h.pos ht))

end

end TruthMines.Results.RoundAverage
