module

public import TruthMines.Results.StrictCircle.Mean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Entropy for nonnegative functions of a finite uniform random variable.
A product of one-letter tests bounds the entropy of all the marginals
simultaneously. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Results.FractionalSpectrum Real
namespace TruthMines.Results.StrictCircle

variable {I : Type} [Fintype I] [Nonempty I] {n : ℕ}

def ent (f : I → ℝ) : ℝ := av (fun i => f i * log (f i)) - av f * log (av f)

def loss (x y : ℝ) := x * log x - x * log y - x + y

theorem loss_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (√x - √y)^2 ≤ loss x y := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [loss, Real.sq_sqrt hy.le]
  have px := sqrt_pos.2 hx
  have py := sqrt_pos.2 hy
  have t := log_le_sub_one_of_pos (div_pos py px)
  rw [log_div py.ne' px.ne', log_sqrt hy.le, log_sqrt hx.le] at t
  have t' := (le_div_iff₀ px).mp (le_sub_iff_add_le.mp t)
  have p := mul_le_mul_of_nonneg_right t' px.le
  rw [mul_assoc, ← sq, sq_sqrt hx.le] at p
  unfold loss
  nlinarith only [p, sq_sqrt hx.le, sq_sqrt hy.le]

theorem loss_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * loss x y ≤ (x-y)^2 := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [loss,sq]
  have t := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at t
  have q := (le_div_iff₀ hy).mp (le_sub_iff_add_le.mp t)
  unfold loss
  nlinarith only [mul_le_mul_of_nonneg_left q hx.le]

theorem ent_loss (f : I → ℝ) : ent f = av (fun i => loss (f i) (av f)) := by
  unfold loss ent
  rw [av_add, av_sub, av_sub, av_mul, av_const]
  ring

omit [Nonempty I] in
theorem av_zero_of_nonneg {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (h : av f = 0) :
    f = fun _ => 0 := by
  funext i
  have := av_single hf i
  rw [h, mul_zero] at this
  exact le_antisymm this (hf i)

theorem ent_hellinger {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    av (fun i => (√(f i) - √(av f))^2) ≤ ent f := by
  rw [ent_loss]
  rcases (av_nonneg hf).eq_or_lt with h|h
  · rw [av_zero_of_nonneg hf h.symm]
    simp [av_const,loss]
  · exact av_le fun i => loss_lower (hf i) h

theorem ent_nonneg {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ ent f :=
  (av_nonneg fun _ => sq_nonneg _).trans (ent_hellinger hf)

omit [Nonempty I] in
theorem test_one {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hs : ∀ i, 0 < f i → 0 < g i) (h : av g = 1) :
    av (fun i => f i * log (g i)) ≤ ent f := by
  have t (i : I) : f i * log (g i) ≤ f i * log (f i) - f i * log (av f) - f i + av f * g i := by
    rcases (hf i).eq_or_lt with e|e
    · rw [← e]
      simp only [zero_mul, sub_zero,zero_add]
      exact mul_nonneg (av_nonneg hf) (hg i)
    have p := av_pos hf e
    have q := hs i e
    have w := (sq_nonneg _).trans (loss_lower e.le (mul_pos p q))
    rw [loss,log_mul p.ne' q.ne'] at w
    linarith
  have u := av_le t
  rw [av_add, av_sub,av_sub,av_mul,mul_av,h] at u
  unfold ent
  linarith

omit [Nonempty I] in
theorem test {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hs : ∀ i, 0 < f i → 0 < g i) (h : 0 < av g) :
    av (fun i => f i * log (g i)) ≤ ent f + av f * log (av g) := by
  have p := test_one hf (fun i => div_nonneg (hg i) h.le)
    (fun i hi => div_pos (hs i hi) h) (by rw [av_div,div_self h.ne'])
  have t (i : I) : f i * log (g i / av g) = f i * log (g i) - f i * log (av g) := by
    rcases (hf i).eq_or_lt with e|e
    · simp [← e]
    rw [log_div (hs i e).ne' h.ne',mul_sub]
  simp_rw [t] at p
  rw [av_sub,av_mul] at p
  linarith

def marginal (f : Word I (n+1) → ℝ) (i : Fin (n+1)) (a : I) := av fun x => f (ins i a x)

omit [Nonempty I] in
theorem av_marginal (f : Word I (n+1) → ℝ) (i : Fin (n+1)) :
    av (marginal f i) = av f := (av_ins' i f).symm

omit [Nonempty I] in
theorem marginal_nonneg {f : Word I (n+1) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (i : Fin (n+1)) (a : I) : 0 ≤ marginal f i a := av_nonneg fun _ => hf _

omit [Nonempty I] in
theorem marginal_pos {f : Word I (n+1) → ℝ} (hf : ∀ x, 0 ≤ f x)
    {x : Word I (n+1)} (hx : 0 < f x) (i : Fin (n+1)) : 0 < marginal f i (x i) := by
  apply av_pos (i := fun j => x (i.succAbove j)) (fun _ => hf _)
  rwa [ins_word]

theorem ent_marginals {f : Word I (n+1) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ i, ent (marginal f i)) ≤ ent f := by
  rcases (av_nonneg hf).eq_or_lt with h|h
  · rw [av_zero_of_nonneg hf h.symm]
    simp [ent,av_marginal,marginal,av_const]
  let g (i : Fin (n+1)) (a : I) := marginal f i a / av f
  have gp (i : Fin (n+1)) (a : I) := div_nonneg (marginal_nonneg hf i a) h.le
  have supp (x : Word I (n+1)) (hx : 0 < f x) (i : Fin (n+1)) : 0 < g i (x i) :=
    div_pos (marginal_pos hf hx i) h
  have one (i : Fin (n+1)) : av (g i) = 1 := by
    unfold g
    rw [av_div,av_marginal,div_self h.ne']
  have p := test_one (g := fun x => ∏ i, g i (x i)) hf
    (fun x => prod_nonneg fun i _ => gp i (x i))
    (fun x hx => prod_pos fun i _ => supp x hx i) (by rw [av_word_prod]; simp [one])
  have e (x : Word I (n+1)) :
      f x * log (∏ i, g i (x i)) = ∑ i, f x * log (g i (x i)) := by
    rcases (hf x).eq_or_lt with h0|hx
    · simp [← h0]
    rw [Real.log_prod (fun i _ => (supp x hx i).ne'),mul_sum]
  simp_rw [e] at p
  rw [av_sum (fun i x => f x * log (g i (x i)))] at p
  refine le_trans (le_of_eq ?_) p
  apply sum_congr rfl
  intro i _
  rw [av_ins' i (fun x => f x * log (g i (x i)))]
  simp only [ins_at,av_mul]
  change ent (marginal f i) = av (fun a => marginal f i a * log (marginal f i a / av f))
  rw [ent,av_marginal, ← av_marginal f i,← av_mul,← av_sub]
  apply av_congr
  intro a
  rw [av_marginal]
  rcases (marginal_nonneg hf i a).eq_or_lt with ha|ha
  · simp [← ha]
  rw [log_div ha.ne' h.ne',mul_sub]

end TruthMines.Results.StrictCircle
