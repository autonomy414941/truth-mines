module

public import TruthMines.Core.InformationTheory.DeletionChannel.TraceComplex
public import TruthMines.Results.AverageTrace.Counts

/-!
# Removing an output prefix in the stable regime
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind)
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}

def observed (p : Parameter) (f : Bits → ℂ) (k : ℕ) (x : Bits) :=
  cm (trace p x) (fun u => f (u.drop k))

lemma observed_cons (p : Parameter) (f : Bits → ℂ) (k : ℕ) (x : Bits) (a : Sym) :
    observed p f (k+1) (a :: x) =
      p.d * observed p f (k+1) x + rate p * observed p f k x := by
  simp only [observed, cm_cons, List.drop_succ_cons]

@[simp] lemma observed_zero (p : Parameter) (f : Bits → ℂ) (x : Bits) :
    observed p (invTest p f) 0 x = f x := by simp [observed,unbiased]

lemma observed_bound (p : Parameter) (hf : ∀ u : Bits, u.length ≤ N → ‖f u‖ ≤ L)
    (hx : x.length ≤ N) (k : ℕ) : ‖observed p f k x‖ ≤ L := by
  apply cm_bound
  intro u hu
  apply hf
  have := trace_le hu
  rw [List.length_drop]
  omega

private lemma convex_error (p : Parameter) {z' v' : ℂ} (hz : ‖z-z'-q‖ ≤ a) (hv : ‖v-v'-q‖ ≤ b) :
    ‖(p.d*z + rate p*v)-(p.d*z'+rate p*v')-q‖ ≤ p.d*a + rate p*b := by
  rw [show (p.d*z + rate p*v)-(p.d*z'+rate p*v')-q =
      p.d*(z-z'-q)+rate p*(v-v'-q) by unfold rate; push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg p.pos.le,
    abs_of_nonneg (rate_pos p).le]
  exact add_le_add (mul_le_mul_of_nonneg_left hz p.pos.le)
    (mul_le_mul_of_nonneg_left hv (rate_pos p).le)

lemma skip (hf : ∀ u : Bits, u.length ≤ N → ‖invTest p f u‖ ≤ L)
    (hq : ‖q‖ ≤ 2*L) (hx : x.length ≤ N) (hy : y.length ≤ N)
    (hix : i ≤ x.length) (hiy : i ≤ y.length)
    (h : ∀ j ≤ i, ‖f (x.drop j)-f (y.drop j)-q‖ ≤ ‖q‖/4) (k : ℕ) :
    ‖observed p (invTest p f) k x-observed p (invTest p f) k y-q‖ ≤
      ‖q‖/4 + 4*L*prob (bin p i) (fun n => n < k) := by
  have hL : 0 ≤ L := by linarith [norm_nonneg q]
  induction i generalizing x y k with
  | zero =>
    cases k with
    | zero =>
      rw [observed_zero,observed_zero]
      exact (by simpa using h 0 le_rfl : ‖f x - f y - q‖ ≤ ‖q‖/4).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (prob_ge _ _)))
    | succ k =>
      rw [prob,bin_zero,ind,ite_eq_left (Nat.zero_lt_succ _)]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_sub_le (observed p (invTest p f) (k+1) x)
        (observed p (invTest p f) (k+1) y),observed_bound p hf hx (k+1),
        observed_bound p hf hy (k+1),norm_nonneg q]
  | succ i ih =>
    cases k with
    | zero =>
      rw [observed_zero,observed_zero]
      exact (by simpa using h 0 (Nat.zero_le _) : ‖f x - f y - q‖ ≤ ‖q‖/4).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (prob_ge _ _)))
    | succ k =>
      obtain _|⟨a,x⟩ := x
      · simp at hix
      obtain _|⟨b,y⟩ := y
      · simp at hiy
      simp only [List.length_cons] at hx hy hix hiy
      have hh := ih (x := x) (y := y) (by omega) (by omega) (by omega) (by omega)
        (fun j hj => h (j+1) (by omega))
      rw [observed_cons,observed_cons]
      refine (convex_error p (hh (k+1)) (hh k)).trans_eq ?_
      simp only [prob,bin_step,Nat.succ_lt_succ_iff]
      unfold rate
      ring

lemma bin_short (hk : (k:ℝ) ≤ rate p / 2 * i) :
    prob (bin p i) (fun n => n < k) ≤ exp (-(rate p/2)^2*i/8) := by
  let u : Bits := List.replicate i 0
  have hu : u.length = i := List.length_replicate
  have h := short_tail p u (b := k) (by rwa [hu])
  rw [prob,trace_count p u (fun n => ind (n < k)),hu] at h
  exact h

end

end TruthMines.Results.AverageTrace
