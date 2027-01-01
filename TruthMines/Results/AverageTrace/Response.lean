module

public import TruthMines.Results.AverageTrace.Inverse
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A bound for damped recurrences on words
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {ι : Type} {x y w : List ι} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List ι → ℂ} {α β γ : ℂ}

lemma norm_rmul (a : ℝ) (ha : 0 ≤ a) (z : ℂ) : ‖(a:ℂ)*z‖ = a*‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

lemma norm_mix (h : ‖α‖+‖β‖ ≤ 1) (hz : ‖z‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖α*z + β*v‖ ≤ B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ‖α‖*B+‖β‖*B := by gcongr
    _ ≤ B := by rw [← add_mul]; exact mul_le_of_le_one_left ((norm_nonneg _).trans hz) h

lemma response (ha : a ≤ 1) (hB : 0 ≤ B)
    (h0 : ‖f []‖ ≤ L)
    (h : ∀ (u : List ι) (b : ι), u.length < N →
      ‖f (u++[b])‖ ≤ exp (-a)*‖f u‖ + B*exp (-a*u.length))
    (hx : x.length ≤ N) :
    ‖f x‖ ≤ (L+3*x.length*B)*exp (-a*x.length) := by
  induction x using List.reverseRecOn with
  | nil => simpa
  | append_singleton x b ih =>
    simp only [List.length_append,List.length_singleton] at hx ⊢
    refine (h x b hx).trans ?_
    have he := (exp_le_exp.mpr ha).trans (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
    calc
      _ ≤ exp (-a)*((L+3*x.length*B)*exp (-a*x.length)) + B*exp (-a*x.length) := by
        gcongr
        exact ih (by omega)
      _ = (L+3*x.length*B+exp a*B)*exp (-a*(x.length+1:ℝ)) := by
        rw [show -a*(x.length+1:ℝ) = -a + -a*x.length by ring,exp_add,exp_neg]
        field_simp
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le

structure Room (p : Parameter) (a δ : ℝ) (R N : ℕ) (B : ℝ) : Prop where
  pos : 0 < a
  small : a ≤ 1
  nonneg : 0 ≤ δ
  width : (↑R+1)*δ ≤ rate p/2
  base : 4 ≤ B
  cost : 6*(↑N+1)*4^R/rate p ≤ B

namespace Room

lemma one (H : Room p a δ R N B) : 1 ≤ B := by linarith [H.base]

lemma le (H : Room p a δ R N B) (hr : r ≤ R) :
    3*(↑N+1)*(4^r/rate p) ≤ B/2 := by
  have hp := rate_pos p
  have hh : (4:ℝ)^r ≤ 4^R := pow_le_pow_right₀ (by norm_num) hr
  rw [← mul_div_assoc]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ H.cost
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (N:ℝ) by positivity)]

lemma le' (H : Room p a δ R N B) (hr : r ≤ R) :
    3*(↑N+1)*4^r ≤ B/2 := by
  refine le_trans ?_ (H.le hr)
  have := rate_pos p
  gcongr
  exact le_div_self (by positivity) this (rate_lt p).le

end Room

lemma Room.absorb (H : Room p a δ R N B) (k : ℕ) (hn : n ≤ N)
    (hL : L ≤ B^k) (ht : 0 ≤ t) (hc : 3*(↑N+1)*t ≤ B/2) :
    L+3*n*(t*B^k) ≤ B^(k+1) := by
  have hb := H.base
  have hb' : (0:ℝ) ≤ B^k := by positivity
  have hn' : 3*(n:ℝ)*t ≤ B/2 := by
    refine le_trans ?_ hc
    gcongr
    exact (Nat.cast_le.mpr hn).trans (by linarith)
  rw [pow_succ]
  linarith only [hL,mul_le_mul_of_nonneg_right hn' hb',
    mul_le_mul_of_nonneg_left hb hb',hb']

lemma force_step (f : List ι → ℂ) (z : ℂ) (r : ℕ) (b : ι) (x : List ι) :
    f (x++[b]) = z*f x + 4^r*((f (x++[b])-z*f x)/4^r) := by
  field_simp
  ring

end

end TruthMines.Results.AverageTrace
