module

public import TruthMines.Results.TwistDisks.Continuation
public import TruthMines.Results.TwistDisks.Discrepancy
public import TruthMines.Results.HybridDensity.Completion

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # The first moment to the left of absolute convergence -/

variable {F : Family 3} {δ B ε : ℝ}

def mainTerm (Q : ℝ) (m : ℕ) : ℂ := if m = 1 then (family Q).card else 0

def remainder (F : Family 3) (Q : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (∑ x ∈ family Q, x.χ m * F.L x z) - mainTerm Q m

theorem diff (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists) (Q : ℝ) (m : ℕ) :
    Differentiable ℂ (remainder F Q m) := by
  exact (Differentiable.fun_sum (u := family Q)
    (A := fun x z => x.χ m * F.L x z)
    (fun x _ => (hf.differentiable_L (ha x)).const_mul _)).sub_const _

private theorem term_eq (hf : F.Admissible) (Q : ℝ) (m n : ℕ) (z : ℂ) :
    (∑ x ∈ family Q, x.χ m * LSeries.term (fun k => F.a k * x.χ k) z n)
      - (if n = 1 then mainTerm Q m else 0) = LSeries.term (coeff F Q m) z n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne n 1 with rfl | hn'
  · by_cases hm : m = 1
    · subst m
      simp [hf.mult.1,coeff,off,mainTerm]
    simp [hf.mult.1,coeff,off,mainTerm,hm]
  have hmn : m*n ≠ 1 := fun h => hn' (Nat.eq_one_of_dvd_one ⟨m,h.symm.trans (mul_comm _ _)⟩)
  rw [ite_eq_right hn',sub_zero,LSeries.term_of_ne_zero hn,coeff,off,ite_eq_right hmn,mul_sum,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [LSeries.term_of_ne_zero hn,Nat.cast_mul,map_mul]
  ring

theorem series (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (Q : ℝ) (m : ℕ) (z : ℂ) (hz : 1 < z.re) :
    LSeriesHasSum (coeff F Q m) z (remainder F Q m z) := by
  let f (x : Twist) (n : ℕ) :=
    x.χ m * LSeries.term (fun k => F.a k * x.χ k) z n
  have hs : HasSum (fun n => ∑ x ∈ family Q, f x n) (∑ x ∈ family Q, x.χ m * F.L x z) :=
    hasSum_sum (f := f) fun x _ => (hf.series x (ha x) z hz).mul_left _
  have hc : HasSum (fun n : ℕ => if n = 1 then mainTerm Q m else 0) (mainTerm Q m) :=
    hasSum_ite_eq (1:ℕ) (mainTerm Q m)
  unfold LSeriesHasSum remainder
  apply (hs.sub hc).congr_fun
  exact fun n => (term_eq hf Q m n z).symm

theorem right_edge (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (h : Correlation F.a δ B) (hB : 0 < B) (hδ : 0 < δ) (hδ' : δ < 1/4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Q^ε →
      ∀ z : ℂ, z.re = 1-δ/2 →
        ‖remainder F Q m z‖ ≤ C * Q^(1+4*ε) * (1+|z.im|)^6 := by
  obtain ⟨K,hK,hk⟩ := discrepancy hf h hB hδ hδ' hε
  refine ⟨K/(δ/2),by positivity,fun Q hQ m hm hM z hz => ?_⟩
  have h₀ : 0 < Q := by linarith
  have he := right_continuation (by linarith : 0 < 1-δ) (by linarith) (by positivity)
    (hk Q hQ m hm hM) (diff hf ha Q m) (series hf ha Q m) z (by linarith)
  rw [show z.re-(1-δ) = δ/2 by linarith] at he
  have h₁ : ‖z‖ ≤ (1+|z.im|)^6 := by
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    have ht : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (add_le_add_left ht _).trans (le_self_pow₀ (by simp) (by norm_num))
  refine he.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans (le_of_eq ?_))
  ring

end TruthMines.Results.TwistDisks
