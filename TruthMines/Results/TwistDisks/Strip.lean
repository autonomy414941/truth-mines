module

public import TruthMines.Results.TwistDisks.Left
public import TruthMines.Results.TwistClusters.Damping

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Weighting the interpolated first moment

The direct edge can be moved inwards, while the cost of using the
reflected series can be made arbitrarily close to the third power.
This is where any fixed saving in the shifted sum suffices.
-/

open HybridDensity.LogFree TwistClusters

variable {F : Family 3} {δ ε Q : ℝ}

theorem crude (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists) (hε : 0 < ε) (hε' : ε < 1/4)
    (hQ : 1 ≤ Q) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, -ε ≤ z.re → z.re ≤ 1 →
      ‖remainder F Q m z‖ ≤ B * (1+|z.im|)^6 := by
  obtain ⟨C,hC,h⟩ := growth_bound hf hε hε'.le
  have hp : 0 < Q := by linarith
  have hc : 0 < C := by linarith
  refine ⟨(family Q).card * (C * Q^6) + Q^2,by positivity,fun z hl hu => ?_⟩
  rw [remainder,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_assoc,← nsmul_eq_mul,← sum_const]
    refine norm_sum_le_of_le _ fun x hx => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (x.χ.norm_le_one _)).trans
      ((h x (ha x) z hl (by linarith)).trans ?_)
    rw [mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow_of_exponent_le (twist_height_ge_one _ _) (show power 3 ε ≤ ((6:ℕ):ℝ) from ?_)).trans ?_
    · unfold power
      push_cast
      linarith
    have ht := (mem_family hp.le).mp hx
    gcongr
  exact (main_le ha hp.le m).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

private theorem put_weight {p C D : ℝ} {z : ℂ} {v : ℂ} (hc : 0 < C) (hcd : C ≤ D)
    (hQ : 1 ≤ Q) (hp : p+(2+δ)*(z.re-1/2) ≤ 2-20*ε)
    (h : ‖v‖ ≤ C * Q^p * (1+|z.im|)^6) :
    Real.exp ((2+δ)*Real.log Q*(z.re-1/2)) * ‖v‖ ≤
      D * Q^(2-20*ε) * (1+|z.im|)^6 := by
  have h₀ : 0 < Q := by linarith
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [show (2+δ)*Real.log Q*(z.re-1/2) = Real.log Q*((2+δ)*(z.re-1/2)) by ring,
    ← Real.rpow_def_of_pos h₀]
  calc
    _ = C * Q^(p+(2+δ)*(z.re-1/2)) * (1+|z.im|)^6 := by rw [Real.rpow_add h₀ p]; ring
    _ ≤ _ := by have := hc.trans_le hcd; gcongr

def Weighted (F : Family 3) (δ ε C Q : ℝ) (m : ℕ) :=
  ∀ z : ℂ, z.re = -ε ∨ z.re = 1-δ/2 →
    Real.exp ((2+δ)*Real.log Q*(z.re-1/2)) * ‖remainder F Q m z‖ ≤
      C * Q^(2-20*ε) * (1+|z.im|)^6

theorem edges (hf : F.Admissible) (ha : ∀ x, x ∈ F.twists)
    (hs : spectral F) (hr : RootCancellation F.root) {B : ℝ}
    (h : Correlation F.a δ B) (hB : 0 < B) (hδ : 0 < δ) (hδ' : δ < 1/4)
    (hε : 0 < ε) (hε' : ε ≤ δ/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Q^ε →
      Weighted F δ ε C Q m := by
  obtain ⟨C,hC,hc⟩ := left_edge hf ha hs hr hε (by linarith)
  obtain ⟨D,hD,hd⟩ := right_edge hf ha h hB hδ hδ' hε
  refine ⟨C+D,by positivity,fun Q hQ m hm hM z hz => ?_⟩
  rcases hz with hz|hz
  · exact put_weight hC (le_add_of_nonneg_right hD.le) hQ
      (by rw [hz]; nlinarith) (hc Q hQ m z hz)
  exact put_weight hD (le_add_of_nonneg_left hC.le) hQ
    (by rw [hz]; nlinarith [sq_nonneg δ]) (hd Q hQ m hm hM z hz)

end TruthMines.Results.TwistDisks
