module

public import TruthMines.Results.AverageTrace.Rotations

/-!
# A discrepancy in at most four Fourier factors
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {a b c t u δ E B L : ℝ} {z v q w α β γ : ℂ}
variable {M : ℂ → Prop} {φ F G : ℂ → ℂ} {n : ℕ}

structure Tiny (M : ℂ → Prop) (F G : ℂ → ℂ) (b L : ℝ) : Prop where
  two : ∀ {z w}, M z → M w → ‖z-w‖ ≤ b →
    ‖F z*conj (F w) - G z*conj (G w)‖ ≤ exp (-(200*L))
  three : ∀ {z w v}, M z → M w → M v → z*w = v →
    ‖F z*F w*conj (F v) - G z*G w*conj (G v)‖ ≤ exp (-(200*L))
  four : ∀ {z w v q}, M z → M w → M v → M q → z*q = w*v →
    ‖F z*conj (F w)*conj (F v)*F q - G z*conj (G w)*conj (G v)*G q‖ ≤ exp (-(200*L))

lemma Tiny.matches (h : Tiny M F G b L) (hb : 0 ≤ b) (hL : 10 ≤ L)
    (hg : ∀ z, M z → exp (-L) ≤ ‖F z-G z‖) :
    Matches M (fun z => relative (F z) (G z)) b (exp (-(100*L))) := by
  have ha (z : ℂ) (hz : M z) := amplitude hL (hg z hz)
    (square_gap (h.two hz hz (by simpa)))
  have hp (z : ℂ) (hz : M z) := (exp_pos _).trans_le (ha z hz).1
  have hq (z : ℂ) (hz : M z) := (exp_pos _).trans_le (ha z hz).2
  constructor
  · intro z hz
    exact rel_norm (hp z hz) (hq z hz)
  · intro z w hz hw hzw
    have hh := small_phase hL ?_ ?_ (h.two hz hw hzw)
    · simpa only [rel_mul,rel_conj] using hh
    · rw [norm_mul,Complex.norm_conj]
      refine le_trans ?_ (mul_le_mul (ha z hz).1 (ha w hw).1 (exp_pos _).le (norm_nonneg _))
      rw [← exp_add,exp_le_exp]
      linarith
    rw [norm_mul,Complex.norm_conj]
    exact mul_pos (hq z hz) (hq w hw)
  · intro z w v hz hw hv hzw
    have hh := small_phase hL ?_ ?_ (h.three hz hw hv hzw)
    · simpa only [rel_mul,rel_conj] using hh
    · simp only [norm_mul,Complex.norm_conj]
      have h₁ := (ha z hz).1
      have h₂ := (ha w hw).1
      have h₃ := (ha v hv).1
      refine le_trans (b := exp (-(2*L))*exp (-(2*L))*exp (-(2*L))) ?_ (by gcongr)
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith
    simp only [norm_mul,Complex.norm_conj]
    exact mul_pos (mul_pos (hq z hz) (hq w hw)) (hq v hv)
  · intro z w v q hz hw hv hq' hzw
    have hh := small_phase hL ?_ ?_ (h.four hz hw hv hq' hzw)
    · simpa only [rel_mul,rel_conj] using hh
    · simp only [norm_mul,Complex.norm_conj]
      have h₁ := (ha z hz).1
      have h₂ := (ha w hw).1
      have h₃ := (ha v hv).1
      have h₄ := (ha q hq').1
      refine le_trans (b := exp (-(2*L))*exp (-(2*L))*exp (-(2*L))*exp (-(2*L))) ?_ (by gcongr)
      rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
      linarith
    simp only [norm_mul,Complex.norm_conj]
    exact mul_pos (mul_pos (mul_pos (hq z hz) (hq w hw)) (hq v hv)) (hq q hq')

lemma phase_test (hm : Abundant M a) (ha : 0 < a) (ha' : 10*a ≤ 1) (hL : 10 ≤ L)
    (hb : exp (-L) ≤ b) (hg : ∀ z, M z → exp (-L) ≤ ‖F z-G z‖)
    (hf : ∀ z, M z → ‖F z‖ ≤ exp L) : ¬ Tiny M F G b L := by
  intro h
  have hb' := (exp_pos _).le.trans hb
  obtain ⟨z,hz,hp⟩ := (h.matches hb' hL hg).anchor ha ha' hm hL hb
  have hs := square_gap (h.two hz hz (by simpa))
  have he := amplitude hL (hg z hz) hs
  have hh := gap_rel ((exp_pos _).trans_le he.1) ((exp_pos _).trans_le he.2)
  have hc := (hg z hz).trans (hh.trans (add_le_add
    (mul_le_mul (hf z hz) hp (norm_nonneg _) (exp_pos _).le) hs))
  rw [← exp_add] at hc
  have h₁ := times_exp_lt (show (2:ℝ) < -L - (L + -(3*L)) + 1 by linarith)
  have h₂ := exp_le_exp.mpr (show -(100*L) ≤ L + -(3*L) by linarith)
  linarith

end

end TruthMines.Results.AverageTrace
