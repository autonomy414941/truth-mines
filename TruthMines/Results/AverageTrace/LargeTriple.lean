module

public import TruthMines.Results.AverageTrace.Arc

/-!
# Simultaneous large Fourier values at two prescribed frequency differences
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real
open scoped ComplexConjugate

open InnerProductSpace Metric Polynomial

variable {r E L : ℝ} {u v t : ℂ}

lemma exp_twice {x y : ℝ} (h : x+1 ≤ y) : exp x + exp x ≤ exp y := by
  have hh := exp_le_exp.mpr h
  rw [exp_add] at hh
  nlinarith [exp_pos x,add_one_le_exp (1:ℝ)]

lemma large_triple (hr : 0 ≤ r) (ht : r < 1) (hu : ‖u‖ = 1) (hw : ‖t‖ = 1) (hv : ‖v‖ < 1)
    (hE : 1 ≤ E) (hL : 1 ≤ L)
    (h₁ : ∀ z, ‖z‖ = 1 → poissonKernel 0 r z ≤ L * poissonKernel 0 v z)
    (h₂ : ∀ z, ‖z‖ = 1 → poissonKernel 0 (u*r) z ≤ L * poissonKernel 0 v z)
    (h₃ : ∀ z, ‖z‖ = 1 → poissonKernel 0 (t*r) z ≤ L * poissonKernel 0 v z)
    (P : ℂ[X]) (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ exp E)
    (hs : exp (-E) ≤ ‖P.eval v‖) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖1-z‖ ≤ 5*(1-r) ∧ exp (-(100*L*E)) ≤ ‖P.eval z‖ ∧
      exp (-(100*L*E)) ≤ ‖P.eval (u*z)‖ ∧ exp (-(100*L*E)) ≤ ‖P.eval (t*z)‖ := by
  have hP₀ : P ≠ 0 := by
    rintro rfl
    simp at hs
    exact (exp_pos _).not_ge hs
  have hEl : E ≤ L*E := le_mul_of_one_le_left (by linarith) hL
  let ε := exp (-(100*L*E))
  obtain ⟨Q,hq,hb⟩ := outer_poly P hP₀ (show 0 < ε from exp_pos _)
  let f := fun z : ℂ => 2*E - log ‖Q.eval z‖
  have hf : HarmonicOnNhd f (closedBall 0 1) := by
    simpa only [one_mul] using loss_harmonic Q (fun z hz => (hq z hz).1) (2*E) (norm_one (α := ℂ))
  have hg : HarmonicOnNhd (fun z => f (u*z)) (closedBall 0 1) :=
    loss_harmonic Q (fun z hz => (hq z hz).1) _ hu
  have hi : HarmonicOnNhd (fun z => f (t*z)) (closedBall 0 1) :=
    loss_harmonic Q (fun z hz => (hq z hz).1) _ hw
  have hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z := by
    intro z hz
    refine sub_nonneg.mpr ((log_le_iff_le_exp (norm_pos_iff.mpr (hq z hz.le).1)).mpr ?_)
    apply (hb _ hz).trans
    exact (add_le_add (hP z hz) (exp_le_exp.mpr (show -(100*L*E) ≤ E by linarith))).trans
      (exp_twice (by linarith))
  have hfv : f v ≤ 3*E := by
    have hh := hs.trans (hq v hv.le).2
    have := (le_log_iff_exp_le (norm_pos_iff.mpr (hq v hv.le).1)).mpr hh
    unfold f
    linarith
  have hr' : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_nonneg hr] using ht
  have hu' : ‖u*r‖ < 1 := by rwa [norm_mul,hu,one_mul]
  have hfr := (harnack hr' hv hf hpos h₁).trans (mul_le_mul_of_nonneg_left hfv (by linarith : 0 ≤ L))
  have hfu := (harnack hu' hv hf hpos h₂).trans (mul_le_mul_of_nonneg_left hfv (by linarith : 0 ≤ L))
  have ht' : ‖t*r‖ < 1 := by rwa [norm_mul,hw,one_mul]
  have hft := (harnack ht' hv hf hpos h₃).trans (mul_le_mul_of_nonneg_left hfv (by linarith : 0 ≤ L))
  have hts : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f (t*z) :=
    fun z hz => hpos _ (by rw [norm_mul,hw,hz,one_mul])
  have hgg : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f (u*z) :=
    fun z hz => hpos _ (by rw [norm_mul,hu,hz,one_mul])
  obtain ⟨z,hz,ha,hf'⟩ := good_arc hr ht ((hf.add hg).add hi)
    (fun z hz => add_nonneg (add_nonneg (hpos _ hz) (hgg _ hz)) (hts _ hz)) (show 0 < 9*L*E by linarith)
    (by change f r + f (u*r) + f (t*r) ≤ _; linarith)
  change f z + f (u*z) + f (t*z) ≤ _ at hf'
  have large (w : ℂ) (hw : ‖w‖ = 1) (hd : f w ≤ 72*L*E) : ε ≤ ‖P.eval w‖ := by
    have hh : ε+ε ≤ ‖Q.eval w‖ := by
      rw [← exp_log (norm_pos_iff.mpr (hq w hw.le).1)]
      apply exp_twice
      unfold f at hd
      linarith
    linarith [hb w hw]
  exact ⟨z,hz,ha,large z hz (by linarith [hgg z hz,hts z hz]),
    large (u*z) (by rw [norm_mul,hu,hz,one_mul]) (by linarith [hpos z hz,hts z hz]),
    large (t*z) (by rw [norm_mul,hw,hz,one_mul]) (by linarith [hpos z hz,hgg z hz])⟩

end

end TruthMines.Results.AverageTrace
