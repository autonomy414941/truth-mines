-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Map.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.MapData

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace GammaData

variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

lemma E_le_sq (i : ι) (t : ℝ) : Γ.E i t ≤ Γ.E i t * Γ.ℓ i t ^ 2 := by
  have h1 := Γ.ℓ_one i t
  have h0 := Γ.E_nonneg i t
  nlinarith [mul_nonneg h0 (by nlinarith : 0 ≤ Γ.ℓ i t ^ 2 - 1)]

lemma Eℓ_le_sq (i : ι) (t : ℝ) : Γ.E i t * Γ.ℓ i t ≤ Γ.E i t * Γ.ℓ i t ^ 2 := by
  have h1 := Γ.ℓ_one i t
  have h0 := Γ.E_nonneg i t
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ Γ.ℓ i t)) (by linarith : 0 ≤ Γ.ℓ i t - 1)]

lemma sum_bound {g : ι → ℝ → ℂ} {c : ℝ} (hg : ∀ ν, AEStronglyMeasurable (g ν))
    (hb : ∀ ν t, ‖g ν t‖ ≤ c * (Γ.E ν t * Γ.ℓ ν t ^ 2)) :
    (∀ ν, Integrable (g ν)) ∧ Summable (fun ν => ∫ t, ‖g ν t‖) ∧
      Summable (fun ν => ‖∫ t, g ν t‖) ∧ ‖∑' ν, ∫ t, g ν t‖ ≤ c * Γ.η := by
  have hi : ∀ ν, Integrable (g ν) := fun ν =>
    ((Γ.int ν).const_mul c).mono' (hg ν) (Eventually.of_forall (hb ν))
  have hle : ∀ ν, ∫ t, ‖g ν t‖ ≤ c * ∫ t, Γ.E ν t * Γ.ℓ ν t ^ 2 := by
    intro ν
    rw [← integral_const_mul]
    exact integral_mono (hi ν).norm ((Γ.int ν).const_mul c) (hb ν)
  have hs : Summable (fun ν => ∫ t, ‖g ν t‖) :=
    Summable.of_nonneg_of_le (fun ν => integral_nonneg (fun t => norm_nonneg _)) hle
      (Γ.summ.mul_left c)
  have hs' : Summable (fun ν => ‖∫ t, g ν t‖) :=
    Summable.of_nonneg_of_le (fun ν => norm_nonneg _)
      (fun ν => norm_integral_le_integral_norm _) hs
  refine ⟨hi, hs, hs', ?_⟩
  calc ‖∑' ν, ∫ t, g ν t‖ ≤ ∑' ν, ‖∫ t, g ν t‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ ∑' ν, c * ∫ t, Γ.E ν t * Γ.ℓ ν t ^ 2 :=
        Summable.tsum_le_tsum (fun ν => (norm_integral_le_integral_norm _).trans (hle ν)) hs'
          (Γ.summ.mul_left c)
    _ = c * Γ.η := by rw [tsum_mul_left]; rfl

lemma sum_sub_bound {g g' : ι → ℝ → ℂ} {c c' c'' : ℝ} (hg : ∀ ν, AEStronglyMeasurable (g ν))
    (hg' : ∀ ν, AEStronglyMeasurable (g' ν))
    (hb : ∀ ν t, ‖g ν t‖ ≤ c * (Γ.E ν t * Γ.ℓ ν t ^ 2))
    (hb' : ∀ ν t, ‖g' ν t‖ ≤ c' * (Γ.E ν t * Γ.ℓ ν t ^ 2))
    (hd : ∀ ν t, ‖g ν t - g' ν t‖ ≤ c'' * (Γ.E ν t * Γ.ℓ ν t ^ 2)) :
    ‖(∑' ν, ∫ t, g ν t) - ∑' ν, ∫ t, g' ν t‖ ≤ c'' * Γ.η := by
  obtain ⟨hi, -, hs, -⟩ := Γ.sum_bound hg hb
  obtain ⟨hi', -, hs', -⟩ := Γ.sum_bound hg' hb'
  obtain ⟨-, -, -, h⟩ := Γ.sum_bound (fun ν => (hg ν).sub (hg' ν)) hd
  rw [← (hs.of_norm).tsum_sub hs'.of_norm]
  simp_rw [← integral_sub (hi _) (hi' _)]
  exact h

lemma η_nonneg : 0 ≤ Γ.η :=
  tsum_nonneg fun i => integral_nonneg fun t =>
    mul_nonneg (Γ.E_nonneg i t) (sq_nonneg _)

lemma G_continuousAt {i : ι} {s : ℂ} (hs : 1 / 2 - P.θ ≤ s.re) : ContinuousAt (Γ.G i) s :=
  (Γ.G_an i s hs).continuousAt

lemma Rb_continuous {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) :
    Continuous (Γ.Rb Dp Dm i) := by
  have hθ := P.θ_pos
  have c1 : Continuous fun t : ℝ => Γ.G (X.bar i) (1 / 2 + pt (-P.θ) (-t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    apply ContinuousAt.comp (g := Γ.G (X.bar i)) (Γ.G_continuousAt (by simp))
    unfold pt
    fun_prop
  have c2 : Continuous fun t : ℝ => Γ.G i (1 / 2 + pt P.θ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    apply ContinuousAt.comp (g := Γ.G i) (Γ.G_continuousAt (by simp; linarith))
    unfold pt
    fun_prop
  have c3 : Continuous fun t : ℝ => Dm (X.bar i) (-t) := (h.cont_m _).comp continuous_neg
  have c4 := h.cont_p i
  unfold Rb
  refine Continuous.div (continuous_const.mul (c1.mul (Complex.continuous_exp.comp c3)))
    (c2.mul (Complex.continuous_exp.comp c4)) (fun t => ?_)
  exact mul_ne_zero (Γ.G_ne i _ (by simp; linarith)) (Complex.exp_ne_zero _)

lemma fb_continuous {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) :
    Continuous (Γ.fb Dp Dm i) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply ContinuousAt.clog ((continuous_const.add (Γ.Rb_continuous h i)).continuousAt)
  apply Complex.mem_slitPlane_of_norm_lt_one
  linarith [Γ.norm_Rb_le_half h i t]

end GammaData

end TruthMines.Results.TwistPatterns.Reflection
