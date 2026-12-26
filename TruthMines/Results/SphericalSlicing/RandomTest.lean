module

public import TruthMines.Results.SphericalSlicing.Separation

/-!
# Duality for a random family of discontinuous tests

An averaged absolute difference bound is enough. We choose a sign on
each test before averaging, and extend the resulting Lipschitz function
from the sphere.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]

    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Measure B} [IsProbabilityMeasure P]

theorem random_test {X : A → E} (hm : Measurable X)
    (hx : ∀ a, X a = 0 ∨ ‖X a‖ = 1) {F : B → E → ℝ}
    (hf : Measurable (Function.uncurry F)) (hb : ∀ w z, |F w z| ≤ 1) (hz : ∀ w, F w 0 = 0)
    {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ z z' : E, ‖z‖ = 1 → ‖z'‖ = 1 →
      (∫ w, |F w z - F w z'| ∂P) ≤ L * ‖z-z'‖) :
    (∫ w, |gap μ ν (fun a => F w (X a))| ∂P) ≤ (1+2*L) * transport μ ν X := by
  let c (w : B) := Real.sign (gap μ ν (fun a => F w (X a)))
  let f (z : E) := ∫ w, c w * F w z ∂P
  have hc : Measurable c := measurable_sign.comp (measurable_gap μ ν
    (F := fun w a => F w (X a)) (hf.comp (measurable_fst.prodMk (hm.comp measurable_snd))))
  have h1 (w : B) (z : E) : |c w * F w z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sign_bound _)).trans (hb w z)
  have hi (ρ : Measure A) [IsProbabilityMeasure ρ] :
      Integrable (fun p : A × B => c p.2 * F p.2 (X p.1)) (ρ.prod P) :=
    int_bounded ((hc.comp measurable_snd).mul
      (hf.comp (measurable_snd.prodMk (hm.comp measurable_fst)))) (K := 1)
      (fun p => h1 p.2 (X p.1))
  have he : gap μ ν (fun a => extendUnit f (X a)) =
      ∫ w, |gap μ ν (fun a => F w (X a))| ∂P := by
    have hg : ∀ a, extendUnit f (X a) = f (X a) := by
      intro a
      rcases hx a with h|h
      · simp [h, f, hz]
      · exact extend_unit _ h
    rw [gap_congr μ ν hg, gap_integral (F := fun a w => c w * F w (X a)) (hi μ) (hi ν)]
    exact integral_congr_ae (ae_of_all _ fun w => by dsimp only; rw [gap_smul]; exact sign_mul_eq_abs _)
  have hb' (z : E) (_ : ‖z‖ = 1) : |f z| ≤ 1 := abs_mean_le (fun w => h1 w z)
  have hl' (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |f x - f y| ≤ L * ‖x-y‖ := by
    have hm' (z : E) : Measurable (fun w => F w z) := hf.comp measurable_prodMk_right
    have hj (z : E) := int_bounded (μ := P) (hc.mul (hm' z)) (K := 1) (fun w => h1 w z)
    have hk (z : E) := int_bounded (μ := P) (hm' z) (K := 1) (fun w => hb w z)
    refine (integral_error (hj x) (hj y) ((hk x).sub (hk y)).abs ?_).trans (hl _ _ hx hy)
    exact ae_of_all _ fun w => by
      dsimp only [Pi.mul_apply]
      rw [← mul_sub, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (sign_bound _)
  have hc' (a : A) : ‖X a‖ ≤ 1 := by rcases hx a with h|h <;> simp [h]
  rw [← he]
  exact (le_abs_self _).trans (gap_le_transport μ ν hc' (by positivity) (extend_zero f)
    (extend_lip hL hb' hl'))

end TruthMines.SphericalSlicing
