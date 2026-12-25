module

public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.HalfLines
public import TruthMines.Core.MeasureTheory.GaugeTheory.OSReflectionPositivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonExpectationReal

/-! # The summed Wilson reflection inequality with two boundary-fixed spatial legs -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge

open _root_.MeasureTheory
variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem fold_pair (β : ℝ) (F G : Colour → GaugeConfig 2 L → ℂ)
    (cf : ∀ p, Continuous (F p)) (cg : ∀ p, Continuous (G p)) :
    (∑ p, wilsonExpectationC 2 L β (fun U => star (F p (siteReflectConfig U)) * G p U)) =
    wilsonExpectationC 2 L β (fun U => ∑ p, star (F p (siteReflectConfig U)) * G p U) := by
  exact (wilsonExpectationC_finsetSum _ _ _ fun p _ =>
    (continuous_star.comp ((cf p).comp continuous_siteReflectConfig)).mul (cg p)).symm

/-- Removing the two transverse legs costs the squared Hilbert–Schmidt norm 4
of their tensor; the other OS diagonal is the actual product of wound traces. -/
theorem boundarySchwarz {H : ℕ} (he : L 0 = 2*H) (β : ℝ)
    (A B C D : GaugeConfig 2 L → SUN 2)
    (ca : Continuous A) (cb : Continuous B) (cc : Continuous C) (cd : Continuous D)
    (loc : ∀ U V : GaugeConfig 2 L, (∀ e, IsClosedPosHalfLink H e → U e = V e) →
      A U = A V ∧ B U = B V ∧ C U = C V ∧ D U = D V)
    (fixed : ∀ U, C (siteReflectConfig U) = C U ∧ D (siteReflectConfig U) = D U) :
    ‖wilsonExpectationC 2 L β (fun U => (A U * C U * (B U)⁻¹ * (D U)⁻¹).1.trace)‖^2 ≤
      4 * (wilsonExpectationC 2 L β fun U =>
        (A U * (A (siteReflectConfig U))⁻¹).1.trace *
        (B (siteReflectConfig U) * (B U)⁻¹).1.trace).re := by
  let F : Colour → GaugeConfig 2 L → ℂ := fun p U => edges (C U) (D U) p
  let G : Colour → GaugeConfig 2 L → ℂ := fun p U => legs (A U) (B U) p
  have entry (X : GaugeConfig 2 L → SUN 2) (h : Continuous X) (i j : Fin 2) :
      Continuous fun U => (X U).1 i j := (continuous_subtype_val.comp h).matrix_elem i j
  have cf (p : Colour) : Continuous (F p) := (continuous_star.comp (entry _ cc _ _)).mul (entry _ cd _ _)
  have cg (p : Colour) : Continuous (G p) := (entry _ ca _ _).mul (continuous_star.comp (entry _ cb _ _))
  have h := wilsonExpectationC_siteReflect_cauchy_schwarz he β F G cf cg
    (fun p U V h => by obtain ⟨_,_,c,d⟩ := loc U V h; simp only [F,c,d])
    (fun p U V h => by obtain ⟨a,b,_,_⟩ := loc U V h; simp only [G,a,b])
  rw [fold_pair β F G cf cg, ← Complex.re_sum, ← Complex.re_sum,
    fold_pair β F F cf cf, fold_pair β G G cg cg] at h
  have mixed (U : GaugeConfig 2 L) : (∑ p, star (F p (siteReflectConfig U)) * G p U) =
      (A U * C U * (B U)⁻¹ * (D U)⁻¹).1.trace := by
    simp only [F,G,(fixed U).1,(fixed U).2,contract_mixed]
  have diagF (U : GaugeConfig 2 L) : (∑ p, star (F p (siteReflectConfig U)) * F p U) = 4 := by
    simp only [F,(fixed U).1,(fixed U).2,contract_edges]
  have diagG (U : GaugeConfig 2 L) : (∑ p, star (G p (siteReflectConfig U)) * G p U) =
      (A U * (A (siteReflectConfig U))⁻¹).1.trace *
      (B (siteReflectConfig U) * (B U)⁻¹).1.trace := contract_legs _ _ _ _
  have const4 : wilsonExpectationC 2 L β (fun _ => (4:ℂ)) = 4 := by
    rw [← integral_wilsonMeasure_complex]; simp
  simpa only [mixed, diagF, diagG, const4, Complex.re_ofNat] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
