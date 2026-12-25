module

public import TruthMines.Results.PlanarSignUncertainty.Statement

/-!
# Basic Lemmas and Self-Fourier Transfer Theorem for Planar Positive Sign Uncertainty
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PlanarSignUncertainty

open MeasureTheory

theorem planarNormSq_nonneg (x : Plane) : 0 ≤ planarNormSq x := by
  unfold planarNormSq
  positivity

theorem planarNorm_nonneg (x : Plane) : 0 ≤ planarNorm x :=
  Real.sqrt_nonneg _

@[simp]
theorem planarNormSq_zero : planarNormSq (0 : Plane) = 0 := by
  simp [planarNormSq]

@[simp]
theorem planarNorm_zero : planarNorm (0 : Plane) = 0 := by
  simp [planarNorm]

theorem sq_le_planarNormSq_of_le_planarNorm {R : ℝ} {x : Plane}
    (hR : 0 ≤ R) (hx : R ≤ planarNorm x) :
    R ^ 2 ≤ planarNormSq x := by
  have hsq : R ^ 2 ≤ (planarNorm x) ^ 2 := by
    nlinarith [planarNorm_nonneg x]
  simpa [planarNorm, Real.sq_sqrt (planarNormSq_nonneg x)] using hsq

theorem lastSignChangeRadius_le {g : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hg : EventuallyNonnegOutside g R) :
    lastSignChangeRadius g ≤ R := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨hr, -⟩
    exact hr
  · exact ⟨hR, hg⟩

theorem lastSignChangeRadius_nonneg {g : Plane → ℝ} :
    0 ≤ lastSignChangeRadius g := by
  apply Real.sInf_nonneg
  rintro r ⟨hr, -⟩
  exact hr

theorem planarSignUncertaintyPlus_nonneg : 0 ≤ planarSignUncertaintyPlus := by
  apply Real.sInf_nonneg
  rintro v ⟨_, _, rfl⟩
  exact Real.sqrt_nonneg _

/-- **Self-Fourier Witness Upper-Bound Transfer Theorem**:
If `f : ℝ² → ℝ` is continuous, integrable, nonzero, satisfies `f̂(ξ) = f(ξ)` for all `ξ ∈ ℝ²`,
`f(0) ≤ 0`, and `f(x) ≥ 0` whenever `‖x‖₂ ≥ R` (with `R ≥ 0`), then `f ∈ AdmissiblePlus` and
`A₊(2) ≤ R`. -/
theorem planarSignUncertaintyPlus_le_of_selfFourier
    {f : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R)
    (hcont : Continuous f)
    (hint : Integrable f)
    (hnz : ∃ x : Plane, f x ≠ 0)
    (heig : ∀ ξ : Plane, planarFourier f ξ = (f ξ : ℂ))
    (h0 : f 0 ≤ 0)
    (hpos : EventuallyNonnegOutside f R) :
    planarSignUncertaintyPlus ≤ R := by
  have hre : planarFourierRe f = f := by
    funext ξ
    simp [planarFourierRe, heig ξ]
  have hadm : AdmissiblePlus f := {
    continuous_f := hcont
    integrable_f := hint
    integrable_fourier := by
      have hfeq : planarFourier f = fun ξ => Complex.ofRealCLM (f ξ) := funext heig
      rw [hfeq]
      exact Complex.ofRealCLM.integrable_comp hint
    fourier_real := fun ξ => by simp [heig ξ]
    nonzero := hnz
    origin_nonpos := h0
    fourier_origin_nonpos := by simpa [hre] using h0
    eventually_nonneg := ⟨R, hR, hpos⟩
    fourier_eventually_nonneg := ⟨R, hR, by simpa [hre] using hpos⟩
  }
  have hrad_le : lastSignChangeRadius f ≤ R := lastSignChangeRadius_le hR hpos
  have hrad_nn : 0 ≤ lastSignChangeRadius f := lastSignChangeRadius_nonneg
  have hv_le :
      Real.sqrt (lastSignChangeRadius f * lastSignChangeRadius (planarFourierRe f)) ≤ R := by
    rw [hre, ← sq, Real.sqrt_sq hrad_nn]
    exact hrad_le
  refine le_trans ?_ hv_le
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨_, _, rfl⟩
    exact Real.sqrt_nonneg _
  · exact ⟨f, hadm, rfl⟩

end TruthMines.Results.PlanarSignUncertainty
