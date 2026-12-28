module

public import TruthMines.Results.WilsonWeakCoupling.Gauss

/-!
# Real continuous eigenfunctions from the physical transfer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped ENNReal InnerProductSpace

variable {L : ℕ} [NeZero L]

variable {v s : ℝ} {f : State L}

/-- Nonzero eigenvalues have pointwise integral eigenfunctions even
when the input vector is only given modulo a Haar null set. -/
theorem representative (hv : 0 < v) (hf : f ≠ 0)
    (he : spatialPhysicalWilsonTransfer (s^2) f = (v : ℂ) • f) :
    ∃ F : C(Slice L, ℂ), (∃ U, F U ≠ 0) ∧ (f.1 : Slice L → ℂ) =ᵐ[law L] ⇑F ∧
      ∀ U, (∫ V, ((bare L s).K U V : ℂ) * F V ∂(law L)) = (v : ℂ) * F U := by
  have hn := Complex.ofReal_ne_zero.mpr hv.ne'
  let F := (v : ℂ)⁻¹ • output s f
  have hF (U : Slice L) : output s f U = (v : ℂ) * F U := by
    change _ = (v : ℂ) * ((v : ℂ)⁻¹ * output s f U)
    rw [mul_inv_cancel_left₀ hn]
  have hae : (f.1 : Slice L → ℂ) =ᵐ[law L] ⇑F := by
    have h := physical_output s f
    rw [he] at h
    filter_upwards [h, Lp.coeFn_smul (v : ℂ) f.1] with U h₁ h₂
    apply mul_left_cancel₀ hn
    rw [← hF, ← h₁]
    exact h₂.symm
  refine ⟨F, ?_, hae, fun U => ?_⟩
  · by_contra! h
    apply hf
    apply Subtype.ext
    change f.1 = 0
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (law L)] with U hu hz
    rw [hu, hz]
    exact h U
  · rw [← hF, output_eq]
    exact integral_congr_ae (hae.mono fun V h => congrArg (((bare L s).K U V : ℂ) * ·) h.symm)

theorem real_mode (hv : 0 < v) (hf : f ≠ 0)
    (he : spatialPhysicalWilsonTransfer (s^2) f = (v : ℂ) • f) :
    ∃ A : C(Slice L, ℝ), (bare L s).step (law L) A = v • A ∧ ∃ U, A U ≠ 0 := by
  obtain ⟨F, ⟨U, hu⟩, _, hF⟩ := representative hv hf he
  obtain ⟨p, hp⟩ : ∃ p : ℂ →L[ℝ] ℝ, p (F U) ≠ 0 := by
    by_cases h : (F U).re = 0
    · exact ⟨Complex.imCLM, fun h' => hu (Complex.ext h h')⟩
    · exact ⟨Complex.reCLM, h⟩
  refine ⟨⟨_, p.continuous.comp F.continuous⟩, ?_, U, hp⟩
  apply ContinuousMap.ext
  intro W
  have hi : Integrable (fun V => ((bare L s).K W V : ℂ) * F V) (law L) :=
    ((Complex.continuous_ofReal.comp ((bare L s).continuous_right W)).mul
      F.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := p.integral_comp_comm hi
  rw [hF W] at h
  simp only [← Complex.real_smul, map_smul, smul_eq_mul] at h
  exact h

end TruthMines.WilsonWeakCoupling
