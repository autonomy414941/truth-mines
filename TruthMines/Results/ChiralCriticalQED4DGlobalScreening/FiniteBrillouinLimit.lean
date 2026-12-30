/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteBrillouinPush
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BrillouinRectangularGrid

/-! # Infinite-volume free Maxwell covariance

The finite Fourier average is reindexed by centered integer
representatives of the actual finite momentum torus. Its bounded
Brillouin projection kernel is continuous away from zero on the
fundamental box, so the rectangular Riemann limit applies without
restrictions on the relative axis lengths or the positive charges.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Filter Set MeasureTheory Topology Fin.NatCast
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

def brillouinGridEquiv (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    BrillouinGrid L ≃ Site4D L :=
  Equiv.piCongrRight fun μ =>
    (ZMod.finEquiv (L μ)).toEquiv.trans
      { toFun := fun q => q - (brillouinCenterIndex L μ : ZMod (L μ))
        invFun := fun q => q + (brillouinCenterIndex L μ : ZMod (L μ))
        left_inv := fun q => sub_add_cancel q _
        right_inv := fun q => add_sub_cancel_right q _ }

theorem brillouinGridEquiv_apply (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) (μ : Fin 4) :
    brillouinGridEquiv L p μ = (brillouinGridInteger L p μ : ZMod (L μ)) := by
  change (ZMod.finEquiv (L μ)) (p μ) - (brillouinCenterIndex L μ : ZMod (L μ)) = _
  have hp : (ZMod.finEquiv (L μ)) (p μ) = ((p μ).val : ZMod (L μ)) := by
    have hfin (n : ℕ) [NeZero n] (a : Fin n) :
        ZMod.finEquiv n a = (a.val : ZMod n) := by
      cases n with
      | zero => exact Fin.elim0 a
      | succ n =>
        change a = (a.val : Fin (n+1))
        exact (Fin.cast_val_eq_self a).symm
    exact hfin (L μ) (p μ)
  rw [hp]
  unfold brillouinGridInteger
  push_cast
  rfl

/-- The integer representative of a centered grid cell gives the
same lattice Fourier character, including for negative coordinates. -/
theorem brillouinGridWavehat (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) (μ : Fin 4) :
    finiteWavehat (brillouinGridEquiv L p) μ =
      brillouinWavehat (brillouinGridPoint L p) μ := by
  unfold finiteWavehat brillouinWavehat
  rw [brillouinGridEquiv_apply,ZMod.stdAddChar_coe]
  congr 2
  unfold brillouinGridPoint brillouinMesh
  push_cast
  ring

theorem brillouinGridCharacter (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) (y : SiteZ4) :
    star (latticeCharacter (brillouinGridEquiv L p) (torusSiteOfZ4 L y)) =
      Complex.exp (-((∑ μ : Fin 4, brillouinGridPoint L p μ * (y μ : ℝ) : ℝ):ℂ) * Complex.I) := by
  rw [latticeCharacter_conj]
  unfold latticeCharacter torusSiteOfZ4
  have he (μ : Fin 4) :
      ZMod.stdAddChar ((-brillouinGridEquiv L p) μ * (y μ : ZMod (L μ))) =
        Complex.exp (-((brillouinGridPoint L p μ * (y μ : ℝ) : ℝ):ℂ) * Complex.I) := by
    have hh : (-brillouinGridEquiv L p) μ * (y μ : ZMod (L μ)) =
        ((-(brillouinGridInteger L p μ) * y μ : ℤ):ZMod (L μ)) := by
      simp only [Pi.neg_apply,brillouinGridEquiv_apply]
      push_cast
      rfl
    rw [hh,ZMod.stdAddChar_coe]
    congr 1
    unfold brillouinGridPoint brillouinMesh
    push_cast
    ring
  simp_rw [he,← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_mul,Finset.sum_neg_distrib]

theorem brillouinGridAntisym (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) :
    antisymPlaquetteFourierZ4 supp c (finiteWavevector (brillouinGridEquiv L p)) μ ν =
      antisymPlaquetteFourierZ4 supp c (brillouinGridPoint L p) μ ν := by
  unfold antisymPlaquetteFourierZ4
  apply Finset.sum_congr rfl
  intro y _
  rw [← torusSiteOfZ4_character,brillouinGridCharacter]

theorem brillouinGridKernel (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (p : BrillouinGrid L) (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ) :
    brillouinProjectedQuadratic (finiteWavevector (brillouinGridEquiv L p))
        (antisymPlaquetteFourierZ4 supp c (finiteWavevector (brillouinGridEquiv L p))) =
      brillouinProjectedQuadratic (brillouinGridPoint L p)
        (antisymPlaquetteFourierZ4 supp c (brillouinGridPoint L p)) := by
  unfold brillouinProjectedQuadratic
  simp_rw [brillouinMomentumSq_eq_sum_normSq,← finiteWavehat_brillouin,brillouinGridWavehat,
    brillouinGridAntisym]

theorem brillouinGridAverage_eq_finite (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ) (e₀ : ℝ) (he : 0 < e₀) :
    freeMaxwellExpectation L e₀ 1 (fun A => (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2) =
      (Fintype.card (BrillouinGrid L):ℝ)⁻¹ *
        ∑ p : BrillouinGrid L, brillouinProjectedQuadratic (brillouinGridPoint L p)
          (antisymPlaquetteFourierZ4 supp c (brillouinGridPoint L p)) := by
  rw [freeMaxwell_torusPlaquetteTest_brillouinAverage supp c e₀ he,
    ← Fintype.card_congr (brillouinGridEquiv L)]
  congr 1
  symm
  exact Fintype.sum_equiv (brillouinGridEquiv L) _ _ (fun p => (brillouinGridKernel L p supp c).symm)

theorem brillouinMomentumSq_pos_halfOpen {q : Fin 4 → ℝ}
    (hq : q ∈ brillouinHalfOpen) (hn : q ≠ 0) : 0 < brillouinMomentumSq q := by
  obtain ⟨μ,hμ⟩ : ∃ μ, q μ ≠ 0 := by
    by_contra! hh
    apply hn
    funext μ
    exact hh μ
  have hrad := hq μ (mem_univ μ)
  have hp : Real.sin (q μ / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hμ with hm|hm
    · have hs : 0 < Real.sin (-(q μ / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hrad.1,Real.pi_pos])
      rw [Real.sin_neg] at hs
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hrad.2,Real.pi_pos])).ne'
  refine lt_of_lt_of_le (show 0 < 4 * (Real.sin (q μ / 2))^2 by positivity) ?_
  unfold brillouinMomentumSq
  exact Finset.single_le_sum (f := fun j : Fin 4 => 4 * (Real.sin (q j / 2))^2)
    (fun j _ => mul_nonneg (by norm_num) (sq_nonneg _)) (mem_univ μ)

theorem continuousAt_brillouinFreeKernel (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ)
    {q : Fin 4 → ℝ} (hq : q ∈ brillouinHalfOpen) (hn : q ≠ 0) :
    ContinuousAt (fun q => brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q)) q := by
  unfold brillouinProjectedQuadratic
  have hD : Continuous brillouinMomentumSq := by unfold brillouinMomentumSq; fun_prop
  have hN : Continuous (fun q => ∑ ν : Fin 4, Complex.normSq
      (∑ μ : Fin 4, star (brillouinWavehat q μ)*antisymPlaquetteFourierZ4 supp c q μ ν)) := by
    unfold brillouinWavehat antisymPlaquetteFourierZ4
    fun_prop
  exact (continuousAt_const.div hD.continuousAt (brillouinMomentumSq_pos_halfOpen hq hn).ne').mul hN.continuousAt

/-- Exact thermodynamic limit of the free, regulated-gauge-normalized
Maxwell field-strength covariance on every rectangular exhaustion
of the integer lattice, for arbitrary positive charges. -/
theorem freeMaxwell_torusPlaquetteTest_tendsto (L : ℕ → Fin 4 → ℕ) [∀ n μ, NeZero (L n μ)]
    (hL : ∀ μ, Tendsto (fun n => L n μ) atTop atTop)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n)
    (supp : Finset SiteZ4) (c : SiteZ4 → Fin 4 → Fin 4 → ℝ) :
    Tendsto (fun n => freeMaxwellExpectation (L n) (e n) 1
      (fun A => (fieldStrengthPairing (torusPlaquetteTest supp c) A)^2)) atTop
      (𝓝 (freeMaxwellZ4QuadraticForm supp c)) := by
  let K : (Fin 4 → ℝ) → ℝ := fun q =>
    brillouinProjectedQuadratic q (antisymPlaquetteFourierZ4 supp c q)
  let C : ℝ := ∑ ν : Fin 4,∑ μ : Fin 4,(∑ x∈supp, |c x μ ν-c x ν μ|)^2
  have hcont : ∀ᵐ q ∂volume.restrict brillouinHalfOpen, ContinuousAt K q := by
    have haz : ∀ᵐ q : Fin 4 → ℝ ∂volume, q ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_brillouinHalfOpen,ae_restrict_of_ae haz] with q hq hn
    exact continuousAt_brillouinFreeKernel supp c hq hn
  have hbd (q : Fin 4 → ℝ) : ‖K q‖ ≤ C := by
    dsimp [K,C]
    rw [abs_of_nonneg (brillouinProjectedQuadratic_nonneg _ _)]
    exact brillouinFreeKernel_bounded supp c q
  have ht := brillouinGridAverage_tendsto L hL K (measurable_brillouinFreeKernel supp c) C hbd hcont
  exact Tendsto.congr' (Eventually.of_forall fun n =>
      (brillouinGridAverage_eq_finite (L n) supp c (e n) (he n)).symm) ht

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
