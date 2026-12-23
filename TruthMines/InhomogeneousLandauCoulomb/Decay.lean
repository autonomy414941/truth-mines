import TruthMines.InhomogeneousLandauCoulomb.KernelIdentity

/-!
# Classes of decaying functions
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- Partial derivatives. -/
def partialD (g : V → ℝ) (v : V) (i : Fin 3) : ℝ := fderiv ℝ g v (EuclideanSpace.single i 1)

/-- Continuous functions bounded by a multiple of `(1 + |z|)^{-k}`. -/
structure Dec (k : ℝ) (F : V → ℝ) : Prop where
  cont : Continuous F
  bound : ∃ C, 0 ≤ C ∧ ∀ z, |F z| ≤ C * (1 + ‖z‖) ^ (-k)

variable {k : ℝ}

lemma japanese_le_one (hk : 0 ≤ k) (z : V) : (1 + ‖z‖) ^ (-k) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith)

lemma Dec.integrable (hk : 3 < k) {F : V → ℝ} (hF : Dec k F) : Integrable F := by
  obtain ⟨C, _, hb⟩ := hF.bound
  exact ((integrable_japanese hk).const_mul C).mono' hF.cont.aestronglyMeasurable
    (ae_of_all _ hb)

lemma Dec.mul (hk : 0 ≤ k) {F H : V → ℝ} (hF : Dec k F) (hH : Dec k H) :
    Dec k fun z => F z * H z := by
  obtain ⟨C, hC, h1⟩ := hF.bound
  obtain ⟨C', hC', h2⟩ := hH.bound
  refine ⟨hF.cont.mul hH.cont, C * C', by positivity, fun z => ?_⟩
  have hJ := japanese_le_one hk z
  rw [abs_mul]
  calc |F z| * |H z| ≤ (C * (1 + ‖z‖) ^ (-k)) * (C' * 1) := by
        gcongr
        · exact h1 z
        · exact (h2 z).trans (by gcongr)
    _ = _ := by ring

lemma norm_single_one (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : V)‖ = 1 := by simp

lemma Decays.dec {u : V → ℝ} (hu : Decays k u) : Dec k u := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  exact ⟨hu.smooth.continuous, C, hC, fun z => (hb z).1⟩

lemma Decays.dec_partial {u : V → ℝ} (hu : Decays k u) (i : Fin 3) :
    Dec k fun v => partialD u v i := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  have h1 := (continuous_fderiv2 hu.smooth).1
  refine ⟨by unfold partialD; fun_prop, C, hC, fun z => ?_⟩
  refine ((fderiv ℝ u z).le_opNorm _).trans ?_
  rw [norm_single_one, mul_one]
  exact (hb z).2.1

lemma Decays.dec_hess {u : V → ℝ} (hu : Decays k u) (i j : Fin 3) :
    Dec k fun v => hess u v i j := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  have h1 := (continuous_fderiv2 hu.smooth).2
  refine ⟨by unfold hess; fun_prop, C, hC, fun z => ?_⟩
  refine ((fderiv ℝ (fderiv ℝ u) z).le_opNorm₂ _ _).trans ?_
  rw [norm_single_one, norm_single_one, mul_one, mul_one]
  exact (hb z).2.2

end TruthMines.LandauCoulomb
