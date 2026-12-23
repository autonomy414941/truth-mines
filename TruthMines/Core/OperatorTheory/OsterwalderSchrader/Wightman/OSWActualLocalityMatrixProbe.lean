
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualGradedEnergyProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWPositiveFrequencyUniquenessProbe
import Mathlib.Tactic

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWPointJetsComplex OSWPositiveFrequencyUniqueness

namespace OSWActualLocalityMatrix

def matrixHol {F : ScalarFamily} (h : ReflectedOSTimeData F) (u v : Hilb h)
    (z : ℂ) : ℂ := inner ℂ u (intrinsicHol h (-I*z) v)

theorem matrixHol_cont {F : ScalarFamily} (h : ReflectedOSTimeData F) (u v : Hilb h) :
    ContinuousOn (matrixHol h u v) {z | 0≤z.im} := by
  apply ((innerSL ℂ u).continuous.comp_continuousOn
    ((intrinsicHol_semigroup h).2.2.2.2.1 v)).comp
    (continuous_const.mul continuous_id).continuousOn
  intro z hz
  change 0≤(-I*z).re
  simpa [Complex.mul_re] using hz

theorem matrixHol_hol {F : ScalarFamily} (h : ReflectedOSTimeData F) (u v : Hilb h) :
    DifferentiableOn ℂ (matrixHol h u v) {z | 0<z.im} := by
  have hd : Differentiable ℂ (fun z : ℂ => -I*z) := by fun_prop
  apply ((innerSL ℂ u).differentiable.comp_differentiableOn
    (evolution_orbit_hol (intrinsicT h 1) (intrinsicT_isPositive h 1) (intrinsicT_norm h 1) v)).comp
    hd.differentiableOn
  intro z hz
  change 0<(-I*z).re
  simpa [Complex.mul_re] using hz

/-- The actual OS time-boundary matrix elements are determined by their
values on any real interval, in precisely the sign convention of the
genuine Wick regulator. -/
theorem intrinsicPhysicalTime_matrix_unique {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (u v u' v' : Hilb h)
    (hLoc : ∀ᶠ t : ℝ in 𝓝 0, inner ℂ u (intrinsicPhysicalTime h t v)=
      inner ℂ u' (intrinsicPhysicalTime h t v')) :
    ∀ t : ℝ, inner ℂ u (intrinsicPhysicalTime h t v)=inner ℂ u' (intrinsicPhysicalTime h t v') := by
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.1 hLoc
  let D := matrixHol h u v-matrixHol h u' v'
  have hC : ContinuousOn D {z | 0≤z.im} :=
    (matrixHol_cont h u v).sub (matrixHol_cont h u' v')
  have hH : DifferentiableOn ℂ D {z | 0<z.im} :=
    (matrixHol_hol h u v).sub (matrixHol_hol h u' v')
  have hh (t : ℝ) (ht : t∈Ioo (-δ) δ) : D t=0 := by
    have htB : t∈Metric.ball (0:ℝ) δ := by
      simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using ht
    exact sub_eq_zero.mpr (hB htB)
  have hZ := continuous_upper_boundary_zero_on_interval (by linarith : -δ<δ) hC hH hh
  exact fun t=>sub_eq_zero.mp (hZ t)

/-- Suffix shifts of genuine Wightman products are compared through
the actual OS time matrix elements. This covers a cut on either
side of the adjacent pair, not an assumed full spectator tube. -/
theorem actual_Wick_suffix_time_line_unique {F W : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (G : ActualWickBorchersGram (Hilb h.reflectedTimeData) W)
    (hSame : G.timeAction=intrinsicPhysicalTime h.reflectedTimeData)
    (m n m' n' : ℕ) (f : Test m) (g : Test n) (f' : Test m') (g' : Test n') :
    let P (t : ℝ) := W (m+n) (fun _=>PUnit.unit)
      (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)
        (translationTest n (-timeVector t) g))
    let P' (t : ℝ) := W (m'+n') (fun _=>PUnit.unit)
      (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f')
        (translationTest n' (-timeVector t) g'))
    (∀ᶠ t : ℝ in 𝓝 0,P t=P' t) → ∀ t,P t=P' t := by
  dsimp only
  intro ht
  have hU (t : ℝ) :
      W (m+n) (fun _=>PUnit.unit)
        (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)
          (translationTest n (-timeVector t) g)) =
      inner ℂ (G.q m f) (intrinsicPhysicalTime h.reflectedTimeData t (G.q n g)) := by
    rw [←G.gram,G.time_covariance,hSame]
  have hU' (t : ℝ) :
      W (m'+n') (fun _=>PUnit.unit)
        (combineTests (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f')
          (translationTest n' (-timeVector t) g')) =
      inner ℂ (G.q m' f') (intrinsicPhysicalTime h.reflectedTimeData t (G.q n' g')) := by
    rw [←G.gram,G.time_covariance,hSame]
  simp only [hU,hU'] at ht ⊢
  exact intrinsicPhysicalTime_matrix_unique h.reflectedTimeData _ _ _ _ ht

#print axioms intrinsicPhysicalTime_matrix_unique
#print axioms actual_Wick_suffix_time_line_unique
end OSWActualLocalityMatrix
