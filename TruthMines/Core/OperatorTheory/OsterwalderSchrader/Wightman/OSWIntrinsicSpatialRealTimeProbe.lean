
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWIntrinsicSpatialClusterProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualNativeVacuum

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open OSWIntrinsicSpatial OSWPointJetsComplex

namespace OSWIntrinsicSpatialRealTime

/-- A spatial translation of the original OS quotient also commutes
with its genuine Wick boundary group, by holomorphic uniqueness
from the real Euclidean semigroup. -/
theorem intrinsicSpatial_commutes_physical {F : ScalarFamily} (h : ReflectedOSTimeData F)
    (a : Euclidean4) (ha : a 0=0) (t : ℝ) (x : Hilb h) :
    intrinsicSpatial h a ha (intrinsicPhysicalTime h t x)=
      intrinsicPhysicalTime h t (intrinsicSpatial h a ha x) := by
  let S := intrinsicSpatial h a ha
  let B (z : ℂ) := S (intrinsicHol h z x)-intrinsicHol h z (S x)
  have hB : DifferentiableOn ℂ B openHalf :=
    (S.differentiable.comp_differentiableOn
      (evolution_orbit_hol (intrinsicT h 1) (intrinsicT_isPositive h 1) (intrinsicT_norm h 1) x)).sub
      (evolution_orbit_hol (intrinsicT h 1) (intrinsicT_isPositive h 1) (intrinsicT_norm h 1) (S x))
  have hO : IsOpen openHalf := isOpen_lt continuous_const Complex.continuous_re
  have hC : IsPreconnected openHalf :=
    ((convex_Ioi (0:ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have h1 : (1:ℂ)∈openHalf := by change 0<(1:ℂ).re; norm_num
  have ht₁ : Tendsto (Complex.ofReal : ℝ→ℂ) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ)≤𝓝 1)
    · filter_upwards [(self_mem_nhdsWithin : Ioi (1:ℝ)∈𝓝[>] 1)] with s hs
      have hh : (1:ℝ)<s := hs
      simpa using hh.ne'
  have hEq (s : ℝ) (hs : 1<s) : B (s:ℂ)=0 := by
    let u : ℝ≥0 := ⟨s,zero_le_one.trans hs.le⟩
    have e : realComplex u=(s:ℂ) := rfl
    unfold B
    rw [←e,intrinsicHol_real]
    exact sub_eq_zero.mpr (congrArg (fun A : Hilb h→L[ℂ]Hilb h=>A x)
      (intrinsicSpatial_commutes_time h a ha u))
  have hEvt : ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), B (s:ℂ)=0 := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (1:ℝ)∈𝓝[>] 1)] with s hs
    exact hEq s hs
  have hFeq : ∃ᶠ z in 𝓝[≠] (1:ℂ), B z=0 := ht₁.frequently hEvt.frequently
  have hAll := (hB.analyticOnNhd hO).eqOn_zero_of_preconnected_of_frequently_eq_zero hC h1 hFeq
  let q : ℂ := -I*(t:ℂ)
  have hq : q∈closedHalf := by change 0≤(-I*(t:ℂ)).re; simp [Complex.mul_re]
  have hCont : ContinuousOn B closedHalf := by
    exact (S.continuous.comp_continuousOn ((intrinsicHol_semigroup h).2.2.2.2.1 x)).sub
      ((intrinsicHol_semigroup h).2.2.2.2.1 (S x))
  let P (s : ℝ) : ℂ := (s:ℂ)+q
  have hP : Continuous P := Complex.continuous_ofReal.add continuous_const
  have hT : Tendsto P (𝓝[>] (0:ℝ)) (𝓝[closedHalf] q) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have e := (hP.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
      simpa [P] using e
    · filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with s hs
      change 0≤((s:ℂ)+q).re
      simpa [q,Complex.mul_re] using (le_of_lt hs)
  have hLast := (hCont q hq).tendsto.comp hT
  have hZero : (fun s : ℝ=>B (P s)) =ᶠ[𝓝[>] (0:ℝ)] fun _=>0 := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with s hs
    apply hAll
    change 0<((s:ℂ)+q).re
    simpa [q,Complex.mul_re] using hs
  exact sub_eq_zero.mp (tendsto_nhds_unique hLast (tendsto_const_nhds.congr' hZero.symm))

#print axioms intrinsicSpatial_commutes_physical
end OSWIntrinsicSpatialRealTime
