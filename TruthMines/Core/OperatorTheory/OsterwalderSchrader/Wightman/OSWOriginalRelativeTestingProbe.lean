import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWRelativeAnchorGapProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWOriginalStageOneProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWSchwartzTensorOperationProbe
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWAbsoluteNormalization OSWRelativeAnchorGap OSWSchwartzTensorOperation
open OSWOriginalStageOne OSWLocalHolomorphicExtension

namespace OSWOriginalRelativeTesting

def RelativeChronologicalFlat {k : ℕ} (f : Test k) : Prop :=
  ∀ y : Tuples k, ¬ (∀ i : Fin k, 0 < y i 0) →
    f y=0 ∧ ∀ r, iteratedFDeriv ℝ r (f : Tuples k→ℂ) y=0

def relativeDensity {F : ScalarFamily} (h : ScalarOSAnalyticInput F) {k : ℕ} (y : Tuples k) : ℂ :=
  actualRealSchwinger h (fun i => y i 0)
    (fun i => WithLp.toLp 2 (fun j : Fin 3 => y i j.succ))

def anchorTest (χ : 𝓢(Euclidean4,ℂ)) (k : ℕ) : Test k →L[ℂ] Test (k+1) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (anchorGap k)).comp (outerRightCLM χ)

@[simp] theorem anchorTest_apply (χ : 𝓢(Euclidean4,ℂ)) {k : ℕ} (f : Test k) (X : Tuples (k+1)) :
    anchorTest χ k f X = χ ((anchorGap k X).1) * f ((anchorGap k X).2) := by
  simp only [anchorTest, ContinuousLinearMap.comp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, outerRightCLM_apply]
  rfl

def relativeOS (F : ScalarFamily) (χ : 𝓢(Euclidean4,ℂ)) (k : ℕ) : Test k →L[ℂ] ℂ :=
  (F (k+1) (fun _ => PUnit.unit)).comp (anchorTest χ k)

private theorem anchorTest_chronologicalFlat (χ : 𝓢(Euclidean4,ℂ)) {k : ℕ}
    (f : Test k) (hf : RelativeChronologicalFlat f) :
    ChronologicalFlat (anchorTest χ k f) := by
  intro X hX
  let A := anchorGap (E:=Euclidean4) k
  let P := (ContinuousLinearMap.fst ℝ Euclidean4 (Tuples k)).comp A.toContinuousLinearMap
  let D := (ContinuousLinearMap.snd ℝ Euclidean4 (Tuples k)).comp A.toContinuousLinearMap
  have hY : ¬ (∀ i : Fin k, 0 < D X i 0) := by
    intro hY
    apply hX
    apply (chronological_iff_positive_relativeTimes X).2
    intro i
    have he : D X i 0 = relativeTimes X i := by
      change (A X).2 i 0 = _
      rw [anchorGap_apply]
      rfl
    exact he ▸ hY i
  obtain ⟨h₀,hD⟩ := hf (D X) hY
  refine ⟨?_,fun r => ?_⟩
  · rw [anchorTest_apply]
    change χ (P X)*f (D X)=0
    rw [h₀,mul_zero]
  · have he : (anchorTest χ k f : Tuples (k+1)→ℂ) =
      ((χ : Euclidean4→ℂ) ∘ P)*((f : Tuples k→ℂ) ∘ D) := by
        funext Y
        rw [anchorTest_apply]
        rfl
    have hZ (j : ℕ) : iteratedFDeriv ℝ j ((f : Tuples k→ℂ) ∘ D) X = 0 := by
      rw [D.iteratedFDeriv_comp_right (f := (f : Tuples k → ℂ)) f.smooth' X (i := j) (by simp), hD]
      rfl
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    rw [he]
    refine (norm_iteratedFDeriv_mul_le
      (f := ((χ : Euclidean4 → ℂ) ∘ P)) (g := ((f : Tuples k → ℂ) ∘ D))
      (χ.smooth'.comp P.contDiff) (f.smooth'.comp D.contDiff) X (n:=r) (by simp)).trans ?_
    simp [hZ]

/-- Exactly change from the original absolute distribution tests to
the relative distribution in equation (4.4). The anchor test cancels
by its integral; the relative variables retain ordinary Lebesgue
normalization. No factor or diagonal contact evaluation is inserted. -/
theorem relative_OSII_4_4 {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (χ : 𝓢(Euclidean4,ℂ)) (hχ : ∫ x, χ x = 1) {k : ℕ}
    (f : Test k) (hf : RelativeChronologicalFlat f) :
    Integrable (fun y => relativeDensity h y * f y) ∧
      relativeOS F χ k f = ∫ y, relativeDensity h y * f y := by
  let A := anchorGap (E:=Euclidean4) k
  let g := fun y : Tuples k => relativeDensity h y*f y
  let H := fun p : Euclidean4×Tuples k => χ p.1*g p.2
  have hA : MeasurePreserving A := anchorGap_preserving (E:=Euclidean4) k
  have hEq : (fun X => actualRealSchwinger h (relativeTimes X) (spaceGaps X) *
      anchorTest χ k f X) = H ∘ A := by
    funext X
    rw [anchorTest_apply]
    change _ = χ (A X).1 * (relativeDensity h (A X).2*f (A X).2)
    have e : relativeDensity h (A X).2 = actualRealSchwinger h (relativeTimes X) (spaceGaps X) := by
      unfold A
      rw [anchorGap_apply]
      rfl
    rw [e]
    ring
  obtain ⟨hI,hF⟩ := (corrected_OS_real_slice h).1 k (anchorTest χ k f)
    (anchorTest_chronologicalFlat χ f hf)
  rw [hEq] at hI hF
  have hH := (hA.integrable_comp_emb A.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hI
  have hInt (y : Tuples k) : (∫ z : Euclidean4, H (z,y)) = g y := by
    change (∫ z : Euclidean4, χ z * g y)=_
    rw [integral_mul_const,hχ,one_mul]
  refine ⟨?_,?_⟩
  · change Integrable g
    simpa only [hInt] using hH.integral_prod_right
  · change F (k+1) _ (anchorTest χ k f) = ∫ y,g y
    rw [hF]
    change (∫ X : Tuples (k+1), H (A X)) = _
    calc
      _ = ∫ p, H p := hA.integral_comp A.toHomeomorph.toMeasurableEquiv.measurableEmbedding H
      _ = ∫ y, ∫ x, H (x,y) := integral_prod_symm H hH
      _ = _ := integral_congr_ae (ae_of_all _ hInt)


/-- A canonical unit-integral anchor is an ordinary normalized
compactly supported smooth bump on one absolute Euclidean slot. -/
def unitAnchor : 𝓢(Euclidean4,ℂ) := by
  let b : ContDiffBump (0 : Euclidean4) := ⟨1,2,by norm_num,by norm_num⟩
  let χ : 𝓢(Euclidean4,ℝ) := (b.hasCompactSupport_normed (μ:=volume)).toSchwartzMap (b.contDiff_normed (μ:=volume))
  exact χ.postcompCLM Complex.ofRealCLM

theorem integral_unitAnchor : ∫ x, unitAnchor x = 1 := by
  let b : ContDiffBump (0 : Euclidean4) := ⟨1,2,by norm_num,by norm_num⟩
  change (∫ x, Complex.ofRealCLM (b.normed volume x)) = _
  rw [Complex.ofRealCLM.integral_comp_comm b.integrable_normed, b.integral_normed]
  rfl

theorem original_relative_OSII_equation4_4 {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {k : ℕ} (f : Test k) (hf : RelativeChronologicalFlat f) :
    Integrable (fun y => relativeDensity h y*f y) ∧
      relativeOS F unitAnchor k f = ∫ y, relativeDensity h y*f y :=
  relative_OSII_4_4 h unitAnchor integral_unitAnchor f hf


/-- The relative distribution agrees for all unit-integral Schwartz
anchors on the original chronological-flat test space. -/
theorem relativeOS_anchor_independent {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {χ ψ : 𝓢(Euclidean4,ℂ)} (hχ : ∫ x, χ x = 1) (hψ : ∫ x, ψ x = 1)
    {k : ℕ} (f : Test k) (hf : RelativeChronologicalFlat f) :
    relativeOS F χ k f = relativeOS F ψ k f :=
  (relative_OSII_4_4 h χ hχ f hf).2.trans (relative_OSII_4_4 h ψ hψ f hf).2.symm

/-- The ordinary components of a relative Euclidean tuple. This is
only a coordinate readout; the measure in (4.4) stays Euclidean Haar. -/
def relativeComponent {k : ℕ} (y : Tuples k) : RealGaps k := fun i => y i.1 i.2

/-- Theorem 4.1 of OS II under just E0-prime, E1 and E2: one analytic
extension per arity on a complex neighborhood, the exact relative
distribution formula (4.4), and the all-arity factorial bound (4.5).
Neither permutations nor clustering are input to this first stage. -/
theorem original_relative_OSII_theorem_4_1 {F : ScalarFamily} (h : ScalarOSAnalyticInput F) :
    ∃ (U : ∀ k : ℕ, Set (ComplexGaps k)) (G : ∀ k : ℕ, ComplexGaps k → ℂ),
      (∀ k, IsOpen (U k) ∧ AnalyticOnNhd ℂ (G k) (U k) ∧
        ∀ a ∈ strictRealGaps k, realIn a ∈ U k) ∧
      (∀ k (f : Test k), RelativeChronologicalFlat f →
        Integrable (fun y => G k (realIn (relativeComponent y)) * f y) ∧
          relativeOS F unitAnchor k f =
            ∫ y, G k (realIn (relativeComponent y)) * f y) ∧
      ∃ (M B : ℕ) (A C : ℝ), 0 < M ∧ 0 < A ∧ 0 < C ∧
        ∀ k (a : RealGaps k), a ∈ strictRealGaps k →
          ‖G k (realIn a)‖ ≤ A*C^k*(k.factorial:ℝ)^B*
            (relativeActualGrowthFactor (timeCoordinates a) (spaceCoordinates a))^(M*k) := by
  classical
  choose U G hU hGa hGe using fun k => complex_neighborhood (analytic_realSlice h k)
  obtain ⟨_,M,B,A,C,hM,hA,hC,hGrowth⟩ := corrected_OS_real_slice h
  refine ⟨U,G,fun k => ⟨hU k,hGa k,fun a ha => (hGe k a ha).1⟩,?_,?_⟩
  · intro k f hf
    have hEq : (fun y => G k (realIn (relativeComponent y)) * f y) =
        (fun y => relativeDensity h y * f y) := by
      funext y
      by_cases hy : ∀ i : Fin k, 0 < y i 0
      · rw [(hGe k (relativeComponent y) hy).2]
        rfl
      · rw [(hf y hy).1,mul_zero,mul_zero]
    simpa only [hEq] using original_relative_OSII_equation4_4 h f hf
  · refine ⟨M,B,A,C,hM,hA,hC,fun k a ha => ?_⟩
    rw [(hGe k a ha).2]
    exact hGrowth k (timeCoordinates a) (spaceCoordinates a) ha

#print axioms relativeOS_anchor_independent
#print axioms original_relative_OSII_equation4_4
#print axioms original_relative_OSII_theorem_4_1
end OSWOriginalRelativeTesting
