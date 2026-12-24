module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Bounds
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
public import Mathlib.MeasureTheory.Constructions.Pi
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCharts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap FourierTransform NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
private theorem direction_affinePull {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G]
    (L : G ≃L[ℝ] E) (a : E) (v : G) (f : 𝓢(E,ℂ)) (q : ℕ) :
    ((fun g : 𝓢(G,ℂ) => ∂_{v} g)^[q]) (affinePull L a f) =
      affinePull L a (((fun g : 𝓢(E,ℂ) => ∂_{L v} g)^[q]) f) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rw [show ∀ g : 𝓢(E,ℂ), ∂_{v} (affinePull L a g) = affinePull L a (∂_{L v} g) by
      intro g
      simp only [affinePull,ContinuousLinearMap.comp_apply,
        SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℂ,TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut.direction_translate]]

private theorem direction_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (v : E) (f : 𝓢(E,ℂ)) (q : ℕ) :
    ((fun g : 𝓢(E,ℂ) => ∂_{r•v} g)^[q]) f =
      (r:ℂ)^q • ((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[q]) f := by
  have h (g : 𝓢(E,ℂ)) : ∂_{r•v} g = (r:ℂ) • (∂_{v} g : 𝓢(E,ℂ)) := by
    ext x
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,smul_apply,map_smul,
      Complex.real_smul]
    rfl
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,h]
    change (r:ℂ) •
      (lineDerivOpCLM ℂ 𝓢(E,ℂ) v (((r:ℂ)^q) • ((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[q]) f))
      = _
    rw [map_smul,smul_smul,pow_succ']
    rfl

/-- A small affine coordinate cell in the actual physical suffix basis.
The whole closed cut-off cube lies inside the original compact patch. -/
theorem suffix_cell_inside {n : ℕ} (X : Tuples n) (b : Basis (Fin n × Fin 4) ℝ (Tuples n))
    {K : Set (Tuples n)} (hX : X ∈ interior K) :
    ∃ (E : Eucl (n*4) ≃L[ℝ] Tuples n) (a : Tuples n) (r : ℝ), 0 < r ∧
      (∀ i, E (EuclideanSpace.single i 1) = r • b (finProdFinEquiv.symm i)) ∧
      (fun y => E y+a) '' TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff.outerCube (n*4) ⊆ K ∧
      X ∈ (fun y => E y+a) '' TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff.innerCube (n*4) := by
  let d := n*4
  let U : Eucl d ≃L[ℝ] Tuples n :=
    ((PiLp.basisFun 2 ℝ (Fin d)).equiv b finProdFinEquiv.symm).toContinuousLinearEquiv
  obtain ⟨ε,hε,hεK⟩ := Metric.isOpen_iff.mp isOpen_interior X hX
  let c : Eucl d := WithLp.toLp 2 (fun _ => (1/2:ℝ))
  have hc : c ∈ TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff.innerCube d := by
    intro i
    change |10*(1/2:ℝ)-5| < 1
    norm_num
  have hc' (y : Eucl d) (hy : y ∈ TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff.outerCube d) : y-c ∈ (fun y : Eucl d => y-c) '' TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff.outerCube d :=
    ⟨y,hy,rfl⟩
  have hbounded : Bornology.IsBounded ((fun y : Eucl d => y-c) '' TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff.outerCube d) :=
    ((TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff.outerCube_compact d).image (continuous_id.sub continuous_const)).isBounded
  obtain ⟨ρ,hρ⟩ := hbounded.subset_closedBall (0 : Eucl d)
  let B := (1+‖U.toContinuousLinearMap‖)*(1+max 0 ρ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let r := ε/(2*B)
  have hr : 0 < r := by dsimp [r]; positivity
  let S : Eucl d ≃L[ℝ] Eucl d := (LinearEquiv.smulOfNeZero ℝ (Eucl d) r hr.ne').toContinuousLinearEquiv
  let E := S.trans U
  let a := X-E c
  have hE (y : Eucl d) : E y = r • U y := by
    change U (r • y) = _
    rw [map_smul]
  refine ⟨E,a,r,hr,fun i => ?_,?_ ,?_⟩
  · rw [hE]
    change r • ((PiLp.basisFun 2 ℝ (Fin d)).equiv b finProdFinEquiv.symm)
        (EuclideanSpace.single i 1) = _
    have he : EuclideanSpace.single i (1:ℝ) = PiLp.basisFun 2 ℝ (Fin d) i := by
      rw [PiLp.basisFun_apply]
    rw [he, Basis.equiv_apply]
  · rintro _ ⟨y,hy,rfl⟩
    apply interior_subset
    apply hεK
    rw [Metric.mem_ball,dist_eq_norm]
    have he : E y+a-X = E (y-c) := by dsimp only [a]; rw [map_sub]; abel
    rw [he,hE,norm_smul,Real.norm_of_nonneg hr.le]
    have hn : ‖y-c‖ ≤ ρ := by simpa only [Metric.mem_closedBall,dist_zero_right] using hρ (hc' y hy)
    have hU : ‖U (y-c)‖ ≤ ‖U.toContinuousLinearMap‖ * ‖y-c‖ :=
      U.toContinuousLinearMap.le_opNorm _
    have hsmall : ‖U (y-c)‖ ≤ B := by
      apply hU.trans
      dsimp only [B]
      exact mul_le_mul (by linarith) (hn.trans (by linarith [le_max_right 0 ρ]))
        (norm_nonneg _) (by positivity)
    apply (mul_le_mul_of_nonneg_left hsmall hr.le).trans_lt
    dsimp only [r]
    have he' : ε/(2*B)*B = ε/2 := by field_simp
    rw [he']
    linarith
  · refine ⟨c,hc,?_⟩
    dsimp only [a]
    abel

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open Set Filter MeasureTheory LineDeriv Module
open scoped ContDiff Topology BigOperators SchwartzMap NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ActualAnalyticSeed

/-- At every strict absolute ordering point the original corrected OS
distribution, not only its separated products, is an analytic density
in a physical affine chart. The integration is the actual normalized
Lebesgue measure in that chart. -/
theorem corrected_OS_analytic_absolute_germ {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} (hn : 0 < n) (X : Tuples n) (hX : strictChronological X) :
    ∃ (E : Eucl (n*4) ≃L[ℝ] Tuples n) (a : Tuples n) (g : Eucl (n*4) → ℂ),
      Continuous g ∧ AnalyticOnNhd ℝ g (innerCube (n*4)) ∧
      X ∈ (fun y => E y+a) '' innerCube (n*4) ∧
      ∀ φ : Test n, tsupport (φ : Tuples n → ℂ) ⊆ (fun y => E y+a) '' innerCube (n*4) →
        F n (fun _ => PUnit.unit) φ = ∫ y, g y * φ (E y+a) := by
  classical
  obtain ⟨b,K,A,P,_,hXK,hA,hP,hbound⟩ := corrected_all_suffix_Cauchy h X hX
  obtain ⟨E,a,r,hr,hE,hCell,hXCell⟩ := suffix_cell_inside X b hXK
  let d := n*4
  let B : 𝓢(Eucl d,ℂ) →L[ℂ] Test n := affinePull E.symm (-E.symm a)
  let T := (F n (fun _ => PUnit.unit)).comp B
  let Q := P.comp B.toLinearMap
  obtain ⟨I,M,_,hM⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Eucl d) ℂ) Q (hP.comp B.continuous)
  let s := max (I.sup Prod.fst) (I.sup Prod.snd)
  have hQ (f : 𝓢(Eucl d,ℂ)) (U : ℝ) (hU : 0 ≤ U)
      (hU' : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ U) : P (B f) ≤ (M:ℝ)*U := by
    apply (hM f).trans
    change (M:ℝ) * (I.sup (schwartzSeminormFamily ℂ (Eucl d) ℂ)) f ≤ _
    apply mul_le_mul_of_nonneg_left _ M.property
    apply Seminorm.finset_sup_apply_le hU
    intro i hi
    exact hU' i.1 ((Finset.le_sup (f := Prod.fst) hi).trans (le_max_left _ _))
      i.2 ((Finset.le_sup (f := Prod.snd) hi).trans (le_max_right _ _))
  have hSupp (f : 𝓢(Eucl d,ℂ)) (hf : tsupport (f : Eucl d → ℂ) ⊆ outerCube d) :
      tsupport (B f : Tuples n → ℂ) ⊆ K := by
    change tsupport (affinePull E.symm (-E.symm a) f : Tuples n → ℂ) ⊆ K
    rw [affinePull_tsupport]
    intro x hx
    apply hCell
    refine ⟨E.symm x + -E.symm a,hf hx,?_⟩
    simp only [map_add,map_neg,ContinuousLinearEquiv.apply_symm_apply,neg_add_cancel_right]
  have hT (i : Fin d) (f : 𝓢(Eucl d,ℂ)) (q : ℕ) (U : ℝ)
      (hf : tsupport (f : Eucl d → ℂ) ⊆ outerCube d)
      (hU : 0 ≤ U) (hU' : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ U) :
      ‖T (((fun g : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} g)^[q]) f)‖ ≤
        (M:ℝ)*(r*A)^q*(q.factorial : ℝ)*U := by
    let v : Eucl d := EuclideanSpace.single i 1
    have he : B (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[q]) f) =
        (r:ℂ)^q • (((fun g : Test n => ∂_{b (finProdFinEquiv.symm i)} g)^[q]) (B f)) := by
      have he₀ := direction_affinePull E.symm (-E.symm a) (E v) f q
      rw [ContinuousLinearEquiv.symm_apply_apply] at he₀
      change (((fun g : Test n => ∂_{E v} g)^[q]) (B f)) =
         B (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[q]) f) at he₀
      rw [← he₀,hE,direction_scale]
    change ‖F n (fun _ => PUnit.unit) (B (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[q]) f))‖ ≤ _
    rw [he,map_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    calc
      _ ≤ r^q*((q.factorial:ℝ)*P (B f)*A^q) :=
        mul_le_mul_of_nonneg_left (hbound _ _ _ (hSupp f hf)) (by positivity)
      _ ≤ r^q*((q.factorial:ℝ)*((M:ℝ)*U)*A^q) := by
        gcongr
        exact hQ f U hU hU'
      _ = _ := by rw [mul_pow]; ring
  have hT₀ (f : 𝓢(Eucl d,ℂ)) (U : ℝ) (hf : tsupport (f : Eucl d → ℂ) ⊆ outerCube d)
      (hU : 0 ≤ U) (hU' : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ U) :
      ‖T f‖ ≤ (M:ℝ)*U := by
    let i : Fin d := ⟨0,by dsimp only [d]; omega⟩
    simpa only [Function.iterate_zero,id_eq,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
      using hT i f 0 U hf hU hU'
  have hRA : 0 < r*A := mul_pos hr (lt_of_lt_of_le zero_lt_one hA)
  obtain ⟨g,hg,hag,hRepr⟩ := analytic_cell_from_directional_bounds T s (r*A) M hRA M.property hT hT₀
  refine ⟨E,a,g,hg,hag,hXCell,fun φ hφ => ?_⟩
  let f := affinePull E a φ
  have hf : tsupport (f : Eucl d → ℂ) ⊆ innerCube d := by
    change tsupport (affinePull E a φ : Eucl d → ℂ) ⊆ innerCube d
    rw [affinePull_tsupport]
    intro y hy
    obtain ⟨z,hz,he⟩ := hφ hy
    have hz' : z = y := E.injective (add_right_cancel he)
    exact hz' ▸ hz
  have hcalc := hRepr f hf
  change F n (fun _ => PUnit.unit) (affinePull E.symm (-E.symm a) (affinePull E a φ)) =
    ∫ y, g y * affinePull E a φ y at hcalc
  simpa only [affinePull_inverse,affinePull_apply] using hcalc

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas
open Set Filter MeasureTheory
open scoped Topology BigOperators SchwartzMap ContDiff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

/-- An analytic chart representative is assigned its genuine density in
the fixed Euclidean coordinates, including its exact inverse absolute
Jacobian. No additional translation-invariance axiom is used. -/
theorem affine_density_exact {d : ℕ} (L : Eucl d ≃L[ℝ] Eucl d) (a : Eucl d)
    (g : Eucl d → ℂ) (hg : Continuous g) {U : Set (Eucl d)}
    (ha : AnalyticOnNhd ℝ g U) :
    let J := fun x => L x+a
    let k := fun x => (|(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| : ℝ) • g (L.symm (x-a))
    Continuous k ∧ AnalyticOnNhd ℝ k (J '' U) ∧
      ∀ f : Eucl d → ℂ, Continuous f → (∫ y, g y*f (J y)) = ∫ x, k x*f x := by
  intro J k
  have hD : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := by
    have he : L.symm.toLinearEquiv.toLinearMap.comp L.toLinearEquiv.toLinearMap = LinearMap.id := by
      ext1 x
      exact L.symm_apply_apply x
    have hd := congrArg LinearMap.det he
    rw [LinearMap.det_comp,LinearMap.det_id] at hd
    intro hn
    rw [hn,mul_zero] at hd
    exact zero_ne_one hd
  let c := |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹|
  let P := fun x => L.symm (x-a)
  have hP : Continuous P := L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hJ : Continuous J := L.continuous.add continuous_const
  have hc : 0 ≤ c := abs_nonneg _
  have hPInv (y : Eucl d) : P (J y) = y := by
    change L.symm (L y+a-a) = y
    rw [add_sub_cancel_right,L.symm_apply_apply]
  refine ⟨(show Continuous (fun x => c • g (P x)) from
    (hg.comp hP).const_smul c), ?_, fun f hf => ?_⟩
  · rintro x ⟨y,hy,rfl⟩
    have hP' : AnalyticAt ℝ P (J y) :=
      (L.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have hG : AnalyticAt ℝ g (P (J y)) := by rw [hPInv]; exact ha y hy
    have hC : AnalyticAt ℝ (fun _ : Eucl d => c) (J y) := analyticAt_const
    exact hC.smul (hG.comp hP')
  · have hMap : Measure.map J (volume : Measure (Eucl d)) = ENNReal.ofReal c • volume := by
      have hM : Measure.map L (volume : Measure (Eucl d)) = ENNReal.ofReal c • volume :=
        Measure.map_linearMap_addHaar_eq_smul_addHaar volume hD
      let Ad := fun x : Eucl d => x+a
      have hAd : Continuous Ad := continuous_id.add continuous_const
      change Measure.map (Ad ∘ L) _ = _
      rw [← Measure.map_map hAd.measurable L.continuous.measurable, hM,
        Measure.map_smul _ hAd.measurable.aemeasurable]
      dsimp only [Ad]
      rw [map_add_right_eq_self]
    let fG := fun z => g (P z)*f z
    have hInt : (∫ z, fG z ∂(Measure.map J volume)) = ∫ y, fG (J y) :=
      integral_map hJ.measurable.aemeasurable ((hg.comp hP).mul hf).aestronglyMeasurable
    rw [hMap,integral_smul_measure,ENNReal.toReal_ofReal hc] at hInt
    have hmain : (∫ y, fG (J y)) = ∫ y, g y*f (J y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by dsimp only [fG]; rw [hPInv]
    rw [hmain] at hInt
    rw [← hInt, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with x
    change c • (g (P x)*f x) = (c • g (P x))*f x
    exact (smul_mul_assoc c _ _).symm


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut

/-- Fix one Euclidean volume normalization for every absolute chart. -/
def canonicalAbsoluteCoords (n : ℕ) : Tuples n ≃L[ℝ] Eucl (n*4) :=
  (flat n).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).toContinuousLinearEquiv

def canonicalAbsoluteDistribution (F : ScalarFamily) (n : ℕ) : 𝓢(Eucl (n*4),ℂ) →L[ℂ] ℂ :=
  (F n (fun _ => PUnit.unit)).comp (affinePull (canonicalAbsoluteCoords n) 0)

/-- Local analytic reconstruction of the original corrected distribution
on one fixed Euclidean reference measure. In overlapping rotated cut
charts the coordinate densities now agree on the nose after the exact
Jacobian correction, by uniqueness of a continuous tested density. -/
theorem canonical_OS_analytic_germ {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} (hn : 0 < n) (x : Eucl (n*4))
    (hx : strictChronological ((canonicalAbsoluteCoords n).symm x)) :
    ∃ (U : Set (Eucl (n*4))) (g : Eucl (n*4) → ℂ), IsOpen U ∧ x ∈ U ∧ Continuous g ∧
      AnalyticOnNhd ℝ g U ∧ ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
        canonicalAbsoluteDistribution F n f = ∫ y, g y*f y := by
  let Q := canonicalAbsoluteCoords n
  obtain ⟨E,a,g,hg,ha,hx',hRepr⟩ := corrected_OS_analytic_absolute_germ h hn (Q.symm x) hx
  let L := E.trans Q
  let a' := Q a
  let J := fun y => L y+a'
  let V := J '' innerCube (n*4)
  let k := fun y => (|(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| : ℝ) • g (L.symm (y-a'))
  have hJ (y) : J y = Q (E y+a) := (map_add Q _ _).symm
  obtain ⟨hk,ha',hInt⟩ := affine_density_exact L a' g hg ha
  have hV : IsOpen V :=
    ((L.toHomeomorph.trans (Homeomorph.addRight a')).isOpenMap _ (innerCube_open (n*4)))
  have hxV : x ∈ V := by
    obtain ⟨y,hy,he⟩ := hx'
    change E y+a = Q.symm x at he
    exact ⟨y,hy,by rw [hJ,he,Q.apply_symm_apply]⟩
  refine ⟨V,k,hV,hxV,hk,ha',fun f hf => ?_⟩
  have hSupp : tsupport (affinePull Q 0 f : Tuples n → ℂ) ⊆ (fun y => E y+a) '' innerCube (n*4) := by
    rw [affinePull_tsupport]
    intro y hy
    have hy' : Q y ∈ tsupport (f : Eucl (n*4) → ℂ) := by simpa only [mem_preimage,add_zero] using hy
    obtain ⟨z,hz,he⟩ := hf hy'
    exact ⟨z,hz,Q.injective ((hJ z).symm.trans he)⟩
  calc
    _ = ∫ y, g y * affinePull Q 0 f (E y+a) := hRepr _ hSupp
    _ = ∫ y, g y * f (J y) := by simp only [affinePull_apply,add_zero,hJ]
    _ = _ := hInt f f.continuous

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut

def canonicalChronological (n : ℕ) : Set (Eucl (n*4)) :=
  (canonicalAbsoluteCoords n).symm ⁻¹' {x | strictChronological x}

theorem canonicalChronological_isOpen (n : ℕ) : IsOpen (canonicalChronological n) :=
  (strictChronological_open n).preimage (canonicalAbsoluteCoords n).symm.continuous

/-- The uniquely normalized local representatives agree on intersections.
They therefore define one analytic function on the entire strictly
chronological chamber, representing the distribution in every
neighbourhood there. -/
theorem canonical_OS_analytic_chamber {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {n : ℕ} (hn : 0 < n) :
    ∃ g : Eucl (n*4) → ℂ, AnalyticOnNhd ℝ g (canonicalChronological n) ∧
      ∀ x ∈ canonicalChronological n, ∃ U : Set (Eucl (n*4)),
        IsOpen U ∧ x ∈ U ∧ U ⊆ canonicalChronological n ∧
        ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
          canonicalAbsoluteDistribution F n f = ∫ y, g y*f y := by
  classical
  let O := canonicalChronological n
  let T := canonicalAbsoluteDistribution F n
  choose U u hU hUx hu ha hlo using fun x : O => canonical_OS_analytic_germ h hn x.val x.property
  let g := fun x : Eucl (n*4) => if hx : x ∈ O then u ⟨x,hx⟩ x else 0
  have hAgree (x : O) : EqOn (u x) g (U x ∩ O) := by
    intro y hy
    obtain ⟨hyx,hyO⟩ := hy
    let z : O := ⟨y,hyO⟩
    change u x y = dite (y ∈ O) _ _
    rw [dite_eq_left hyO]
    change u x y = u z y
    have he := continuous_representatives_eqOn ((hU x).inter (hU z)) (hu x).continuousOn (hu z).continuousOn
      (fun f _ hf => (hlo x f (hf.trans inter_subset_left)).symm.trans
        (hlo z f (hf.trans inter_subset_right)))
    exact he ⟨hyx,hUx z⟩
  refine ⟨g,fun x hx => ?_,fun x hx => ?_⟩
  · let z : O := ⟨x,hx⟩
    have h₁ : x ∈ U z := hUx z
    have h₂ : AnalyticAt ℝ (u z) x := ha z x h₁
    exact h₂.congr ((hAgree z).eventuallyEq_of_mem
      (((hU z).inter (canonicalChronological_isOpen n)).mem_nhds ⟨h₁,hx⟩))
  · let z : O := ⟨x,hx⟩
    refine ⟨U z ∩ O,(hU z).inter (canonicalChronological_isOpen n),⟨hUx z,hx⟩,inter_subset_right,
      fun f hf => ?_⟩
    change T f = _
    rw [hlo z f (hf.trans inter_subset_left)]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ U z ∩ O
    · rw [hAgree z hy]
    · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hf h))
      simp only [h0,mul_zero]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
