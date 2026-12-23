
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualWickBoostProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWLightConePreCovarianceProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWCompactSmoothParameterProbe
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWSmoothCutoffForCovarianceProbe

open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap ContDiff BigOperators Interval
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWActualRealRotation OSWAbsoluteNormalization OSWActualTemporalBoundary
open OSWCompactWard WightmanLightConeProbe OSWWickBoost
noncomputable section

namespace OSWFiniteBoost
set_option maxHeartbeats 400000
set_option maxRecDepth 1600

def spatialBoostDirection (u : Spatial) (X : Euclidean4) : Euclidean4 :=
  point (dot u (sp X)) (X 0 • u)

def slotBoostDirection {n : ℕ} (u : Spatial) (X : Tuples n) : Tuples n :=
  fun i => spatialBoostDirection u (X i)

private theorem slotBoostDirection_sum {n : ℕ} (u : Spatial) (X : Tuples n) :
    slotBoostDirection u X = ∑ b : Fin 3,u b • axisBoostDirection b X := by
  ext i l
  change coordinate i l (slotBoostDirection u X) = coordinate i l (∑ b : Fin 3,u b • axisBoostDirection b X)
  rw [map_sum]
  simp only [map_smul,coordinate_apply,smul_eq_mul]
  refine Fin.cases ?_ (fun j=>?_) l
  · simp [slotBoostDirection,spatialBoostDirection,point,sp,dot,axisBoostDirection,
      timeAxis,spatialAxis,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply]
  · simp [slotBoostDirection,spatialBoostDirection,point,sp,dot,axisBoostDirection,
      timeAxis,spatialAxis,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply, mul_comm,Finset.mul_sum]

def directionTest {n : ℕ} (u : Spatial) (f : Test n) : Test n :=
  ∑ b : Fin 3, (u b:ℂ) • boostGeneratorTest b f

theorem directionTest_apply {n : ℕ} (u : Spatial) (f : Test n) (X : Tuples n) :
    directionTest u f X=fderiv ℝ (f : Tuples n→ℂ) X (slotBoostDirection u X) := by
  rw [slotBoostDirection_sum,map_sum]
  simp [directionTest,boostGeneratorTest_apply_fderiv,Complex.real_smul]

def rapidBoost (u : Spatial) (hu : dot u u=1) (s : ℝ) : Euclidean4 ≃L[ℝ] Euclidean4 :=
  (boost u hu (Real.exp s) (Real.exp_pos s).ne').toContinuousLinearEquiv

def rapidBoostSlots (n : ℕ) (u : Spatial) (hu : dot u u=1) (s : ℝ) : Tuples n ≃L[ℝ] Tuples n :=
  ContinuousLinearEquiv.piCongrRight (fun _ : Fin n => rapidBoost u hu s)

private theorem rapidSplit (u : Spatial) (hu : dot u u=1) (s : ℝ) (X : Euclidean4) :
    splitLight u hu (rapidBoost u hu s X) =
      ((Real.exp s*(splitLight u hu X).1.1,Real.exp (-s)*(splitLight u hu X).1.2),(splitLight u hu X).2) := by
  simpa [rapidBoost,Real.exp_neg] using split_boost u hu (Real.exp s) (Real.exp_pos s).ne' X

private theorem rapidBoost_joint_smooth (u : Spatial) (hu : dot u u=1) :
    ContDiff ℝ ∞ (fun p : ℝ×Euclidean4 => rapidBoost u hu p.1 p.2) := by
  let L := (splitLight u hu).toContinuousLinearEquiv
  have h (p : ℝ×Euclidean4) :
      rapidBoost u hu p.1 p.2 =
        L.symm ((Real.exp p.1*(L p.2).1.1,Real.exp (-p.1)*(L p.2).1.2),(L p.2).2) := by
    apply L.injective
    rw [L.apply_symm_apply]
    exact rapidSplit u hu p.1 p.2
  simp_rw [h]
  have hL : ContDiff ℝ ∞ (fun p : ℝ×Euclidean4=>L p.2) := L.contDiff.comp contDiff_snd
  have hE : ContDiff ℝ ∞ (fun p : ℝ×Euclidean4=>Real.exp p.1) := Real.contDiff_exp.comp contDiff_fst
  have hE' : ContDiff ℝ ∞ (fun p : ℝ×Euclidean4=>Real.exp (-p.1)) := Real.contDiff_exp.comp contDiff_fst.neg
  exact L.symm.contDiff.comp (((hE.mul (hL.fst.fst)).prodMk (hE'.mul (hL.fst.snd))).prodMk hL.snd)

private theorem generic_slots_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    {B : ℝ×E→F} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun (p : ℝ×(Fin n→E)) (i : Fin n)=>B (p.1,p.2 i)) := by
  rw [contDiff_pi]
  intro i
  have hproj : ContDiff ℝ ∞ (fun x : Fin n→E => x i) :=
    (ContinuousLinearMap.proj i : (Fin n→E)→L[ℝ]E).contDiff
  have hmap : ContDiff ℝ ∞ (fun p : ℝ×(Fin n→E) => (p.1,p.2 i)) :=
    contDiff_fst.prodMk (hproj.comp contDiff_snd)
  exact hB.comp hmap

private theorem rapidBoostSlots_joint_smooth (n : ℕ) (u : Spatial) (hu : dot u u=1) :
    ContDiff ℝ ∞ (fun p : ℝ×Tuples n => rapidBoostSlots n u hu p.1 p.2) := by
  let Q : ℝ×Tuples n→Tuples n := fun p i=>rapidBoost u hu p.1 (p.2 i)
  have hQ : ContDiff ℝ ∞ Q := generic_slots_smooth n (rapidBoost_joint_smooth u hu)
  have he : (fun p : ℝ×Tuples n=>rapidBoostSlots n u hu p.1 p.2)=Q := by
    funext p i
    rfl
  rw [he]
  exact hQ

private theorem split_spatialBoostDirection (u : Spatial) (hu : dot u u=1) (X : Euclidean4) :
    splitLight u hu (spatialBoostDirection u X) =
      (((splitLight u hu X).1.1,-(splitLight u hu X).1.2),0) := by
  have hD : dot u (X 0 • u) = X 0 := by simp [hu,smul_eq_mul]
  apply Prod.ext
  · apply Prod.ext
    · change (dot u (sp X)+dot u (X 0 • u))/2=(X 0+dot u (sp X))/2
      rw [hD,add_comm]
    · change (dot u (sp X)-dot u (X 0 • u))/2 = -((X 0-dot u (sp X))/2)
      rw [hD]
      ring
  · apply Subtype.ext
    change X 0 • u-dot u (X 0 • u) • u=0
    rw [hD,sub_self]

private theorem rapidBoost_hasDerivAt (u : Spatial) (hu : dot u u=1) (s : ℝ) (X : Euclidean4) :
    HasDerivAt (fun r =>rapidBoost u hu r X) (rapidBoost u hu s (spatialBoostDirection u X)) s := by
  let L := (splitLight u hu).toContinuousLinearEquiv
  let p := L X
  let g (r : ℝ) : (ℝ×ℝ)×Perp u :=
    ((Real.exp r*p.1.1,Real.exp (-r)*p.1.2),p.2)
  have hL (r : ℝ) : L (rapidBoost u hu r X)=g r := rapidSplit u hu r X
  have hn : HasDerivAt (fun r : ℝ=>Real.exp (-r)) (-(Real.exp (-s))) s := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  have hg : HasDerivAt g ((Real.exp s*p.1.1,-(Real.exp (-s))*p.1.2),0) s :=
    (((Real.hasDerivAt_exp s).mul_const p.1.1).prodMk (hn.mul_const p.1.2)).prodMk
      (hasDerivAt_const s p.2)
  have h := L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hg
  have hh : (fun r =>rapidBoost u hu r X)=L.symm ∘ g := by
    funext r
    apply L.injective
    rw [hL]
    simp [Function.comp_def]
  have eD : rapidBoost u hu s (spatialBoostDirection u X) =
      L.symm ((Real.exp s*p.1.1,-(Real.exp (-s))*p.1.2),0) := by
    apply L.injective
    calc
      _ = ((Real.exp s*(L (spatialBoostDirection u X)).1.1,
          Real.exp (-s)*(L (spatialBoostDirection u X)).1.2),(L (spatialBoostDirection u X)).2) :=
        rapidSplit u hu s (spatialBoostDirection u X)
      _ = _ := by
        rw [L.apply_symm_apply]
        have e : L (spatialBoostDirection u X) = ((p.1.1,-p.1.2),0) :=
          split_spatialBoostDirection u hu X
        rw [e]
        simp [mul_neg,neg_mul]
  rw [hh,eD]
  exact h

private theorem rapidBoostSlots_hasDerivAt {n : ℕ} (u : Spatial) (hu : dot u u=1) (s : ℝ) (X : Tuples n) :
    HasDerivAt (fun r =>rapidBoostSlots n u hu r X) (rapidBoostSlots n u hu s (slotBoostDirection u X)) s := by
  exact hasDerivAt_pi.2 fun i => rapidBoost_hasDerivAt u hu s (X i)

private theorem rapidBoost_zero (u : Spatial) (hu : dot u u=1) (X : Euclidean4) :
    rapidBoost u hu 0 X=X := by
  apply (splitLight u hu).injective
  rw [rapidSplit]
  simp

private theorem rapidBoost_neg_cancel (u : Spatial) (hu : dot u u=1) (s : ℝ) (X : Euclidean4) :
    rapidBoost u hu (-s) (rapidBoost u hu s X)=X := by
  apply (splitLight u hu).injective
  rw [rapidSplit,rapidSplit]
  simp only [neg_neg,←mul_assoc,←Real.exp_add,neg_add_cancel,add_neg_cancel,Real.exp_zero,one_mul]

private theorem rapidBoostSlots_zero {n : ℕ} (u : Spatial) (hu : dot u u=1) (X : Tuples n) :
    rapidBoostSlots n u hu 0 X=X :=
  funext fun i=>rapidBoost_zero u hu (X i)

private theorem rapidBoostSlots_neg_cancel {n : ℕ} (u : Spatial) (hu : dot u u=1) (s : ℝ) (X : Tuples n) :
    rapidBoostSlots n u hu (-s) (rapidBoostSlots n u hu s X)=X :=
  funext fun i=>rapidBoost_neg_cancel u hu s (X i)

def boostPullback {n : ℕ} (u : Spatial) (hu : dot u u=1) (s : ℝ) : Test n →L[ℂ] Test n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rapidBoostSlots n u hu s)

private def boostOrbitIntegral {n : ℕ} (u : Spatial) (hu : dot u u=1) (s : ℝ)
    (f : Test n) (X : Tuples n) : ℂ := ∫ t in 0..s, f (rapidBoostSlots n u hu t X)

private theorem boostOrbitIntegral_smooth {n : ℕ} (u : Spatial) (hu : dot u u=1) (s : ℝ) (f : Test n) :
    ContDiff ℝ ∞ (boostOrbitIntegral u hu s f) :=
  smooth_compact_parameter_integral (f.smooth'.comp (rapidBoostSlots_joint_smooth n u hu))

private theorem generic_compact_orbit_integral {E : Type*} [TopologicalSpace E] [T2Space E]
    (A : ℝ→E→E) (hA : Continuous (fun p : ℝ×E => A (-p.1) p.2))
    (hInv : ∀ t x, A (-t) (A t x)=x) (s : ℝ) (f : E→ℂ)
    (hf : HasCompactSupport f) :
    HasCompactSupport (fun x=>∫ t in 0..s,f (A t x)) := by
  let B := uIcc 0 s ×ˢ tsupport f
  let P (p : ℝ×E) := A (-p.1) p.2
  have hB : IsCompact (P '' B) := (isCompact_uIcc.prod hf).image hA
  have hs : Function.support (fun x=>∫ t in 0..s,f (A t x)) ⊆ P '' B := by
    intro x hx
    by_contra! hx'
    have hEq : EqOn (fun t=>f (A t x)) (fun _=>0) (uIcc 0 s) := by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro htx
      exact hx' ⟨(t,A t x),⟨ht,htx⟩,hInv t x⟩
    have he : (∫ t in 0..s,f (A t x))=0 :=
      (intervalIntegral.integral_congr hEq).trans (intervalIntegral.integral_zero)
    exact hx he
  exact hB.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs hB.isClosed)

private theorem boostOrbitIntegral_compact {n : ℕ} (u : Spatial) (hu : dot u u=1) (s : ℝ) (f : Test n)
    (hC : HasCompactSupport (f : Tuples n→ℂ)) : HasCompactSupport (boostOrbitIntegral u hu s f) := by
  let A (t : ℝ) (X : Tuples n) := rapidBoostSlots n u hu t X
  let M (p : ℝ×Tuples n) := (-p.1,p.2)
  have hM : Continuous M := continuous_fst.neg.prodMk continuous_snd
  have h0 : Continuous (fun p : ℝ×Tuples n => A p.1 p.2) :=
    rapidBoostSlots_joint_smooth n u hu |>.continuous
  have hAA : Continuous ((fun p : ℝ×Tuples n => A p.1 p.2) ∘ M) := h0.comp hM
  have hA : Continuous (fun p : ℝ×Tuples n => A (-p.1) p.2) := hAA
  have hInv : ∀ (t : ℝ) (X : Tuples n), A (-t) (A t X)=X :=
    fun t X => rapidBoostSlots_neg_cancel u hu t X
  have hK : HasCompactSupport (fun X : Tuples n=>∫ t in 0..s,(f : Tuples n→ℂ) (A t X)) :=
    @generic_compact_orbit_integral (Tuples n) inferInstance inferInstance A hA hInv s f hC
  exact hK

/-- A true finite Lorentz boost of a compact test differs from the
test by the generator applied to its compact smooth orbit integral. -/
theorem boost_difference_generator {n : ℕ} (u : Spatial) (hu : dot u u=1) (s : ℝ) (f : Test n)
    (hC : HasCompactSupport (f : Tuples n→ℂ)) :
    ∃ g : Test n, HasCompactSupport (g : Tuples n→ℂ) ∧
      boostPullback u hu s f-f=directionTest u g := by
  let G (p : ℝ×Tuples n) := f (rapidBoostSlots n u hu p.1 p.2)
  let g₀ := boostOrbitIntegral u hu s f
  have hG : ContDiff ℝ ∞ G := f.smooth'.comp (rapidBoostSlots_joint_smooth n u hu)
  have hgC := boostOrbitIntegral_compact u hu s f hC
  let g : Test n := hgC.toSchwartzMap (boostOrbitIntegral_smooth u hu s f)
  refine ⟨g,hgC,?_⟩
  ext X
  have hgD : fderiv ℝ (g : Tuples n→ℂ) X=∫ t in 0..s,partialSpace G (t,X) :=
    (hasFDerivAt_compact_parameter_interval (a:=0) (b:=s) hG X).fderiv
  have hDer (t : ℝ) :
      HasDerivAt (fun r =>f (rapidBoostSlots n u hu r X))
        (partialSpace G (t,X) (slotBoostDirection u X)) t := by
    have hF := (f.smooth'.differentiable (by simp) (rapidBoostSlots n u hu t X)).hasFDerivAt
    have hS := hF.comp X (rapidBoostSlots n u hu t).toContinuousLinearMap.hasFDerivAt
    have hP := partialSpace_slice (hG.differentiable (by simp)) t X
    have hPS : (fderiv ℝ (f : Tuples n→ℂ) (rapidBoostSlots n u hu t X)).comp
        (rapidBoostSlots n u hu t).toContinuousLinearMap = partialSpace G (t,X) :=
      hS.unique hP
    have hDir := hF.comp_hasDerivAt t (rapidBoostSlots_hasDerivAt u hu t X)
    rw [←hPS]
    exact hDir
  have hI : IntervalIntegrable (fun t =>partialSpace G (t,X)) volume 0 s :=
    ((partialSpace_smooth hG).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hIA : IntervalIntegrable (fun t =>partialSpace G (t,X) (slotBoostDirection u X)) volume 0 s :=
    ((ContinuousLinearMap.apply ℝ ℂ (slotBoostDirection u X)).continuous.comp
      ((partialSpace_smooth hG).continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hDer t) hIA
  rw [rapidBoostSlots_zero] at H
  rw [directionTest_apply,hgD,ContinuousLinearMap.intervalIntegral_apply hI,H]
  rfl

#print axioms boost_difference_generator



private theorem actual_boundary_directionTest_zero {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {W : ScalarFamily}
    (hW : ∀ (k : ℕ) (f : Test (k+1)),
      Tendsto (fun e : Fin k→ℝ =>
        ∫ x,K.eval k (fun i => (e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) (fun _ => PUnit.unit) f)))
    {n : ℕ} (u : Spatial) (f : Test n)
    (hf : HasCompactSupport (f : Tuples n→ℂ)) :
    W n (fun _=>PUnit.unit) (directionTest u f)=0 := by
  cases n with
  | zero =>
    have e : directionTest u f=0 := by
      ext X
      rw [directionTest_apply]
      have e : slotBoostDirection u X=0 := funext (fun i=>i.elim0)
      rw [e]
      exact (fderiv ℝ (f : Tuples 0→ℂ) X).map_zero
    simp [e]
  | succ k =>
    unfold directionTest
    rw [map_sum]
    simp only [map_smul,actual_Wick_boundary_compact_boost_ward h K hTrace hW _ f hf,smul_zero,
      Finset.sum_const_zero]

/-- True finite Lorentz boosts preserve the genuine absolute Wick
boundary on the full Schwartz space, not just products or a compact
support restriction. -/
theorem actual_Wick_boundary_finite_boost {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) (K : TemperedSchwingerTimeTube F)
    (hTrace : ∀ k x t,(∀ i,0<t i) → K.eval k (OSWPhysicalChartGlue.realPoint t) x=actualRealSchwinger h.analyticInput t x)
    {W : ScalarFamily}
    (hW : ∀ (k : ℕ) (f : Test (k+1)),
      Tendsto (fun e : Fin k→ℝ =>
        ∫ x,K.eval k (fun i => (e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) (fun _ => PUnit.unit) f)))
    {n : ℕ} (u : Spatial) (hu : dot u u=1) (s : ℝ) (f : Test n) :
    W n (fun _=>PUnit.unit) (boostPullback u hu s f)=W n (fun _=>PUnit.unit) f := by
  have hac (g : Test n) (hg : HasCompactSupport (g : Tuples n→ℂ)) :
      W n (fun _=>PUnit.unit) (boostPullback u hu s g)=W n (fun _=>PUnit.unit) g := by
    obtain ⟨p,hpc,hp⟩ := boost_difference_generator u hu s g hg
    apply sub_eq_zero.mp
    rw [←map_sub,hp,actual_boundary_directionTest_zero h K hTrace hW u p hpc]
  let d : ContDiffBump (0 : Tuples n) := ⟨1,2,by norm_num,by norm_num⟩
  let g (X : Tuples n) : ℂ := d X
  have hg : HasCompactSupport g := d.hasCompactSupport.comp_left Complex.ofReal_zero
  have hG : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp d.contDiff
  have hg0 : g 0=1 := by
    change (d 0:ℂ)=1
    rw [d.one_of_mem_closedBall (Metric.mem_closedBall_self d.rIn_pos.le)]
    simp
  let a := OSWCompactCutoff.dilationSchwartzCutoff g hg hG f
  let l := 𝓝[≠] (0:ℝ)
  have hA : Tendsto a l (𝓝 f) :=
    (OSWCompactCutoff.dilationSchwartzCutoff_tendsto g hg hG hg0 f).mono_left nhdsWithin_le_nhds
  have hP : Tendsto (fun t => W n (fun _=>PUnit.unit) (boostPullback u hu s (a t))) l
      (𝓝 (W n (fun _=>PUnit.unit) (boostPullback u hu s f))) :=
    ((W n (fun _=>PUnit.unit)).continuous.tendsto _).comp
      (((boostPullback u hu s).continuous.tendsto f).comp hA)
  have hQ : Tendsto (fun t => W n (fun _=>PUnit.unit) (a t)) l (𝓝 (W n (fun _=>PUnit.unit) f)) :=
    ((W n (fun _=>PUnit.unit)).continuous.tendsto _).comp hA
  have hEq : (fun t => W n (fun _=>PUnit.unit) (boostPullback u hu s (a t))) =ᶠ[l]
      (fun t => W n (fun _=>PUnit.unit) (a t)) := by
    filter_upwards [(self_mem_nhdsWithin : ({0}ᶜ : Set ℝ)∈l)] with t ht
    exact hac (a t) (OSWCompactCutoff.compactSupport_dilationSchwartzCutoff g hg hG f ht)
  exact tendsto_nhds_unique (hP.congr' hEq) hQ

#print axioms actual_Wick_boundary_finite_boost

end OSWFiniteBoost
