module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RaychaudhuriControl
public import TruthMines.Results.SubextremalKerrHorizonGluing.CompactPaths
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive-area junction with an exactly affine control window

Join prescribed expanding collars by integrating a positive derivative
field. The constant middle derivative is solved from the *actual*
endpoint area difference, rather than interpolating two metrics or
assuming the lapse constraint. The free shear can subsequently be
inserted in the affine window and the expanding algebraic lapse solver
applied. This implements the scalar junction used in Czimek
(arXiv:2610.35836, Lemma 5.2 and §6.1).
-/
@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.AreaJunction

open Parametric

variable {a b : ℝ}

def middleWeight (χL χR : ℝ→ℝ) (v : ℝ) := 1-χL v-χR v

def collarVelocity (χL χR dL dR : ℝ→ℝ) (v : ℝ) :=
  χL v*dL v+χR v*dR v

def slope (a b A B : ℝ) (χL χR dL dR : ℝ→ℝ) :=
  (B-A-∫ v in a..b,collarVelocity χL χR dL dR v)/
    (∫ v in a..b,middleWeight χL χR v)

def velocity (a b A B : ℝ) (χL χR dL dR : ℝ→ℝ) (v : ℝ) :=
  collarVelocity χL χR dL dR v+
    middleWeight χL χR v*slope a b A B χL χR dL dR

def join (a b A B : ℝ) (χL χR dL dR : ℝ→ℝ) (v : ℝ) :=
  A+∫ t in a..v,velocity a b A B χL χR dL dR t

variable {χL χR dL dR : ℝ→ℝ} {A B : ℝ}

lemma middleWeight_cont (hL : Continuous χL) (hR : Continuous χR) :
    Continuous (middleWeight χL χR) := (continuous_const.sub hL).sub hR

lemma collarVelocity_cont (hL : Continuous χL) (hR : Continuous χR)
    (hdL : Continuous dL) (hdR : Continuous dR) :
    Continuous (collarVelocity χL χR dL dR) := (hL.mul hdL).add (hR.mul hdR)

lemma velocity_cont (hL : Continuous χL) (hR : Continuous χR)
    (hdL : Continuous dL) (hdR : Continuous dR) :
    Continuous (velocity a b A B χL χR dL dR) :=
  (collarVelocity_cont hL hR hdL hdR).add ((middleWeight_cont hL hR).mul continuous_const)

lemma join_right (hL : Continuous χL) (hR : Continuous χR)
    (hdL : Continuous dL) (hdR : Continuous dR)
    (hden : (∫ v in a..b,middleWeight χL χR v)≠0) :
    join a b A B χL χR dL dR b=B := by
  unfold join velocity
  have hI : IntervalIntegrable (fun t=>middleWeight χL χR t *
      slope a b A B χL χR dL dR) volume a b :=
    ((middleWeight_cont hL hR).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add
    ((collarVelocity_cont hL hR hdL hdR).intervalIntegrable _ _) hI,
    intervalIntegral.integral_mul_const,slope,← mul_div_assoc,mul_div_cancel_left₀ _ hden]
  ring

lemma join_derivative (hL : Continuous χL) (hR : Continuous χR)
    (hdL : Continuous dL) (hdR : Continuous dR) (v : ℝ) :
    HasDerivAt (join a b A B χL χR dL dR)
      (velocity a b A B χL χR dL dR v) v := by
  unfold join
  have hg := velocity_cont (a:=a) (b:=b) (A:=A) (B:=B) hL hR hdL hdR
  have hm : StronglyMeasurableAtFilter (velocity a b A B χL χR dL dR) (𝓝 v) volume :=
    hg.stronglyMeasurableAtFilter _ _
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _) hm
    hg.continuousAt).const_add _

theorem join_left_collar {u : ℝ→ℝ} {v : ℝ}
    (hL : Continuous χL) (hR : Continuous χR)
    (hdL : Continuous dL) (hdR : Continuous dR) (ha : u a=A)
    (hu : ∀ t∈uIcc a v,HasDerivAt u (dL t) t)
    (hχ : ∀ t∈uIcc a v,χL t=1 ∧ χR t=0) :
    join a b A B χL χR dL dR v=u v := by
  have he : (∫ t in a..v,velocity a b A B χL χR dL dR t)=∫ t in a..v,dL t := by
    apply intervalIntegral.integral_congr
    intro t ht
    obtain ⟨h₁,h₂⟩ := hχ t ht
    simp [velocity,collarVelocity,middleWeight,h₁,h₂]
  rw [join,he,intervalIntegral.integral_eq_sub_of_hasDerivAt hu (hdL.intervalIntegrable _ _),ha]
  ring

theorem join_right_collar {u : ℝ→ℝ} {v : ℝ}
    (hL : Continuous χL) (hR : Continuous χR)
    (hdL : Continuous dL) (hdR : Continuous dR) (hb : u b=B)
    (hden : (∫ t in a..b,middleWeight χL χR t)≠0)
    (hu : ∀ t∈uIcc v b,HasDerivAt u (dR t) t)
    (hχ : ∀ t∈uIcc v b,χL t=0 ∧ χR t=1) :
    join a b A B χL χR dL dR v=u v := by
  have he : (∫ t in v..b,velocity a b A B χL χR dL dR t)=∫ t in v..b,dR t := by
    apply intervalIntegral.integral_congr
    intro t ht
    obtain ⟨h₁,h₂⟩ := hχ t ht
    simp [velocity,collarVelocity,middleWeight,h₁,h₂]
  have hd := join_derivative hL hR hdL hdR (a:=a) (b:=b) (A:=A) (B:=B)
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t∈uIcc v b)=>hd t) ((velocity_cont hL hR hdL hdR).intervalIntegrable _ _)
  rw [join_right hL hR hdL hdR hden] at h₁
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt hu (hdR.intervalIntegrable _ _),hb] at h₁
  linarith

/-- A smooth left cutoff with an exactly constant inner collar and a
compact transition collar, depending only on the time coordinate. -/
def leftCut (a δ v : ℝ) :=
  1-Real.smoothTransition ((v-a-δ)/δ)

def rightCut (b δ v : ℝ) := leftCut (-b) δ (-v)

lemma leftCut_smooth (a δ : ℝ) : ContDiff ℝ ∞ (leftCut a δ) := by
  unfold leftCut
  exact contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub
      contDiff_const |>.div_const δ))

lemma rightCut_smooth (b δ : ℝ) : ContDiff ℝ ∞ (rightCut b δ) :=
  (leftCut_smooth _ _).comp contDiff_id.neg

lemma leftCut_nonneg (a δ v : ℝ) : 0≤leftCut a δ v :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma leftCut_le_one (a δ v : ℝ) : leftCut a δ v≤1 := by
  unfold leftCut
  linarith [Real.smoothTransition.nonneg ((v-a-δ)/δ)]

lemma leftCut_one {a δ v : ℝ} (hδ : 0<δ) (hv : v≤a+δ) :
    leftCut a δ v=1 := by
  unfold leftCut
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
  ring

lemma leftCut_zero {a δ v : ℝ} (hδ : 0<δ) (hv : a+2*δ≤v) :
    leftCut a δ v=0 := by
  unfold leftCut
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))]
  ring

lemma rightCut_one {b δ v : ℝ} (hδ : 0<δ) (hv : b-δ≤v) :
    rightCut b δ v=1 :=
  leftCut_one hδ (by linarith)

lemma rightCut_zero {b δ v : ℝ} (hδ : 0<δ) (hv : v≤b-2*δ) :
    rightCut b δ v=0 :=
  leftCut_zero hδ (by linarith)

lemma cutMiddle_nonneg {a b δ v : ℝ} (hδ : 0<δ) (hsep : a+2*δ≤b-2*δ) :
    0≤middleWeight (leftCut a δ) (rightCut b δ) v := by
  unfold middleWeight
  by_cases hv : a+2*δ≤v
  · rw [leftCut_zero hδ hv,sub_zero]
    exact sub_nonneg.mpr (leftCut_le_one _ _ _)
  · rw [rightCut_zero hδ (by linarith)]
    rw [sub_zero]
    exact sub_nonneg.mpr (leftCut_le_one _ _ _)

lemma cutMiddle_posIntegral {a b δ : ℝ} (hδ : 0<δ) (hsep : a+2*δ<b-2*δ) :
    0<∫ v in a..b,middleWeight (leftCut a δ) (rightCut b δ) v := by
  apply intervalIntegral.integral_pos (by linarith)
    (middleWeight_cont (leftCut_smooth _ _).continuous
      (rightCut_smooth _ _).continuous).continuousOn
  · intro v _
    exact cutMiddle_nonneg hδ hsep.le
  · refine ⟨(a+b)/2,⟨by linarith,by linarith⟩,?_⟩
    rw [middleWeight,leftCut_zero hδ (by linarith),rightCut_zero hδ (by linarith)]
    norm_num

theorem cutCollar_integral_le {a b δ C : ℝ} (hδ : 0<δ) (hC : 0≤C)
    (hsep : a+2*δ≤b-2*δ) (hdL : Continuous dL) (hdR : Continuous dR)
    (hL : ∀ v∈Icc a b,dL v≤C) (hR : ∀ v∈Icc a b,dR v≤C) :
    (∫ v in a..b,collarVelocity (leftCut a δ) (rightCut b δ) dL dR v)≤4*δ*C := by
  let L : ℝ→ℝ := fun v=>leftCut a δ v*dL v
  let R : ℝ→ℝ := fun v=>rightCut b δ v*dR v
  have hLc : Continuous L := (leftCut_smooth _ _).continuous.mul hdL
  have hRc : Continuous R := (rightCut_smooth _ _).continuous.mul hdR
  have hLa : (∫ v in a+2*δ..b,L v)=0 := by
    rw [intervalIntegral.integral_congr (g:=fun _=>0) (by
      intro v hv
      rw [uIcc_of_le (by linarith : a+2*δ≤b)] at hv
      simp [L,leftCut_zero hδ hv.1]),intervalIntegral.integral_zero]
  have hRa : (∫ v in a..b-2*δ,R v)=0 := by
    rw [intervalIntegral.integral_congr (g:=fun _=>0) (by
      intro v hv
      rw [uIcc_of_le (by linarith : a≤b-2*δ)] at hv
      simp [R,rightCut_zero hδ hv.2]),intervalIntegral.integral_zero]
  have hLi : (∫ v in a..a+2*δ,L v)≤2*δ*C := by
    have h := intervalIntegral.integral_mono_on (by linarith : a≤a+2*δ)
      (hLc.intervalIntegrable (μ:=volume) _ _) (continuous_const.intervalIntegrable _ _)
      (g:=fun _=>C) (fun v hv=>by
        calc
          L v≤leftCut a δ v*C := mul_le_mul_of_nonneg_left
            (hL v ⟨hv.1,by linarith [hv.2]⟩) (leftCut_nonneg _ _ _)
          _≤C := by simpa using mul_le_mul_of_nonneg_right (leftCut_le_one a δ v) hC)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith
  have hRi : (∫ v in b-2*δ..b,R v)≤2*δ*C := by
    have h := intervalIntegral.integral_mono_on (by linarith : b-2*δ≤b)
      (hRc.intervalIntegrable (μ:=volume) _ _) (continuous_const.intervalIntegrable _ _)
      (g:=fun _=>C) (fun v hv=>by
        calc
          R v≤rightCut b δ v*C := mul_le_mul_of_nonneg_left
            (hR v ⟨by linarith [hv.1],hv.2⟩) (leftCut_nonneg _ _ _)
          _≤C := by simpa [rightCut] using
            mul_le_mul_of_nonneg_right (leftCut_le_one (-b) δ (-v)) hC)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith
  change (∫ v in a..b,L v+R v)≤4*δ*C
  rw [intervalIntegral.integral_add (hLc.intervalIntegrable _ _) (hRc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hLc.intervalIntegrable a (a+2*δ)) (hLc.intervalIntegrable (a+2*δ) b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hRc.intervalIntegrable a (b-2*δ)) (hRc.intervalIntegrable (b-2*δ) b),
    hLa,hRa]
  linarith

end TruthMines.SubextremalKerrHorizonGluing.AreaJunction
