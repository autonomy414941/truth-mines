/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.FundamentalWeitzenbock
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# Actual endpoint covariant differences and the zero-loss sine map

The displacement in the right-adjoint multiplier is the **source**
displacement of the forward operator. This is exactly the endpoint at
which the right multiplier in the forward formula is based. The adjoint
identity below holds for square-summable fields on the entire lattice,
not merely finite periodic samples.
-/

@[expose] public noncomputable section
open Finset Matrix Set
open scoped Matrix BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

abbrev EndpointMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev EndpointField := SiteZ4 → EndpointMatrix

local notation "qInner" =>
  TruthMines.Results.YangMills4DStationaryGap.quatMatInner
local notation "qNormSq" =>
  TruthMines.Results.YangMills4DStationaryGap.quatMatNormSq

def endpointUnit (i : Fin 4) : SiteZ4 := Pi.single i 1

theorem shiftSite_eq_add_endpointUnit (x : SiteZ4) (i : Fin 4) :
    shiftSiteZ4 x i = x+endpointUnit i := by
  ext j
  by_cases h : j=i
  · subst j
    simp [shiftSiteZ4,endpointUnit]
  · simp [shiftSiteZ4,endpointUnit,h]

def endpointLeft (U : LinkField (SUN 2)) (j : Fin 4) (F : EndpointField) : EndpointField :=
  fun x => (U (x,j)).1 * F (x+endpointUnit j)

def endpointRight (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    (F : EndpointField) : EndpointField :=
  fun x => F x * (U (x+δ,j)).1

def endpointLeftAdj (U : LinkField (SUN 2)) (j : Fin 4)
    (H : EndpointField) : EndpointField :=
  fun x => ((U (x-endpointUnit j,j))⁻¹).1 * H (x-endpointUnit j)

def endpointRightAdj (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    (H : EndpointField) : EndpointField :=
  fun x => H x * ((U (x+δ,j))⁻¹).1

def endpointDifference (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    (F : EndpointField) : EndpointField :=
  fun x => endpointLeft U j F x - endpointRight U δ j F x

def endpointDifferenceAdj (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    (H : EndpointField) : EndpointField :=
  fun x => endpointLeftAdj U j H x - endpointRightAdj U δ j H x

private theorem inner_left_adjoint (A B : EndpointMatrix) (Q : SUN 2) :
    qInner A (Q.1*B) = qInner ((Q⁻¹).1*A) B := by
  have h := TruthMines.Results.YangMills4DStationaryGap.quatMatInner_mul_left_unitary Q
    ((Q⁻¹).1*A) B
  have hQ : Q.1*(Q⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel Q)
  rw [← Matrix.mul_assoc,hQ,Matrix.one_mul] at h
  exact h

private theorem inner_right_adjoint (A B : EndpointMatrix) (Q : SUN 2) :
    qInner A (B*Q.1) = qInner (A*(Q⁻¹).1) B := by
  have h := TruthMines.Results.YangMills4DStationaryGap.quatMatInner_mul_right_unitary
    (A*(Q⁻¹).1) B Q
  have hQ : (Q⁻¹).1*Q.1 = 1 := congrArg Subtype.val (inv_mul_cancel Q)
  rw [Matrix.mul_assoc,hQ,Matrix.mul_one] at h
  exact h

private theorem endpoint_inner_sub_right (A B C : EndpointMatrix) :
    qInner A (B-C) = qInner A B-qInner A C := by
  rw [TruthMines.Results.YangMills4DStationaryGap.quatMatInner_comm A (B-C),
    TruthMines.Results.YangMills4DStationaryGap.quatMatInner_sub_left,
    TruthMines.Results.YangMills4DStationaryGap.quatMatInner_comm B A,
    TruthMines.Results.YangMills4DStationaryGap.quatMatInner_comm C A]

private theorem endpoint_inner_abs_bound (A B : EndpointMatrix) :
    |qInner A B| ≤ (qNormSq A+qNormSq B)/2 := by
  have h := TruthMines.Results.YangMills4DStationaryGap.quatMatInner_sq_le A B
  have hA := TruthMines.Results.YangMills4DStationaryGap.quatMatNormSq_nonneg A
  have hB := TruthMines.Results.YangMills4DStationaryGap.quatMatNormSq_nonneg B
  have hsq : |qInner A B|^2 ≤ ((qNormSq A+qNormSq B)/2)^2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (qNormSq A-qNormSq B)]
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mp hsq

private theorem endpoint_inner_summable (F H : EndpointField)
    (hF : Summable fun x => qNormSq (F x)) (hH : Summable fun x => qNormSq (H x)) :
    Summable fun x => qInner (F x) (H x) := by
  refine Summable.of_norm_bounded ((hF.add hH).div_const 2) fun x => ?_
  rw [Real.norm_eq_abs]
  exact endpoint_inner_abs_bound _ _

private theorem endpoint_left_sq (U : LinkField (SUN 2)) (j : Fin 4) (F : EndpointField)
    (x : SiteZ4) : qNormSq (endpointLeft U j F x) = qNormSq (F (x+endpointUnit j)) :=
  TruthMines.Results.YangMills4DStationaryGap.quatMatInner_mul_left_unitary
    (U (x,j)) (F (x+endpointUnit j)) (F (x+endpointUnit j))

private theorem endpoint_right_sq (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    (F : EndpointField) (x : SiteZ4) : qNormSq (endpointRight U δ j F x) = qNormSq (F x) :=
  TruthMines.Results.YangMills4DStationaryGap.quatMatInner_mul_right_unitary
    (F x) (F x) (U (x+δ,j))

private theorem endpoint_leftAdj_sq (U : LinkField (SUN 2)) (j : Fin 4) (H : EndpointField)
    (x : SiteZ4) : qNormSq (endpointLeftAdj U j H x) = qNormSq (H (x-endpointUnit j)) :=
  TruthMines.Results.YangMills4DStationaryGap.quatMatInner_mul_left_unitary
    ((U (x-endpointUnit j,j))⁻¹) (H (x-endpointUnit j)) (H (x-endpointUnit j))

private theorem endpoint_rightAdj_sq (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    (H : EndpointField) (x : SiteZ4) : qNormSq (endpointRightAdj U δ j H x) = qNormSq (H x) :=
  TruthMines.Results.YangMills4DStationaryGap.quatMatInner_mul_right_unitary
    (H x) (H x) ((U (x+δ,j))⁻¹)

private def endpointShiftEquiv (j : Fin 4) : SiteZ4 ≃ SiteZ4 where
  toFun x := x+endpointUnit j
  invFun x := x-endpointUnit j
  left_inv x := add_sub_cancel_right x (endpointUnit j)
  right_inv x := sub_add_cancel x (endpointUnit j)

private theorem endpoint_norm_summable_shift (F : EndpointField) (j : Fin 4)
    (hF : Summable fun x => qNormSq (F x)) :
    Summable fun x => qNormSq (F (x+endpointUnit j)) := by
  change Summable ((fun x : SiteZ4 => qNormSq (F x)) ∘ endpointShiftEquiv j)
  exact (endpointShiftEquiv j).summable_iff.mpr hF

private theorem endpoint_norm_summable_unshift (F : EndpointField) (j : Fin 4)
    (hF : Summable fun x => qNormSq (F x)) :
    Summable fun x => qNormSq (F (x-endpointUnit j)) := by
  change Summable ((fun x : SiteZ4 => qNormSq (F x)) ∘ (endpointShiftEquiv j).symm)
  exact (endpointShiftEquiv j).symm.summable_iff.mpr hF

/-- Exact Hilbert adjoint on the full lattice for every square-summable
pair of matrix fields. The reindexing uses a genuine lattice equivalence. -/
theorem endpointDifference_adjoint (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    (F H : EndpointField)
    (hF : Summable fun x => qNormSq (F x)) (hH : Summable fun x => qNormSq (H x)) :
    (∑' x, qInner (H x) (endpointDifference U δ j F x)) =
      ∑' x, qInner (endpointDifferenceAdj U δ j H x) (F x) := by
  have hFshift := endpoint_norm_summable_shift F j hF
  have hHshift := endpoint_norm_summable_unshift H j hH
  have hLF : Summable fun x => qNormSq (endpointLeft U j F x) :=
    hFshift.congr fun x => (endpoint_left_sq U j F x).symm
  have hRF : Summable fun x => qNormSq (endpointRight U δ j F x) :=
    hF.congr fun x => (endpoint_right_sq U δ j F x).symm
  have hLAdj : Summable fun x => qNormSq (endpointLeftAdj U j H x) :=
    hHshift.congr fun x => (endpoint_leftAdj_sq U j H x).symm
  have hRAdj : Summable fun x => qNormSq (endpointRightAdj U δ j H x) :=
    hH.congr fun x => (endpoint_rightAdj_sq U δ j H x).symm
  simp only [endpointDifference,endpointDifferenceAdj,endpoint_inner_sub_right,
    TruthMines.Results.YangMills4DStationaryGap.quatMatInner_sub_left]
  rw [(endpoint_inner_summable H _ hH hLF).tsum_sub (endpoint_inner_summable H _ hH hRF),
      (endpoint_inner_summable _ F hLAdj hF).tsum_sub (endpoint_inner_summable _ F hRAdj hF)]
  congr 1
  · rw [← (endpointShiftEquiv j).tsum_eq (fun x => qInner (endpointLeftAdj U j H x) (F x))]
    refine tsum_congr fun x => ?_
    simp only [endpointShiftEquiv,Equiv.coe_fn_mk,endpointLeft,endpointLeftAdj,add_sub_cancel_right]
    exact inner_left_adjoint _ _ _
  · exact tsum_congr fun x => inner_right_adjoint _ _ _

/-- Exact vanishing of the first mixed left-right commutator, with the
right endpoint translated by the left shift. -/
theorem endpoint_left_rightAdj_comm (U : LinkField (SUN 2)) (δ : SiteZ4)
    (j k : Fin 4) (F : EndpointField) :
    endpointLeft U j (endpointRightAdj U δ k F) =
      endpointRightAdj U (δ+endpointUnit j) k (endpointLeft U j F) := by
  funext x
  simp only [endpointLeft,endpointRightAdj]
  rw [show x+endpointUnit j+δ=x+(δ+endpointUnit j) by abel]
  rw [Matrix.mul_assoc]

/-- Exact vanishing of the other mixed commutator. -/
theorem endpoint_right_leftAdj_comm (U : LinkField (SUN 2)) (δ : SiteZ4)
    (j k : Fin 4) (F : EndpointField) :
    endpointRight U (δ-endpointUnit k) j (endpointLeftAdj U k F) =
      endpointLeftAdj U k (endpointRight U δ j F) := by
  funext x
  simp only [endpointRight,endpointLeftAdj]
  rw [show x+(δ-endpointUnit k)=x-endpointUnit k+δ by abel]
  rw [Matrix.mul_assoc]

/-! The zero-loss sine map on the stated closed chordal interval. -/

def sineAmplitude (h : ℝ) : ℝ := h*Real.sqrt (1-h^2/4)

theorem sineAmplitude_derivative (h : ℝ) (hh : 0 < 1-h^2/4) :
    HasDerivAt sineAmplitude ((1-h^2/2)/Real.sqrt (1-h^2/4)) h := by
  have ha : HasDerivAt (fun t : ℝ => 1-t^2/4) (-h/2) h := by
    convert (hasDerivAt_const h (1:ℝ)).sub (((hasDerivAt_id h).pow 2).div_const 4) using 1
    · funext t
      simp [id]
    · simp [id]
      ring
  have hb := (Real.hasDerivAt_sqrt hh.ne').comp h ha
  have hc := (hasDerivAt_id h).mul hb
  convert hc using 1
  · rfl
  change (1-h^2/2)/Real.sqrt (1-h^2/4) =
    1 * Real.sqrt (1-h^2/4) + h * (1/(2*Real.sqrt (1-h^2/4))*(-h/2))
  let z := Real.sqrt (1-h^2/4)
  have hz : 0<z := Real.sqrt_pos.2 hh
  have hs : z^2=1-h^2/4 := Real.sq_sqrt hh.le
  change (1-h^2/2)/z = 1*z + h*(1/(2*z)*(-h/2))
  calc
    _ = (z^2-h^2/4)/z := by rw [hs]; ring
    _ = _ := by field_simp [hz.ne']; ring

theorem sineAmplitude_derivative_bound (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) (Real.sqrt 3)) :
    |(1-h^2/2)/Real.sqrt (1-h^2/4)| ≤ 1 := by
  have hsq : h^2 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num),
      mul_nonneg (sub_nonneg.mpr hh.2) (add_nonneg hh.1 (Real.sqrt_nonneg 3))]
  have ht : 0 < 1-h^2/4 := by linarith
  have hpol : 1-h^2/4-(1-h^2/2)^2=h^2*(3-h^2)/4 := by ring
  have hnn : 0 ≤ h^2*(3-h^2)/4 :=
    div_nonneg (mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hsq)) (by norm_num)
  have hs : |1-h^2/2| ≤ Real.sqrt (1-h^2/4) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt ht.le]
    linarith
  rw [abs_div,abs_of_pos (Real.sqrt_pos.2 ht),div_le_iff₀ (Real.sqrt_pos.2 ht),one_mul]
  exact hs

/-- No gradient constant is lost by switching from chord to sine amplitude
on the entire interval `[0,√3]`. -/
theorem sineAmplitude_lipschitz (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) (Real.sqrt 3))
    (hb : b ∈ Set.Icc (0 : ℝ) (Real.sqrt 3)) :
    |sineAmplitude b-sineAmplitude a| ≤ |b-a| := by
  have hd (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) (Real.sqrt 3)) :
      HasDerivAt sineAmplitude ((1-h^2/2)/Real.sqrt (1-h^2/4)) h := by
    apply sineAmplitude_derivative
    have hsq : h^2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num),
        mul_nonneg (sub_nonneg.mpr hh.2) (add_nonneg hh.1 (Real.sqrt_nonneg 3))]
    linarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun h hh => (hd h hh).differentiableAt)
    (fun h hh => by rw [(hd h hh).deriv,Real.norm_eq_abs]; exact sineAmplitude_derivative_bound h hh)
    (convex_Icc (0:ℝ) (Real.sqrt 3)) ha hb
  simpa [Real.norm_eq_abs] using h

/-! ## Finite-action endpoint energy identity

The identity here uses the actual positive-direction lattice commutators.
The commutator term is written as an operator commutator rather than
as an unproved local plaquette-triple trace formula.
-/

open TruthMines.Results.YangMills4DStationaryGap

private theorem endpoint_inner_add_left (A B C : EndpointMatrix) :
    qInner (A+B) C = qInner A C+qInner B C := by
  simpa using quatMatInner_linearity 1 1 A B C

private theorem endpoint_inner_add_right (A B C : EndpointMatrix) :
    qInner A (B+C) = qInner A B+qInner A C := by
  rw [quatMatInner_comm A (B+C),endpoint_inner_add_left,
    quatMatInner_comm B A,quatMatInner_comm C A]

private theorem endpoint_sq_sub_le (A B : EndpointMatrix) :
    qNormSq (A-B) ≤ 2*(qNormSq A+qNormSq B) := by
  have h := endpoint_inner_abs_bound A B
  change qInner (A-B) (A-B) ≤ _
  rw [quatMatInner_sub_left,endpoint_inner_sub_right,endpoint_inner_sub_right,
    quatMatInner_comm B A]
  change qNormSq A-qInner A B-(qInner A B-qNormSq B) ≤ _
  linarith [(abs_le.mp h).1]

private theorem endpoint_sq_add_le (A B : EndpointMatrix) :
    qNormSq (A+B) ≤ 2*(qNormSq A+qNormSq B) := by
  have h := endpoint_inner_abs_bound A B
  change qInner (A+B) (A+B) ≤ _
  rw [endpoint_inner_add_left,endpoint_inner_add_right,endpoint_inner_add_right,
    quatMatInner_comm B A]
  change qNormSq A+qInner A B+(qInner A B+qNormSq B) ≤ _
  linarith [(abs_le.mp h).2]

private abbrev EndpointL2 (F : EndpointField) : Prop :=
  Summable fun x => qNormSq (F x)

private theorem endpointL2_sub {F H : EndpointField} (hF : EndpointL2 F) (hH : EndpointL2 H) :
    EndpointL2 (F-H) :=
  Summable.of_nonneg_of_le (fun _ => quatMatNormSq_nonneg _)
    (fun x => endpoint_sq_sub_le (F x) (H x)) ((hF.add hH).mul_left 2)

private theorem endpointL2_add {F H : EndpointField} (hF : EndpointL2 F) (hH : EndpointL2 H) :
    EndpointL2 (F+H) :=
  Summable.of_nonneg_of_le (fun _ => quatMatNormSq_nonneg _)
    (fun x => endpoint_sq_add_le (F x) (H x)) ((hF.add hH).mul_left 2)

private theorem endpointL2_sum {ι : Type*} (s : Finset ι) (F : ι → EndpointField)
    (hF : ∀ i∈s, EndpointL2 (F i)) : EndpointL2 (∑ i∈s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [EndpointL2,quatMatNormSq,quatMatInner]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact endpointL2_add (hF i (mem_insert_self _ _))
      (ih fun j hj => hF j (mem_insert_of_mem hj))

private theorem endpointL2_D (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    {F : EndpointField} (hF : EndpointL2 F) : EndpointL2 (endpointDifference U δ j F) :=
  endpointL2_sub
    ((endpoint_norm_summable_shift F j hF).congr fun x => (endpoint_left_sq U j F x).symm)
    (hF.congr fun x => (endpoint_right_sq U δ j F x).symm)

private theorem endpointL2_DAdj (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    {F : EndpointField} (hF : EndpointL2 F) : EndpointL2 (endpointDifferenceAdj U δ j F) :=
  endpointL2_sub
    ((endpoint_norm_summable_unshift F j hF).congr fun x => (endpoint_leftAdj_sq U j F x).symm)
    (hF.congr fun x => (endpoint_rightAdj_sq U δ j F x).symm)

/-- Endpoint curvature with its actual group-valued links. -/
def endpointCurvature (U : LinkField (SUN 2)) (i j : Fin 4) : EndpointField :=
  fun x => commMat U x (true,i) (true,j)

private theorem endpoint_curvature_L2 (U : LinkField (SUN 2)) (hfin : HasFiniteWilsonActionZ4 U)
    (i j : Fin 4) : EndpointL2 (endpointCurvature U i j) := by
  change Summable (fun x => qNormSq (endpointCurvature U i j x))
  refine Summable.of_nonneg_of_le (fun x => quatMatNormSq_nonneg _) ?_
    ((summable_siteH2 hfin).mul_left 8)
  intro x
  have h1 : qNormSq (commMat U x (true,i) (true,j)) ≤
      ∑ b : SignedDir, qNormSq (commMat U x (true,i) b) :=
    Finset.single_le_sum (f := fun b : SignedDir => qNormSq (commMat U x (true,i) b))
      (fun _ _ => quatMatNormSq_nonneg _) (mem_univ (true,j))
  have h2 : (∑ b : SignedDir, qNormSq (commMat U x (true,i) b)) ≤
      ∑ a : SignedDir, ∑ b : SignedDir, qNormSq (commMat U x a b) :=
    Finset.single_le_sum (f := fun a : SignedDir => ∑ b : SignedDir, qNormSq (commMat U x a b))
      (fun _ _ => Finset.sum_nonneg fun _ _ => quatMatNormSq_nonneg _) (mem_univ (true,i))
  unfold endpointCurvature siteH2
  linarith

private theorem endpoint_curvature_swap (U : LinkField (SUN 2)) (i j : Fin 4) :
    endpointCurvature U j i = -endpointCurvature U i j :=
  funext fun x => commMat_swap U x (true,i) (true,j)

/-- The genuine forward derivative of the endpoint curvature. -/
def endpointCurvatureDerivative (U : LinkField (SUN 2)) (i j k : Fin 4) : EndpointField :=
  endpointDifference U (endpointUnit i+endpointUnit j) k (endpointCurvature U i j)

theorem endpoint_curvature_derivative_eq_jac (U : LinkField (SUN 2)) (i j k : Fin 4) (x : SiteZ4) :
    endpointCurvatureDerivative U i j k x = jacMat U x (true,k) (true,i) (true,j) := by
  simp only [endpointCurvatureDerivative,endpointCurvature,endpointDifference,endpointLeft,endpointRight,
    jacMat,stepSiteZ4,signedLinkSUN,ite_true,shiftSite_eq_add_endpointUnit]
  rw [show x+(endpointUnit i+endpointUnit j)=x+endpointUnit i+endpointUnit j by abel]

private theorem endpoint_curvature_derivative_swap (U : LinkField (SUN 2)) (i j k : Fin 4) :
    endpointCurvatureDerivative U j i k = -endpointCurvatureDerivative U i j k := by
  funext x
  simp only [endpoint_curvature_derivative_eq_jac,Pi.neg_apply]
  exact jacMat_swap U x (true,k) (true,i) (true,j)

theorem endpoint_curvature_bianchi (U : LinkField (SUN 2)) (i j k : Fin 4) :
    endpointCurvatureDerivative U i j k =
      endpointCurvatureDerivative U i k j - endpointCurvatureDerivative U j k i := by
  funext x
  simp only [Pi.sub_apply,endpoint_curvature_derivative_eq_jac]
  have h := jacMat_jacobi_eq_zero U x (true,k) (true,i) (true,j)
  rw [jacMat_swap U x (true,j) (true,i) (true,k)] at h
  have h' : jacMat U x (true,k) (true,i) (true,j) +
      jacMat U x (true,i) (true,j) (true,k) -
      jacMat U x (true,j) (true,i) (true,k) = 0 := by simpa [sub_eq_add_neg] using h
  calc
    _ = (jacMat U x (true,k) (true,i) (true,j) +
      jacMat U x (true,i) (true,j) (true,k) -
      jacMat U x (true,j) (true,i) (true,k)) +
      jacMat U x (true,j) (true,i) (true,k) -
      jacMat U x (true,i) (true,j) (true,k) := by abel
    _ = _ := by rw [h']; abel

/-- The incoming divergence component based on the source displacement
of the forward operator. -/
def endpointDivergenceTerm (U : LinkField (SUN 2)) (i j : Fin 4) : EndpointField :=
  endpointDifferenceAdj U (endpointUnit i) j (endpointCurvature U i j)

def endpointDivergence (U : LinkField (SUN 2)) (i : Fin 4) : EndpointField :=
  ∑ j : Fin 4, endpointDivergenceTerm U i j

/-- The endpoint-shifted operator commutator in the integrated identity. -/
def endpointCurvatureCommutator (U : LinkField (SUN 2)) (i j k : Fin 4) : EndpointField :=
  endpointDifference U (endpointUnit i) j (endpointDivergenceTerm U i k) -
    endpointDifferenceAdj U (endpointUnit i+endpointUnit j) k
      (endpointCurvatureDerivative U i k j)

private def endpointPairing (F H : EndpointField) : ℝ := ∑' x, qInner (F x) (H x)

private theorem endpoint_pairing_comm (F H : EndpointField) :
    endpointPairing F H = endpointPairing H F :=
  tsum_congr fun _ => quatMatInner_comm _ _

private theorem endpoint_pairing_sub_right {F H K : EndpointField}
    (hF : EndpointL2 F) (hH : EndpointL2 H) (hK : EndpointL2 K) :
    endpointPairing F (H-K) = endpointPairing F H-endpointPairing F K := by
  unfold endpointPairing
  simp only [Pi.sub_apply,endpoint_inner_sub_right]
  exact (endpoint_inner_summable F H hF hH).tsum_sub (endpoint_inner_summable F K hF hK)

private theorem endpoint_pairing_neg_left (F H : EndpointField) :
    endpointPairing (-F) H = -endpointPairing F H := by
  unfold endpointPairing
  have h (x : SiteZ4) : qInner ((-F) x) (H x) = -qInner (F x) (H x) := by
    change qInner (-(F x)) (H x) = _
    rw [← zero_sub,quatMatInner_sub_left]
    simp [quatMatInner]
  simp only [h]
  exact tsum_neg

private theorem endpoint_pairing_sum_left {ι : Type*} (s : Finset ι)
    (F : ι → EndpointField) (H : EndpointField) (hF : ∀ i∈s, EndpointL2 (F i))
    (hH : EndpointL2 H) :
    endpointPairing (∑ i∈s,F i) H = ∑ i∈s,endpointPairing (F i) H := by
  simp only [endpointPairing,Finset.sum_apply,quatMatInner_sum_left]
  exact Summable.tsum_finsetSum (fun i hi => endpoint_inner_summable (F i) H (hF i hi) hH)

private theorem endpoint_pairing_sum_right {ι : Type*} (s : Finset ι)
    (F : EndpointField) (H : ι → EndpointField) (hF : EndpointL2 F)
    (hH : ∀ i∈s, EndpointL2 (H i)) :
    endpointPairing F (∑ i∈s,H i) = ∑ i∈s,endpointPairing F (H i) := by
  rw [endpoint_pairing_comm,endpoint_pairing_sum_left s H F hH hF]
  exact Finset.sum_congr rfl fun i _ => endpoint_pairing_comm _ _

private theorem endpoint_pairing_adj (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    (F H : EndpointField) (hF : EndpointL2 F) (hH : EndpointL2 H) :
    endpointPairing H (endpointDifference U δ j F) =
      endpointPairing (endpointDifferenceAdj U δ j H) F :=
  endpointDifference_adjoint U δ j F H hF hH

/-- Exact integrated endpoint Weitzenböck identity with an antisymmetric
curvature and consequently a factor one half on ordered pairs. All
terms are actual full-lattice sums; finite action suffices. -/
theorem endpoint_weitzenbock_energy (U : LinkField (SUN 2)) (hfin : HasFiniteWilsonActionZ4 U) :
    (1/2:ℝ)*(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      ∑' x, qNormSq (endpointCurvatureDerivative U i j k x)) =
      (∑ i : Fin 4, ∑' x, qNormSq (endpointDivergence U i x)) -
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑' x,
          qInner (endpointCurvature U i j x) (endpointCurvatureCommutator U i j k x) := by
  let F := endpointCurvature U
  let G := endpointCurvatureDerivative U
  let V := endpointDivergenceTerm U
  let C := endpointCurvatureCommutator U
  have hF (i j : Fin 4) : EndpointL2 (F i j) := endpoint_curvature_L2 U hfin i j
  have hG (i j k : Fin 4) : EndpointL2 (G i j k) := endpointL2_D U _ _ (hF i j)
  have hV (i j : Fin 4) : EndpointL2 (V i j) := endpointL2_DAdj U _ _ (hF i j)
  have hpoint (i j k : Fin 4) :
      endpointPairing (G i j k) (G i j k) =
        endpointPairing (G i j k) (G i k j) - endpointPairing (G i j k) (G j k i) := by
    calc
      _ = endpointPairing (G i j k) (G i k j-G j k i) :=
        congrArg (endpointPairing (G i j k)) (endpoint_curvature_bianchi U i j k)
      _ = _ := endpoint_pairing_sub_right (hG i j k) (hG i k j) (hG j k i)
  have hcross (i j k : Fin 4) : endpointPairing (G i j k) (G j k i) =
      -endpointPairing (G j i k) (G j k i) := by
    have h : G i j k = -G j i k := endpoint_curvature_derivative_swap U j i k
    calc
      _ = endpointPairing (-G j i k) (G j k i) := congrArg (fun T => endpointPairing T (G j k i)) h
      _ = _ := endpoint_pairing_neg_left _ _
  let S := ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, endpointPairing (G i j k) (G i k j)
  have hsum : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      endpointPairing (G i j k) (G j k i)) = -S := by
    simp_rw [hcross,Finset.sum_neg_distrib]
    unfold S
    rw [Finset.sum_comm]
  have hD : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, endpointPairing (G i j k) (G i j k)) =
      2*S := by
    simp_rw [hpoint,Finset.sum_sub_distrib]
    rw [hsum]
    change S-(-S)=2*S
    ring
  have hadj (i j k : Fin 4) :
      endpointPairing (G i j k) (G i k j) =
        endpointPairing (V i j) (V i k)-endpointPairing (F i j) (C i j k) := by
    let P := endpointDifference U (endpointUnit i) j (V i k)
    let Q := endpointDifferenceAdj U (endpointUnit i+endpointUnit j) k (G i k j)
    have hP : EndpointL2 P := endpointL2_D U _ _ (hV i k)
    have hQ : EndpointL2 Q := endpointL2_DAdj U _ _ (hG i k j)
    have h1 : endpointPairing (G i j k) (G i k j) = endpointPairing (F i j) Q := by
      rw [endpoint_pairing_comm (G i j k) (G i k j)]
      change endpointPairing (G i k j) (endpointDifference U _ k (F i j)) = _
      rw [endpoint_pairing_adj U _ k (F i j) (G i k j) (hF i j) (hG i k j)]
      exact endpoint_pairing_comm _ _
    have h2 : endpointPairing (V i j) (V i k) = endpointPairing (F i j) P :=
      (endpoint_pairing_adj U _ j (V i k) (F i j) (hV i k) (hF i j)).symm
    have h3 : endpointPairing (F i j) (C i j k) =
        endpointPairing (F i j) P-endpointPairing (F i j) Q :=
      endpoint_pairing_sub_right (hF i j) hP hQ
    rw [h1,h2,h3]
    ring
  have hdiv (i : Fin 4) :
      endpointPairing (endpointDivergence U i) (endpointDivergence U i) =
        ∑ j : Fin 4, ∑ k : Fin 4, endpointPairing (V i j) (V i k) := by
    change endpointPairing (∑ j:Fin 4,V i j) (∑ k:Fin 4,V i k) = _
    rw [endpoint_pairing_sum_left univ (V i) _ (fun j _ => hV i j)
      (endpointL2_sum univ (V i) (fun j _ => hV i j))]
    exact Finset.sum_congr rfl fun j _ =>
      endpoint_pairing_sum_right univ (V i j) (V i) (hV i j) (fun k _ => hV i k)
  change (1/2:ℝ)*(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      endpointPairing (G i j k) (G i j k)) =
      (∑ i : Fin 4, endpointPairing (endpointDivergence U i) (endpointDivergence U i)) -
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, endpointPairing (F i j) (C i j k)
  rw [hD]
  have hS : S = (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, endpointPairing (V i j) (V i k)) -
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, endpointPairing (F i j) (C i j k) := by
    unfold S
    simp_rw [hadj,Finset.sum_sub_distrib]
  simp_rw [hdiv]
  linarith [hS]


private theorem endpointL2_left (U : LinkField (SUN 2)) (j : Fin 4)
    {F : EndpointField} (hF : EndpointL2 F) : EndpointL2 (endpointLeft U j F) :=
  (endpoint_norm_summable_shift F j hF).congr fun x => (endpoint_left_sq U j F x).symm

private theorem endpointL2_right (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    {F : EndpointField} (hF : EndpointL2 F) : EndpointL2 (endpointRight U δ j F) :=
  hF.congr fun x => (endpoint_right_sq U δ j F x).symm

private theorem endpointL2_leftAdj (U : LinkField (SUN 2)) (j : Fin 4)
    {F : EndpointField} (hF : EndpointL2 F) : EndpointL2 (endpointLeftAdj U j F) :=
  (endpoint_norm_summable_unshift F j hF).congr fun x => (endpoint_leftAdj_sq U j F x).symm

private theorem endpointL2_rightAdj (U : LinkField (SUN 2)) (δ : SiteZ4) (j : Fin 4)
    {F : EndpointField} (hF : EndpointL2 F) : EndpointL2 (endpointRightAdj U δ j F) :=
  hF.congr fun x => (endpoint_rightAdj_sq U δ j F x).symm

/-- The actual two left compositions have summable pairing against
finite-action curvature. -/
theorem endpoint_left_corner_pairing_summable (U : LinkField (SUN 2))
    (hfin : HasFiniteWilsonActionZ4 U) (i j k : Fin 4) :
    Summable (fun x => qInner (endpointCurvature U i j x)
      ((endpointLeft U j (endpointLeftAdj U k (endpointCurvature U i k)) -
        endpointLeftAdj U k (endpointLeft U j (endpointCurvature U i k))) x)) :=
  endpoint_inner_summable _ _ (endpoint_curvature_L2 U hfin i j)
    (endpointL2_sub
      (endpointL2_left U j (endpointL2_leftAdj U k (endpoint_curvature_L2 U hfin i k)))
      (endpointL2_leftAdj U k (endpointL2_left U j (endpoint_curvature_L2 U hfin i k))))

/-- The actual two right compositions have summable pairing against
finite-action curvature. -/
theorem endpoint_right_corner_pairing_summable (U : LinkField (SUN 2))
    (hfin : HasFiniteWilsonActionZ4 U) (i j k : Fin 4) :
    Summable (fun x => qInner (endpointCurvature U i j x)
      ((endpointRight U (endpointUnit i) j
        (endpointRightAdj U (endpointUnit i) k (endpointCurvature U i k)) -
      endpointRightAdj U (endpointUnit i+endpointUnit j) k
        (endpointRight U (endpointUnit i+endpointUnit k) j (endpointCurvature U i k))) x)) :=
  endpoint_inner_summable _ _ (endpoint_curvature_L2 U hfin i j)
    (endpointL2_sub
      (endpointL2_right U _ j (endpointL2_rightAdj U _ k (endpoint_curvature_L2 U hfin i k)))
      (endpointL2_rightAdj U _ k (endpointL2_right U _ j (endpoint_curvature_L2 U hfin i k))))

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
