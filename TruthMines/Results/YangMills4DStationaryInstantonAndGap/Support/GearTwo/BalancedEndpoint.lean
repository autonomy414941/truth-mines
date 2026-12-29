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

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
