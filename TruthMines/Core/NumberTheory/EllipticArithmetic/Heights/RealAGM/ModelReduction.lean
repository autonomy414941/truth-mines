/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.Transport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.Sequence
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction of every real Weierstrass point to an exact value or a nonnegative split chart -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

open WeierstrassCurve
open Filter
open scoped Matrix Topology BigOperators NNReal
open TateKummer

noncomputable section

private theorem unitChartTate (W V : WeierstrassCurve ℝ) [W.IsElliptic]
    (C : VariableChange ℝ) (hC : C.u = 1) (e : C • W = V) (P : W.toAffine.Point) :
    localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) W P =
      localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) V
        (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine e) ((variableChangePointEquiv C W).symm P)) := by
  rw [localHeight_affineCurveEqPointEquiv _ e]
  let E := variableChangePointEquiv C W
  let Q : (C • W).toAffine.Point := E.symm P
  change _ = localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ Q
  by_cases hP : P = 0
  · have hQ : Q = 0 := by simp [Q,hP]
    rw [hP,hQ,localNumberFieldNeronTateHeight_zero,localNumberFieldNeronTateHeight_zero]
  have hEQ : E Q = P := E.apply_symm_apply P
  have hQ : Q ≠ 0 := by
    intro hh
    rw [hh,E.map_zero] at hEQ
    exact hP hEQ.symm
  have H := localTateHeight_variableChange (NormedField.toAbsoluteValue ℝ) C W Q hQ
  change localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) W (E Q) = _ at H
  rw [hEQ,hC,Units.val_one,map_one,Real.log_one,add_zero] at H
  exact H

private theorem realCubic_root (u v w : ℝ) : ∃ r : ℝ, r^3+u*r^2+v*r+w=0 := by
  let f (x : ℝ) := x^3 + (u*x^2+v*x+w)
  let S := |u|+|v|+|w|
  let R := S+1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hr2 : R ≤ R^2 := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hR)]
  have hb (x : ℝ) (hh : |x|=R) : |u*x^2+v*x+w| ≤ S*R^2 := by
    calc
      _ ≤ |u*x^2| + |v*x| + |w| := (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      _ = |u| * R^2 + |v| * R + |w| := by rw [abs_mul,abs_mul,abs_pow,hh]
      _ ≤ |u| * R^2 + |v| * R^2 + |w| * R^2 := by
        apply add_le_add
        · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr2 (abs_nonneg v))
        · simpa using mul_le_mul_of_nonneg_left (hR.trans hr2) (abs_nonneg w)
      _ = _ := by dsimp [S]; ring
  have htop : S*R^2 < R^3 := by
    rw [show R^3=R*R^2 by ring]
    exact mul_lt_mul_of_pos_right (by dsimp [R]; linarith) (by positivity)
  have hLeft : f (-R) ≤ 0 := by
    have h := (le_abs_self (u*(-R)^2+v*(-R)+w)).trans
      (hb (-R) (by rw [abs_neg,abs_of_pos hr]))
    dsimp [f]
    rw [show (-R)^3= -R^3 by ring]
    linarith only [h,htop]
  have hRight : 0 ≤ f R := by
    have h := (neg_le_abs (u*R^2+v*R+w)).trans (hb R (abs_of_pos hr))
    dsimp [f]
    linarith only [h,htop]
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨r,_,hr'⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hf.continuousOn
    (show 0 ∈ Set.Icc (f (-R)) (f R) from ⟨hLeft,hRight⟩)
  exact ⟨r,by dsimp [f] at hr'; linarith only [hr']⟩

/-- The completed-square cubic, whose real roots give real 2-torsion coordinates. -/
def centeredCubic (W : WeierstrassCurve ℝ) (r : ℝ) : ℝ :=
  W.Ψ₂Sq.eval r / 4

private theorem centeredCubic_eq (W : WeierstrassCurve ℝ) (r : ℝ) :
    centeredCubic W r =
      r^3 + (W.a₂+W.a₁^2/4)*r^2 + (W.a₄+W.a₁*W.a₃/2)*r + (W.a₆+W.a₃^2/4) := by
  simp [centeredCubic,WeierstrassCurve.Ψ₂Sq,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

/-- Complete the square and translate the chosen root to the origin. -/
def rootChartChange (W : WeierstrassCurve ℝ) (r : ℝ) : VariableChange ℝ :=
  ⟨1,r,-W.a₁/2,-(W.a₃+r*W.a₁)/2⟩

/-- The quadratic coefficient after translating the chosen root. -/
def chartU (W : WeierstrassCurve ℝ) (r : ℝ) : ℝ := W.a₂ + W.a₁^2/4 + 3*r

/-- The linear coefficient after translating the chosen root. -/
def chartV (W : WeierstrassCurve ℝ) (r : ℝ) : ℝ :=
  W.a₄ + W.a₁*W.a₃/2 + 2*(W.a₂ + W.a₁^2/4)*r + 3*r^2

/-- The explicit unit-scale chart determined by an actual root. -/
theorem rootChart_eq (W : WeierstrassCurve ℝ) (r : ℝ) (hr : centeredCubic W r = 0) :
    rootChartChange W r • W = rootModel (chartU W r) (chartV W r) := by
  ext
  · simp [rootChartChange,rootModel,variableChange_a₁]; ring
  · simp [rootChartChange,rootModel,chartU,variableChange_a₂]; ring
  · simp [rootChartChange,rootModel,variableChange_a₃]; ring
  · simp [rootChartChange,rootModel,chartV,variableChange_a₄]; ring
  · simp [rootChartChange,rootModel,variableChange_a₆]
    rw [centeredCubic_eq] at hr
    linear_combination hr

/-- The native point obtained from the explicit root chart. -/
def rootChartPoint (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) (r : ℝ)
    (hr : centeredCubic W r=0) : (rootModel (chartU W r) (chartV W r)).toAffine.Point :=
  affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine (rootChart_eq W r hr))
    ((variableChangePointEquiv (rootChartChange W r) W).symm P)

private theorem exists_centeredCubic_root (W : WeierstrassCurve ℝ) :
    ∃ r, centeredCubic W r=0 := by
  simpa only [centeredCubic_eq] using
    realCubic_root (W.a₂+W.a₁^2/4) (W.a₄+W.a₁*W.a₃/2) (W.a₆+W.a₃^2/4)

private theorem rootModel_of_unitChart_elliptic (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (C : VariableChange ℝ) (hC : C.u = 1) (u v : ℝ) (e : C • W = rootModel u v) :
    (rootModel u v).IsElliptic := by
  rw [(rootModel u v).isElliptic_iff, ← e, variableChange_Δ,hC]
  simpa using (W.isElliptic_iff).mp (inferInstance : W.IsElliptic)

/-- Translate a specified x-coordinate to zero, with no scaling. -/
def splitChartChange (r : ℝ) : VariableChange ℝ := ⟨1,r,0,0⟩

/-- The two positive AGM parameters are the square roots of differences of ordered real roots. -/
structure SplitChart (u v : ℝ) (b a : ℝ≥0) where
  lower : ℝ
  middle : ℝ
  upper : ℝ
  lower_lt_middle : lower < middle
  middle_lt_upper : middle < upper
  a_sq : (a:ℝ)^2 = upper-lower
  b_sq : (b:ℝ)^2 = upper-middle
  model_eq : splitChartChange upper • rootModel u v = stageModel b a 0

/-- The native point in a specified split chart. -/
def SplitChart.point {u v : ℝ} {b a : ℝ≥0} (C : SplitChart u v b a)
    (P : (rootModel u v).toAffine.Point) : (stageModel b a 0).toAffine.Point :=
  affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine C.model_eq)
    ((variableChangePointEquiv (splitChartChange C.upper) (rootModel u v)).symm P)

private theorem sorted_roots_chart (u v l m r : ℝ) (hlm : l < m) (hmr : m < r)
    (hu : u = -(l+m+r)) (hv : v = l*m+l*r+m*r) (hz : l*m*r=0) :
    ∃ b a : ℝ≥0, 0 < b ∧ b < a ∧ Nonempty (SplitChart u v b a) := by
  have hs : 0 < r-l := sub_pos.mpr (hlm.trans hmr)
  have ht : 0 < r-m := sub_pos.mpr hmr
  let a : ℝ≥0 := ⟨Real.sqrt (r-l),Real.sqrt_nonneg _⟩
  let b : ℝ≥0 := ⟨Real.sqrt (r-m),Real.sqrt_nonneg _⟩
  have ha2 : (a:ℝ)^2=r-l := Real.sq_sqrt hs.le
  have hb2 : (b:ℝ)^2=r-m := Real.sq_sqrt ht.le
  have hB : 0 < b := Real.sqrt_pos.mpr ht
  have hBA : b < a := Real.sqrt_lt_sqrt ht.le (by linarith only [hlm])
  let C := splitChartChange r
  refine ⟨b,a,hB,hBA,⟨⟨l,m,r,hlm,hmr,ha2,hb2,?_⟩⟩⟩
  change C • rootModel u v = rootModel ((a:ℝ)^2+(b:ℝ)^2) ((a:ℝ)^2*(b:ℝ)^2)
  rw [ha2,hb2]
  ext
  · simp [C,splitChartChange,rootModel,variableChange_a₁]
  · simp [C,splitChartChange,rootModel,variableChange_a₂,hu]; ring
  · simp [C,splitChartChange,rootModel,variableChange_a₃]
  · simp [C,splitChartChange,rootModel,variableChange_a₄,hu,hv]; ring
  · simp [C,splitChartChange,rootModel,variableChange_a₆,hu,hv]
    linear_combination hz

private theorem split_discr_chart (u v : ℝ) (hv : v ≠ 0) (hD : 0 < u^2-4*v) :
    ∃ b a : ℝ≥0, 0 < b ∧ b < a ∧ Nonempty (SplitChart u v b a) := by
  let d := Real.sqrt (u^2-4*v)
  let L := (-u-d)/2
  let R := (-u+d)/2
  have hd : 0 < d := Real.sqrt_pos.mpr hD
  have hdd : d^2=u^2-4*v := Real.sq_sqrt hD.le
  have hLR : L < R := by dsimp [L,R]; linarith
  have hS : L+R = -u := by dsimp [L,R]; ring
  have hP : L*R = v := by dsimp [L,R]; nlinarith only [hdd]
  have hL0 : L ≠ 0 := by intro hL; apply hv; rw [← hP,hL,zero_mul]
  have hR0 : R ≠ 0 := by intro hR; apply hv; rw [← hP,hR,mul_zero]
  obtain hR | hR := lt_or_gt_of_ne hR0
  · exact sorted_roots_chart u v L R 0 hLR hR (by linarith only [hS])
      (by simpa using hP.symm) (by simp)
  · obtain hL | hL := lt_or_gt_of_ne hL0
    · exact sorted_roots_chart u v L 0 R hL hR (by linarith only [hS])
        (by simpa using hP.symm) (by simp)
    · exact sorted_roots_chart u v 0 L R hL hLR (by linarith only [hS])
        (by simpa using hP.symm) (by simp)

private theorem rootQuot_log_distortion (u v : ℝ) (hv : v ≠ 0) :
    ∃ C : ℝ, ∀ X, X ≠ 0 →
      |Real.log (radius (NormedField.toAbsoluteValue ℝ) (rootQuot u v X)) -
        (2:ℝ)*Real.log (radius (NormedField.toAbsoluteValue ℝ) X)| ≤ C := by
  refine homMap_log_distortion (rootQuot u v) 2 ?_ ?_ ?_
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [rootQuot] <;> fun_prop
  · exact fun _ ↦ rootQuot_ne_zero u v hv
  · intro c X
    ext i
    fin_cases i <;> simp [rootQuot] <;> ring

private theorem rootQuot_point (u v : ℝ) (hv : v ≠ 0)
    [hV : (rootModel (-2*u) (u^2-4*v)).IsElliptic]
    (P : (rootModel u v).toAffine.Point) :
    ∃ (Q : (rootModel (-2*u) (u^2-4*v)).toAffine.Point) (c : ℝ),
      c ≠ 0 ∧ rootQuot u v P.xRep = c • Q.xRep := by
  cases P with
  | zero =>
    exact ⟨0,1,one_ne_zero,by ext i; fin_cases i <;> simp [rootQuot,Affine.Point.xRep]⟩
  | some x y h =>
    by_cases hx : x=0
    · subst x
      exact ⟨0,v,hv,by ext i; fin_cases i <;> simp [rootQuot,Affine.Point.xRep]⟩
    · let X := (x^2 + u*x + v)/x
      let Y := y*(x^2-v)/x^2
      have hyE := (Affine.equation_iff _ _).mp h.1
      have hy : y^2 = x*(x^2+u*x+v) := by
        change y^2+0*x*y+0*y = x^3+u*x^2+v*x+0 at hyE
        linear_combination hyE
      have hX : X^2 + (-2*u)*X + (u^2-4*v) = (x^2-v)^2/x^2 := by
        dsimp [X]
        field_simp
        ring
      have hXY : Y^2=X*(X^2+(-2*u)*X+(u^2-4*v)) := by
        rw [hX]
        dsimp [X,Y]
        rw [div_pow,mul_pow,hy]
        field_simp
      have hQ : (rootModel (-2*u) (u^2-4*v)).toAffine.Nonsingular X Y := by
        apply Affine.equation_iff_nonsingular.mp
        rw [Affine.equation_iff]
        change Y^2+0*X*Y+0*Y = X^3+(-2*u)*X^2+(u^2-4*v)*X+0
        linear_combination hXY
      refine ⟨.some X Y hQ,x,hx,?_⟩
      ext i
      fin_cases i
      · simp [rootQuot,Affine.Point.xRep,X]
        field_simp
      · simp [rootQuot,Affine.Point.xRep]

private theorem rootModel_params (u v : ℝ) [hW : (rootModel u v).IsElliptic] :
    v ≠ 0 ∧ u^2-4*v ≠ 0 := by
  have h := isUnit_iff_ne_zero.mp ((rootModel u v).isElliptic_iff.mp hW)
  rw [rootModel_disc] at h
  exact ⟨fun hv ↦ h (by rw [hv]; ring), fun hD ↦ h (by rw [hD,mul_zero])⟩

private theorem rawHeight_rootQuot (u v : ℝ) (hv : v ≠ 0)
    [hW : (rootModel u v).IsElliptic] [hV : (rootModel (-2*u) (u^2-4*v)).IsElliptic]
    (P : (rootModel u v).toAffine.Point) (Q : (rootModel (-2*u) (u^2-4*v)).toAffine.Point)
    (c : ℝ) (hc : c ≠ 0) (hPQ : rootQuot u v P.xRep = c • Q.xRep) :
    rawHeight (rootModel u v) P =
        (Real.log ‖c‖ + rawHeight (rootModel (-2*u) (u^2-4*v)) Q)/2 := by
  obtain ⟨C,hC⟩ := rootQuot_log_distortion u v hv
  have hH := tateHeight_semiconjugacy (NormedField.toAbsoluteValue ℝ)
    (rootModel u v) (rootModel (-2*u) (u^2-4*v)) P Q (rootQuot u v) 2 C c hc hPQ
    (rootQuot_semiconjugate u v) hC
  change Real.log ‖c‖ + rawHeight _ Q = 2 * rawHeight _ P at hH
  linarith only [hH]

/-- The coordinate-only reduction of a rooted real curve, including the precise
isogeny scale when the real curve has only one real 2-torsion root. -/
inductive RootedReduction (u v : ℝ) (P : (rootModel u v).toAffine.Point)
    (b a : ℝ≥0) : (stageModel b a 0).toAffine.Point → ℝ → ℝ → Prop
  | split (hD : 0 < u^2-4*v) (C : SplitChart u v b a) :
      RootedReduction u v P b a (C.point P) 0 1
  | nonsplit (hD : u^2-4*v < 0) (Q : (rootModel (-2*u) (u^2-4*v)).toAffine.Point)
      (c : ℝ) (hc : c ≠ 0) (hq : rootQuot u v P.xRep = c • Q.xRep)
      (C : SplitChart (-2*u) (u^2-4*v) b a) :
      RootedReduction u v P b a (C.point Q) (Real.log ‖c‖/2) (1/2)

private theorem rooted_reduction_sound {u v : ℝ} [hW : (rootModel u v).IsElliptic]
    {P : (rootModel u v).toAffine.Point}
    {b a : ℝ≥0} {Q : (stageModel b a 0).toAffine.Point} {δ k : ℝ}
    (h : RootedReduction u v P b a Q δ k) :
    0 < k ∧ k ≤ 1 ∧ rawHeight (rootModel u v) P = δ+k*rawHeight (stageModel b a 0) Q := by
  cases h with
  | split hD C =>
    have he := unitChartTate _ _ (splitChartChange C.upper) rfl C.model_eq P
    change _ = localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ (C.point P) at he
    refine ⟨zero_lt_one,le_rfl,?_⟩
    simp [rawHeight,he]
  | nonsplit hD T c hc he C =>
    have hvp : 0 < v := by nlinarith only [hD,sq_nonneg u]
    have hd' : 0 < (-2*u)^2-4*(u^2-4*v) := by nlinarith only [hvp]
    let _ : (rootModel (-2*u) (u^2-4*v)).IsElliptic := rootModel_proper _ _ hD.ne (ne_of_gt hd')
    have hq := rawHeight_rootQuot u v hvp.ne' P T c hc he
    have hh := unitChartTate _ _ (splitChartChange C.upper) rfl C.model_eq T
    change _ = localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) _ (C.point T) at hh
    refine ⟨by norm_num,by norm_num,?_⟩
    rw [hq]
    unfold rawHeight
    rw [hh]
    ring

private theorem rooted_real_to_split (u v : ℝ) [hW : (rootModel u v).IsElliptic]
    (P : (rootModel u v).toAffine.Point) :
    ∃ (b a : ℝ≥0) (Q : (stageModel b a 0).toAffine.Point) (δ k : ℝ),
      0 < b ∧ b < a ∧ RootedReduction u v P b a Q δ k := by
  obtain ⟨hv,hD⟩ := rootModel_params u v
  obtain hd | hd := lt_or_gt_of_ne hD
  · have hvp : 0 < v := by nlinarith only [hd,sq_nonneg u]
    have hd' : 0 < (-2*u)^2-4*(u^2-4*v) := by nlinarith only [hvp]
    let _ : (rootModel (-2*u) (u^2-4*v)).IsElliptic := rootModel_proper _ _ hD (ne_of_gt hd')
    obtain ⟨T,c,hc,hq⟩ := rootQuot_point u v hv P
    obtain ⟨b,a,hb,hba,⟨C⟩⟩ := split_discr_chart _ _ hD hd'
    exact ⟨b,a,C.point T,Real.log ‖c‖/2,1/2,hb,hba,.nonsplit hd T c hc hq C⟩
  · obtain ⟨b,a,hb,hba,⟨C⟩⟩ := split_discr_chart u v hv hd
    exact ⟨b,a,C.point P,0,1,hb,hba,.split hd C⟩

/-- An input-tied reduction of a real point. It uses only equations,
actual roots and Kummer representatives, and never mentions the height. -/
def RealReduction (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) (b a : ℝ≥0)
    (Q : (stageModel b a 0).toAffine.Point) (δ k : ℝ) : Prop :=
  ∃ (r : ℝ) (hr : centeredCubic W r=0),
    RootedReduction (chartU W r) (chartV W r) (rootChartPoint W P r hr) b a Q δ k

/-- Every real Weierstrass point admits an input-tied reduction to a split chart. -/
theorem real_to_split (W : WeierstrassCurve ℝ) [hW : W.IsElliptic]
    (P : W.toAffine.Point) :
    ∃ (b a : ℝ≥0) (Q : (stageModel b a 0).toAffine.Point) (δ k : ℝ),
      0 < b ∧ b < a ∧ RealReduction W P b a Q δ k := by
  obtain ⟨r, hr⟩ := exists_centeredCubic_root W
  let _ : (rootModel (chartU W r) (chartV W r)).IsElliptic :=
    rootModel_of_unitChart_elliptic W (rootChartChange W r) rfl _ _ (rootChart_eq W r hr)
  obtain ⟨b,a,Q,δ,k,hb,hba,h⟩ := rooted_real_to_split _ _ (rootChartPoint W P r hr)
  exact ⟨b,a,Q,δ,k,hb,hba,r,hr,h⟩

/-- A coordinate-only reduction gives the stated affine height transport. -/
theorem real_reduction_sound {W : WeierstrassCurve ℝ} [W.IsElliptic] {P : W.toAffine.Point}
    {b a : ℝ≥0} {Q : (stageModel b a 0).toAffine.Point} {δ k : ℝ}
    (h : RealReduction W P b a Q δ k) :
    0 < k ∧ k ≤ 1 ∧ rawHeight W P = δ+k*rawHeight (stageModel b a 0) Q := by
  obtain ⟨r,hr,hR⟩ := h
  let _ : (rootModel (chartU W r) (chartV W r)).IsElliptic :=
    rootModel_of_unitChart_elliptic W (rootChartChange W r) rfl _ _ (rootChart_eq W r hr)
  obtain ⟨hk,hk1,h⟩ := rooted_reduction_sound hR
  have he := unitChartTate W _ (rootChartChange W r) rfl (rootChart_eq W r hr) P
  exact ⟨hk,hk1,(congrArg (fun z : ℝ ↦ 2*z) he).trans h⟩

/-- For genuine points, the second quartic is nonnegative even on the
oval where the first coordinate of the input pair is negative. -/
private theorem splitDup_point_nonnegative (b a : ℝ≥0) (P : (stageModel b a 0).toAffine.Point) :
    0 ≤ duplicationLift (stageModel b a 0) P.xRep 0 ∧
    0 ≤ duplicationLift (stageModel b a 0) P.xRep 1 := by
  let u : ℝ := (a:ℝ)^2+(b:ℝ)^2
  let v : ℝ := (a:ℝ)^2*(b:ℝ)^2
  change 0 ≤ duplicationLift (rootModel u v) P.xRep 0 ∧
    0 ≤ duplicationLift (rootModel u v) P.xRep 1
  cases P with
  | zero =>
    simp [rootModel_duplication,Affine.Point.xRep]
  | some x y h =>
    have hyE := (Affine.equation_iff _ _).mp h.1
    have hy : y^2=x*(x^2+u*x+v) := by
      change y^2+0*x*y+0*y = x^3+u*x^2+v*x+0 at hyE
      linear_combination hyE
    simp only [rootModel_duplication,Affine.Point.xRep,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_one,one_pow]
    refine ⟨sq_nonneg _,?_⟩
    rw [mul_assoc,← hy]
    positivity

/-- The native doubled split point has its exact homogeneous scale and is
the identity or has nonnegative x-coordinate. -/
theorem splitDouble_real_point (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (P : (stageModel b a 0).toAffine.Point) :
    ∃ (c : ℝ), c ≠ 0 ∧
      duplicationLift (stageModel b a 0) P.xRep = c • ((2:ℕ) • P).xRep ∧
      (((2:ℕ) • P) = 0 ∨ ∃ x : ℝ, 0 ≤ x ∧ ((2:ℕ) • P).xRep = ![x,1]) := by
  let _ : (stageModel b a 0).IsElliptic := stageModel_isElliptic b a hb hba 0
  obtain ⟨c,hc,hcD⟩ := duplicationLift_eq_smul_xRep P
  refine ⟨c,hc,hcD,?_⟩
  by_cases h : (2:ℕ) • P = 0
  · exact Or.inl h
  have h1 := xRep_snd_of_ne_zero h
  refine Or.inr ⟨((2:ℕ) • P).xRep 0,?_,?_⟩
  have hd := splitDup_point_nonnegative b a P
  rw [hcD] at hd
  have hC : 0 ≤ c := by simpa [Pi.smul_apply,smul_eq_mul,h1] using hd.2
  have h0 := hd.1
  rw [Pi.smul_apply,smul_eq_mul] at h0
  · exact (mul_nonneg_iff_of_pos_left (lt_of_le_of_ne hC hc.symm)).mp h0
  · ext i
    fin_cases i <;> simp [h1]

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

end
