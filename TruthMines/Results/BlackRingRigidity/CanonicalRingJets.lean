/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingSymbolicCalculus
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact rational coefficients, inverse, differentiated connection and
Ricci contractions in the two-variable canonical ring chart. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel

open RationalExpr

def belt (ν : ℝ) : Set E :=
  {x | F ν (x 1) ≠ 0 ∧ F ν (x 2) ≠ 0 ∧ G ν (x 1) ≠ 0 ∧
    G ν (x 2) ≠ 0 ∧ x 1 - x 2 ≠ 0}

theorem belt_open (ν : ℝ) : IsOpen (belt ν) := by
  unfold belt
  have hF (i : I) : Continuous (fun x : E => F ν (x i)) := by unfold F; fun_prop
  have hG (i : I) : Continuous (fun x : E => G ν (x i)) := by unfold G; fun_prop
  exact (isOpen_ne_fun (hF 1) continuous_const).inter
    ((isOpen_ne_fun (hF 2) continuous_const).inter
      ((isOpen_ne_fun (hG 1) continuous_const).inter
        ((isOpen_ne_fun (hG 2) continuous_const).inter
          (isOpen_ne_fun ((continuous_apply 1).sub (continuous_apply 2)) continuous_const))))

def exprF (ν : ℝ) (z : RationalExpr) : RationalExpr := 1+const (lam ν)*z

def exprG (ν : ℝ) (z : RationalExpr) : RationalExpr := (1-z*z)*(1+const ν*z)

def difference : RationalExpr := coord 1-coord 2

def exprA (ν : ℝ) : RationalExpr := -exprF ν (coord 2)/exprF ν (coord 1)
def exprB (ν : ℝ) : RationalExpr := const (cross ν)*(1+coord 2)/exprF ν (coord 1)
def exprC (ν : ℝ) : RationalExpr :=
  let z := const (cross ν)*(1+coord 2)
  (-z)*z/(exprF ν (coord 1)*exprF ν (coord 2)) -
    const (scaleSq ν*angleScaleSq ν)*exprF ν (coord 1)*exprG ν (coord 2)/
      (difference*difference*exprF ν (coord 2))
def exprX (ν : ℝ) : RationalExpr :=
  const (scaleSq ν)*exprF ν (coord 1)/(difference*difference*exprG ν (coord 1))
def exprY (ν : ℝ) : RationalExpr :=
  -const (scaleSq ν)*exprF ν (coord 1)/(difference*difference*exprG ν (coord 2))
def exprP (ν : ℝ) : RationalExpr :=
  const (scaleSq ν*angleScaleSq ν)*exprG ν (coord 1)/(difference*difference)

def exprDelta (ν : ℝ) : RationalExpr :=
  const (scaleSq ν*angleScaleSq ν)*exprG ν (coord 2)/(difference*difference)

def sparse (a b c dx dy az : RationalExpr) : Matrix I I RationalExpr :=
  !![a,0,0,0,b; 0,dx,0,0,0; 0,0,dy,0,0; 0,0,0,az,0; b,0,0,0,c]

def table (ν : ℝ) : Matrix I I RationalExpr :=
  sparse (exprA ν) (exprB ν) (exprC ν) (exprX ν) (exprY ν) (exprP ν)

def invTable (ν : ℝ) : Matrix I I RationalExpr :=
  sparse (exprC ν/exprDelta ν) (-exprB ν/exprDelta ν) (exprA ν/exprDelta ν)
    (exprX ν)⁻¹ (exprY ν)⁻¹ (exprP ν)⁻¹

theorem exprF_value (ν : ℝ) (i : I) (x : E) :
    (exprF ν (coord i)).value x = F ν (x i) := rfl

theorem exprG_value (ν : ℝ) (i : I) (x : E) :
    (exprG ν (coord i)).value x = G ν (x i) := by
  simp [exprG,value,G,pow_two]

theorem exprDelta_value (ν : ℝ) (x : E) :
    (exprDelta ν).value x =
      scaleSq ν*angleScaleSq ν*G ν (x 2)/(x 1-x 2)^2 := by
  simp [exprDelta,exprG_value,difference,value,pow_two]

theorem table_value (ν : ℝ) (x : E) (i j : I) :
    (table ν i j).value x = metric ν x i j := by
  fin_cases i <;> fin_cases j <;>
    simp [table,sparse,exprA,exprB,exprC,exprX,exprY,exprP,exprF_value,exprG_value,
      difference,value,metric,canonical,sparseMetric,timeTime,timeRing,ringRing,latLat,
      radialRadial,azAz,pow_two] <;> ring

theorem nonzero_scales {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    scaleSq ν ≠ 0 ∧ angleScaleSq ν ≠ 0 :=
  ⟨(div_pos (by positivity) (sub_pos.mpr hν1)).ne',(one_div_pos.mpr (by positivity)).ne'⟩

theorem invTable_value {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {x : E} (hx : x ∈ belt ν) (i j : I) :
    (invTable ν i j).value x = (metric ν x)⁻¹ i j := by
  rcases hx with ⟨hF1,hF2,hG1,hG2,hD⟩
  obtain ⟨hR,hK⟩ := nonzero_scales hν hν1
  have hdel := block_delta hF1 hF2 hD
  let a := timeTime ν (x 1) (x 2)
  let b := timeRing ν (x 1) (x 2)
  let c := ringRing ν (x 1) (x 2)
  let X := latLat ν (x 1) (x 2)
  let Y := radialRadial ν (x 1) (x 2)
  let P := azAz ν (x 1) (x 2)
  let d := scaleSq ν*angleScaleSq ν*G ν (x 2)/(x 1-x 2)^2
  have hdn : d ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hR hK) hG2) (pow_ne_zero _ hD)
  have hX : X ≠ 0 := div_ne_zero (mul_ne_zero hR hF1) (mul_ne_zero (pow_ne_zero _ hD) hG1)
  have hY : Y ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hR) hF1) (mul_ne_zero (pow_ne_zero _ hD) hG2)
  have hP : P ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hR hK) hG1) (pow_ne_zero _ hD)
  have hM : metric ν x = sparseMetric a b c X Y P := rfl
  let N := sparseMetric (c/d) (-b/d) (a/d) X⁻¹ Y⁻¹ P⁻¹
  have hprod : metric ν x * N = 1 := by
    rw [hM]
    ext l k
    fin_cases l <;> fin_cases k <;>
      simp [N,sparseMetric,Matrix.mul_apply,Fin.sum_univ_five,hX,hY,hP] <;>
      field_simp [hdn] <;> change a*c-b^2=d at hdel <;> nlinarith only [hdel]
  have hdet : (metric ν x).det ≠ 0 := by
    rw [hM,sparseMetric_det,show a*c-b^2=d from hdel]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hX hY) hP) hdn
  have hN : N=(metric ν x)⁻¹ := by
    have h := congrArg ((metric ν x)⁻¹ * ·) hprod
    rwa [← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),one_mul,mul_one] at h
  rw [← hN]
  fin_cases i <;> fin_cases j <;>
    simp [N,invTable,sparse,sparseMetric,exprA,exprB,exprC,exprX,exprY,exprP,exprF_value,
      exprG_value,exprDelta_value,difference,value,pow_two,a,b,c,X,Y,P,d,timeTime,timeRing,
      ringRing,latLat,radialRadial,azAz] <;> ring

@[simp] theorem exprF_defined (ν : ℝ) (i : I) (x : E) :
    (exprF ν (coord i)).defined x := by simp [exprF]

@[simp] theorem exprG_defined (ν : ℝ) (i : I) (x : E) :
    (exprG ν (coord i)).defined x := by simp [exprG]

theorem table_defined {ν : ℝ} {x : E} (hx : x ∈ belt ν) (i j : I) :
    (table ν i j).defined x := by
  rcases hx with ⟨hF1,hF2,hG1,hG2,hD⟩
  fin_cases i <;> fin_cases j <;>
    simp [table,sparse,exprA,exprB,exprC,exprX,exprY,exprP,difference,
      exprF_value,exprG_value,value,hF1,hF2,hG1,hG2,hD]

theorem invTable_defined {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {x : E} (hx : x ∈ belt ν) (i j : I) : (invTable ν i j).defined x := by
  rcases hx with ⟨hF1,hF2,hG1,hG2,hD⟩
  obtain ⟨hR,hK⟩ := nonzero_scales hν hν1
  fin_cases i <;> fin_cases j <;>
    simp [invTable,sparse,exprA,exprB,exprC,exprX,exprY,exprP,exprDelta,difference,
      exprF_value,exprG_value,value,hF1,hF2,hG1,hG2,hD,hR,hK]

def sum5 (f : I → RationalExpr) := f 0+f 1+f 2+f 3+f 4

theorem sum5_value (f : I → RationalExpr) (x : E) :
    (sum5 f).value x = ∑ i,(f i).value x := by
  simp [sum5,Fin.sum_univ_five]

theorem sum5_defined (f : I → RationalExpr) {x : E} (h : ∀ i, (f i).defined x) :
    (sum5 f).defined x := ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩

/-- Actual Levi-Civita coefficients as expressions, not supplied
independent connection or curvature data. -/
def gamma (ν : ℝ) (a i j : I) : RationalExpr :=
  const (1/2)*sum5 (fun k =>
    invTable ν a k * (deriv i (table ν j k) + deriv j (table ν i k) - deriv k (table ν i j)))

theorem gamma_defined {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {x : E} (hx : x ∈ belt ν) (a i j : I) : (gamma ν a i j).defined x := by
  unfold gamma
  refine ⟨trivial,sum5_defined _ ?_⟩
  intro k
  exact ⟨invTable_defined hν hν1 hx a k,⟨⟨deriv_defined _ _ (table_defined hx j k),
    deriv_defined _ _ (table_defined hx i k)⟩,deriv_defined _ _ (table_defined hx i j)⟩⟩

theorem gamma_value {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {x : E} (hx : x ∈ belt ν) (a i j : I) :
    (gamma ν a i j).value x = Coordinate.christoffel D (metric ν) x a i j := by
  have he (u v : I) : (table ν u v).value=fun y => metric ν y u v :=
    funext fun y => table_value ν y u v
  unfold gamma Coordinate.christoffel
  simp only [value_mul,sum5_value,value_add,value_sub,value,
    invTable_value hν hν1 hx]
  simp only [eval_deriv _ _ (table_defined hx _ _),he]

/-- Coordinate Ricci with the native contraction sign convention. -/
def ricciExpr (ν : ℝ) (i j : I) : RationalExpr :=
  sum5 (fun a =>
    deriv a (gamma ν a j i) - deriv j (gamma ν a a i) +
      sum5 (fun k => gamma ν a a k*gamma ν k j i-gamma ν a j k*gamma ν k a i))

theorem ricciExpr_value {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {x : E} (hx : x ∈ belt ν) (i j : I) :
    (ricciExpr ν i j).value x =
      Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (metric ν))) x i j := by
  have hd (k a p q : I) :
      value (deriv k (gamma ν a p q)) x =
        D k (fun y => Coordinate.christoffel D (metric ν) y a p q) x := by
    rw [eval_deriv _ _ (gamma_defined hν hν1 hx a p q)]
    apply Coordinate.partialAlong_congr_nhds e _ k
    filter_upwards [(belt_open ν).mem_nhds hx] with y hy
    exact gamma_value hν hν1 hy a p q
  unfold ricciExpr Coordinate.ricci Coordinate.riemann
  simp only [sum5_value,value_add,value_sub,value_mul,hd,gamma_value hν hν1 hx]

end TruthMines.Results.BlackRingRigidity.RingModel
