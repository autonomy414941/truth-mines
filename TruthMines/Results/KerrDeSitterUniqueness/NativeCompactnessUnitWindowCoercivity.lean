/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessUnitWindowSlice
import Mathlib.Tactic

/-! # Fixed nonzero-spin coercivity on each actual radial slice

The strict polar absorption and the positive metric logarithm control
disjoint parts of the real energy. This yields a scalar differential
inequality controlling both logarithms as well as the genuine energy,
with constants depending only on the cosmological constant and spin.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Function
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessPolar
namespace TruthMines.Results.KerrDeSitterUniqueness

def compactnessWindowConstant (Λ J : ℝ) : ℝ :=
  2+2*(polarConstant J+2*compactnessPositiveConstant Λ)

theorem compactnessWindowConstant_pos (Λ J : ℝ) : 0<compactnessWindowConstant Λ J := by
  unfold compactnessWindowConstant polarConstant compactnessPositiveConstant
  positivity

private theorem weightedSlice_nonneg {f : OrbitPlane→ℝ} (hf : Continuous f) (x : ℝ)
    (h : ∀ y∈Icc (0:ℝ) Real.pi,0≤f (x,y)) :
    0≤compactnessWeightedSlice f x := by
  have H := compactnessWeightedSlice_mono (f:=fun _=>0) continuous_const hf x h
  rw [compactnessWeightedSlice_const,mul_zero] at H
  exact H

variable (S : Space) (T : GlobalTwist S)

/-- Native pointwise-in-radius absorption with constants independent
of the conformal modulus. -/
theorem compactnessWindow_slice_coercive (hJ : T.J≠0) (x : ℝ)
    (hx : x∈Icc (0:ℝ) Real.pi) :
    S.μ⁻¹^2*compactnessWeightedSlice (orbD 0 (orbD 0 (compactnessWindowProfile S))) x≤
      compactnessWindowConstant S.Λ T.J-(1/32)*compactnessWindowEnergy S T x ∧
    |compactnessWeightedSlice (compactnessWindowProfile S) x|≤compactnessWindowEnergy S T x := by
  let v := regularLogV S
  let w := S.a
  let ep := compactnessEnergy S T
  let pot (p : OrbitPlane) := S.Λ*Real.exp (2*w p)
  let pol (p : OrbitPlane) := (orbD 1 v p)^2+(compactnessTwistY S T p)^2
  let pn (p : OrbitPlane) := max (w p) 0
  let nn (p : OrbitPlane) := max (-v p) 0
  let ab (p : OrbitPlane) := |w p|+|v p|
  let e := compactnessWeightedSlice ep x
  let P := compactnessWeightedSlice pol x
  let Q := compactnessWeightedSlice pot x
  let p := compactnessWeightedSlice pn x
  let n := compactnessWeightedSlice nn x
  let A := compactnessWeightedSlice ab x
  let E := compactnessWindowEnergy S T x
  let K := polarConstant T.J+2*compactnessPositiveConstant S.Λ
  have vc := (regularLogV_smooth S).continuous
  have wc := S.a_smooth.continuous
  have ec := (compactnessEnergy_smooth S T).continuous
  have pc : Continuous pot := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul wc))
  have bc : Continuous pol := ((orbD_smooth (regularLogV_smooth S) 1).continuous.pow 2).add
    ((compactnessTwistY_smooth S T).continuous.pow 2)
  have pnc : Continuous pn := wc.max continuous_const
  have nnc : Continuous nn := vc.neg.max continuous_const
  have abc : Continuous ab := wc.abs.add vc.abs
  have hK : 0≤K := by dsimp [K]; unfold polarConstant compactnessPositiveConstant; positivity
  have hΛ := S.Λ_pos
  have hQ : 0≤Q := weightedSlice_nonneg pc x (fun _ _=>by dsimp [pot]; positivity)
  have he : 0≤e := weightedSlice_nonneg ec x (fun y _=>compactnessEnergy_nonneg S T (x,y))
  have hN : n≤(15/16)*P+polarConstant T.J :=
    compactness_slice_negative_bound S T hJ x
  have hP : p≤(1/2)*Q+2*compactnessPositiveConstant S.Λ := by
    have H := compactnessWeightedSlice_mono pnc
      ((continuous_const.mul pc).add continuous_const) x
      (fun y _=>by
        have h := positive_le_exp S.Λ_pos (w (x,y))
        change max (w (x,y)) 0≤(1/2)*pot (x,y)+compactnessPositiveConstant S.Λ
        dsimp [pot]
        linarith)
    change compactnessWeightedSlice pn x≤compactnessWeightedSlice
      (fun z:OrbitPlane=>(1/2:ℝ)*pot z+compactnessPositiveConstant S.Λ) x at H
    have H1 := compactnessWeightedSlice_add (f:=fun z:OrbitPlane=>(1/2:ℝ)*pot z)
      (g:=fun _=>compactnessPositiveConstant S.Λ) (continuous_const.mul pc) continuous_const x
    rw [H1,compactnessWeightedSlice_scale,compactnessWeightedSlice_const] at H
    exact H
  have hPQ : P+Q≤e := by
    have H := compactnessWeightedSlice_mono (bc.add pc) ec x (fun y _=>by
      change pol (x,y)+pot (x,y)≤compactnessEnergy S T (x,y)
      rw [compactnessEnergy_eq]
      dsimp [pol,pot,ep,v,w]
      have h : 0≤S.μ⁻¹^2*(orbD 0 (regularLogV S) (x,y))^2+
          (compactnessTwistX S T (x,y))^2 := by positivity
      linarith)
    change compactnessWeightedSlice (fun z:OrbitPlane=>pol z+pot z) x≤compactnessWeightedSlice ep x at H
    rw [compactnessWeightedSlice_add bc pc x] at H
    exact H
  have hPN : p+n≤(15/16)*e+K := by
    dsimp [K]
    linarith only [hN,hP,hPQ,hQ]
  have hA : p+n≤A := by
    have H := compactnessWeightedSlice_mono (pnc.add nnc) abc x (fun y _=>by
      change max (w (x,y)) 0+max (-v (x,y)) 0≤|w (x,y)|+|v (x,y)|
      exact add_le_add (max_le (le_abs_self _) (abs_nonneg _)) (max_le (neg_le_abs _) (abs_nonneg _)))
    change compactnessWeightedSlice (fun z:OrbitPlane=>pn z+nn z) x≤compactnessWeightedSlice ab x at H
    rw [compactnessWeightedSlice_add pnc nnc x] at H
    exact H
  have hE : E=e+A := by
    unfold E compactnessWindowEnergy
    exact compactnessWeightedSlice_add ec abc x
  have hsum : compactnessWeightedSlice (fun z=>w z-v z) x+A=2*(p+n) := by
    have eq : (fun z:OrbitPlane=>w z-v z+ab z)=fun z=>2*(pn z+nn z) := by
      funext z
      dsimp [ab,pn,nn]
      by_cases hw : 0≤w z <;> by_cases hv : 0≤v z
      · rw [abs_of_nonneg hw,abs_of_nonneg hv,max_eq_left hw,max_eq_right (neg_nonpos.mpr hv)]
        ring
      · rw [abs_of_nonneg hw,abs_of_nonpos (le_of_not_ge hv),max_eq_left hw,
          max_eq_left (neg_nonneg.mpr (le_of_not_ge hv))]
        ring
      · rw [abs_of_nonpos (le_of_not_ge hw),abs_of_nonneg hv,max_eq_right (le_of_not_ge hw),
          max_eq_right (neg_nonpos.mpr hv)]
        ring
      · rw [abs_of_nonpos (le_of_not_ge hw),abs_of_nonpos (le_of_not_ge hv),
          max_eq_right (le_of_not_ge hw),max_eq_left (neg_nonneg.mpr (le_of_not_ge hv))]
        ring
    have H := congrArg (fun f=>compactnessWeightedSlice f x) eq
    have H1 := compactnessWeightedSlice_add (f:=fun z:OrbitPlane=>w z-v z)
      (g:=ab) (wc.sub vc) abc x
    have H2 := compactnessWeightedSlice_scale 2 (fun z:OrbitPlane=>pn z+nn z) x
    rw [H1,H2,compactnessWeightedSlice_add pnc nnc x] at H
    exact H
  have hFlux := compactnessWindow_slice_flux S T x hx
  change S.μ⁻¹^2*compactnessWeightedSlice (orbD 0 (orbD 0 (compactnessWindowProfile S))) x=
    2-e+compactnessWeightedSlice (fun z=>w z-v z) x at hFlux
  constructor
  · change S.μ⁻¹^2*compactnessWeightedSlice (orbD 0 (orbD 0 (compactnessWindowProfile S))) x≤
      2+2*K-(1/32)*E
    linarith only [hPN,hA,hE,hsum,hFlux,he,hK]
  · have H := compactnessWeightedSlice_abs_le (compactnessWindowProfile_smooth S).continuous x
    refine H.trans ?_
    exact compactnessWeightedSlice_mono (compactnessWindowProfile_smooth S).continuous.abs
      (ec.add abc) x (fun y _=>by
        change |v (x,y)+w (x,y)|≤ep (x,y)+(|w (x,y)|+|v (x,y)|)
        linarith only [abs_add_le (v (x,y)) (w (x,y)),compactnessEnergy_nonneg S T (x,y)])

end TruthMines.Results.KerrDeSitterUniqueness
end
