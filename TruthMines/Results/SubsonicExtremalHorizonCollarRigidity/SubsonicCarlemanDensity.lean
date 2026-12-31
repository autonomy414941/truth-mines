/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCarlemanPairing
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPrincipalEnergyBounds

/-!
# Quantitative logarithmic Carleman coercivity

The pointwise estimate separates the exact leading angular form,
the generator derivative in the scaled basis, the small variable
principal error, and the scalar half-divergence potential.  The
only nonlocal absorption is the actual period-Poincaré inequality.
The comparison is valid for compact tests supported in the tube:
the extended coefficients outside their support need no geometric
bounds.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma CylCoeff.pow_nat {P:ℝ} {f:E→ℝ} (hf:CylCoeff P f) (n:ℕ) :
    CylCoeff P (fun z=>f z^n) :=
  ⟨hf.smooth.pow n,fun v y=>by rw [hf.periodic]⟩

lemma CylTest.square {P:ℝ} {f:E→ℝ} (hf:CylTest P f) :
    CylTest P (fun z=>(f z)^2) := by
  simpa only [pow_two] using hf.mul_coeff hf.coeff

lemma CylTest.sub {P:ℝ} {f g:E→ℝ} (hf:CylTest P f) (hg:CylTest P g) :
    CylTest P (fun z=>f z-g z) := by
  convert hf.add (hg.const_mul (-1)) using 1
  funext z
  ring

lemma cylIntegral_sub {P:ℝ} {f g:E→ℝ} (hf:CylTest P f) (hg:CylTest P g) :
    cylIntegral P (fun z=>f z-g z)=cylIntegral P f-cylIntegral P g :=
  integral_sub hf.integrable hg.integrable

def cylQuadratic (J:MetricField) (u:E→ℝ) (z:E) : ℝ :=
  ∑ i:I,∑ j:I,J z i j*D j u z*D i u z

lemma CylTest.quadratic {P:ℝ} {J:MetricField} (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    {u:E→ℝ} (hu:CylTest P u) : CylTest P (cylQuadratic J u) :=
  CylTest.sum univ fun i _=>CylTest.sum univ fun j _=>
    ((hu.coordinateDerivative j).coeff_mul (hJ i j)).mul_coeff
      (hu.coordinateDerivative i).coeff

/-- Quantitative pointwise inequality for the exact shifted-square
integrand.  The potential and explicit drift defect may have either sign.
The defect cancels after summing the components of the true
helical tensor system; no componentwise helical control is assumed. -/
theorem subsonic_shifted_density_lower_defect {δ η C a a1 a3 x β u du V G K q qlie pot:ℝ}
    (_hδ:0<δ) (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8) (hC:0≤C)
    (ha:1≤a) (haL:(2+2*C+η⁻¹)/η≤a)
    (ha1:0≤a1) (ha1a:a1≤a) (ha3:|a3|≤a) (hp:|pot|≤C)
    (hdef:a-a1≤β*x) (hG:0≤G)
    (hJ:2*q-2*qlie≥2*(V^2+G-K^2)-η*(V^2+G))
    :
    min (δ/2) (1/2) * (a*du^2+a*V^2+a*G+a^3*u^2) ≤
      (4*a1*du^2+2*a*du^2+2*du*(a1*u)-a3*u^2+4*a^2*a1*u^2-
        2*a*qlie-2*a*pot*u^2+2*a*q-2*a^3*u^2-a^2*u^2)+
      4*β^2*a*x^2*u^2-a*V^2/2+
      2*a*(K^2-((1-δ/2)*G+η*(V^2+a^2*u^2))) := by
  have ha0:0<a:=lt_of_lt_of_le zero_lt_one ha
  have hinv:0<η⁻¹:=inv_pos.mpr hη
  have ha1abs:|a1|≤a:=by rwa [abs_of_nonneg ha1]
  have hcross: -η*a*du^2-a*η⁻¹*u^2≤2*du*(a1*u) := by
    have hmul: |a1| * |du| * |u|≤a* |du| * |u| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha1abs (abs_nonneg _)) (abs_nonneg _)
    have hsq:=sq_abs du
    have hsq' := sq_abs u
    have hcoef:η*η⁻¹=1:=mul_inv_cancel₀ hη.ne'
    have hl: -|du*(a1*u)|≤du*(a1*u) := neg_abs_le _
    rw [abs_mul,abs_mul] at hl
    have hz: 0≤a*((η* |du|-|u|)^2)*η⁻¹:=by positivity
    rw [show (η* |du|-|u|)^2=η^2*du^2-2*η* |du| * |u|+u^2 by
      rw [←hsq,←hsq'];ring] at hz
    have hh: a*(η^2*du^2-2*η* |du| * |u|+u^2)*η⁻¹ =
      a*η*du^2-2*a* |du| * |u|+a*η⁻¹*u^2 := by
      calc
        _=(η*η⁻¹)*(a*η*du^2-2*a* |du| * |u|)+a*η⁻¹*u^2:=by ring
        _=_:=by rw [hcoef,one_mul]
    rw [hh] at hz
    nlinarith only [hz,hmul,hl]
  have hpot' : -2*a*C*u^2≤ -2*a*pot*u^2 := by
    have hp' := (abs_le.mp hp).2
    nlinarith only [mul_le_mul_of_nonneg_left hp' (show 0≤2*a*u^2 by positivity)]
  have h3' : -a*u^2≤ -a3*u^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp ha3).2 (sq_nonneg u)]
  have hL' : 2+2*C+η⁻¹≤η*a := by
    have hh:=(div_le_iff₀ hη).mp haL
    simpa only [mul_comm a η] using hh
  have hscalar: (1+2*C+η⁻¹)*a*u^2+a^2*u^2≤η*a^3*u^2 := by
    have haux:(1+2*C+η⁻¹)+a≤η*a^2 := by
      -- a is large enough to absorb both a and the fixed scalar
      -- potential in the cubic mass term.
      have h1:0≤(a-1)*(1+2*C+η⁻¹):=
        mul_nonneg (sub_nonneg.mpr ha) (by positivity)
      have h2:=mul_le_mul_of_nonneg_right hL' ha0.le
      nlinarith only [h1,h2]
    nlinarith only [mul_le_mul_of_nonneg_right haux (show 0≤a*u^2 by positivity)]
  have hdef':4*a^2*(a-a1)*u^2≤a^3*u^2+4*β^2*a*x^2*u^2 :=
    subsonicWave_deficit_bound a a1 β x (u^2) ha0.le (sq_nonneg _) hdef
  have hJ':a*(2*q-2*qlie)≥a*(2*(V^2+G-K^2)-η*(V^2+G)) :=
    mul_le_mul_of_nonneg_left hJ ha0.le
  let c:=min (δ/2) (1/2)
  have hcd:c≤δ/2:=min_le_left _ _
  have hc1:c≤1/2:=min_le_right _ _
  have hD:c*(a*du^2)≤(2-η)*(a*du^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hV:c*(a*V^2)≤(3/2-3*η)*(a*V^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hA:c*(a*G)≤(δ-η)*(a*G) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hU:c*(a^3*u^2)≤(1-3*η)*(a^3*u^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hRad:0≤4*a1*du^2:=by positivity
  change c*(a*du^2+a*V^2+a*G+a^3*u^2) ≤ _
  nlinarith only [hD,hV,hA,hU,hRad,hcross,hpot',h3',hscalar,hdef',hJ']

/-- Quantitative pointwise inequality for the exact shifted-square
integrand.  The potential may have either sign; no positivity of
the tangential principal tensor is used. -/
theorem subsonic_shifted_density_lower {δ η C a a1 a3 x β u du V G K q qlie pot:ℝ}
    (hδ:0<δ) (hη:0<η) (hηδ:η≤δ/8) (hη8:η≤1/8) (hC:0≤C)
    (ha:1≤a) (haL:(2+2*C+η⁻¹)/η≤a)
    (ha1:0≤a1) (ha1a:a1≤a) (ha3:|a3|≤a) (hp:|pot|≤C)
    (hdef:a-a1≤β*x) (hG:0≤G)
    (hJ:2*q-2*qlie≥2*(V^2+G-K^2)-η*(V^2+G))
    (hK:K^2≤(1-δ/2)*G+η*(V^2+a^2*u^2)) :
    min (δ/2) (1/2) * (a*du^2+a*V^2+a*G+a^3*u^2) ≤
      (4*a1*du^2+2*a*du^2+2*du*(a1*u)-a3*u^2+4*a^2*a1*u^2-
        2*a*qlie-2*a*pot*u^2+2*a*q-2*a^3*u^2-a^2*u^2)+
      4*β^2*a*x^2*u^2-a*V^2/2 := by
  have h:=subsonic_shifted_density_lower_defect (u:=u) (du:=du) hδ hη hηδ hη8 hC ha haL
    ha1 ha1a ha3 hp hdef hG hJ
  have hd:2*a*(K^2-((1-δ/2)*G+η*(V^2+a^2*u^2)))≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hK)
  linarith only [h,hd]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
