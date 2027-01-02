/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingEFScalars
public import TruthMines.Results.BlackRingRigidity.RingChartMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pointwise pullback identity uses the exact frozen Cartesian
coefficients and the differentiated local angular/time chart. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel

private def sourcePsiPoly (ν ξ η : ℝ) : ℝ :=
  ν ^ 4 * η ^ 2 - ν ^ 4 * η + 2 * ν ^ 3 * ξ ^ 2 * η + 2 * ν ^ 3 * ξ ^ 2 -
    8 * ν ^ 3 * ξ * η + 3 * ν ^ 3 * η ^ 2 + 2 * ν ^ 3 * η - ν ^ 3 -
    2 * ν ^ 2 * ξ ^ 2 * η + 6 * ν ^ 2 * ξ ^ 2 - 4 * ν ^ 2 * ξ * η -
    4 * ν ^ 2 * ξ + 3 * ν ^ 2 * η ^ 2 + ν ^ 2 - 4 * ν * ξ * η +
    4 * ν * ξ + ν * η ^ 2 - ν - η + 1

private theorem sourcePsiPoly_eq (ν ξ η : ℝ) :
    sourcePsiPoly ν ξ η=psiPositivePoly ν ξ η := by
  unfold sourcePsiPoly psiPositivePoly
  ring

def refTimeOm (ν : ℝ) (x : E) :=
    Real.sqrt (2*(1+ν))*(4*ν*(1+ν)*(1/sigma0 x)^2)/
      ((1-ν)*(ringEta x-1)*rawF ν (ringXi x))

def refTimeEta (ν : ℝ) (x : E) :=
    Real.sqrt (2/(1-ν))*(2*ν^3*(ringEta x+1)*(1/sigma0 x))/
      ((ν-1)*rawF ν (ringXi x))

def refOmEta (ν : ℝ) (x : E) :=
    (1/Real.sqrt (1-ν^2)) *
      (2*ν^3*(ringEta x+1)*
        psiCrossPoly ν (ringXi x) (ringEta x)*(1/sigma0 x))/
      ((1-ν)^2*(ringEta x-1)*rawF ν (ringXi x))

theorem reference_folded (ν : ℝ) (x : E) (i j : I) :
    reference ν x i j =
      -rawF ν (ringEta x)/rawF ν (ringXi x)*e 0 i*e 0 j +
      polarBx ν (ringXi x)*plane12 x i j +
      polarBy ν (ringXi x) (ringEta x)*plane34 x i j +
      polarQx ν (ringXi x)*scaledDXi x i*scaledDXi x j +
      polarQy ν (ringXi x) (ringEta x)*scaledDEta x i*scaledDEta x j +
      refTimeOm ν x*(e 0 i*ringOm2 x j+ringOm2 x i*e 0 j) +
      refTimeEta ν x*(e 0 i*scaledDEta x j+scaledDEta x i*e 0 j) +
      refOmEta ν x*(ringOm2 x i*scaledDEta x j+scaledDEta x i*ringOm2 x j) := by
  have h : sourcePsiPoly ν (ringXi x) (ringEta x)=psiPositivePoly ν (ringXi x) (ringEta x) :=
    sourcePsiPoly_eq ν _ _
  rw [polarBy,← h]
  unfold reference refTimeOm refTimeEta refOmEta polarBx polarQx polarQy
    plane12 plane34 scaledDXi scaledDEta ringDu1 ringDu2 ringOm1 ringOm2 ringU
    rawF sourcePsiPoly radialQuotient psiCrossPoly
  simp only [ringXi,ringEta]
  ring

theorem u1_ring_chart {x : E} (hσ : 0<sigma0 x) :
    u1 x=(1-(ringXi x)^2)/(ringXi x-ringEta x)^2 := by
  rw [ringXi_square_deficit hσ,ringXi_eta_diff]
  field_simp [hσ.ne']
  ring

theorem u2_ring_chart {x : E} (hσ : 0<sigma0 x) :
    u2 x=((ringEta x)^2-1)/(ringXi x-ringEta x)^2 := by
  rw [ringEta_square_excess hσ,ringXi_eta_diff]
  field_simp [hσ.ne']
  ring

private theorem sparse_pullback (a b c X Y P : ℝ) (J : Matrix I I ℝ) (i j : I) :
    (J.transpose*sparseMetric a b c X Y P*J) i j =
      a*J 0 i*J 0 j+b*(J 0 i*J 4 j+J 4 i*J 0 j)+c*J 4 i*J 4 j+
      X*J 1 i*J 1 j+Y*J 2 i*J 2 j+P*J 3 i*J 3 j := by
  simp [sparseMetric,Matrix.mul_apply,Fin.sum_univ_five]
  ring

private theorem shear_pullback (a b c Y At Aψ d vi vj qi qj wi wj : ℝ) :
    a*(vi+At*d*qi)*(vj+At*d*qj) +
      b*((vi+At*d*qi)*(wj+Aψ*d*qj)+(wi+Aψ*d*qi)*(vj+At*d*qj))+
      c*(wi+Aψ*d*qi)*(wj+Aψ*d*qj)+Y*(d*qi)*(d*qj) =
      a*vi*vj+b*(vi*wj+wi*vj)+c*wi*wj+
      (a*At+b*Aψ)*d*(vi*qj+qi*vj)+
      (b*At+c*Aψ)*d*(wi*qj+qi*wj)+
      (Y+a*At^2+2*b*At*Aψ+c*Aψ^2)*d^2*qi*qj := by ring

theorem chart_pullback_expanded {ν : ℝ} (hν : 0<ν) {x : E} (hx : x∈slit ν) (i j : I) :
    ( (chartJac ν x).transpose * metric ν (chart ν x) * chartJac ν x) i j =
    let ξ := ringXi x
    let η := ringEta x
    let d := 2/sigma0 x
    let o := fun k => ringOm2 x k/u2 x
    timeTime ν ξ η*e 0 i*e 0 j +
      timeRing ν ξ η*(e 0 i*o j+o i*e 0 j)+ringRing ν ξ η*o i*o j+
      timeEtaEF ν ξ η*d*(e 0 i*scaledDEta x j+scaledDEta x i*e 0 j)+
      psiEtaEF ν ξ η*d*(o i*scaledDEta x j+scaledDEta x i*o j)+
      etaEtaEF ν ξ η*d^2*scaledDEta x i*scaledDEta x j+
      latLat ν ξ η*d^2*scaledDXi x i*scaledDXi x j+
      azAz ν ξ η*(ringOm1 x i/u1 x)*(ringOm1 x j/u1 x) := by
  change ((chartJac ν x).transpose*canonical ν (ringXi x) (ringEta x)*chartJac ν x) i j=_
  unfold canonical
  rw [sparse_pullback]
  obtain ⟨hi0,hi1,hi2,hi3,hi4⟩ := chartJac_entry hν hx i
  obtain ⟨hj0,hj1,hj2,hj3,hj4⟩ := chartJac_entry hν hx j
  rw [hi0,hi1,hi2,hi3,hi4,hj0,hj1,hj2,hj3,hj4]
  simp only [timeEtaEF,psiEtaEF,etaEtaEF]
  ring

theorem coef_timeTime {ν ξ η : ℝ} (hf : rawF ν ξ≠0) :
    timeTime ν ξ η= -rawF ν η/rawF ν ξ := by
  unfold timeTime
  rw [F_raw,F_raw]
  field_simp [hf,show 1+ν^2≠0 by positivity]

theorem coef_timeOm {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    timeRing ν (ringXi x) (ringEta x)/u2 x=refTimeOm ν x := by
  have hσ : 0<sigma0 x := hx.1
  have hη := strict_eta hx
  have hf : rawF ν (ringXi x)≠0 := by
    intro h
    have h' := (F_latitude_pos hν hν1 (strict_latitude hx).1).ne'
    exact h' (by rw [F_raw,h,zero_div])
  unfold timeRing cross refTimeOm
  rw [F_raw,u2_ring_chart hσ,ringXi_eta_diff]
  have hfactor : (ringEta x)^2-1=(ringEta x-1)*(ringEta x+1) := by ring
  rw [hfactor]
  field_simp [(sub_pos.mpr hν1).ne',hf,hσ.ne',show ringEta x-1≠0 by linarith,
    show ringEta x+1≠0 by linarith,show 1+ν^2≠0 by positivity]
  ring

theorem coef_timeEta {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    timeEtaEF ν (ringXi x) (ringEta x)*(2/sigma0 x)=refTimeEta ν x := by
  have hF := (F_latitude_pos hν hν1 (strict_latitude hx).1).ne'
  have hσ : 0<sigma0 x := hx.1
  have hf : rawF ν (ringXi x)≠0 := by
    intro h
    exact hF (by rw [F_raw,h,zero_div])
  rw [timeEtaEF_factor hν hν1 hF hx.2.2.2.1]
  unfold refTimeEta
  field_simp [hf,hσ.ne',(sub_neg.mpr hν1).ne]

theorem coef_omEta {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    psiEtaEF ν (ringXi x) (ringEta x)*(2/sigma0 x)/u2 x=refOmEta ν x := by
  have hσ : 0<sigma0 x := hx.1
  have hη := strict_eta hx
  have hξ := strict_latitude hx
  have hF := (F_latitude_pos hν hν1 hξ.1).ne'
  have hf : rawF ν (ringXi x)≠0 := by
    intro h
    exact hF (by rw [F_raw,h,zero_div])
  have hd : ringXi x-ringEta x≠0 := (by linarith [hξ.1] : 0<ringXi x-ringEta x).ne'
  have hB : 0<1-ν^2 := by nlinarith [mul_pos (sub_pos.mpr hν1) (by linarith : 0<1+ν)]
  rw [psiEtaEF_factor hν hν1 hF hx.2.2.2.2 hx.2.2.2.1 hd,u2_ring_chart hσ]
  have hfactor : (ringEta x)^2-1=(ringEta x-1)*(ringEta x+1) := by ring
  rw [hfactor]
  unfold refOmEta
  field_simp [hf,hσ.ne',hd,(sub_pos.mpr hν1).ne',(Real.sqrt_pos_of_pos hB).ne',
    show ringEta x-1≠0 by linarith,show ringEta x+1≠0 by linarith]

/-- The frozen pole-free reference is the actual pullback of the
canonical balanced black-ring metric, not just at sample points. -/
theorem chart_pullback {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈slit ν) :
    (chartJac ν x).transpose * metric ν (chart ν x) * chartJac ν x = reference ν x := by
  have hσ : 0<sigma0 x := hx.1
  obtain ⟨hξ₁,hξ₂⟩ := strict_latitude hx
  have hη := strict_eta hx
  let ξ := ringXi x
  let η := ringEta x
  let d := 2/sigma0 x
  have hd : d≠0 := (div_pos (by norm_num) hσ).ne'
  have hdξ : ξ-η=d := ringXi_eta_diff x
  have hdn : ξ-η≠0 := by rwa [hdξ]
  have hF := (F_latitude_pos hν hν1 hξ₁).ne'
  have hf : rawF ν ξ≠0 := by
    intro h
    exact hF (by rw [F_raw,h,zero_div])
  have hη₁ := hx.2.2.2.2
  have hη₂ := hx.2.2.2.1
  have hu1 := (u1_pos_of_slit hx).ne'
  have hu2 := (u2_pos_of_slit hx).ne'
  have h1 : u1 x=(1-ξ^2)/d^2 := by rw [u1_ring_chart hσ,hdξ]
  have h2 : u2 x=(η^2-1)/d^2 := by rw [u2_ring_chart hσ,hdξ]
  have hlat : latLat ν ξ η*d^2=polarBx ν ξ/(1-ξ^2)+polarQx ν ξ := by
    rw [latLat_polar hν hν1 hξ₁ hξ₂ hdn,hdξ,div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
  have haz : azAz ν ξ η=polarBx ν ξ*u1 x := by rw [azAz_polar hν hν1,hdξ,mul_div_assoc,← h1]
  have hψ : ringRing ν ξ η=polarBy ν ξ η*u2 x := by
    rw [ringRing_polar hν hν1 hF hη₁ hdn hη,hdξ,mul_div_assoc,← h2]
  have hy : etaEtaEF ν ξ η*d^2=polarBy ν ξ η/(η^2-1)+polarQy ν ξ η := by
    rw [etaEtaEF_polar hν hν1 hF hη₁ hη₂ hdn hη,hdξ,div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
  have ht := coef_timeTime (ν:=ν) (η:=η) hf
  have hto := coef_timeOm hν hν1 hx
  have hte := coef_timeEta hν hν1 hx
  have hoe := coef_omEta hν hν1 hx
  ext i j
  rw [chart_pullback_expanded hν hx,reference_folded,plane12_polar hσ (u1_pos_of_slit hx),
    plane34_polar hσ (u2_pos_of_slit hx)]
  -- Collect each scalar coefficient once before the final bilinear ring identity.
  simp only [mul_assoc]
  -- The expressions on both sides are sums of the same six coframe products.
  have hto' : timeRing ν ξ η=refTimeOm ν x*u2 x := (div_eq_iff hu2).mp hto
  have hoe' : psiEtaEF ν ξ η*d=refOmEta ν x*u2 x := (div_eq_iff hu2).mp hoe
  have hlat' : latLat ν ξ η= (polarBx ν ξ/(1-ξ^2)+polarQx ν ξ)/d^2 :=
    (eq_div_iff (pow_ne_zero 2 hd)).mpr hlat
  have hy' : etaEtaEF ν ξ η=(polarBy ν ξ η/(η^2-1)+polarQy ν ξ η)/d^2 :=
    (eq_div_iff (pow_ne_zero 2 hd)).mpr hy
  have hte' : timeEtaEF ν ξ η=refTimeEta ν x/d := (eq_div_iff hd).mpr hte
  have hoe'' : psiEtaEF ν ξ η=refOmEta ν x*u2 x/d := (eq_div_iff hd).mpr hoe'
  rw [ht,hto',hψ,hlat',haz,hy',hte',hoe'']
  have hξn : 1-ξ^2≠0 := by nlinarith [mul_pos (by linarith : 0<1+ξ) (sub_pos.mpr hξ₂)]
  have hηn : η^2-1≠0 := by nlinarith [mul_pos (by linarith : 0< -1-η) (by linarith : 0<1-η)]
  simp only [← show d=2/sigma0 x from rfl, ← show ξ=ringXi x from rfl,
    ← show η=ringEta x from rfl]
  rw [h1,h2]
  field_simp [hd,hξn,hηn,hf]
  <;> ring

end TruthMines.Results.BlackRingRigidity.RingModel
