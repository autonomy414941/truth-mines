/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPMetric
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# True differentials of the Cartesian reference covectors

The covectors in the frozen definition are verified as actual scalar
derivatives. Pullback by the smooth angular belt therefore transports the
specified metric and not an independently defined surrogate.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology Real
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def refProj (i : I) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma refFrame (u : E) : u=∑ i, refProj i u • e i := by
  ext j
  simp [refProj,e,Pi.single_apply]

lemma refD_directional {f : E→ℝ} {x : E} (v : E) :
    mpCov (fun i => D i f x) v = fderiv ℝ f x v := by
  conv_rhs => rw [refFrame v, map_sum]
  simp only [mpCov,D,Coordinate.partialAlong,map_smul,smul_eq_mul,refProj]
  apply Finset.sum_congr rfl
  intro i _
  change (fderiv ℝ f x) (e i)*v i=(fderiv ℝ f x) (e i)*v i
  rfl

lemma refD_chain {U V : Set E} (hu : IsOpen U) (hv : IsOpen V) {F : E→E}
    (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V) {f : E→ℝ}
    (hs : ContDiffOn ℝ ∞ f V) {x : E} (hx : x∈U) (i : I) :
    mpCov (fun k => D k f (F x)) (fun k=>Coordinate.jacobian e refProj F x k i)
      = D i (fun y=>f (F y)) x := by
  rw [D, Coordinate.partialAlong_comp e refProj refFrame hu hv hf hm hs hx]
  unfold mpCov
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

lemma refD_coord (i j : I) (x : E) :
    D i (fun y : E => y j) x=e i j := by
  unfold D Coordinate.partialAlong
  rw [(hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) j x).fderiv]
  rfl

lemma mpRho4_partial {x : E} (hx : 0 < rho4 x) (i : I) :
    D i rho4 x=mpN x i := by
  have hp (j : I) := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) j x
  have hs : 0 < ∑ j : Fin 4, x j.succ^2 := by
    simpa [Fin.sum_univ_four,rho4] using Real.sqrt_pos.mp hx
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun (j : Fin 4) (y : E) => y j.succ ^ 2)
    (fun j _ => (hp j.succ).pow 2)
  have he : rho4=(fun y : E => Real.sqrt (∑ j : Fin 4, y j.succ^2)) := by
    funext y
    simp [rho4,Fin.sum_univ_four]
  rw [D,Coordinate.partialAlong,he,(hd.sqrt hs.ne').fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,Fin.sum_univ_four]
  fin_cases i <;> norm_num [e,Pi.single_apply,mpN,mpRadialDir,rho4,Fin.sum_univ_four] <;> ring

lemma mpN_partial {x : E} (hx : 0<rho4 x) (i k : I) :
    D i (fun y=>mpN y k) x=mpDN x k i := by
  by_cases hk : k=0
  · subst k; simp [mpN_time,mpDN,D,Coordinate.partialAlong_const]
  · have hp := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) k x
    have hρ : DifferentiableAt ℝ rho4 x :=
      (mpRho4_smooth.contDiffAt (mpPositiveDomain_open.mem_nhds hx)).differentiableAt (by simp)
    have hinv := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x hρ.hasFDerivAt
    have h := hp.fun_mul hinv
    have h' := h.fderiv
    simp only [Function.comp_def] at h'
    simp only [mpN,mpRadialDir,hk,ite_false,mpDN,div_eq_mul_inv] 
    unfold D Coordinate.partialAlong
    rw [h']
    simp only [_root_.smul_apply,_root_.add_apply,smul_eq_mul]
    change x k*(-(rho4 x^2)⁻¹*D i rho4 x)+(rho4 x)⁻¹*e i k=_
    rw [mpRho4_partial hx]
    have he : e i k=(if i=k then (1:ℝ) else 0) := by
      by_cases he : i=k <;> simp [e,Pi.single_apply,he]
    rw [he]
    simp only [mpN,mpRadialDir,div_eq_mul_inv]
    field_simp [hx.ne']
    ring

lemma mpSignedRad_partial {x : E} (hx : 0<rho4 x) (i : I) :
    D i mpSignedRad x=mpN x i := by
  have hr : DifferentiableAt ℝ rho4 x :=
    (mpRho4_smooth.contDiffAt (mpPositiveDomain_open.mem_nhds hx)).differentiableAt (by simp)
  unfold mpSignedRad D
  rw [Coordinate.partialAlong_sub _ hr (differentiableAt_const _), Coordinate.partialAlong_const,sub_zero]
  exact mpRho4_partial hx i

lemma mpGamma_partial {x : E} (hx : 0<rho4 x) (a b : ℝ) (i : I) :
    D i (mpGamma a b) x=mpDGamma a b x i := by
  have hd (k : I) : DifferentiableAt ℝ (fun y=>mpN y k) x :=
    ((mpN_smooth k).contDiffAt (mpPositiveDomain_open.mem_nhds hx)).differentiableAt (by simp)
  have hs (k : I) : HasFDerivAt (fun y=>mpN y k^2)
      ((2*mpN x k) • fderiv ℝ (fun y=>mpN y k) x) x := by
    convert (hd k).hasFDerivAt.pow 2 using 1 <;> simp [pow_one]
  have h := ((((hs 3).add (hs 4)).const_smul a).add
    (((hs 1).add (hs 2)).const_smul b)).const_smul ((a+b)/4)
  have he : mpGamma a b=(fun y=>((a+b)/4)*(a*(mpN y 3^2+mpN y 4^2)+b*(mpN y 1^2+mpN y 2^2))) := by
    funext y
    unfold mpGamma mpU mpY1 mpY2
    ring
  have h' : HasFDerivAt (fun y : E=>(a+b)/4*(a*(mpN y 3^2+mpN y 4^2)+b*(mpN y 1^2+mpN y 2^2))) _ x := by
    exact h
  rw [D,Coordinate.partialAlong,he,h'.fderiv]
  simp only [_root_.smul_apply,_root_.add_apply,smul_eq_mul]
  change _ = mpDGamma a b x i
  simp only [mpDGamma]
  have h₁ := mpN_partial hx i 1
  have h₂ := mpN_partial hx i 2
  have h₃ := mpN_partial hx i 3
  have h₄ := mpN_partial hx i 4
  unfold D Coordinate.partialAlong at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  ring

lemma mpRadialDeriv_line {f : E→ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    mpRadialDeriv f x=deriv (fun t : ℝ => f (x+t • mpN x)) 0 := by
  have hline : HasDerivAt (fun t : ℝ=>x+t • mpN x) (mpN x) 0 := by
    have h := (hasDerivAt_const (0:ℝ) x).fun_add ((hasDerivAt_id (0:ℝ)).smul_const (mpN x))
    simpa only [zero_add,id_eq,one_smul] using h
  have h₀ : x+(0:ℝ) • mpN x=x := by simp
  have h := hf.hasFDerivAt
  rw [← h₀] at h
  have h' := h.comp_hasDerivAt 0 hline
  rw [h₀] at h'
  have hderiv := h'.deriv
  simp only [Function.comp_def] at hderiv
  rw [hderiv,← refD_directional]
  unfold mpRadialDeriv mpCov
  exact Finset.sum_congr rfl fun i _=>mul_comm _ _

lemma mpShell_radialDeriv {r₀ : ℝ} (h₀ : 0<r₀) (h₁ : r₀<1) {x : E}
    (hx : proj4 x∈mpShellDomain r₀) (f : E→ℝ) :
    (mpShell r₀ h₀ h₁).radialDeriv f x=mpRadialDeriv f x := by
  unfold HorizonShell4.radialDeriv mpRadialDeriv
  rw [mpShell_radialDir h₀ h₁ hx]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
