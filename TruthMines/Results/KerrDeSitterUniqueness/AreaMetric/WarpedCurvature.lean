module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedConnection
import Mathlib.Tactic

/-! # Warped-product Ricci in the interior of the regular orbit chart -/
@[expose] public noncomputable section
open Set Filter
open scoped Matrix Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedChart

theorem ricci_horizontal {Q : OrbitPlane→OrbitMatrix} {ρ : OrbitPlane→ℝ} {p : OrbitPlane}
    (h : ContDiffAt ℝ 2 ρ p) (nh : ρ p≠0) (i j : OrbitSlot) :
    ricci Q ρ p (.inl i) (.inl j) =
      horizontalRic Q p i j - orbitHess Q ρ i j p / ρ p := by
  simp only [ricci,Fintype.sum_sum_type,Fintype.sum_unique,rate,connection,horizontalRic,orbitHess,
    Fin.sum_univ_two,orbitD_ratio_rate h nh]
  field_simp [nh]; ring

theorem ricci_horizontal_angular (Q : OrbitPlane→OrbitMatrix) (ρ : OrbitPlane→ℝ) (p : OrbitPlane)
    (i : OrbitSlot) : ricci Q ρ p (.inl i) (.inr ())=0 := by
  simp [ricci,Fintype.sum_sum_type,Fin.sum_univ_two,rate,connection,orbitD]

theorem ricci_angular_horizontal (Q : OrbitPlane→OrbitMatrix) (ρ : OrbitPlane→ℝ) (p : OrbitPlane)
    (i : OrbitSlot) : ricci Q ρ p (.inr ()) (.inl i)=0 := by
  simp [ricci,Fintype.sum_sum_type,Fin.sum_univ_two,rate,connection,orbitD]

private def wt (μ : ℝ) (i : OrbitSlot) := if i=0 then μ⁻¹^2 else 1

private def invScale (a : OrbitPlane→ℝ) (p : OrbitPlane) := Real.exp (-(2*a p))

private theorem upper_conformal {μ : ℝ} (hm : μ≠0) (a ρ : OrbitPlane→ℝ) (p : OrbitPlane) (i : OrbitSlot) :
    radiusUpper (conformalBase μ a) ρ p i = (-wt μ i)*((ρ p*invScale a p)*orbitD i ρ p) := by
  unfold radiusUpper conformalBase invScale
  rw [sym2_inverse,Real.exp_neg]
  fin_cases i <;> simp [cof2,CircularNative.sym2,wt,Fin.sum_univ_two] <;>
    field_simp [hm,(Real.exp_pos (2*a p)).ne'] <;> ring

private theorem upper_derivative {μ : ℝ} (hm : μ≠0) {a ρ : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : DifferentiableAt ℝ a p) (h : ContDiffAt ℝ 2 ρ p) (i : OrbitSlot) :
    orbitD i (fun y=>radiusUpper (conformalBase μ a) ρ y i) p =
      -wt μ i*invScale a p*((orbitD i ρ p)^2-2*ρ p*orbitD i a p*orbitD i ρ p+ρ p*orbitD i (orbitD i ρ) p) := by
  simp_rw [upper_conformal hm]
  have dφ : HasDerivAt (fun t:ℝ=>Real.exp (-(2*t))) (-2*invScale a p) (a p) := by
    convert (((hasDerivAt_id (a p)).const_mul (2:ℝ)).neg.exp) using 1 <;> simp [invScale,mul_comm]
  have dc : DifferentiableAt ℝ (invScale a) p:=dφ.differentiableAt.comp p da
  have EC : orbitD i (invScale a) p=(-2*invScale a p)*orbitD i a p:=dir_chain (v:=planarBasis i) da dφ
  have dρ := h.differentiableAt (by norm_num)
  have d' : DifferentiableAt ℝ (orbitD i ρ) p :=
    (directional_contDiffAt (n:=1) (planarBasis i) h).differentiableAt (by norm_num)
  have H1:=directional_mul_real (planarBasis i) (a:=fun _=> -wt μ i) (b:=fun y=>ρ y*invScale a y*orbitD i ρ y) (differentiableAt_const (-wt μ i)) ((dρ.mul dc).mul d')
  have H2:=directional_mul_real (planarBasis i) (a:=fun y=>ρ y*invScale a y) (b:=orbitD i ρ) (dρ.mul dc) d'
  have H3:=directional_mul_real (planarBasis i) dρ dc
  change directional (planarBasis i) _ p=_
  rw [H1,H2,H3,directional_const]
  change (0:ℝ)*_ + (-wt μ i)*((orbitD i ρ p*invScale a p+ρ p*orbitD i (invScale a) p)*orbitD i ρ p+
    (ρ p*invScale a p)*orbitD i (orbitD i ρ) p)=_
  rw [EC]; ring

theorem ricci_angular {μ : ℝ} (hm : μ≠0) {a ρ : OrbitPlane→ℝ} {p : OrbitPlane}
    (da : DifferentiableAt ℝ a p) (h : ContDiffAt ℝ 2 ρ p) (nh : ρ p≠0) :
    ricci (conformalBase μ a) ρ p (.inr ()) (.inr ()) =
      -ρ p*conformalLaplacian μ ρ p/Real.exp (2*a p) := by
  simp only [ricci,Fintype.sum_sum_type,Fintype.sum_unique,rate,connection,Fin.sum_univ_two]
  simp only [upper_derivative hm da h]
  simp only [upper_conformal hm,horizontal_conformal_symbol hm da]
  change _= -ρ p*(μ⁻¹^2*orbitD 0 (orbitD 0 ρ) p+orbitD 1 (orbitD 1 ρ) p)/_
  simp [conformalSymbols,wt,invScale,Real.exp_neg]
  field_simp [hm,nh,(Real.exp_pos (2*a p)).ne']; ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedChart
