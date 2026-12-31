/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicOverlapCoefficientBounds
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicAngularEnergyComparison
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogSourceEnergy

/-!
# Curvature-only part of the genuine differentiated overlap

The undifferentiated curvature variation transforms homogeneously
on an overlap. Its energy is therefore comparable without any
connection or inverse-basis variation on the right. This is the
necessary separate mass estimate for angular partition derivatives.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

abbrev CurvatureIndex:=I×(Fin 3→I)

lemma finite_linear_square_bound {ι κ:Type*} [Fintype ι] [Fintype κ]
    (a:ι→κ→ℝ) (u:κ→ℝ) {C:ℝ} (_hC:0≤C) (ha:∀ i j,|a i j|≤C):
    (∑ i:ι,(∑ j:κ,a i j*u j)^2)≤
      (Fintype.card ι:ℝ)*(Fintype.card κ:ℝ)*C^2*(∑ j:κ,(u j)^2):=by
  let W:=∑ j:κ,|u j|
  have hW:0≤W:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hcs:W^2≤(Fintype.card κ:ℝ)*∑ j:κ,(u j)^2:=finite_abs_sum_sq_bound u
  have hb(i:ι):|∑ j:κ,a i j*u j|≤C*W:=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _=>by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ha i j) (abs_nonneg _)
  calc
    _≤∑ i:ι,(C*W)^2:=Finset.sum_le_sum fun i _=>by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
    _=(Fintype.card ι:ℝ)*C^2*W^2:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
    _≤(Fintype.card ι:ℝ)*C^2*((Fintype.card κ:ℝ)*∑ j:κ,(u j)^2):=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _=_:=by ring

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c d:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g) (Q:PreparedRadialFrame d g)

def affineCurvatureEnergy (Γ:E4→ℝ) (z:E):ℝ:=
  ∑ q:CurvatureIndex,(P.variation Γ z (.curv q.1 q.2))^2

def logCurvatureEnergy (Γ:E4→ℝ) (sgn:ℝ) (z:E):ℝ:=
  ∑ q:CurvatureIndex,(P.logVariation Γ sgn (.curv q.1 q.2) z)^2

lemma logCurvatureEnergy_nonneg (Γ:E4→ℝ) (sgn:ℝ) (z:E):0≤P.logCurvatureEnergy Γ sgn z:=
  Finset.sum_nonneg fun _ _=>sq_nonneg _

lemma logCurvatureEnergy_continuousOn {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hP:P.Periodic Ω)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1):
    ContinuousOn (P.logCurvatureEnergy Γ sgn) (P.logDomain Γ):=
  continuousOn_finsetSum _ fun q _=>(P.logVariation_smooth hg hΩ hP hs (.curv q.1 q.2)).continuousOn.pow 2

theorem curvature_overlap_energy_bound {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (s:ℝ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hR:0<R) (hRP:R≤P.R) (hRQ:R≤Q.R)
    (hWP:radialCylinder U R⊆P.W)
    (hWQ:MapsTo (c.helicalChartMap d Ω s) (radialCylinder U R) Q.W)
    (hov:radialCylinder U R⊆c.helicalOverlap d Ω s)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R):
    ∃ C≥0,∀ z∈K,z 1≠0→P.affineCurvatureEnergy Γ z≤
      C*Q.affineCurvatureEnergy Γ (c.helicalChartMap d Ω s z):=by
  let W:=radialCylinder U R
  let V:=W∩{z:E|z 1≠0}
  let F:=c.helicalChartMap d Ω s
  let J:=c.helicalJacobian d Ω s
  have hW:=radialCylinder_open hU R
  have hV:IsOpen V:=hW.inter (isOpen_ne.preimage
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous)
  have hstrip(y:E)(hy:y∈W):c.helicalStripPoint y:=
    c.radialCylinder_is_helicalStrip hR (hWP.trans P.W_sub) hy
  have hstripQ(y:E)(hy:y∈Q.W):d.helicalStripPoint y:=
    d.radialCylinder_is_helicalStrip Q.pos_R Q.W_sub hy
  have hmap:MapsTo F V Q.V:=by
    intro y hy
    refine ⟨hWQ hy.1,?_⟩
    change F y 1≠0
    rw [show F y=c.helicalBlockMap d Ω s y from
      c.helicalChartMap_eq_block d hg.toGaussianNullVacuumData4 s (hstrip y hy.1)]
    exact hy.2
  have hUP:V⊆P.V:=fun y hy=>⟨hWP hy.1,hy.2⟩
  have hframe:∀ y∈V,J y*P.boost Γ y=Q.boost Γ (F y)*J y:=fun y hy=>
    P.preparedBoost_helical Q hg s hU hR hRP hRQ hWP hWQ hov hstrip
      (fun y hy=>hstripQ _ (hWQ hy)) hy.1
  obtain ⟨C,hC,hCb⟩:=c.baseOverlapCoeff_compact_bounds d hg s hR hU (hWP.trans P.W_sub) hov hK hKW
  let n:ℝ:=Fintype.card CurvatureIndex
  refine ⟨n*n*C^2,by positivity,?_⟩
  intro z hz hr
  have hv:z∈V:=⟨hKW hz,hr⟩
  let coef:=fun (a b:CurvatureIndex)=>
    baseOverlapCoeff (J z) (.inr (.inr a)) (.inr (.inr b))
  let v:=fun a:CurvatureIndex=>Q.variation Γ (F z) (.curv a.1 a.2)
  have hrel(a:CurvatureIndex):P.variation Γ z (.curv a.1 a.2)=∑ b:CurvatureIndex,coef a b*v b:=by
    have h:=P.baseOverlap_linear_relation Q hg hΩ s hV hUP hmap (fun _ hy=>hov hy.1) hframe hv
      (.inr (.inr a))
    change P.variation Γ z (.curv a.1 a.2)=_ at h
    rw [h]
    simp only [Fintype.sum_sum_type,baseOverlapCoeff,zero_mul,Finset.sum_const_zero,zero_add]
    rfl
  unfold affineCurvatureEnergy
  simp_rw [hrel]
  exact finite_linear_square_bound coef v (by linarith)
    (fun a b=>(hCb (.inr (.inr a)) (.inr (.inr b)) z hz).1)

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
