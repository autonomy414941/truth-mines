/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanPotential
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanLeadingMatch

/-!
# Actual logarithmic principal coefficient errors

The estimates are in the moving scaled basis. The error in a
coordinate tensor entry includes the appropriate genuine basis
scale in each slot.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartLogPrincipal_column_scale {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    cylRadialColumn (c.chartLogPrincipal g Γ sgn) z=
      cylScaleVector (cylRadialColumn (c.chartScaledPrincipal g Γ)∘c.chartAffineFromLog Γ sgn) z := by
  funext i
  unfold cylRadialColumn cylScaleVector
  rw [c.chartLogPrincipal_scaled hg hR hsub htrans hs hz]
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,logBasisScale,show (1:I)≠0 by decide]

lemma chartLogPrincipal_tangential_scale {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn) z=
      cylScaleMatrix (cylTangentialPrincipal (c.chartScaledPrincipal g Γ)∘c.chartAffineFromLog Γ sgn) z := by
  unfold cylTangentialPrincipal
  ext i j
  simp only [Matrix.sub_apply,cylScaleMatrix,cylOuter,Function.comp_apply,
    chartLogPrincipal_column_scale c hg hR hsub htrans hs hz]
  rw [c.chartLogPrincipal_scaled hg hR hsub htrans hs hz]
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,cylScaleVector,cylRadialColumn,Function.comp_apply]
  ring

theorem chartLogPrincipal_lie_scale {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    cylPrincipalLie (cylRadialColumn (c.chartLogPrincipal g Γ sgn))
      (cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)) z=
      cylScaleMatrix (c.regularScaledLie Γ (cylRadialColumn (c.chartScaledPrincipal g Γ))
        (cylTangentialPrincipal (c.chartScaledPrincipal g Γ))∘c.chartAffineFromLog Γ sgn) z := by
  let X:=cylRadialColumn (c.chartScaledPrincipal g Γ)
  let J:=cylTangentialPrincipal (c.chartScaledPrincipal g Γ)
  let F:=c.chartAffineFromLog Γ sgn
  let W:=c.chartLogDomain Γ U R
  have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hX(i:I):AllGeneratorFlat (radialCylinder U R) (fun y=>X y i):=
    c.chartScaledPrincipal_flat hg hΩ hU hsub hp i 1
  have hJ:=c.chartScaledTangential_flat hg hΩ hU hsub hp
  have hF:ContDiffOn ℝ ∞ F W:=(c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn).mono
    (fun _ hy=>hy.1)
  have hmaps:MapsTo F W (radialCylinder U R):=fun _ hy=>c.chartAffineFromLog_maps hg hR hsub htrans hs hy
  have hx(i:I):ContDiffOn ℝ ∞ (fun y=>X (F y) i) W :=
    ((allGeneratorFlat_iff (radialCylinder_open hU R)).mp (hX i)).1.comp hF hmaps
  have hj(i j:I):ContDiffOn ℝ ∞ (fun y=>J (F y) i j) W :=
    ((allGeneratorFlat_iff (radialCylinder_open hU R)).mp (hJ i j)).1.comp hF hmaps
  rw [cylPrincipalLie_congr_local ho
    (fun y hy=>c.chartLogPrincipal_column_scale hg hR hsub htrans hs hy)
    (fun y hy=>c.chartLogPrincipal_tangential_scale hg hR hsub htrans hs hy) hz]
  change cylPrincipalLie (cylScaleVector (fun y=>X (F y))) (cylScaleMatrix (fun y=>J (F y))) z=_
  rw [cylScaledLie_eq ho hx hj hz]
  have he:=c.regularScaledLie_log_comp hg hR hU hsub htrans hs hX hJ hz
  ext i j
  change logBasisScale z i*cylScaledLie (fun y=>X (F y)) (fun y=>J (F y)) z i j*logBasisScale z j =
    logBasisScale z i*c.regularScaledLie Γ X J (F z) i j*logBasisScale z j
  have hentry : cylScaledLie (fun y=>X (F y)) (fun y=>J (F y)) z i j =
      c.regularScaledLie Γ X J (F z) i j := congrArg (fun M:Matrix I I ℝ=>M i j) he
  rw [hentry]

lemma chartLeadingScaledColumn_log_comp (Γ:E4→ℝ) (k:E4→E4) (sgn:ℝ) (z:E) :
    c.chartLeadingScaledColumn k (c.chartAffineFromLog Γ sgn z)=c.chartLeadingScaledColumn k z := by
  unfold chartAffineFromLog chartLeadingScaledColumn
  rw [c.chartLeadingDrift_shift k _ _ 1 (Or.inr rfl),
    c.chartLeadingDrift_shift k _ _ 0 (Or.inl rfl)]

lemma chartLeadingScaledTangential_log_comp {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) (sgn:ℝ) :
    c.chartLeadingScaledTangential g Γ k (c.chartAffineFromLog Γ sgn z)=
      c.chartLeadingScaledTangential g Γ k z := by
  unfold chartAffineFromLog
  rw [c.chartLeadingScaledTangential_radial_shift hg hΩ
    ((c.chartHorizonDomain_time_shift_iff z ((sgn-1)*z 0)).mpr hz)]
  unfold chartLeadingScaledTangential
  rw [c.chartLeadingAngularPrincipal_shift hg hΩ hz _ 0 (Or.inl rfl)]
  congr 1
  ext i j
  change (c.chartLeadingDrift k (z+((sgn-1)*z 0) • e 0)-e 0) i*(c.chartLeadingDrift k (z+((sgn-1)*z 0) • e 0)-e 0) j=_
  rw [c.chartLeadingDrift_shift k _ z 0 (Or.inl rfl)]
  rfl

lemma chartLeadingScaledLieField_log_comp (Γ:E4→ℝ) (k:E4→E4) (sgn:ℝ) (z:E) :
    c.chartLeadingScaledLieField k (c.chartAffineFromLog Γ sgn z)=c.chartLeadingScaledLieField k z := by
  have hK : c.chartLeadingDrift k (c.chartAffineFromLog Γ sgn z)=c.chartLeadingDrift k z := by
    unfold chartAffineFromLog
    rw [c.chartLeadingDrift_shift k _ _ 1 (Or.inr rfl),c.chartLeadingDrift_shift k _ _ 0 (Or.inl rfl)]
  ext i j
  change e 0 i*(c.chartLeadingDrift k (c.chartAffineFromLog Γ sgn z)-e 0) j+
    (c.chartLeadingDrift k (c.chartAffineFromLog Γ sgn z)-e 0) i*e 0 j=_
  rw [hK]
  rfl

lemma chartLeadingScaledLieField_scale (k:E4→E4) (z:E) :
    cylScaleMatrix (c.chartLeadingScaledLieField k) z=
      cylMixedOuter cylScaledGenerator (fun y=>c.chartLeadingDrift k y-cylScaledGenerator y) z+
      cylMixedOuter (fun y=>c.chartLeadingDrift k y-cylScaledGenerator y) cylScaledGenerator z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cylScaleMatrix,chartLeadingScaledLieField,cylMixedOuter,Matrix.add_apply,logBasisScale,
      chartLeadingDrift,cylScaledGenerator,e,angularLift]; ring

theorem chartLogPrincipal_uniform_errors {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) :
    ∃ C≥0,∀ sgn,(sgn=1∨sgn= -1)→∀ z,
      z∈c.chartLogDomain Γ U R→c.chartAffineFromLog Γ sgn z∈K→∀ i j:I,
      let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
      let J:=cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)
      let X0:=c.chartLeadingLogColumn k
      let J0:=c.chartLeadingLogTangential g Γ k
      let s:=logBasisScale z
      |X z i-X0 z i|≤C*Real.exp (-z 1)*s i ∧
      |J z i j-J0 z i j|≤C*Real.exp (-z 1)*s i*s j ∧
      |cylPrincipalLie X J z i j-cylPrincipalLie X0 J0 z i j|≤C*Real.exp (-z 1)*s i*s j := by
  obtain ⟨C,hC,hE⟩:=c.chartPrincipal_regular_errors hg hΩ hR hU hsub htrans hp hK hKW {[]}
  obtain ⟨D,hD,hL⟩:=c.chartPrincipal_leadingLie_log_error hg hΩ hR hU hsub htrans hp hK hKW {[]}
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro sgn hs z hz hzK i j X J X0 J0 s
  have hdom:=c.chartLogDomain_horizonDomain hR hsub hz
  obtain ⟨hX,hJ,_⟩:=hE i j [] (by simp) sgn hs z hz hzK
  have hLie:=hL i j [] (by simp) sgn hs z hz hzK
  simp only [cylScaledIter,Function.comp_apply,c.chartLeadingScaledColumn_log_comp,
    c.chartLeadingScaledTangential_log_comp hg hΩ hdom,c.chartLeadingScaledLieField_log_comp] at hX hJ hLie
  have hspos(a:I):0<s a:=by unfold s logBasisScale;split <;> positivity
  have hCX:C*Real.exp (-z 1)≤(C+D)*Real.exp (-z 1):=by gcongr;linarith
  have hDX:D*Real.exp (-z 1)≤(C+D)*Real.exp (-z 1):=by gcongr;linarith
  have fX:=c.chartLogPrincipal_column_scale hg hR hsub htrans hs hz
  have fJ:=c.chartLogPrincipal_tangential_scale hg hR hsub htrans hs hz
  have fL:=c.chartLogPrincipal_lie_scale hg hΩ hR hU hsub htrans hp hs hz
  constructor
  · change |cylRadialColumn (c.chartLogPrincipal g Γ sgn) z i-c.chartLeadingLogColumn k z i|≤_
    rw [fX,←c.chartLeadingScaledColumn_scale]
    change |s i*_-s i*_|≤_
    rw [←mul_sub,abs_mul,abs_of_pos (hspos i)]
    exact (mul_le_mul_of_nonneg_left (hX.trans hCX) (hspos i).le).trans_eq (mul_comm _ _)
  constructor
  · change |cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn) z i j-
      c.chartLeadingLogTangential g Γ k z i j|≤_
    rw [fJ,←c.chartLeadingScaledTangential_scale]
    change |s i*_*s j-s i*_*s j|≤_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_pos (hspos i),abs_of_pos (hspos j)]
    calc
      _≤(s i*((C+D)*Real.exp (-z 1)))*s j:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hJ.trans hCX) (hspos i).le) (hspos j).le
      _=_:=by ring
  · change |cylPrincipalLie (cylRadialColumn (c.chartLogPrincipal g Γ sgn))
      (cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)) z i j-
      cylPrincipalLie (c.chartLeadingLogColumn k) (c.chartLeadingLogTangential g Γ k) z i j|≤_
    rw [fL,c.chartLeadingLogTangential_commutator hg hΩ hdom,←c.chartLeadingScaledLieField_scale]
    change |s i*_*s j-s i*_*s j|≤_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_pos (hspos i),abs_of_pos (hspos j)]
    calc
      _≤(s i*((C+D)*Real.exp (-z 1)))*s j:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLie.trans hDX) (hspos i).le) (hspos j).le
      _=_:=by ring

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
