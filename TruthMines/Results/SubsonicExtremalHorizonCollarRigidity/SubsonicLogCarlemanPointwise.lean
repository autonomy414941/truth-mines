/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanAngular
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanCoefficientError
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWaveCompletion

/-!
# True leading principal energy and the small logarithmic error

The tangential quadratic comparison does not carry an uncontrolled
radial derivative. Both the actual normalized radial-column
subtraction and its Lie principal have an exactly zero radial row
and column.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open NormalChart4

lemma cylPrincipalLie_radial_zero_on {W:Set E} (ho:IsOpen W) {X:E→E} {J:MetricField}
    (hX:∀ z∈W,X z 1=1) (hJ:∀ z∈W,∀ i:I,J z i 1=0 ∧ J z 1 i=0)
    {z:E} (hz:z∈W) (i:I) :
    cylPrincipalLie X J z i 1=0 ∧ cylPrincipalLie X J z 1 i=0 := by
  have hx(a:I):D a (fun y=>X y 1) z=0:=D_const_on_open ho hX hz a
  have hj(a b:I):D a (fun y=>J y b 1) z=0:=D_const_on_open ho (fun y hy=>(hJ y hy b).1) hz a
  have hj'(a b:I):D a (fun y=>J y 1 b) z=0:=D_const_on_open ho (fun y hy=>(hJ y hy b).2) hz a
  constructor
  · change (∑ a:I,X z a*D a (fun y=>J y i 1) z)-
      (∑ a:I,(D a (fun y=>X y i) z*J z a 1+J z i a*D a (fun y=>X y 1) z))=0
    simp [hx,hj,fun a=>(hJ z hz a).1]
  · change (∑ a:I,X z a*D a (fun y=>J y 1 i) z)-
      (∑ a:I,(D a (fun y=>X y 1) z*J z a i+J z 1 a*D a (fun y=>X y i) z))=0
    simp [hx,hj',fun a=>(hJ z hz a).2]

lemma quadratic_erase_radial {M:Matrix I I ℝ} (hM:∀ i:I,M i 1=0 ∧ M 1 i=0) (v:E) :
    (∑ i:I,∑ j:I,M i j*v j*v i)=
      ∑ i:I,∑ j:I,M i j*(if j=1 then 0 else v j)*(if i=1 then 0 else v i) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi:i=1
  · subst i;simp [(hM j).2]
  · by_cases hj:j=1
    · subst j;simp [(hM i).1]
    · simp [hi,hj]

lemma cylQuadratic_sub (J K:MetricField) (u:E→ℝ) (z:E) :
    cylQuadratic J u z-cylQuadratic K u z=cylQuadratic (fun y=>J y-K y) u z := by
  unfold cylQuadratic
  simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma scaled_tangential_norm_eq (z:E) (v:E) :
    (∑ i:I,(logBasisScale z i*(if i=1 then 0 else v i))^2)=
      (Real.exp (z 1)*v 0)^2+∑ a:Fin 3,(v (angularIndex a))^2 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change (logBasisScale z 0*(if (0:I)=1 then 0 else v 0))^2+
    ((logBasisScale z 1*(if (1:I)=1 then 0 else v 1))^2+
      ∑ a:Fin 3,(logBasisScale z (angularIndex a)*(if angularIndex a=1 then 0 else v (angularIndex a)))^2)=_
  have h0(a:Fin 3):angularIndex a≠0:=by fin_cases a <;> decide
  have h1(a:Fin 3):angularIndex a≠1:=by fin_cases a <;> decide
  simp [logBasisScale,h0,h1]

lemma scaled_tangential_quadratic_error {J K:MetricField} {ε:ℝ}
    (hε:0≤ε) (z:E) (u:E→ℝ)
    (hJ:∀ i:I,J z i 1=0 ∧ J z 1 i=0) (hK:∀ i:I,K z i 1=0 ∧ K z 1 i=0)
    (he:∀ i j:I,|J z i j-K z i j|≤ε*logBasisScale z i*logBasisScale z j) :
    |cylQuadratic J u z-cylQuadratic K u z|≤
      5*ε*((Real.exp (z 1)*D 0 u z)^2+∑ a:Fin 3,(D (angularIndex a) u z)^2) := by
  rw [cylQuadratic_sub]
  let M:Matrix I I ℝ:=J z-K z
  have hM(i:I):M i 1=0 ∧ M 1 i=0:=by simp [M,(hJ i).1,(hJ i).2,(hK i).1,(hK i).2]
  change |∑ i:I,∑ j:I,M i j*D j u z*D i u z|≤_
  rw [quadratic_erase_radial hM]
  have h:=scaled_matrix_error_bound (M:=M) (s:=logBasisScale z)
    (v:=fun i=>if i=1 then 0 else D i u z) hε
    (fun i=>by unfold logBasisScale; split <;> positivity) he
  rw [scaled_tangential_norm_eq z (fun i=>D i u z)] at h
  exact h

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartLogMetric_symm {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    (c.chartLogMetric g Γ sgn z).IsSymm := by
  have h:=c.chartLogMetric_pullback hg hR hU hsub htrans hs hz
  dsimp only at h
  unfold Matrix.IsSymm
  rw [h,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    c.metric_symmetric hg.toGaussianNullVacuumData4
      (hsub (c.chartAffineFromLog_maps hg hR hsub htrans hs hz))]
  simp [Matrix.mul_assoc]

lemma chartLogPrincipal_symm {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    (c.chartLogPrincipal g Γ sgn z).IsSymm := by
  unfold chartLogPrincipal Matrix.IsSymm
  rw [Matrix.transpose_smul,Matrix.transpose_nonsing_inv,c.chartLogMetric_symm hg hR hU hsub htrans hs hz]

lemma chartLeadingLogTangential_radial_zero (g:MetricField) (Γ:E4→ℝ) (k:E4→E4)
    (z:E) (i:I) :
    c.chartLeadingLogTangential g Γ k z i 1=0 ∧
    c.chartLeadingLogTangential g Γ k z 1 i=0 := by
  have h:(c.chartLeadingDrift k z-cylScaledGenerator z) 1=0:=by
    have hk : c.chartLeadingDrift k z 1=0 := rfl
    simp [hk,cylScaledGenerator,e]
  simp [chartLeadingLogTangential,chartLeadingAngularPrincipal,cylOuter,h]

lemma chartLeadingLog_principal_energy {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) (u:E→ℝ) :
    2*cylQuadratic (c.chartLeadingLogTangential g Γ k) u z-
      2*cylQuadratic (cylPrincipalLie (c.chartLeadingLogColumn k)
        (c.chartLeadingLogTangential g Γ k)) u z =
      2*((Real.exp (z 1)*D 0 u z)^2+cylQuadratic (c.chartLeadingAngularPrincipal g Γ) u z-
        (cylDirection (c.chartLeadingDrift k) u z)^2) := by
  have h:=subsonicLeading_principal_energy_pointwise (c.chartLeadingAngularPrincipal g Γ z)
    (c.chartLeadingDrift k z) (cylScaledGenerator z) (fun i=>D i u z)
  dsimp only at h
  have hv:(∑ i:I,cylScaledGenerator z i*D i u z)=Real.exp (z 1)*D 0 u z := by
    rw [Finset.sum_eq_single 0]
    · simp [cylScaledGenerator,e]
    · intro i _ hi
      simp [cylScaledGenerator,e,hi]
    · simp
  rw [hv] at h
  unfold cylQuadratic cylDirection
  simp_rw [c.chartLeadingLogTangential_commutator hg hΩ hz]
  change 2*(∑ i:I,∑ j:I,(c.chartLeadingAngularPrincipal g Γ z - Matrix.of (fun a b=>(c.chartLeadingDrift k z-cylScaledGenerator z) a*(c.chartLeadingDrift k z-cylScaledGenerator z) b)) i j*D j u z*D i u z)-2*(∑ i:I,∑ j:I,(cylScaledGenerator z i*(c.chartLeadingDrift k z-cylScaledGenerator z) j+(c.chartLeadingDrift k z-cylScaledGenerator z) i*cylScaledGenerator z j)*D j u z*D i u z)=_
  linarith only [h]

/-- On the true compact affine tube the leading angular energy is
uniformly positive and the signed tangential principal error is
small relative to the angular and scaled generator energies. -/
theorem chartLogPrincipal_tangential_energy_bound {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) :
    ∃ c₀>0,∃ C≥0,∀ sgn,(sgn=1∨sgn= -1)→∀ z,
      z∈c.chartLogDomain Γ U R→c.chartAffineFromLog Γ sgn z∈K→∀ u:E→ℝ,
      let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
      let J:=cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)
      let Q:=c.chartLeadingAngularPrincipal g Γ
      let V:=Real.exp (z 1)*D 0 u z
      let G:=cylQuadratic Q u z
      let B:=cylDirection (c.chartLeadingDrift k) u z
      c₀*(∑ a:Fin 3,(D (angularIndex a) u z)^2)≤G ∧
        |2*cylQuadratic J u z-2*cylQuadratic (cylPrincipalLie X J) u z-
          2*(V^2+G-B^2)|≤C*Real.exp (-z 1)*(V^2+G) := by
  have hKH:=hKW.trans (c.radialCylinder_subset_chartHorizonDomain hsub)
  obtain ⟨c₀,hc,hco⟩:=c.chartLeadingAngular_compact_coercivity hg hK hKH
  obtain ⟨C,hC,he⟩:=c.chartLogPrincipal_uniform_errors hg hΩ hR hU hsub htrans hp hK hKW
  let A:=max 1 c₀⁻¹
  refine ⟨c₀,hc,20*C*A,by positivity,?_⟩
  intro sgn hs z hz hw u X J Q V G B
  have hdom:=c.chartLogDomain_horizonDomain hR hsub hz
  have hQ:Q (c.chartAffineFromLog Γ sgn z)=Q z := by
    unfold Q chartAffineFromLog
    rw [c.chartLeadingAngularPrincipal_shift hg hΩ ((c.chartHorizonDomain_time_shift_iff z ((sgn-1)*z 0)).mpr hdom) _ 1 (Or.inr rfl),
      c.chartLeadingAngularPrincipal_shift hg hΩ hdom _ 0 (Or.inl rfl)]
  have hG:c₀*(∑ a:Fin 3,(D (angularIndex a) u z)^2)≤G := by
    have h:=hco _ hw (fun i=>D i u z)
    unfold Q at hQ
    rw [hQ] at h
    exact h
  refine ⟨hG,?_⟩
  have hGp:0≤G:=le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _=>sq_nonneg _)) hG
  let J0:=c.chartLeadingLogTangential g Γ k
  let L0:=cylPrincipalLie (c.chartLeadingLogColumn k) J0
  have hX' (y:E)(hy:y∈c.chartLogDomain Γ U R):X y 1=1 :=
    c.chartLogPrincipal_radial_one hg hR hsub htrans hs hy
      (hp _ (c.chartAffineFromLog_maps hg hR hsub htrans hs hy))
  have hJ' (y:E)(hy:y∈c.chartLogDomain Γ U R)(i:I):J y i 1=0 ∧ J y 1 i=0 :=
    cylTangentialPrincipal_radial_zero (c.chartLogPrincipal_symm hg hR hU hsub htrans hs hy) (hX' y hy) i
  have hL':∀ i:I,cylPrincipalLie X J z i 1=0 ∧ cylPrincipalLie X J z 1 i=0 :=
    cylPrincipalLie_radial_zero_on (c.chartLogDomain_open hg.smooth_Γ hR hU hsub) hX' hJ' hz
  have hJ0:=c.chartLeadingLogTangential_radial_zero g Γ k z
  have hL0 (i:I):L0 z i 1=0 ∧ L0 z 1 i=0 := by
    unfold L0 J0
    rw [c.chartLeadingLogTangential_commutator hg hΩ hdom]
    have hk1 : c.chartLeadingDrift k z 1=0:=rfl
    simp [cylMixedOuter,cylScaledGenerator,e,hk1]
  have hE:=scaled_tangential_quadratic_error (J:=J) (K:=J0)
    (mul_nonneg hC (Real.exp_pos _).le) z u (hJ' z hz) hJ0
    (fun i j=>(he sgn hs z hz hw i j).2.1)
  have hF:=scaled_tangential_quadratic_error (J:=cylPrincipalLie X J) (K:=L0)
    (mul_nonneg hC (Real.exp_pos _).le) z u hL' hL0
    (fun i j=>(he sgn hs z hz hw i j).2.2)
  have hL:=c.chartLeadingLog_principal_energy hg hΩ hdom u
  change 2*cylQuadratic J0 u z-2*cylQuadratic L0 u z=2*(V^2+G-B^2) at hL
  have hscl : (∑ a:Fin 3,(D (angularIndex a) u z)^2)≤A*G := by
    calc
      _≤c₀⁻¹*G:=by
        have h:=mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hc.le)
        rwa [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h
      _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) hGp
  have hv : V^2≤A*V^2:=le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)
  have hsum : V^2+(∑ a:Fin 3,(D (angularIndex a) u z)^2)≤A*(V^2+G) := by linarith only [hscl,hv]
  have hmul:=mul_le_mul_of_nonneg_left hsum (show 0≤20*(C*Real.exp (-z 1)) by positivity)
  have hE':|cylQuadratic J u z-cylQuadratic J0 u z|≤5*(C*Real.exp (-z 1))*(V^2+∑ a:Fin 3,(D (angularIndex a) u z)^2):=hE
  have hF':|cylQuadratic (cylPrincipalLie X J) u z-cylQuadratic L0 u z|≤5*(C*Real.exp (-z 1))*(V^2+∑ a:Fin 3,(D (angularIndex a) u z)^2):=hF
  obtain ⟨hEa,hEb⟩:=abs_le.mp hE'
  obtain ⟨hFa,hFb⟩:=abs_le.mp hF'
  apply abs_le.mpr
  constructor <;> nlinarith only [hEa,hEb,hFa,hFb,hL,hmul]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
