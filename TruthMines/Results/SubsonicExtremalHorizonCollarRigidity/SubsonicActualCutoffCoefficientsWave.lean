/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualCutoffCoefficientsTail

/-!
# Uniform physical scalar-wave cutoff coefficient

The inverse radial normalization is that of the literal pulled-back
Lorentzian metric. The native principal, density ratio, and
scaled divergence expansions bound the resulting first- and
second-order terms on an actual compact regular affine tube.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian
open NormalChart4

private lemma scaled_partial_mul {W:Set E} (ho:IsOpen W)
    {f g:E→ℝ} (hf:ContDiffOn ℝ ∞ f W) (hg:ContDiffOn ℝ ∞ g W) {z:E} (hz:z∈W)
    (a:I) :
    cylScaledPartial a (fun y=>f y*g y) z=
      cylScaledPartial a f z*g z+f z*cylScaledPartial a g z := by
  unfold cylScaledPartial
  rw [D_product ho hf hg hz]
  ring

private lemma scaled_partial_smooth {W:Set E} (ho:IsOpen W)
    {u:E→ℝ} (hu:ContDiffOn ℝ ∞ u W) (a:I) :
    ContDiffOn ℝ ∞ (cylScaledPartial a u) W :=
  (cylScale_smooth a).contDiffOn.mul (D_smooth ho hu a)

private lemma scaled_flux_partial {W:Set E} (ho:IsOpen W)
    {Q:MetricField} (hQ:∀ i j,ContDiffOn ℝ ∞ (fun y=>Q y i j) W)
    {u:E→ℝ} (hu:ContDiffOn ℝ ∞ u W) {z:E} (hz:z∈W) (i:I) :
    cylScaledPartial i (fun y=>cylScaledFlux Q u y i) z =
      ∑ j:I,(cylScaledPartial i (fun y=>Q y i j) z*cylScaledPartial j u z+
        Q z i j*cylScaledPartial i (cylScaledPartial j u) z) := by
  have hcut (j:I):ContDiffOn ℝ ∞ (fun y=>Q y i j*cylScaledPartial j u y) W:=
    (hQ i j).mul (scaled_partial_smooth ho hu j)
  have he:D i (fun y=>cylScaledFlux Q u y i) z=
      ∑ j:I,D i (fun y=>Q y i j*cylScaledPartial j u y) z :=
    Coordinate.partialAlong_sum e Finset.univ (fun j _=>
      ((hcut j).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) i
  change logBasisScale z i*D i (fun y=>cylScaledFlux Q u y i) z=_
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>scaled_partial_mul ho (hQ i j)
    (scaled_partial_smooth ho hu j) hz i

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

/-- Exact coordinate expansion of the already verified normalized
wave in scaled derivatives of the actual logarithmic principal.
No absolute value is taken before the density and principal terms
are correctly identified. -/
theorem chartLog_normalized_wave_scaled_sum {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R)
    {u:E→ℝ} (hu:ContDiffOn ℝ ∞ u (c.chartLogDomain Γ U R))
    (hΩ:Ω≠0) :
    let M:=c.chartLogMetric g Γ sgn
    let μ:=c.chartSectionDensity g
    let Q:=c.chartScaledPrincipal g Γ ∘ c.chartAffineFromLog Γ sgn
    let L:=c.chartLogDensityRatio g Γ sgn
    coordinateScalarWave M u z/(M z)⁻¹ 1 1 =
      ∑ i:I,∑ j:I,(
        cylScaledPartial i (fun y=>Q y i j) z*cylScaledPartial j u z+
        Q z i j*cylScaledPartial i (cylScaledPartial j u) z+
        Q z i j*cylScaledPartial j u z*cylScaledPartial i (fun y=>Real.log (μ y)) z+
        Q z i j*cylScaledPartial j u z*cylScaledPartial i L z) := by
  intro M μ Q L
  let W:=c.chartLogDomain Γ U R
  let J:=c.chartLogPrincipal g Γ sgn
  have ho:IsOpen W:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hμ:ContDiffOn ℝ ∞ μ W:=(c.chartSectionDensity_smooth hg.toGaussianNullVacuumData4).mono
    (fun _ hy=>c.chartLogDomain_horizonDomain hR hsub hy)
  have hμp(y:E)(hy:y∈W):0<μ y:=
    c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 (c.chartLogDomain_horizonDomain hR hsub hy)
  have hJ(i j:I):ContDiffOn ℝ ∞ (fun y=>J y i j) W :=
    c.chartLogPrincipal_smooth hg hR hU hsub htrans hp hs i j
  have hf:ContDiffOn ℝ ∞ (c.chartAffineFromLog Γ sgn) W:=
    (c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn).mono (fun _ hy=>hy.1)
  have hQ(i j:I):ContDiffOn ℝ ∞ (fun y=>Q y i j) W :=
    ((allGeneratorFlat_iff (radialCylinder_open hU R)).mp
      (c.chartScaledPrincipal_flat hg hΩ hU hsub hp i j)).1.comp hf
      (fun _ hy=>c.chartAffineFromLog_maps hg hR hsub htrans hs hy)
  have hwave:=c.chartLog_normalized_wave_eq hg hR hU hsub htrans hp hs hz hu
  dsimp only at hwave
  change coordinateScalarWave M u z/(M z)⁻¹ 1 1=
    cylSkewDerivative μ (cylRadialColumn J) (cylSkewDerivative μ (cylRadialColumn J) u) z+
    cylDivergenceOperator μ (cylTangentialPrincipal J) u z+
      ((∑ j:I,(∑ i:I,Q z i j*cylScaledPartial i L z)*cylScaledPartial j u z)-
        cylSquarePotential μ (cylRadialColumn J) z*u z) at hwave
  have hrad:=cylDivergence_radialSquare ho hμ hμp hJ hu hz
  dsimp only at hrad
  have he:coordinateScalarWave M u z/(M z)⁻¹ 1 1=
      cylDivergenceOperator μ J u z+
      ∑ j:I,(∑ i:I,Q z i j*cylScaledPartial i L z)*cylScaledPartial j u z :=by
    rw [hwave,hrad];ring
  have hscale:∀ y∈W,J y=cylScaleMatrix Q y:=by
    intro y hy
    rw [show J y=c.chartLogPrincipal g Γ sgn y from rfl,
      c.chartLogPrincipal_scaled hg hR hsub htrans hs hy]
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rfl
  have hflux:∀ y∈W,cylFlux J u y=cylScaleVector (cylScaledFlux Q u) y:=by
    intro y hy
    rw [show cylFlux J u y=cylFlux (cylScaleMatrix Q) u y from by
      unfold cylFlux;rw [hscale y hy],cylScaledFlux_eq]
  have hY(i:I):ContDiffOn ℝ ∞ (fun y=>cylScaledFlux Q u y i) W:=by
    apply ContDiffOn.sum
    intro j _
    exact (hQ i j).mul (scaled_partial_smooth ho hu j)
  have herr:(∑ j:I,(∑ i:I,Q z i j*cylScaledPartial i L z)*cylScaledPartial j u z)=
      ∑ i:I,∑ j:I,Q z i j*cylScaledPartial j u z*cylScaledPartial i L z := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  rw [he,herr]
  unfold cylDivergenceOperator
  rw [cylDiv_congr ho hflux hz,cylScaledDiv_eq ho hY hz]
  unfold cylScaledDiv
  simp_rw [scaled_flux_partial ho hQ hu hz]
  unfold cylScaledFlux
  simp only [Finset.sum_mul,←Finset.sum_add_distrib]

end NormalChart4

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) (i:Fin p.n)

/-- The normalized scalar wave of the actual product cutoff is
uniformly bounded on every compact regular affine tube with positive
radial inverse. The cutoff parameters and the two affine signs are
not part of the constant. -/
theorem calibration_tailCutoff_wave_uniform
    {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U)
    (hsub:radialCylinder U R⊆(p.chart i).spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<((p.chart i).chartScaledBlock g Γ z)⁻¹ 1 1)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) :
    let c:=p.chart i
    let χ:=c.chartCalibration (p.weight i)
    ∃ C≥1,∀ sgn,(sgn=1∨sgn= -1)→∀ T:ℝ,∀ N:ℕ,∀ z:E,
      z∈c.chartLogDomain Γ U R→c.chartAffineFromLog Γ sgn z∈K→
      let η:=fun y:E=>tailCutoff T N (y 1)
      let φ:=fun y:E=>χ y*η y
      let M:=c.chartLogMetric g Γ sgn
      |coordinateScalarWave M φ z/(M z)⁻¹ 1 1|≤
        C*(|η z|+actualCutoffBand T N (z 1)) := by
  classical
  intro c χ
  obtain ⟨A,hA,hA'⟩:=p.calibration_tailCutoff_jets i
  obtain ⟨B,hB,hB'⟩:=c.chartLogLowerCoefficients_uniform hg hΩ hR hU hsub htrans hp hK hKW
  let l:=fun y:E=>Real.log (c.chartSectionDensity g y)
  let F:(I×I)⊕Unit→E→ℝ:=fun a=>
    match a with
    | Sum.inl (i,j)=>fun y=>c.chartScaledPrincipal g Γ y i j
    | Sum.inr _=>l
  have hF(a:(I×I)⊕Unit):AllGeneratorFlat (radialCylinder U R) (F a):=by
    rcases a with ⟨a,b⟩|_
    · exact c.chartScaledPrincipal_flat hg hΩ hU hsub hp a b
    · exact c.chartSectionDensity_log_flat hg.toGaussianNullVacuumData4 hΩ hU hsub
  let ls:Finset (List I):=univ.image (fun a:I=>[a])
  obtain ⟨D,hD,hD'⟩:=c.regularScaledIter_log_bound hg hR hU hsub htrans hK hKW hF ls
  let E₀:=B+D
  have hE:1≤E₀:=by dsimp [E₀];linarith
  have hBE:B≤E₀:=by dsimp [E₀];linarith
  have hDE:D≤E₀:=by dsimp [E₀];linarith
  let C:=100*E₀^2*A
  have hC:1≤C:=by
    have hE':1≤E₀^2:=by nlinarith
    have hEA:1≤E₀^2*A:=one_le_mul_of_one_le_of_one_le hE' hA
    dsimp [C];nlinarith
  refine ⟨C,hC,?_⟩
  intro sgn hs T N z hz hKz η φ M
  let Q:=c.chartScaledPrincipal g Γ ∘ c.chartAffineFromLog Γ sgn
  let L:=c.chartLogDensityRatio g Γ sgn
  let m:=|η z|+actualCutoffBand T N (z 1)
  let J₀:=A*m
  have hm:0≤m:=add_nonneg (abs_nonneg _) (actualCutoffBand_nonneg T N (z 1))
  have hJ₀:0≤J₀:=mul_nonneg (by linarith) hm
  have hdom:=c.chartLogDomain_horizonDomain hR hsub hz
  have hφ:ContDiffOn ℝ ∞ φ (c.chartLogDomain Γ U R):=
    (p.calibration_tailCutoff_smooth i T N).mono (fun _ hy=>c.chartLogDomain_horizonDomain hR hsub hy)
  obtain ⟨h1,h2,_⟩:=hA' T N z hdom
  obtain ⟨_,_,_,hQ,hL⟩:=hB' sgn hs z hz hKz
  have hQb(a b:I):|Q z a b|≤E₀:=(hQ a b).trans hBE
  have hLb(a:I):|cylScaledPartial a L z|≤E₀:=(hL a).trans hBE
  have hDQ(a b d:I):|cylScaledPartial a (fun y=>Q y b d) z|≤E₀:=by
    have h:=hD' (Sum.inl (b,d)) [a] (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩) sgn hs z hz hKz
    change |cylScaledPartial a (fun y=>Q y b d) z|≤D at h
    exact h.trans hDE
  have hl(a:I):|cylScaledPartial a l z|≤E₀:=by
    have he:l∘c.chartAffineFromLog Γ sgn=ᶠ[𝓝 z]l:=by
      filter_upwards [(c.chartLogDomain_open hg.smooth_Γ hR hU hsub).mem_nhds hz] with y hy
      change Real.log (c.chartSectionDensity g (c.chartAffineFromLog Γ sgn y))=
        Real.log (c.chartSectionDensity g y)
      rw [c.chartSectionDensity_log_comp hg.toGaussianNullVacuumData4 hΩ
        (c.chartLogDomain_horizonDomain hR hsub hy)]
    have h:=hD' (Sum.inr ()) [a] (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩) sgn hs z hz hKz
    change |cylScaledPartial a (l∘c.chartAffineFromLog Γ sgn) z|≤D at h
    unfold cylScaledPartial at h
    rw [D_congr_nhds he a] at h
    exact h.trans hDE
  have h:=c.chartLog_normalized_wave_scaled_sum hg hR hU hsub htrans hp hs hz hφ hΩ
  dsimp only at h
  change coordinateScalarWave M φ z/(M z)⁻¹ 1 1=
    ∑ a:I,∑ b:I,(
      cylScaledPartial a (fun y=>Q y a b) z*cylScaledPartial b φ z+
      Q z a b*cylScaledPartial a (cylScaledPartial b φ) z+
      Q z a b*cylScaledPartial b φ z*cylScaledPartial a l z+
      Q z a b*cylScaledPartial b φ z*cylScaledPartial a L z) at h
  rw [h]
  have habs {x y:ℝ} {X Y:ℝ} (hx:|x|≤X) (hy:|y|≤Y):|x*y|≤X*Y:=by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hsmall:E₀*J₀≤E₀^2*J₀:=
    mul_le_mul_of_nonneg_right (by nlinarith) hJ₀
  have hterm(a b:I):
      |cylScaledPartial a (fun y=>Q y a b) z*cylScaledPartial b φ z+
      Q z a b*cylScaledPartial a (cylScaledPartial b φ) z+
      Q z a b*cylScaledPartial b φ z*cylScaledPartial a l z+
      Q z a b*cylScaledPartial b φ z*cylScaledPartial a L z|≤4*E₀^2*J₀ :=by
    have t1:=habs (hDQ a a b) (h1 b)
    have t2:=habs (hQb a b) (h2 a b)
    have t3:=habs (habs (hQb a b) (h1 b)) (hl a)
    have t4:=habs (habs (hQb a b) (h1 b)) (hLb a)
    have t1':|cylScaledPartial a (fun y=>Q y a b) z*cylScaledPartial b φ z|≤E₀^2*J₀:=t1.trans hsmall
    have t2':|Q z a b*cylScaledPartial a (cylScaledPartial b φ) z|≤E₀^2*J₀:=t2.trans hsmall
    have t3':|Q z a b*cylScaledPartial b φ z*cylScaledPartial a l z|≤E₀^2*J₀:=
      t3.trans_eq (by ring)
    have t4':|Q z a b*cylScaledPartial b φ z*cylScaledPartial a L z|≤E₀^2*J₀:=
      t4.trans_eq (by ring)
    have ht:|cylScaledPartial a (fun y=>Q y a b) z*cylScaledPartial b φ z+
        Q z a b*cylScaledPartial a (cylScaledPartial b φ) z+
        Q z a b*cylScaledPartial b φ z*cylScaledPartial a l z+
        Q z a b*cylScaledPartial b φ z*cylScaledPartial a L z|≤
        ((E₀^2*J₀+E₀^2*J₀)+E₀^2*J₀)+E₀^2*J₀ :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add t1' t2')) t3')) t4')
    exact ht.trans_eq (by ring)
  calc
    _≤∑ a:I,|∑ b:I,(
        cylScaledPartial a (fun y=>Q y a b) z*cylScaledPartial b φ z+
        Q z a b*cylScaledPartial a (cylScaledPartial b φ) z+
        Q z a b*cylScaledPartial b φ z*cylScaledPartial a l z+
        Q z a b*cylScaledPartial b φ z*cylScaledPartial a L z)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ a:I,∑ b:I,4*E₀^2*J₀:=Finset.sum_le_sum fun a _=>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _=>hterm a b)
    _=C*m:=by norm_num [I];dsimp [C,J₀];ring

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
