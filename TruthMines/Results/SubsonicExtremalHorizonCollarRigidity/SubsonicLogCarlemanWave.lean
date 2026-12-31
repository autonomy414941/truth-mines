/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanPointwise
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanPeriodicity
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanConjugation

/-!
# The normalized physical wave and its lower-order coefficients

All lower-order coefficients are restrictions of smooth, regular
affine fields. The normalized true scalar wave differs from the
skew square plus tangential divergence by an explicitly bounded
first-order operator and scalar potential.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartLogMetric_radialInverse_pos {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    0<(c.chartLogMetric g Γ sgn z)⁻¹ 1 1 := by
  rw [c.chartLogMetric_inverse hg hR hsub htrans hs hz]
  simpa [Matrix.diagonal_mul,Matrix.mul_diagonal,logBasisScale,show (1:I)≠0 by decide] using
    hp _ (c.chartAffineFromLog_maps hg hR hsub htrans hs hz)

lemma chartLogPrincipal_smooth {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (i j:I) :
    ContDiffOn ℝ ∞ (fun z=>c.chartLogPrincipal g Γ sgn z i j) (c.chartLogDomain Γ U R) := by
  have hG:=c.chartLogMetric_smooth hg hR hU hsub htrans hs
  have hd (z:E)(hz:z∈c.chartLogDomain Γ U R):(c.chartLogMetric g Γ sgn z).det≠0 :=
    (c.chartLogMetric_det_neg hg hR hsub htrans hs hz).ne
  have hM:=Coordinate.smooth_inv hG hd
  exact ((hM 1 1).inv (fun z hz=>(c.chartLogMetric_radialInverse_pos hg hR hsub htrans hp hs hz).ne')).mul (hM i j)

lemma chartLogHalfDiv_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    cylHalfDiv (c.chartSectionDensity g) (cylRadialColumn (c.chartLogPrincipal g Γ sgn)) z =
      c.regularHalfDiv Γ (fun y=>Real.log (c.chartSectionDensity g y))
        (cylRadialColumn (c.chartScaledPrincipal g Γ)) (c.chartAffineFromLog Γ sgn z) := by
  let W:=c.chartLogDomain Γ U R
  let μ:=c.chartSectionDensity g
  let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
  let Xr:=cylRadialColumn (c.chartScaledPrincipal g Γ)
  let F:=c.chartAffineFromLog Γ sgn
  let l:=fun y=>Real.log (μ y)
  let μ':E→ℝ:=fun y=>Real.exp (l (F y))
  have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hl:=c.chartSectionDensity_log_flat hg.toGaussianNullVacuumData4 hΩ hU hsub
  have hXr(i:I):AllGeneratorFlat (radialCylinder U R) (fun y=>Xr y i):=
    c.chartScaledPrincipal_flat hg hΩ hU hsub hp i 1
  have hX:EqOn X (cylScaleVector (Xr∘F)) W := fun _ hy=>
    c.chartLogPrincipal_column_scale hg hR hsub htrans hs hy
  have hμ:EqOn μ μ' W := by
    intro y hy
    have hdom:=c.chartLogDomain_horizonDomain hR hsub hy
    unfold μ' l F μ
    rw [c.chartSectionDensity_log_comp hg.toGaussianNullVacuumData4 hΩ hdom,
      Real.exp_log (c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 hdom)]
  change cylHalfDiv μ X z=c.regularHalfDiv Γ l Xr (F z)
  unfold cylHalfDiv regularHalfDiv
  rw [cylDiv_congr ho (fun v hv=>hX hv) hz,cylDiv_density_congr ho hμ hz,
    c.regularScaledDiv_log_comp hg hR hU hsub htrans hs hl hXr hz]

/-- Every lower-order coefficient used in the actual energy estimate
is uniformly bounded on a compact regular affine tube, independent
of the log radius and sign. -/
theorem chartLogLowerCoefficients_uniform {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) :
    ∃ C≥1,∀ sgn,(sgn=1∨sgn= -1)→∀ z,
      z∈c.chartLogDomain Γ U R→c.chartAffineFromLog Γ sgn z∈K→
      let μ:=c.chartSectionDensity g
      let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
      let J:=cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)
      |cylHalfDiv μ X z|≤C ∧ |cylSquarePotential μ X z|≤C ∧
      |cylDivergenceOperator μ J (cylHalfDiv μ X) z|≤C ∧
      (∀ i j:I,|c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z) i j|≤C) ∧
      (∀ i:I,|cylScaledPartial i (c.chartLogDensityRatio g Γ sgn) z|≤C) := by
  let Xr:=cylRadialColumn (c.chartScaledPrincipal g Γ)
  let Jr:=cylTangentialPrincipal (c.chartScaledPrincipal g Γ)
  let l:=fun y=>Real.log (c.chartSectionDensity g y)
  have hXr (i:I):AllGeneratorFlat (radialCylinder U R) (fun y=>Xr y i):=
    c.chartScaledPrincipal_flat hg hΩ hU hsub hp i 1
  have hJr:=c.chartScaledTangential_flat hg hΩ hU hsub hp
  have hl:=c.chartSectionDensity_log_flat hg.toGaussianNullVacuumData4 hΩ hU hsub
  let f:((I×I)⊕(I⊕Fin 3))→E→ℝ:=fun i=>
    match i with
    | Sum.inl (a,b)=>fun y=>c.chartScaledPrincipal g Γ y a b
    | Sum.inr (Sum.inl a)=>c.regularDensityGradient g Γ a
    | Sum.inr (Sum.inr a)=>if a=0 then c.regularHalfDiv Γ l Xr
      else if a=1 then c.regularSquarePotential Γ l Xr else c.regularCommPotential Γ l Xr Jr
  have hf (i:((I×I)⊕(I⊕Fin 3))):AllGeneratorFlat (radialCylinder U R) (f i) := by
    rcases i with ⟨a,b⟩|i
    · exact c.chartScaledPrincipal_flat hg hΩ hU hsub hp a b
    · rcases i with a|a
      · exact c.regularDensityGradient_flat hg hΩ hU hsub hp a
      · fin_cases a
        · exact c.regularHalfDiv_flat hg hU hsub hl hXr
        · exact c.regularSquarePotential_flat hg hU hsub hl hXr
        · exact c.regularCommPotential_flat hg hU hsub hl hXr hJr
  obtain ⟨C,hC,hB⟩:=c.regularScaledIter_log_bound hg hR hU hsub htrans hK hKW hf {[]}
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro sgn hs z hz hw μ X J
  have h(i:((I×I)⊕(I⊕Fin 3))):|f i (c.chartAffineFromLog Γ sgn z)|≤max 1 C:=
    (hB i [] (by simp) sgn hs z hz hw).trans (le_max_right _ _)
  obtain ⟨hpot,hcomm⟩:=c.chartLogPotentials_eq hg hΩ hR hU hsub htrans hp hs hz
  refine ⟨?_,?_,?_,fun i j=>h (Sum.inl (i,j)),fun i=>?_⟩
  · rw [c.chartLogHalfDiv_eq hg hΩ hR hU hsub htrans hp hs hz]
    exact h (Sum.inr (Sum.inr 0))
  · rw [hpot]
    exact h (Sum.inr (Sum.inr 1))
  · rw [hcomm]
    exact h (Sum.inr (Sum.inr 2))
  · rw [c.regularDensityGradient_log_eq hg hΩ hR hU hsub htrans hs hp hz i]
    exact h (Sum.inr (Sum.inl i))

/-- Literal true scalar wave in skew-square form. The coefficient
of the scaled derivative is a regular product, not an unscaled
metric coefficient. -/
theorem chartLog_normalized_wave_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R)
    {u:E→ℝ} (hu:ContDiffOn ℝ ∞ u (c.chartLogDomain Γ U R)) :
    let M:=c.chartLogMetric g Γ sgn
    let μ:=c.chartSectionDensity g
    let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
    let J:=cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)
    let L:=c.chartLogDensityRatio g Γ sgn
    let P:=c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z)
    coordinateScalarWave M u z/(M z)⁻¹ 1 1=
      cylSkewDerivative μ X (cylSkewDerivative μ X u) z+cylDivergenceOperator μ J u z+
      ((∑ j:I,(∑ i:I,P i j*cylScaledPartial i L z)*cylScaledPartial j u z)-
        cylSquarePotential μ X z*u z) := by
  intro M μ X J L P
  have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hμ:ContDiffOn ℝ ∞ μ (c.chartLogDomain Γ U R) :=
    (c.chartSectionDensity_smooth hg.toGaussianNullVacuumData4).mono
      (fun _ hy=>c.chartLogDomain_horizonDomain hR hsub hy)
  have hμp(y:E)(hy:y∈c.chartLogDomain Γ U R):0<μ y :=
    c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 (c.chartLogDomain_horizonDomain hR hsub hy)
  have he:=normalizedCoordinateScalarWave ho (c.chartLogMetric_smooth hg hR hU hsub htrans hs)
    (fun _ hy=>c.chartLogMetric_symm hg hR hU hsub htrans hs hy)
    (fun _ hy=>(c.chartLogMetric_det_neg hg hR hsub htrans hs hy).ne)
    (fun _ hy=>c.chartLogMetric_radialInverse_pos hg hR hsub htrans hp hs hy) hμ hμp hu hz
  change coordinateScalarWave M u z/(M z)⁻¹ 1 1=
    cylDivergenceOperator μ (c.chartLogPrincipal g Γ sgn) u z+
    cylDirection (cylFlux (c.chartLogPrincipal g Γ sgn) u) L z at he
  rw [he,cylDivergence_radialSquare ho hμ hμp (c.chartLogPrincipal_smooth hg hR hU hsub htrans hp hs) hu hz]
  change _-cylSquarePotential μ X z*u z+_ = _
  have hdir:cylDirection (cylFlux (c.chartLogPrincipal g Γ sgn) u) L z =
      ∑ j:I,(∑ i:I,P i j*cylScaledPartial i L z)*cylScaledPartial j u z := by
    unfold cylDirection cylFlux cylScaledPartial
    simp only [c.chartLogPrincipal_scaled hg hR hsub htrans hs hz,Matrix.diagonal_mul,Matrix.mul_diagonal,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl fun i _=>by
      change logBasisScale z i*P i j*logBasisScale z j*D j u z*D i L z=_
      ring
  rw [hdir]
  ring

/-- The exact first-order correction after phase conjugation.
The bound is uniform in all positive regularization parameters. -/
theorem chartLog_wave_conjugated_error {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R)
    {u:E→ℝ} (hu:ContDiffOn ℝ ∞ u (c.chartLogDomain Γ U R))
    {α β ε C:ℝ} (hε:0<ε) (hC:1≤C) (ha:1≤subsonicLogSlope α β ε (z 1))
    (hpot:|cylSquarePotential (c.chartSectionDensity g) (cylRadialColumn (c.chartLogPrincipal g Γ sgn)) z|≤C)
    (hP:∀ i j:I,|c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z) i j|≤C)
    (hL:∀ i:I,|cylScaledPartial i (c.chartLogDensityRatio g Γ sgn) z|≤C) :
    let M:=c.chartLogMetric g Γ sgn
    let μ:=c.chartSectionDensity g
    let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
    let J:=cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)
    let f:=fun y:E=>subsonicLogPhase α β ε (y 1)
    let a:=subsonicLogSlope α β ε (z 1)
    let w:=fun y:E=>Real.exp (-f y)*u y
    let B:=cylSkewDerivative μ X (cylSkewDerivative μ X w) z+cylDivergenceOperator μ J w z
    (Real.exp (f z)*(coordinateScalarWave M w z/(M z)⁻¹ 1 1-B))^2 ≤
      22*(5*C^2)^2*((∑ i:I,(cylScaledPartial i u z)^2)+a^2*(u z)^2) := by
  intro M μ X J f a w B
  let m:E→ℝ:=fun y=>Real.exp (-f y)
  let L:=c.chartLogDensityRatio g Γ sgn
  let P:=c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z)
  let b:E:=fun j=>∑ i:I,P i j*cylScaledPartial i L z
  have hm:ContDiff ℝ ∞ m := by
    simpa only [neg_one_mul] using (cylLogAmplitude_coeff (P:=0) (α:=α) (β:=β) hε (-1)).smooth
  have hw:ContDiffOn ℝ ∞ w (c.chartLogDomain Γ U R):=hm.contDiffOn.mul hu
  have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hD(j:I):cylScaledPartial j w z=m z*(cylScaledPartial j u z-(if j=1 then a*u z else 0)) := by
    have hd:D j m z=if j=1 then m z*(-a) else 0 := by
      have h:=cylRadialFunction_D (((subsonicLogPhase_hasDerivAt α β ε (z 1) hε).neg).exp) j
      exact h
    unfold cylScaledPartial
    change logBasisScale z j*D j (fun y=>m y*u y) z=_
    have hmul:=Coordinate.partialAlong_mul e (hm.differentiable (by simp) z)
      ((hu.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) j
    change D j (fun y=>m y*u y) z=D j m z*u z+m z*D j u z at hmul
    rw [hmul,hd]
    by_cases h:j=1
    · subst j;simp [logBasisScale,show (1:I)≠0 by decide];ring
    · simp [h];ring
  have he:=c.chartLog_normalized_wave_eq hg hR hU hsub htrans hp hs hz hw
  dsimp only at he
  change coordinateScalarWave M w z/(M z)⁻¹ 1 1=B+((∑ j:I,b j*cylScaledPartial j w z)-cylSquarePotential μ X z*w z) at he
  have hprod:Real.exp (f z)*m z=1:=by unfold m;rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hrem:Real.exp (f z)*(coordinateScalarWave M w z/(M z)⁻¹ 1 1-B)=
      (∑ j:I,b j*(cylScaledPartial j u z-(if j=1 then a*u z else 0)))-cylSquarePotential μ X z*u z := by
    rw [he]
    simp only [add_sub_cancel_left,hD]
    change Real.exp (f z)*((∑ j:I,b j*(m z*(cylScaledPartial j u z-(if j=1 then a*u z else 0))))-
      cylSquarePotential μ X z*(m z*u z))=_
    rw [mul_sub,Finset.mul_sum]
    have hed(j:I):Real.exp (f z)*(b j*(m z*(cylScaledPartial j u z-(if j=1 then a*u z else 0))))=
        b j*(cylScaledPartial j u z-(if j=1 then a*u z else 0)) := by
      calc
        _=(Real.exp (f z)*m z)*(b j*(cylScaledPartial j u z-(if j=1 then a*u z else 0))):=by ring
        _=_:=by rw [hprod,one_mul]
    simp only [hed]
    have heq:Real.exp (f z)*(cylSquarePotential μ X z*(m z*u z))=cylSquarePotential μ X z*u z := by
      calc
        _=(Real.exp (f z)*m z)*(cylSquarePotential μ X z*u z):=by ring
        _=_:=by rw [hprod,one_mul]
    rw [heq]
  have hb(j:I):|b j|≤5*C^2 := by
    unfold b
    calc
      _≤∑ i:I,|P i j*cylScaledPartial i L z|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ _ :I,C^2:=Finset.sum_le_sum fun i _=>by
        rw [abs_mul,pow_two]
        exact mul_le_mul (hP i j) (hL i) (abs_nonneg _) (by linarith)
      _=_:=by norm_num [I]
  have hq:|-cylSquarePotential μ X z|≤5*C^2 := by
    rw [abs_neg]
    exact hpot.trans (by nlinarith [sq_nonneg (C-1)])
  rw [hrem]
  have h:=scaled_firstOrder_conjugated_bound (b:=b) (v:=fun i=>cylScaledPartial i u z)
    (q:= -cylSquarePotential μ X z) (u:=u z) (a:=a) (C:=5*C^2) (by positivity) ha hb hq
  simpa only [neg_mul,sub_eq_add_neg] using h

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
