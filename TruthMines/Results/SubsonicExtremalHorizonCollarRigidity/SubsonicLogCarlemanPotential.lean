/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanDensityGeometry

/-!
# True scalar potentials in affine regularized coefficients

Both the scalar correction to radial square completion and the
commutator potential are calculated using the actual half
divergence of the real normalized radial column.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma cylDiv_density_congr {U:Set E} (ho:IsOpen U) {μ μ':E→ℝ} {X:E→E}
    (hμ:EqOn μ μ' U) {z:E} (hz:z∈U) :
    cylDiv μ X z=cylDiv μ' X z := by
  have he:(fun y=>Real.log (μ y))=ᶠ[𝓝 z](fun y=>Real.log (μ' y)) := by
    filter_upwards [ho.mem_nhds hz] with y hy
    rw [hμ hy]
  unfold cylDiv cylDirection
  simp_rw [D_congr_nhds he]

lemma cylDivergence_local_congr {U:Set E} (ho:IsOpen U)
    {μ μ':E→ℝ} {J J':MetricField} {u u':E→ℝ}
    (hμ:EqOn μ μ' U) (hJ:EqOn J J' U) (hu:EqOn u u' U) {z:E} (hz:z∈U) :
    cylDivergenceOperator μ J u z=cylDivergenceOperator μ' J' u' z := by
  have he:EqOn (cylFlux J u) (cylFlux J' u') U := by
    intro y hy
    have hu':u=ᶠ[𝓝 y]u':=by filter_upwards [ho.mem_nhds hy] with w hw;exact hu hw
    funext i
    simp [cylFlux,hJ hy,D_congr_nhds hu']
  unfold cylDivergenceOperator
  rw [cylDiv_congr ho (fun y hy=>he hy) hz,
    cylDiv_density_congr ho hμ hz]

lemma cylScaleMatrix_radialColumn (J:MetricField) :
    cylRadialColumn (cylScaleMatrix J)=cylScaleVector (cylRadialColumn J) := by
  funext z i
  simp [cylRadialColumn,cylScaleVector,cylScaleMatrix,NormalChart4.logBasisScale,
    show (1:I)≠0 by decide]

lemma cylScaleMatrix_tangential (J:MetricField) :
    cylTangentialPrincipal (cylScaleMatrix J)=cylScaleMatrix (cylTangentialPrincipal J) := by
  funext z
  ext i j
  simp [cylTangentialPrincipal,cylOuter,cylScaleMatrix,cylScaleVector,cylScaleMatrix_radialColumn,
    Matrix.sub_apply]
  ring

namespace NormalChart4

variable {S:HorizonShell4} (c:NormalChart4 S)

theorem regularSquarePotential_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {l:E→ℝ} {X:E→E}
    (hl:AllGeneratorFlat (radialCylinder U R) l)
    (hX:∀ i,AllGeneratorFlat (radialCylinder U R) (fun y=>X y i)) :
    AllGeneratorFlat (radialCylinder U R) (c.regularSquarePotential Γ l X) := by
  have ho:=radialCylinder_open hU R
  have hq:=c.regularHalfDiv_flat hg hU hsub hl hX
  unfold regularSquarePotential
  simp only [pow_two]
  exact (AllGeneratorFlat.sum ho univ (fun i _=>(hX i).mul ho
    (c.regularScaledDerivative_flat hg hU hsub hq i))).add ho (hq.mul ho hq)

theorem regularScaledFlux_log_comp {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    {J:MetricField} {u:E→ℝ} (hu:AllGeneratorFlat (radialCylinder U R) u)
    {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    cylScaledFlux (J∘c.chartAffineFromLog Γ sgn) (u∘c.chartAffineFromLog Γ sgn) z=
      c.regularScaledFlux Γ J u (c.chartAffineFromLog Γ sgn z) := by
  funext i
  unfold cylScaledFlux regularScaledFlux
  apply Finset.sum_congr rfl
  intro j _
  rw [show cylScaledPartial j (u∘c.chartAffineFromLog Γ sgn) z=
    c.regularScaledDerivative Γ j u (c.chartAffineFromLog Γ sgn z) from
      c.regularScaledIter_log_comp hg hR hU hsub htrans hs hu [j] hz]

/-- Exact real geometric potentials in the normalized log
cylinder. No boundedness of the unscaled metric entries is used. -/
theorem chartLogPotentials_eq {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    let μ:=c.chartSectionDensity g
    let X:=cylRadialColumn (c.chartLogPrincipal g Γ sgn)
    let J:=cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn)
    let Xr:=cylRadialColumn (c.chartScaledPrincipal g Γ)
    let Jr:=cylTangentialPrincipal (c.chartScaledPrincipal g Γ)
    let l:=fun y=>Real.log (μ y)
    let w:=c.chartAffineFromLog Γ sgn z
    cylSquarePotential μ X z=c.regularSquarePotential Γ l Xr w ∧
      cylDivergenceOperator μ J (cylHalfDiv μ X) z=c.regularCommPotential Γ l Xr Jr w := by
  intro μ X J Xr Jr l w
  let W:=c.chartLogDomain Γ U R
  let F:=c.chartAffineFromLog Γ sgn
  have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hXr(i:I):AllGeneratorFlat (radialCylinder U R) (fun y=>Xr y i):=
    c.chartScaledPrincipal_flat hg hΩ hU hsub hp i 1
  have hJr:=c.chartScaledTangential_flat hg hΩ hU hsub hp
  have hl:=c.chartSectionDensity_log_flat hg.toGaussianNullVacuumData4 hΩ hU hsub
  have hq:=c.regularHalfDiv_flat hg hU hsub hl hXr
  let qr:=c.regularHalfDiv Γ l Xr
  let μ':E→ℝ:=fun y=>Real.exp (l(F y))
  have hμ:EqOn μ μ' W := by
    intro y hy
    have hdom:=c.chartLogDomain_horizonDomain hR hsub hy
    unfold μ' l F μ
    rw [c.chartSectionDensity_log_comp hg.toGaussianNullVacuumData4 hΩ hdom,
      Real.exp_log (c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 hdom)]
  have hFull:EqOn (c.chartLogPrincipal g Γ sgn)
      (cylScaleMatrix (c.chartScaledPrincipal g Γ∘F)) W := by
    intro y hy
    rw [c.chartLogPrincipal_scaled hg hR hsub htrans hs hy]
    ext i j
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,cylScaleMatrix,F]
  have hX:EqOn X (cylScaleVector (Xr∘F)) W := by
    intro y hy
    have he:=hFull hy
    have h:=congrArg (fun M:Matrix I I ℝ=>fun i:I=>M i 1) he
    change X y=cylRadialColumn (cylScaleMatrix (c.chartScaledPrincipal g Γ∘F)) y at h
    rw [cylScaleMatrix_radialColumn] at h
    exact h
  have hJ:EqOn J (cylScaleMatrix (Jr∘F)) W := by
    intro y hy
    change cylTangentialPrincipal (c.chartLogPrincipal g Γ sgn) y=_
    unfold cylTangentialPrincipal
    rw [hFull hy]
    have he:=hX hy
    change _-cylOuter X y=_
    rw [show cylOuter X y=cylOuter (cylScaleVector (Xr∘F)) y by unfold cylOuter;rw [he]]
    have he':cylRadialColumn (cylScaleMatrix (c.chartScaledPrincipal g Γ∘F))=
        cylScaleVector (Xr∘F):=cylScaleMatrix_radialColumn _
    rw [←he']
    change cylTangentialPrincipal (cylScaleMatrix (c.chartScaledPrincipal g Γ∘F)) y=_
    rw [cylScaleMatrix_tangential]
    rfl
  have hhalf:EqOn (cylHalfDiv μ X) (qr∘F) W := by
    intro y hy
    unfold cylHalfDiv qr regularHalfDiv
    rw [cylDiv_congr ho (fun v hv=>hX hv) hy,cylDiv_density_congr ho hμ hy,
      c.regularScaledDiv_log_comp hg hR hU hsub htrans hs hl hXr hy]
    rfl
  have hpartial (i:I):D i (cylHalfDiv μ X) z=D i (qr∘F) z:=
    D_congr_nhds (by filter_upwards [ho.mem_nhds hz] with y hy;exact hhalf hy) i
  constructor
  · unfold cylSquarePotential regularSquarePotential cylDirection
    rw [hhalf hz]
    simp only [hX hz,cylScaleVector,hpartial,Function.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _=>by
      have he:=c.regularScaledIter_log_comp hg hR hU hsub htrans hs hq [i] hz
      change logBasisScale z i*D i (qr∘F) z=c.regularScaledDerivative Γ i qr w at he
      rw [mul_comm (logBasisScale z i),mul_assoc,he]
  · rw [cylDivergence_local_congr ho hμ hJ hhalf hz]
    unfold cylDivergenceOperator regularCommPotential
    rw [cylScaledFlux_eq]
    have he:EqOn (cylScaleVector (cylScaledFlux (Jr∘F) (qr∘F)))
        (cylScaleVector (c.regularScaledFlux Γ Jr qr∘F)) W := by
      intro y hy
      unfold cylScaleVector
      rw [c.regularScaledFlux_log_comp hg hR hU hsub htrans hs hq hy]
      rfl
    rw [cylDiv_congr ho (fun v hv=>he hv) hz,
      c.regularScaledDiv_log_comp hg hR hU hsub htrans hs hl
        (c.regularScaledFlux_flat hg hU hsub hJr hq) hz]
    rfl

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
