/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanAbsorption
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanLocalGeometry
public import Mathlib.Algebra.Ring.Periodic

/-!
# Local integration of the true normalized scalar wave

Period reduction uses only the exact common generator period.
Auxiliary global coefficients agree on an open neighborhood of
the compact spatial support, including all derivatives in the wave.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

lemma cylCoeff_reduce_period {P:ℝ} (hP:0<P) (z:E) :
    ∃ z':E,z' 0∈Icc (0:ℝ) P ∧ proj4 z'=proj4 z ∧
      ∀ f:E→ℝ,CylCoeff P f→f z'=f z := by
  let n:=⌊z 0/P⌋
  let t:=z 0-(n:ℝ)*P
  have h1: (n:ℝ)≤z 0/P:=Int.floor_le _
  have h2: z 0/P<(n:ℝ)+1:=Int.lt_floor_add_one _
  have ht: t∈Icc (0:ℝ) P := by
    have hn: (n:ℝ)*P≤z 0:=(le_div_iff₀ hP).mp h1
    have hm: z 0<((n:ℝ)+1)*P:=(div_lt_iff₀ hP).mp h2
    exact ⟨by unfold t;linarith,by unfold t;nlinarith⟩
  refine ⟨embed4 t (proj4 z),?_,proj4_embed4 _ _,?_⟩
  · exact ht
  · intro f hf
    have hp:Function.Periodic (fun v=>f (embed4 v (proj4 z))) P:=fun v=>hf.periodic v (proj4 z)
    simpa only [embed4_proj4] using hp.sub_int_mul_eq (x:=z 0) n

lemma cylSkew_local_congr {W:Set E} (ho:IsOpen W) {μ μ':E→ℝ} {X X':E→E} {u u':E→ℝ}
    (hμ:EqOn μ μ' W) (hX:EqOn X X' W) (hu:EqOn u u' W) {z:E} (hz:z∈W) :
    cylSkewDerivative μ X u z=cylSkewDerivative μ' X' u' z := by
  unfold cylSkewDerivative cylHalfDiv
  rw [cylDiv_congr ho (fun y hy=>hX hy) hz,cylDiv_density_congr ho hμ hz,hu hz]
  congr 1
  unfold cylDirection
  rw [hX hz]
  exact Finset.sum_congr rfl fun i _=>by
    rw [D_congr_nhds (by filter_upwards [ho.mem_nhds hz] with y hy;exact hu hy)]

lemma cylSkewSquare_local_congr {W:Set E} (ho:IsOpen W) {μ μ':E→ℝ} {X X':E→E} {u u':E→ℝ}
    (hμ:EqOn μ μ' W) (hX:EqOn X X' W) (hu:EqOn u u' W) {z:E} (hz:z∈W) :
    cylSkewDerivative μ X (cylSkewDerivative μ X u) z=
      cylSkewDerivative μ' X' (cylSkewDerivative μ' X' u') z :=
  cylSkew_local_congr ho hμ hX (fun _ hy=>cylSkew_local_congr ho hμ hX hu hy) hz

def cylNormalizedPhysicalWave (μ:E→ℝ) (M:MetricField) (L u:E→ℝ) (z:E):ℝ :=
  cylDivergenceOperator μ M u z+cylDirection (cylFlux M u) L z

lemma cylNormalizedPhysicalWave_test {P:ℝ} {μ:E→ℝ} {M:MetricField} {L u:E→ℝ}
    (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z) (hM:∀ i j,CylCoeff P (fun z=>M z i j))
    (hL:CylCoeff P L) (hu:CylTest P u) : CylTest P (cylNormalizedPhysicalWave μ M L u) :=
  (hu.divOp hμ hpos hM).add (CylTest.sum univ fun i _=>
    (CylTest.sum univ fun j _=>(hu.coordinateDerivative j).coeff_mul (hM i j)).mul_coeff (hL.coordinateDerivative i))

lemma cylNormalizedPhysicalWave_congr {W:Set E} (ho:IsOpen W)
    {μ μ':E→ℝ} {M M':MetricField} {L L' u:E→ℝ}
    (hμ:EqOn μ μ' W) (hM:EqOn M M' W) (hL:EqOn L L' W) {z:E} (hz:z∈W) :
    cylNormalizedPhysicalWave μ M L u z=cylNormalizedPhysicalWave μ' M' L' u z := by
  unfold cylNormalizedPhysicalWave
  rw [cylDivergence_local_congr ho hμ hM (fun _ _=>rfl) hz]
  congr 1
  unfold cylDirection cylFlux
  rw [hM hz]
  exact Finset.sum_congr rfl fun i _=>by
    rw [D_congr_nhds (by filter_upwards [ho.mem_nhds hz] with y hy;exact hL hy)]

lemma cylPrincipalLie_coeff {P:ℝ} {X:E→E} {J:MetricField}
    (hX:∀ i,CylCoeff P (fun z=>X z i)) (hJ:∀ i j,CylCoeff P (fun z=>J z i j)) (i j:I) :
    CylCoeff P (fun z=>cylPrincipalLie X J z i j) := by
  refine ⟨contDiffOn_univ.mp (cylPrincipalLie_smooth isOpen_univ (fun a=>(hX a).smooth.contDiffOn)
    (fun a b=>(hJ a b).smooth.contDiffOn) i j),?_⟩
  intro v y
  change (∑ a:I,X (embed4 (v+P) y) a*D a (fun z=>J z i j) (embed4 (v+P) y))-
    (∑ a:I,(D a (fun z=>X z i) (embed4 (v+P) y)*J (embed4 (v+P) y) a j+
      J (embed4 (v+P) y) i a*D a (fun z=>X z j) (embed4 (v+P) y)))=_
  simp_rw [fun a=>(hX a).periodic v y,fun a b=>(hJ a b).periodic v y,
    fun a b d=>((hJ a b).coordinateDerivative d).periodic v y,
    fun a b=>((hX a).coordinateDerivative b).periodic v y]
  rfl

lemma cylCommPotential_coeff {P:ℝ} {μ:E→ℝ} {X:E→E} {J:MetricField}
    (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (hJ:∀ i j,CylCoeff P (fun z=>J z i j)) :
    CylCoeff P (cylDivergenceOperator μ J (cylHalfDiv μ X)) :=
  hμ.div hpos fun i=>CylCoeff.sum univ fun j _=>(hJ i j).mul ((hμ.halfDiv hpos hX).coordinateDerivative j)

lemma cylTest_zero_jet_on {W:Set E} (ho:IsOpen W) {u:E→ℝ} (hu:∀ z∈W,u z=0) :
    (∀ z∈W,∀ i:I,D i u z=0) ∧ (∀ z∈W,∀ i j:I,D i (D j u) z=0) := by
  have h1(z:E)(hz:z∈W)(i:I):D i u z=0:=D_const_on_open ho hu hz i
  exact ⟨h1,fun z hz i j=>D_const_on_open ho (fun y hy=>h1 y hy j) hz i⟩

lemma cylSkew_zero_jet_on {W:Set E} (ho:IsOpen W) {μ:E→ℝ} {X:E→E} {u:E→ℝ}
    (hu:∀ z∈W,u z=0) :∀ z∈W,cylSkewDerivative μ X u z=0 := by
  intro z hz
  unfold cylSkewDerivative cylDirection
  simp [hu z hz,fun i=>D_const_on_open ho hu hz i]

lemma cylDivergence_zero_jet_on {W:Set E} (ho:IsOpen W) {μ:E→ℝ} {M:MetricField} {u:E→ℝ}
    (hu:∀ z∈W,u z=0) :∀ z∈W,cylDivergenceOperator μ M u z=0 := by
  have hF(z:E)(hz:z∈W)(i:I):cylFlux M u z i=0 := by
    change (∑ j:I,M z i j*D j u z)=0
    simp [fun j=>D_const_on_open ho hu hz j]
  intro z hz
  unfold cylDivergenceOperator cylDiv cylDirection cylPlainDiv
  simp [fun i=>hF z hz i,fun i j=>D_const_on_open ho (fun y hy=>hF y hy i) hz j]

lemma coordinateScalarWave_zero_on {W:Set E} (ho:IsOpen W) {M:MetricField} {u:E→ℝ}
    (hu:∀ z∈W,u z=0) :∀ z∈W,coordinateScalarWave M u z=0 := by
  intro z hz
  obtain ⟨h1,h2⟩:=cylTest_zero_jet_on ho hu
  unfold coordinateScalarWave
  simp [h1 z hz,h2 z hz]

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartLog_full_energy_bound {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R)
    {a C c₀:ℝ} (ha:1≤a) (hC:1≤C) (hc:0<c₀) (u:E→ℝ)
    (hP:∀ i j:I,|c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z) i j|≤C)
    (hq:|cylHalfDiv (c.chartSectionDensity g) (cylRadialColumn (c.chartLogPrincipal g Γ sgn)) z|≤C)
    (hG:c₀*(∑ i:Fin 3,(D (angularIndex i) u z)^2)≤cylQuadratic (c.chartLeadingAngularPrincipal g Γ) u z)
    (hp:0<(c.chartScaledBlock g Γ (c.chartAffineFromLog Γ sgn z))⁻¹ 1 1) :
    let Dm:=cylSkewDerivative (c.chartSectionDensity g) (cylRadialColumn (c.chartLogPrincipal g Γ sgn)) u z
    let G:=cylQuadratic (c.chartLeadingAngularPrincipal g Γ) u z
    (∑ i:I,(cylScaledPartial i u z)^2)+a^2*(u z)^2≤
      (2+3+15*C^2+3*C^2)*max 1 c₀⁻¹*(Dm^2+(Real.exp (z 1)*D 0 u z)^2+G+a^2*(u z)^2) := by
  intro Dm G
  let V:E:=fun i=>cylScaledPartial i u z
  let P:=c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z)
  let b:E:=fun i=>if i=1 then 0 else P i 1
  let q:=cylHalfDiv (c.chartSectionDensity g) (cylRadialColumn (c.chartLogPrincipal g Γ sgn)) z
  have hb(i:I):|b i|≤C:=by
    by_cases hi:i=1
    · simp [b,hi];linarith
    · simpa [b,hi] using hP i 1
  have hb1:b 1=0:=by simp [b]
  have hA(i:Fin 3):V (angularIndex i)=D (angularIndex i) u z := by
    have h0:angularIndex i≠(0:I):=by fin_cases i <;> decide
    simp [V,cylScaledPartial,logBasisScale,h0]
  have hG':c₀*(∑ i:Fin 3,(V (angularIndex i))^2)≤G:=by simpa only [hA] using hG
  have hD:Dm=V 1+(∑ i:I,b i*V i)+q*u z := by
    change cylDirection (cylRadialColumn (c.chartLogPrincipal g Γ sgn)) u z+q*u z=_
    unfold cylDirection
    rw [c.chartLogPrincipal_column_scale hg hR hsub htrans hs hz]
    have hP1:P 1 1=1:=by simp [P,chartScaledPrincipal,hp.ne']
    have he(i:I):cylScaleVector (cylRadialColumn (c.chartScaledPrincipal g Γ)∘c.chartAffineFromLog Γ sgn) z i*D i u z=
        (if i=1 then 1 else 0)*V i+b i*V i := by
      by_cases hi:i=1
      · subst i;simp [b,V,cylScaleVector,cylScaledPartial,logBasisScale,cylRadialColumn,show (1:I)≠0 by decide]
        simpa only [one_mul] using congrArg (fun t:ℝ=>t*D 1 u z) hP1
      · simp [b,V,cylScaleVector,cylScaledPartial,hi,cylRadialColumn,P];ring
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp [ite_mul]
  have h:=scaled_radial_energy_bound (b:=b) (v:=V) (D:=Dm) (G:=G) (q:=q) (u:=u z)
    hC hc ha hb hq hb1 hG' hD
  exact h

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
