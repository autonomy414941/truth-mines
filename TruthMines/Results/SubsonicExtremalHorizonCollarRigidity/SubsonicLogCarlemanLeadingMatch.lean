/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanReferenceError

/-!
# Identification of the regular leading Lie coefficients

The affine regularization reproduces the logarithmic leading
commutator at radius zero. The comparison field is the actual
angular drift and the generator, with no fictitious commuting
frame.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartLeadingScaledColumn_scale (k:E4→E4) :
    cylScaleVector (c.chartLeadingScaledColumn k)=c.chartLeadingLogColumn k := by
  funext z i
  fin_cases i <;>
    simp [cylScaleVector,chartLeadingScaledColumn,chartLeadingLogColumn,logBasisScale,
      chartLeadingDrift,cylScaledGenerator,e,angularLift]

lemma chartLeadingScaledTangential_scale (g:MetricField) (Γ:E4→ℝ) (k:E4→E4) :
    cylScaleMatrix (c.chartLeadingScaledTangential g Γ k)=c.chartLeadingLogTangential g Γ k := by
  funext z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cylScaleMatrix,chartLeadingScaledTangential,chartLeadingLogTangential,logBasisScale,
      chartLeadingAngularPrincipal,chartLeadingDrift,cylScaledGenerator,cylOuter,
      e,angularLift,Matrix.sub_apply]

lemma chartLeadingScaledColumn_radial_shift (k:E4→E4) (s:ℝ) (z:E) :
    c.chartLeadingScaledColumn k (z+s • e 1)=c.chartLeadingScaledColumn k z := by
  unfold chartLeadingScaledColumn
  rw [c.chartLeadingDrift_shift k s z 1 (Or.inr rfl)]

lemma chartLeadingScaledTangential_radial_shift {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {z:E} (hz:z∈c.chartHorizonDomain) (s:ℝ) :
    c.chartLeadingScaledTangential g Γ k (z+s • e 1)=c.chartLeadingScaledTangential g Γ k z := by
  unfold chartLeadingScaledTangential
  rw [c.chartLeadingAngularPrincipal_shift hg hΩ hz s 1 (Or.inr rfl)]
  congr 1
  ext i j
  change (c.chartLeadingDrift k (z+s • e 1)-e 0) i * (c.chartLeadingDrift k (z+s • e 1)-e 0) j = _
  rw [c.chartLeadingDrift_shift k s z 1 (Or.inr rfl)]
  rfl

def chartLeadingScaledLieField (k:E4→E4) (z:E) : Matrix I I ℝ :=
  cylMixedOuter (fun _=>e 0) (fun y=>c.chartLeadingDrift k y-e 0) z+
    cylMixedOuter (fun y=>c.chartLeadingDrift k y-e 0) (fun _=>e 0) z

theorem chartLeadingRegularLie_horizon {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) :
    c.regularScaledLie Γ (c.chartLeadingScaledColumn k) (c.chartLeadingScaledTangential g Γ k) z=
      c.chartLeadingScaledLieField k z := by
  let X:=c.chartLeadingScaledColumn k
  let J:=c.chartLeadingScaledTangential g Γ k
  let ho:=radialCylinder_open hU R
  have hdom:=c.radialCylinder_subset_chartHorizonDomain hsub hz
  have hX:=c.chartLeadingScaledColumn_flat hg hU hsub
  have hJ:=c.chartLeadingScaledTangential_flat hg hΩ hU hsub
  have hXs(i:I):ContDiffOn ℝ ∞ (fun y=>X y i) (radialCylinder U R):=
    ((allGeneratorFlat_iff ho).mp (hX i)).1
  have hJs(i j:I):ContDiffOn ℝ ∞ (fun y=>J y i j) (radialCylinder U R):=
    ((allGeneratorFlat_iff ho).mp (hJ i j)).1
  have hsc(i:I):logBasisScale z i=1:=by unfold logBasisScale;split <;> simp [hr]
  have h1X(i:I):D 1 (fun y=>X y i) z=0 := D_zero_of_line_const
    (((hXs i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) 1
    (fun s=>congrFun (c.chartLeadingScaledColumn_radial_shift k s z) i)
  have h1J(i j:I):D 1 (fun y=>J y i j) z=0 := D_zero_of_line_const
    (((hJs i j).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)) 1
    (fun s=>congrFun (congrFun (c.chartLeadingScaledTangential_radial_shift hg hΩ hdom s) i) j)
  have hd {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f) (h1:D 1 f z=0) (i:I) :
      c.regularScaledDerivative Γ i f z=cylScaledPartial i f z := by
    have h0:D 0 f z=0:=((allGeneratorFlat_iff ho).mp hf).2 0 z hz hr
    rw [c.regularScaledDerivative_horizon_value hU hf hz hr]
    unfold cylScaledPartial
    rw [hsc,one_mul]
    split
    · rename_i h
      rcases h with rfl|rfl
      · rw [h0]
      · rw [h1]
    · rfl
  have hs:c.regularScaledLie Γ X J z=cylScaledLie X J z := by
    ext i j
    unfold regularScaledLie cylScaledLie
    change (∑ a:I,X z a*(c.regularScaledDerivative Γ a (fun y=>J y i j) z+(cylStructure a i+cylStructure a j)*J z i j)) -
      (∑ a:I,((c.regularScaledDerivative Γ a (fun y=>X y i) z+cylStructure a i*X z i)*J z a j+J z i a*(c.regularScaledDerivative Γ a (fun y=>X y j) z+cylStructure a j*X z j))) =
      (∑ a:I,X z a*(cylScaledPartial a (fun y=>J y i j) z+(cylStructure a i+cylStructure a j)*J z i j)) -
      (∑ a:I,((cylScaledPartial a (fun y=>X y i) z+cylStructure a i*X z i)*J z a j+J z i a*(cylScaledPartial a (fun y=>X y j) z+cylStructure a j*X z j)))
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      have hD := hd (f:=fun y=>J y i j) (hJ i j) (h1J i j) a
      rw [hD]
    · apply Finset.sum_congr rfl
      intro a _
      have hDi := hd (f:=fun y=>X y i) (hX i) (h1X i) a
      have hDj := hd (f:=fun y=>X y j) (hX j) (h1X j) a
      rw [hDi,hDj]
  have hLie:=cylScaledLie_eq ho hXs hJs hz
  have he:cylScaleMatrix (cylScaledLie X J) z=cylScaledLie X J z := by
    ext i j
    simp [cylScaleMatrix,hsc]
  rw [he,c.chartLeadingScaledColumn_scale,c.chartLeadingScaledTangential_scale] at hLie
  rw [hs,←hLie,c.chartLeadingLogTangential_commutator hg hΩ hdom]
  ext i j
  simp [chartLeadingScaledLieField,cylMixedOuter,cylScaledGenerator,hr]

lemma chartLeadingScaledLieField_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain) (i j:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartLeadingScaledLieField k z i j) := by
  have ho:=radialCylinder_open hU R
  have hB(a:I):AllGeneratorFlat (radialCylinder U R) (fun z=>(c.chartLeadingDrift k z-e 0) a) := by
    have h:AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartLeadingScaledColumn k z a):=
      c.chartLeadingScaledColumn_flat hg hU hsub a
    exact (h.sub ho (AllGeneratorFlat.const ho (e 1 a))).congr ho (fun z _=>by
      change e 1 a+(c.chartLeadingDrift k z-e 0) a-e 1 a=_
      ring)
  exact ((AllGeneratorFlat.const ho (e 0 i)).mul ho (hB j)).add ho
    ((hB i).mul ho (AllGeneratorFlat.const ho (e 0 j)))

/-- The genuine scaled Lie principal has uniformly vanishing
error relative to the explicit leading mixed angular-generator
commutator on every compact affine strip. -/
theorem chartPrincipal_leadingLie_log_error {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) (ls:Finset (List I)) :
    let X:=cylRadialColumn (c.chartScaledPrincipal g Γ)
    let J:=cylTangentialPrincipal (c.chartScaledPrincipal g Γ)
    let L:=c.regularScaledLie Γ X J
    let L0:=c.chartLeadingScaledLieField k
    ∃ C≥0,∀ i j l,l∈ls→∀ sgn,(sgn=1∨sgn= -1)→∀ z,
      z∈c.chartLogDomain Γ U R→c.chartAffineFromLog Γ sgn z∈K→
      |cylScaledIter l ((fun y=>L y i j-L0 y i j)∘c.chartAffineFromLog Γ sgn) z|≤C*Real.exp (-z 1) := by
  intro X J L L0
  have hX(i:I):AllGeneratorFlat (radialCylinder U R) (fun y=>X y i):=
    c.chartScaledPrincipal_flat hg hΩ hU hsub hp i 1
  have hJ:=c.chartScaledTangential_flat hg hΩ hU hsub hp
  have hL:=c.regularScaledLie_flat hg hU hsub hX hJ
  have hL0:=c.chartLeadingScaledLieField_flat hg hU hsub
  let f:(I×I)→E→ℝ:=fun a y=>L y a.1 a.2-L0 y a.1 a.2
  have hf(a:I×I):AllGeneratorFlat (radialCylinder U R) (f a) :=
    (hL a.1 a.2).sub (radialCylinder_open hU R) (hL0 a.1 a.2)
  have hz0(a:I×I) (z:E) (hz:z∈radialCylinder U R) (hr:z 1=0):f a z=0 := by
    have h: L z=L0 z := (c.chartRegularLie_horizon_congr hg hΩ hU hsub htrans hp hz hr).trans
      (c.chartLeadingRegularLie_horizon hg hΩ hU hsub hz hr)
    exact sub_eq_zero.mpr (congrFun (congrFun h a.1) a.2)
  obtain ⟨C,hC,h⟩:=c.regularScaledIter_log_error hg hR hU hsub htrans hK hKW hf hz0 ls
  exact ⟨C,hC,fun i j l hl sgn hs z hz hzK=>h (i,j) l hl sgn hs z hz hzK⟩

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
