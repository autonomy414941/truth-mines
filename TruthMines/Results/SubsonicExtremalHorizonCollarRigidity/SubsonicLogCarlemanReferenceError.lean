/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanLeading
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanJets

/-!
# First-order errors of the true logarithmic principal and Lie principal

The horizon comparison is computed from the actual inverse block.
The difference extends through the horizon and vanishes there to
first order in the true radius. No comparison of divergent
unscaled entries is used.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma radialCylinder_subset_chartHorizonDomain {U:Set E} {R:ℝ}
    (hsub:radialCylinder U R⊆c.spacetimeDomain) :
    radialCylinder U R⊆c.chartHorizonDomain := by
  intro z hz
  change horizonProjectCLM z∈c.spacetimeDomain
  rw [←radialScale_zero_eq_horizonProject]
  exact hsub (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩)

lemma regularScaledDerivative_horizon_value {U:Set E} {R:ℝ} (hU:IsOpen U)
    {Γ:E4→ℝ} {f:E→ℝ} (hf:AllGeneratorFlat (radialCylinder U R) f)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) (i:I) :
    c.regularScaledDerivative Γ i f z=if i=0∨i=1 then 0 else D i f z := by
  by_cases hi:i=0
  · subst i
    have hflat:=((allGeneratorFlat_iff (radialCylinder_open hU R)).mp hf).2
    have hzero : D 1 (D 0 f) z = 0 := by simpa using hflat 1 z hz hr
    simp only [regularScaledDerivative,ite_true,true_or,radialDivision_horizon hr,hzero,mul_zero]
  · by_cases hj:i=1
    · subst i;simp [regularScaledDerivative,hr]
    · simp [regularScaledDerivative,hi,hj,hr]

lemma regularScaledDerivative_horizon_congr {U:Set E} {R:ℝ} (hU:IsOpen U)
    {Γ:E4→ℝ} {f h:E→ℝ}
    (hf:AllGeneratorFlat (radialCylinder U R) f)
    (hh:AllGeneratorFlat (radialCylinder U R) h)
    (he:∀ z∈radialCylinder U R,z 1=0→f z=h z)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) (i:I) :
    c.regularScaledDerivative Γ i f z=c.regularScaledDerivative Γ i h z := by
  rw [c.regularScaledDerivative_horizon_value hU hf hz hr,
    c.regularScaledDerivative_horizon_value hU hh hz hr]
  split
  · rfl
  · rename_i hi
    have ho:=radialCylinder_open hU R
    have hs:=((allGeneratorFlat_iff ho).mp hf).1
    have hs':=((allGeneratorFlat_iff ho).mp hh).1
    have hd:=D_tangent_zero ho (hs.sub hs') (fun y hy hr=>sub_eq_zero.mpr (he y hy hr))
      hz hr (fun e=>hi (Or.inr e))
    unfold D at hd
    rw [Coordinate.partialAlong_sub e
       ((hs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
       ((hs'.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))] at hd
    exact sub_eq_zero.mp hd

lemma chartLeadingScaledColumn_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain) (i:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartLeadingScaledColumn k z i) := by
  have ho:=radialCylinder_open hU R
  have hz:=c.radialCylinder_subset_chartHorizonDomain hsub
  have hK:AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartLeadingDrift k z i) :=
    allGeneratorFlat_of_stationary ho
      ((c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k) i).mono hz)
      (fun z hz=>c.chartLeadingDrift_D_zero (contDiffOn_pi.mpr hg.smooth_k)
        (c.radialCylinder_subset_chartHorizonDomain hsub hz) 0 i (Or.inl rfl))
  exact (AllGeneratorFlat.const ho (e 1 i)).add ho
    (hK.sub ho (AllGeneratorFlat.const ho (e 0 i)))

lemma chartLeadingAngularPrincipal_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain) (i j:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartLeadingAngularPrincipal g Γ z i j) := by
  have ho:=radialCylinder_open hU R
  have hs:ContDiffOn ℝ ∞ (fun z=>c.chartLeadingAngularPrincipal g Γ z i j) (radialCylinder U R) :=
    (c.chartLeadingAngularPrincipal_smooth hg i j).mono
      (c.radialCylinder_subset_chartHorizonDomain hsub)
  exact allGeneratorFlat_of_stationary ho hs (fun z hz=>D_zero_of_line_const
    (((hs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))) 0
    (fun s=>congrFun (congrFun (c.chartLeadingAngularPrincipal_shift hg hΩ
      (c.radialCylinder_subset_chartHorizonDomain hsub hz) s 0 (Or.inl rfl)) i) j))

lemma chartLeadingScaledTangential_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain) (i j:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartLeadingScaledTangential g Γ k z i j) := by
  have ho:=radialCylinder_open hU R
  have hB(a:I):AllGeneratorFlat (radialCylinder U R) (fun z=>(c.chartLeadingDrift k z-e 0) a) := by
    have h:AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartLeadingDrift k z a) :=
      allGeneratorFlat_of_stationary ho
        ((c.chartLeadingDrift_smooth (contDiffOn_pi.mpr hg.smooth_k) a).mono
          (c.radialCylinder_subset_chartHorizonDomain hsub))
        (fun z hz=>c.chartLeadingDrift_D_zero (contDiffOn_pi.mpr hg.smooth_k)
          (c.radialCylinder_subset_chartHorizonDomain hsub hz) 0 a (Or.inl rfl))
    exact h.sub ho (AllGeneratorFlat.const ho (e 0 a))
  exact (c.chartLeadingAngularPrincipal_flat hg hΩ hU hsub i j).sub ho
    ((hB i).mul ho (hB j))

/-- The actual regularized Lie principal has the same horizon
value as the regularized leading geometry. Its derivative terms
are genuine tangential derivatives of coinciding horizon values. -/
theorem chartRegularLie_horizon_congr {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) :
    c.regularScaledLie Γ (cylRadialColumn (c.chartScaledPrincipal g Γ))
      (cylTangentialPrincipal (c.chartScaledPrincipal g Γ)) z=
    c.regularScaledLie Γ (c.chartLeadingScaledColumn k)
      (c.chartLeadingScaledTangential g Γ k) z := by
  let X:=cylRadialColumn (c.chartScaledPrincipal g Γ)
  let J:=cylTangentialPrincipal (c.chartScaledPrincipal g Γ)
  let X0:=c.chartLeadingScaledColumn k
  let J0:=c.chartLeadingScaledTangential g Γ k
  have he(y:E) (hy:y∈radialCylinder U R) (hy0:y 1=0):X y=X0 y ∧ J y=J0 y:=
    c.chartScaledPrincipal_horizon_forms hg hΩ hU hsub htrans hy hy0
  have hX(i:I):AllGeneratorFlat (radialCylinder U R) (fun y=>X y i):=
    c.chartScaledPrincipal_flat hg hΩ hU hsub hp i 1
  have hJ:=c.chartScaledTangential_flat hg hΩ hU hsub hp
  have hX0:=c.chartLeadingScaledColumn_flat hg hU hsub
  have hJ0:=c.chartLeadingScaledTangential_flat hg hΩ hU hsub
  have hdX (a i:I):c.regularScaledDerivative Γ a (fun y=>X y i) z=
      c.regularScaledDerivative Γ a (fun y=>X0 y i) z :=
    c.regularScaledDerivative_horizon_congr hU (hX i) (hX0 i)
      (fun y hy hr=>congrFun (he y hy hr).1 i) hz hr a
  have hdJ (a i j:I):c.regularScaledDerivative Γ a (fun y=>J y i j) z=
      c.regularScaledDerivative Γ a (fun y=>J0 y i j) z :=
    c.regularScaledDerivative_horizon_congr hU (hJ i j) (hJ0 i j)
      (fun y hy hr=>congrFun (congrFun (he y hy hr).2 i) j) hz hr a
  ext i j
  change c.regularScaledLie Γ X J z i j=c.regularScaledLie Γ X0 J0 z i j
  unfold regularScaledLie
  simp [hdX,hdJ,(he z hz hr).1,(he z hz hr).2]

/-- Compact uniform error control for the genuine columns,
tangential principal and its affine Lie principal, relative to
their actual leading horizon counterparts. -/
theorem chartPrincipal_regular_errors {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆radialCylinder U R) (ls:Finset (List I)) :
    let X:=cylRadialColumn (c.chartScaledPrincipal g Γ)
    let J:=cylTangentialPrincipal (c.chartScaledPrincipal g Γ)
    let X0:=c.chartLeadingScaledColumn k
    let J0:=c.chartLeadingScaledTangential g Γ k
    let L:=c.regularScaledLie Γ X J
    let L0:=c.regularScaledLie Γ X0 J0
    ∃ C≥0,∀ i j l,l∈ls→∀ sgn,(sgn=1∨sgn= -1)→∀ z,
      z∈c.chartLogDomain Γ U R→c.chartAffineFromLog Γ sgn z∈K→
      |cylScaledIter l ((fun y=>X y i-X0 y i)∘c.chartAffineFromLog Γ sgn) z|≤C*Real.exp (-z 1) ∧
      |cylScaledIter l ((fun y=>J y i j-J0 y i j)∘c.chartAffineFromLog Γ sgn) z|≤C*Real.exp (-z 1) ∧
      |cylScaledIter l ((fun y=>L y i j-L0 y i j)∘c.chartAffineFromLog Γ sgn) z|≤C*Real.exp (-z 1) := by
  intro X J X0 J0 L L0
  let ho:=radialCylinder_open hU R
  have hX(i:I):AllGeneratorFlat (radialCylinder U R) (fun y=>X y i):=
    c.chartScaledPrincipal_flat hg hΩ hU hsub hp i 1
  have hJ:=c.chartScaledTangential_flat hg hΩ hU hsub hp
  have hX0:=c.chartLeadingScaledColumn_flat hg hU hsub
  have hJ0:=c.chartLeadingScaledTangential_flat hg hΩ hU hsub
  have hL:=c.regularScaledLie_flat hg hU hsub hX hJ
  have hL0:=c.regularScaledLie_flat hg hU hsub hX0 hJ0
  let f:Sum I (Sum (I×I) (I×I))→E→ℝ
    | .inl i=>fun y=>X y i-X0 y i
    | .inr (.inl (i,j))=>fun y=>J y i j-J0 y i j
    | .inr (.inr (i,j))=>fun y=>L y i j-L0 y i j
  have hf(a:Sum I (Sum (I×I) (I×I))):AllGeneratorFlat (radialCylinder U R) (f a) := by
    rcases a with i|⟨⟨i,j⟩|⟨i,j⟩⟩
    · exact (hX i).sub ho (hX0 i)
    · exact (hJ i j).sub ho (hJ0 i j)
    · exact (hL i j).sub ho (hL0 i j)
  have hz0 (a:Sum I (Sum (I×I) (I×I))) (z:E) (hz:z∈radialCylinder U R) (hr:z 1=0):f a z=0 := by
    have h:=c.chartScaledPrincipal_horizon_forms hg hΩ hU hsub htrans hz hr
    have h' := c.chartRegularLie_horizon_congr hg hΩ hU hsub htrans hp hz hr
    rcases a with i|⟨⟨i,j⟩|⟨i,j⟩⟩
    · exact sub_eq_zero.mpr (congrFun h.1 i)
    · exact sub_eq_zero.mpr (congrFun (congrFun h.2 i) j)
    · exact sub_eq_zero.mpr (congrFun (congrFun h' i) j)
  obtain ⟨C,hC,h⟩:=c.regularScaledIter_log_error hg hR hU hsub htrans hK hKW hf hz0 ls
  refine ⟨C,hC,?_⟩
  intro i j l hl sgn hs z hz hzK
  exact ⟨h (.inl i) l hl sgn hs z hz hzK,h (.inr (.inl (i,j))) l hl sgn hs z hz hzK,
    h (.inr (.inr (i,j))) l hl sgn hs z hz hzK⟩

end NormalChart4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
