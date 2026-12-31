/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanJets

/-!
# Regularized scaled divergence and scalar potential

The scaled-coordinate divergence keeps the density derivative and
the radial-generator scale. In the coordinate trace the scale
derivative is zero, since exp(t) belongs to the v slot.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def cylScaledDiv (μ:E→ℝ) (X:E→E) (z:E) : ℝ :=
  ∑ i:I, (cylScaledPartial i (fun y=>X y i) z+
    X z i*cylScaledPartial i (fun y=>Real.log (μ y)) z)

lemma cylScaledDiv_eq {U:Set E} (ho:IsOpen U) {X:E→E} {μ:E→ℝ}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun y=>X y i) U) {z:E} (hz:z∈U) :
    cylDiv μ (cylScaleVector X) z=cylScaledDiv μ X z := by
  have hD (i:I):D i (fun y=>cylScaleVector X y i) z=
      cylScaledPartial i (fun y=>X y i) z := by
    change D i (fun y=>NormalChart4.logBasisScale y i*X y i) z=_
    unfold D
    rw [Coordinate.partialAlong_mul e
      ((cylScale_smooth i).differentiable (by simp)).differentiableAt
      (((hX i).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))]
    change D i (fun y=>NormalChart4.logBasisScale y i) z*X z i+
      NormalChart4.logBasisScale z i*D i (fun y=>X y i) z=_
    rw [cylScale_D]
    have hdiag:cylStructure i i=0 := by
      by_cases hi:i=0
      · subst i;norm_num [cylStructure]
      · simp [cylStructure,hi]
    rw [hdiag]
    simp [cylScaledPartial]
  unfold cylDiv cylPlainDiv cylDirection cylScaledDiv
  simp_rw [hD]
  simp only [cylScaleVector,cylScaledPartial,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _=>by ring

def cylScaledFlux (J:MetricField) (u:E→ℝ) (z:E) : E :=
  fun i=>∑ j:I,J z i j*cylScaledPartial j u z

lemma cylScaledFlux_eq (J:MetricField) (u:E→ℝ) :
    cylFlux (cylScaleMatrix J) u=cylScaleVector (cylScaledFlux J u) := by
  funext z i
  simp only [cylFlux,cylScaleMatrix,cylScaleVector,cylScaledFlux,cylScaledPartial,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by ring

namespace NormalChart4

variable {S:HorizonShell4} (c:NormalChart4 S)

def regularScaledDiv (Γ:E4→ℝ) (l:E→ℝ) (X:E→E) (z:E) : ℝ :=
  ∑ i:I,(c.regularScaledDerivative Γ i (fun y=>X y i) z+
    X z i*c.regularScaledDerivative Γ i l z)

def regularScaledFlux (Γ:E4→ℝ) (J:MetricField) (u:E→ℝ) (z:E) : E :=
  fun i=>∑ j:I,J z i j*c.regularScaledDerivative Γ j u z

def regularHalfDiv (Γ:E4→ℝ) (l:E→ℝ) (X:E→E) (z:E) : ℝ :=
  (1/2:ℝ)*c.regularScaledDiv Γ l X z

def regularSquarePotential (Γ:E4→ℝ) (l:E→ℝ) (X:E→E) (z:E) : ℝ :=
  (∑ i:I,X z i*c.regularScaledDerivative Γ i (c.regularHalfDiv Γ l X) z)+
    (c.regularHalfDiv Γ l X z)^2

def regularCommPotential (Γ:E4→ℝ) (l:E→ℝ) (X:E→E) (J:MetricField) (z:E) : ℝ :=
  c.regularScaledDiv Γ l (c.regularScaledFlux Γ J (c.regularHalfDiv Γ l X)) z

theorem regularScaledDiv_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {l:E→ℝ} {X:E→E}
    (hl:AllGeneratorFlat (radialCylinder U R) l)
    (hX:∀ i,AllGeneratorFlat (radialCylinder U R) (fun y=>X y i)) :
    AllGeneratorFlat (radialCylinder U R) (c.regularScaledDiv Γ l X) := by
  have ho:=radialCylinder_open hU R
  unfold regularScaledDiv
  exact AllGeneratorFlat.sum ho univ (fun i _=>
    (c.regularScaledDerivative_flat hg hU hsub (hX i) i).add ho
      ((hX i).mul ho (c.regularScaledDerivative_flat hg hU hsub hl i)))

theorem regularScaledFlux_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {J:MetricField} {u:E→ℝ}
    (hJ:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun y=>J y i j))
    (hu:AllGeneratorFlat (radialCylinder U R) u) (i:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.regularScaledFlux Γ J u z i) := by
  have ho:=radialCylinder_open hU R
  exact AllGeneratorFlat.sum ho univ (fun j _=>
    (hJ i j).mul ho (c.regularScaledDerivative_flat hg hU hsub hu j))

theorem regularHalfDiv_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {l:E→ℝ} {X:E→E} (hl:AllGeneratorFlat (radialCylinder U R) l)
    (hX:∀ i,AllGeneratorFlat (radialCylinder U R) (fun y=>X y i)) :
    AllGeneratorFlat (radialCylinder U R) (c.regularHalfDiv Γ l X) :=
  (AllGeneratorFlat.const (radialCylinder_open hU R) (1/2)).mul (radialCylinder_open hU R)
    (c.regularScaledDiv_flat hg hU hsub hl hX)

theorem regularCommPotential_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {l:E→ℝ} {X:E→E} {J:MetricField} (hl:AllGeneratorFlat (radialCylinder U R) l)
    (hX:∀ i,AllGeneratorFlat (radialCylinder U R) (fun y=>X y i))
    (hJ:∀ i j,AllGeneratorFlat (radialCylinder U R) (fun y=>J y i j)) :
    AllGeneratorFlat (radialCylinder U R) (c.regularCommPotential Γ l X J) :=
  c.regularScaledDiv_flat hg hU hsub hl
    (c.regularScaledFlux_flat hg hU hsub hJ (c.regularHalfDiv_flat hg hU hsub hl hX))

theorem regularScaledDiv_log_comp {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R) (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    {l:E→ℝ} {X:E→E} (hl:AllGeneratorFlat (radialCylinder U R) l)
    (hX:∀ i,AllGeneratorFlat (radialCylinder U R) (fun y=>X y i))
    {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    cylDiv (fun y=>Real.exp (l (c.chartAffineFromLog Γ sgn y)))
      (cylScaleVector (X∘c.chartAffineFromLog Γ sgn)) z=
      c.regularScaledDiv Γ l X (c.chartAffineFromLog Γ sgn z) := by
  have ho:=c.chartLogDomain_open hg.smooth_Γ hR hU hsub
  have hF:=c.chartAffineFromLog_smooth hg.smooth_Γ hR hsub sgn
  have hsm (i:I):ContDiffOn ℝ ∞ (fun y=>X (c.chartAffineFromLog Γ sgn y) i)
      (c.chartLogDomain Γ U R) :=
    ((allGeneratorFlat_iff (radialCylinder_open hU R)).mp (hX i)).1.comp
      (hF.mono fun _ hy=>hy.1) (fun _ hy=>c.chartAffineFromLog_maps hg hR hsub htrans hs hy)
  rw [cylScaledDiv_eq (X:=X∘c.chartAffineFromLog Γ sgn) ho hsm hz]
  have hlog:(fun y=>Real.log (Real.exp (l (c.chartAffineFromLog Γ sgn y))))=
      l∘c.chartAffineFromLog Γ sgn := funext fun y=>Real.log_exp _
  unfold cylScaledDiv regularScaledDiv
  simp only [hlog,Function.comp_apply]
  exact Finset.sum_congr rfl fun i _=>by
    have h1:=c.regularScaledIter_log_comp hg hR hU hsub htrans hs (hX i) [i] hz
    have h2:=c.regularScaledIter_log_comp hg hR hU hsub htrans hs hl [i] hz
    change cylScaledPartial i (fun y=>X (c.chartAffineFromLog Γ sgn y) i) z=_ at h1
    change cylScaledPartial i (l∘c.chartAffineFromLog Γ sgn) z=_ at h2
    rw [h1,h2]
    rfl

end NormalChart4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
