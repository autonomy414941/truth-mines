/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogCarlemanScaledLie
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLeadingKilling
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPrincipalEnergyBounds

/-!
# The true normalized principal and its horizon value
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

def angularPrincipalLift (Q:Matrix (Fin 3) (Fin 3) ℝ) : Matrix I I ℝ :=
  fun i j=>Fin.cases 0 (fun i'=>Fin.cases 0 (fun a=>
    Fin.cases 0 (fun j'=>Fin.cases 0 (fun b=>Q a b) j') j) i') i

@[simp] lemma angularPrincipalLift_left_zero (Q:Matrix (Fin 3) (Fin 3) ℝ) (i:I) :
    angularPrincipalLift Q 0 i=0 := rfl
@[simp] lemma angularPrincipalLift_left_one (Q:Matrix (Fin 3) (Fin 3) ℝ) (i:I) :
    angularPrincipalLift Q 1 i=0 := rfl
@[simp] lemma angularPrincipalLift_right_zero (Q:Matrix (Fin 3) (Fin 3) ℝ) (i:I) :
    angularPrincipalLift Q i 0=0 := by
  refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun _=>rfl) j
@[simp] lemma angularPrincipalLift_right_one (Q:Matrix (Fin 3) (Fin 3) ℝ) (i:I) :
    angularPrincipalLift Q i 1=0 := by
  refine Fin.cases rfl (fun j=>?_) i
  exact Fin.cases rfl (fun _=>rfl) j
@[simp] lemma angularPrincipalLift_entry (Q:Matrix (Fin 3) (Fin 3) ℝ) (a b:Fin 3) :
    angularPrincipalLift Q (angularIndex a) (angularIndex b)=Q a b := rfl

namespace NormalChart4

variable {S:HorizonShell4} (c:NormalChart4 S)

def chartLeadingAngularPrincipal (g:MetricField) (Γ:E4→ℝ) (z:E) : Matrix I I ℝ :=
  angularPrincipalLift (c.chartHorizonGamma Γ z • (c.chartHorizonAngularMetric g z)⁻¹)

def chartLeadingScaledColumn (k:E4→E4) (z:E) : E :=
  e 1 + (c.chartLeadingDrift k z-e 0)

def chartLeadingScaledTangential (g:MetricField) (Γ:E4→ℝ) (k:E4→E4) (z:E) : Matrix I I ℝ :=
  c.chartLeadingAngularPrincipal g Γ z-cylOuter (fun y=>c.chartLeadingDrift k y-e 0) z

theorem chartScaledPrincipal_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1) (i j:I) :
    AllGeneratorFlat (radialCylinder U R) (fun z=>c.chartScaledPrincipal g Γ z i j) := by
  have ho:=radialCylinder_open hU R
  have hI:=allGeneratorFlat_matrix_inverse ho (c.chartScaledBlock_allGeneratorFlat hg hΩ hU hsub)
    (fun z hz=>(c.chartScaledBlock_det_neg hg hsub hz).ne)
  exact ((hI 1 1).inv ho (fun z hz=>(hp z hz).ne')).mul ho (hI i j)

theorem chartScaledTangential_flat {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (hp:∀ z∈radialCylinder U R,0<(c.chartScaledBlock g Γ z)⁻¹ 1 1) (i j:I) :
    AllGeneratorFlat (radialCylinder U R)
      (fun z=>cylTangentialPrincipal (c.chartScaledPrincipal g Γ) z i j) :=
  let h:=c.chartScaledPrincipal_flat hg hΩ hU hsub hp
  let ho:=radialCylinder_open hU R
  (h i j).sub ho ((h i 1).mul ho (h j 1))

/-- Both genuine scaled coefficients agree at radius zero with the
leading angular inverse and drift of the calibrated metric. -/
theorem chartScaledPrincipal_horizon_forms {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) :
    cylRadialColumn (c.chartScaledPrincipal g Γ) z=c.chartLeadingScaledColumn k z ∧
      cylTangentialPrincipal (c.chartScaledPrincipal g Γ) z=c.chartLeadingScaledTangential g Γ k z := by
  let G:=c.chartCalibration Γ z
  let Q:=(c.angularMetric g z)⁻¹
  let K:=c.chartHorizonAngularVector k z
  let M:=(c.chartScaledBlock g Γ z)⁻¹
  have hG:0<G:=c.chartCalibration_pos hg hsub hz
  have h:=c.chartScaledInverse_horizon hg hΩ hU hsub htrans hz hr
  change M 1 1=G⁻¹ ∧ M 0 0=0 ∧ M 0 1= -G⁻¹ ∧ M 1 0= -G⁻¹ ∧
    (∀ a:Fin 3,M 0 (angularIndex a)=0 ∧ M (angularIndex a) 0=0 ∧
      M (angularIndex a) 1=G⁻¹*K a ∧ M 1 (angularIndex a)=G⁻¹*K a) ∧
    ∀ a b:Fin 3,M (angularIndex a) (angularIndex b)=Q a b at h
  obtain ⟨h11,h00,h01,h10,hK,hQ⟩:=h
  have hN (i j:I):c.chartScaledPrincipal g Γ z i j=G*M i j:=by
    change (M 1 1)⁻¹*M i j=_
    rw [h11,inv_inv]
  have hC:cylRadialColumn (c.chartScaledPrincipal g Γ) z=c.chartLeadingScaledColumn k z := by
    funext i
    change c.chartScaledPrincipal g Γ z i 1=e 1 i+
      (angularLift K i-e 0 i)
    rw [hN]
    refine Fin.cases ?_ (fun i'=>?_) i
    · rw [h01]
      simp [e,hG.ne']
    · refine Fin.cases ?_ (fun a=>?_) i'
      · rw [h11]
        simp [e,hG.ne']
      · change G*M (angularIndex a) 1=_
        rw [(hK a).2.2.1]
        simp [e,angularIndex,hG.ne']
        field_simp [hG.ne']
  refine ⟨hC,?_⟩
  have hγ:c.chartHorizonAngularMetric g z=c.angularMetric g z := by
    simp [chartHorizonAngularMetric,hr]
  have hΓ:c.chartHorizonGamma Γ z=G := by
    unfold chartHorizonGamma G chartCalibration
    rw [c.horizonSectionPoint_eq_chartHorizonPoint]
  unfold cylTangentialPrincipal chartLeadingScaledTangential
  rw [show cylOuter (cylRadialColumn (c.chartScaledPrincipal g Γ)) z=
    cylOuter (c.chartLeadingScaledColumn k) z by unfold cylOuter;rw [hC]]
  ext i j
  simp only [Matrix.sub_apply,hN,chartLeadingAngularPrincipal,hγ,hΓ,cylOuter,
    chartLeadingScaledColumn,chartLeadingDrift]
  fin_cases i <;> fin_cases j <;>
    simp [e,angularIndex,h00,h01,h10,h11,hK,hQ,K,Q,Matrix.smul_apply,smul_eq_mul,hG.ne'] <;>
      field_simp [hG.ne'] <;> ring

lemma chartLogPrincipal_radial_one {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1)
    {z:E} (hz:z∈c.chartLogDomain Γ U R)
    (hp:0<(c.chartScaledBlock g Γ (c.chartAffineFromLog Γ sgn z))⁻¹ 1 1) :
    c.chartLogPrincipal g Γ sgn z 1 1=1 := by
  rw [c.chartLogPrincipal_scaled hg hR hsub htrans hs hz]
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal,logBasisScale,chartScaledPrincipal,
    show (1:I)≠0 by decide,hp.ne']

end NormalChart4

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
