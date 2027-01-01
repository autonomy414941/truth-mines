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
      · change G*M 1 1=_
        rw [h11]
        simp [e,hG.ne']
      · change G*M (angularIndex a) 1=_
        rw [(hK a).2.2.1]
        change G*(G⁻¹*K a)=e 1 (angularIndex a)+(angularLift K (angularIndex a)-e 0 (angularIndex a))
        have h0:angularIndex a≠0:=by
          intro h
          have hv:=congrArg Fin.val h
          change a.val+2=0 at hv
          omega
        have h1:angularIndex a≠1:=by
          intro h
          have hv:=congrArg Fin.val h
          change a.val+2=1 at hv
          omega
        rw [angularLift_angular]
        simp [e,h0,h1,hG.ne']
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
  have hK2:M 0 2=0 ∧ M 2 0=0 ∧ M 2 1=G⁻¹*K 0 ∧ M 1 2=G⁻¹*K 0:=hK 0
  have hK3:M 0 3=0 ∧ M 3 0=0 ∧ M 3 1=G⁻¹*K 1 ∧ M 1 3=G⁻¹*K 1:=hK 1
  have hK4:M 0 4=0 ∧ M 4 0=0 ∧ M 4 1=G⁻¹*K 2 ∧ M 1 4=G⁻¹*K 2:=hK 2
  have hQ22:M 2 2=Q 0 0:=hQ 0 0
  have hQ23:M 2 3=Q 0 1:=hQ 0 1
  have hQ24:M 2 4=Q 0 2:=hQ 0 2
  have hQ32:M 3 2=Q 1 0:=hQ 1 0
  have hQ33:M 3 3=Q 1 1:=hQ 1 1
  have hQ34:M 3 4=Q 1 2:=hQ 1 2
  have hQ42:M 4 2=Q 2 0:=hQ 2 0
  have hQ43:M 4 3=Q 2 1:=hQ 2 1
  have hQ44:M 4 4=Q 2 2:=hQ 2 2
  change G*M i j-(e 1 i+(angularLift K i-e 0 i))*(e 1 j+(angularLift K j-e 0 j))=
    angularPrincipalLift (G • Q) i j-(angularLift K i-e 0 i)*(angularLift K j-e 0 j)
  have hA22:angularPrincipalLift (G • Q) 2 2=G*Q 0 0:=rfl
  have hA23:angularPrincipalLift (G • Q) 2 3=G*Q 0 1:=rfl
  have hA24:angularPrincipalLift (G • Q) 2 4=G*Q 0 2:=rfl
  have hA32:angularPrincipalLift (G • Q) 3 2=G*Q 1 0:=rfl
  have hA33:angularPrincipalLift (G • Q) 3 3=G*Q 1 1:=rfl
  have hA34:angularPrincipalLift (G • Q) 3 4=G*Q 1 2:=rfl
  have hA42:angularPrincipalLift (G • Q) 4 2=G*Q 2 0:=rfl
  have hA43:angularPrincipalLift (G • Q) 4 3=G*Q 2 1:=rfl
  have hA44:angularPrincipalLift (G • Q) 4 4=G*Q 2 2:=rfl
  have hL2:angularLift K 2=K 0:=rfl
  have hL3:angularLift K 3=K 1:=rfl
  have hL4:angularLift K 4=K 2:=rfl
  fin_cases i <;> fin_cases j <;>
    simp [e,hL2,hL3,hL4,h00,h01,h10,h11,
      hK2.1,hK2.2.1,hK2.2.2.1,hK2.2.2.2,hK3.1,hK3.2.1,hK3.2.2.1,hK3.2.2.2,
      hK4.1,hK4.2.1,hK4.2.2.1,hK4.2.2.2,hQ22,hQ23,hQ24,hQ32,hQ33,hQ34,hQ42,hQ43,hQ44,
      hA22,hA23,hA24,hA32,hA33,hA34,hA42,hA43,hA44,hG.ne']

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
