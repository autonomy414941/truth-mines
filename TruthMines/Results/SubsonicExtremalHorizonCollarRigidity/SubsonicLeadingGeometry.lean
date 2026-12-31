/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogMetric
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLeadingCommutator
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicParallelFrameGauge
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonAngularKillingChart

/-!
# The actual calibrated leading principal

The horizon value of the inverse scaled Gram matrix is identified
from its genuine first and second null jets. In the normalized
principal the radial column is exactly R+K−V, and subtracting its
outer square gives the leading tangential principal.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

variable {S:HorizonShell4} (c:NormalChart4 S)

lemma horizonSectionPoint_eq_chartHorizonPoint (z:E) :
    c.horizonSectionPoint z=c.chartHorizonPoint z := by
  have he:radialScale 0 z=z-z 1 • e 1 := eq_sub_of_add_eq (radialScale_add_self z)
  rw [horizonSectionPoint,chartHorizonPoint,he]


/-- Both true covariant leading coefficients in the actual chart,
expressed through the angular components of the calibrated drift. -/
theorem chartScaledCalibration_angular {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) :
    let Q:=c.angularMetric g z
    let K:=c.chartHorizonAngularVector k z
    (fun a=>c.chartScaledMixed g Γ z a)=Q*ᵥK ∧
      c.chartScaledLapse g Γ z=K⬝ᵥ(Q*ᵥK)-c.chartCalibration Γ z := by
  intro Q K
  let q:=c.chartHorizonPoint z
  have hq:=c.chartHorizonPoint_mem (hsub hz) hr
  have hK:c.chartAngularTangent z K=k q :=
    c.chartAngularTangent_forward (hsub hz) hr k (hg.tangent_k q hq.1)
  have hF (a:Fin 3) := c.chartScaledCalibration_all hg hΩ hU hsub htrans hz hr a
  have hW (a:Fin 3) : proj4 (fderiv ℝ c.spacetimeInverse z (e (angularIndex a)))=
      c.chartAngularTangent z (Pi.single a 1) := by
    have he:angularLift (Pi.single a (1:ℝ))=e (angularIndex a) := horizonAngular_basis a
    rw [←he,c.chartAngularTangent_inverse (hsub hz),proj4_embed4]
  have hsym (a b:Fin 3):Q a b=Q b a :=
    congrFun (congrFun (c.angularMetric_symmetric hg.toGaussianNullVacuumData4 (hsub hz)) b) a
  refine ⟨?_,?_⟩
  · funext a
    have h:= (hF a).1
    rw [c.horizonSectionPoint_eq_chartHorizonPoint,hW,←hK,
      c.chartAngularTangent_form hg.toGaussianNullVacuumData4 hΩ (hsub hz) hr] at h
    rw [h]
    change K⬝ᵥ(Q*ᵥPi.single a 1)=(Q*ᵥK) a
    simp only [dotProduct,Matrix.mulVec,Pi.single_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact Finset.sum_congr rfl fun b _=>by rw [hsym b a,mul_comm]
  · have h: c.chartScaledLapse g Γ z=sectionForm g q (k q) (k q)-Γ q := by
      have h:=(hF 0).2
      simpa only [c.horizonSectionPoint_eq_chartHorizonPoint] using h
    rw [h,←hK,c.chartAngularTangent_form hg.toGaussianNullVacuumData4 hΩ (hsub hz) hr]
    rw [show c.chartCalibration Γ z=Γ q by unfold chartCalibration q;rw [c.horizonSectionPoint_eq_chartHorizonPoint]]

/-- Smooth scaled normalization before the singular coordinate
generator is rescaled. -/
def chartScaledPrincipal (g:MetricField) (Γ:E4→ℝ) (z:E) : Matrix I I ℝ :=
  ((c.chartScaledBlock g Γ z)⁻¹ 1 1)⁻¹ • (c.chartScaledBlock g Γ z)⁻¹

def chartLogPrincipal (g:MetricField) (Γ:E4→ℝ) (sgn:ℝ) (z:E) : Matrix I I ℝ :=
  ((c.chartLogMetric g Γ sgn z)⁻¹ 1 1)⁻¹ • (c.chartLogMetric g Γ sgn z)⁻¹

lemma chartLogPrincipal_scaled {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U:Set E} {R:ℝ} (hR:0<R)
    (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {z:E} (hz:z∈c.chartLogDomain Γ U R) :
    c.chartLogPrincipal g Γ sgn z=Matrix.diagonal (logBasisScale z)*
      c.chartScaledPrincipal g Γ (c.chartAffineFromLog Γ sgn z)*Matrix.diagonal (logBasisScale z) := by
  unfold chartLogPrincipal
  rw [c.chartLogMetric_inverse hg hR hsub htrans hs hz]
  ext i j
  simp only [chartScaledPrincipal,Matrix.diagonal_mul,Matrix.mul_diagonal,logBasisScale,
    show (1:I)≠0 by decide,if_false,one_mul,mul_one,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The actual inverse at the horizon has radial-radial coefficient
1/Γ, and its normalized angular radial column is exactly K. -/
theorem chartScaledInverse_horizon {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) :
    let M:=(c.chartScaledBlock g Γ z)⁻¹
    let G:=c.chartCalibration Γ z
    let Q:=(c.angularMetric g z)⁻¹
    let K:=c.chartHorizonAngularVector k z
    M 1 1=G⁻¹ ∧
      M 0 0=0 ∧ M 0 1= -G⁻¹ ∧ M 1 0= -G⁻¹ ∧
      (∀ a:Fin 3,M 0 (angularIndex a)=0 ∧ M (angularIndex a) 0=0 ∧
        M (angularIndex a) 1=G⁻¹*K a ∧ M 1 (angularIndex a)=G⁻¹*K a) ∧
      ∀ a b:Fin 3,M (angularIndex a) (angularIndex b)=Q a b := by
  intro M G Q K
  have hG:0<G:=c.chartCalibration_pos hg hsub hz
  let γ:=c.angularMetric g z
  let b:=fun a=>c.chartScaledMixed g Γ z a
  have hcal:=c.chartScaledCalibration_angular hg hΩ hU hsub htrans hz hr
  change b=γ*ᵥK ∧ c.chartScaledLapse g Γ z=K⬝ᵥ(γ*ᵥK)-G at hcal
  have hdet:IsUnit γ.det:=(Matrix.isUnit_iff_isUnit_det _).mp
    (c.angularMetric_posDef hg.toGaussianNullVacuumData4 (hsub hz)).isUnit
  have hQ:(γ⁻¹)*(γ)=1:=Matrix.nonsing_inv_mul γ hdet
  have hraise:Q*ᵥb=K := by
    change γ⁻¹*ᵥb=K
    rw [hcal.1,Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec]
  have hQsym:Q.IsSymm :=
    (c.angularMetric_symmetric hg.toGaussianNullVacuumData4 (hsub hz)).inv
  have hraise' (a:Fin 3): (∑ j:Fin 3,Q a j*b j)=K a := congrFun hraise a
  have hraise'' (a:Fin 3): (∑ j:Fin 3,b j*Q j a)=K a := by
    rw [←hraise' a]
    exact Finset.sum_congr rfl fun j _=>by
      rw [show Q j a=Q a j from congrFun (congrFun hQsym a) j,mul_comm]
  have hraise''' (a:Fin 3): (∑ j:Fin 3,Q j a*b j)=K a := by
    rw [←hraise'' a]
    exact Finset.sum_congr rfl fun j _=>mul_comm _ _
  have hF: -c.chartScaledLapse g Γ z+∑ a:Fin 3,b a*K a=G := by
    rw [hcal.2,←hcal.1,dotProduct_comm]
    change -(∑ a:Fin 3,b a*K a-G)+_=_
    ring
  have hM:=c.chartScaledBlock_inverse hg hsub hz
  dsimp only at hM
  change M= _ at hM
  rw [hM]
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal]
  -- Finite index computation uses the literal Gaussian-null block.
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (-G)⁻¹*(-c.chartScaledLapse g Γ z+
      ∑ a:Fin 3,b a*(∑ j:Fin 3,Q a j*b j))*(-G)⁻¹=G⁻¹
    simp_rw [hraise']
    rw [hF]
    field_simp [hG.ne']
  · simp [gncBlockInvMat5]
  · change 1*1*(-G)⁻¹= -G⁻¹
    simp
  · change (-G)⁻¹*1*1= -G⁻¹
    simp
  · intro a
    fin_cases a <;> simp [gncBlockInvMat5,angularIndex,hraise',hraise'',hraise''',b,Q,G] <;> ring
  · intro a b'
    fin_cases a <;> fin_cases b' <;> simp [gncBlockInvMat5,angularIndex,Q]

/-- The leading radial coefficient is strictly positive at the true
horizon, including the axes. -/
lemma chartScaledInverse_radial_horizon_pos {Ω δ:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {U:Set E} {R:ℝ} (hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    (htrans:∀ s:ℝ,∀ x:E,x∈U↔HorizonShell4.vTranslationFlow s x∈U)
    {z:E} (hz:z∈radialCylinder U R) (hr:z 1=0) :
    0<(c.chartScaledBlock g Γ z)⁻¹ 1 1 := by
  rw [(c.chartScaledInverse_horizon hg hΩ hU hsub htrans hz hr).1]
  exact inv_pos.mpr (c.chartCalibration_pos hg hsub hz)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
