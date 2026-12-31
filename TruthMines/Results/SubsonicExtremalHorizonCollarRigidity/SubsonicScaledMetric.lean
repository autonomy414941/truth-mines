/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.NormalChartRadialDivision
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonCalibratedChart
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonInvariantCalculus
import Mathlib.Tactic.NoncommRing

/-!
# Scaled Gaussian-null coefficients

Write the signed rescaled radial coordinate as (\rho=r/\Gamma).
The frame used here is `(Γ/r ∂v, -r ∂r, ∂A + r (∂A Γ)/Γ ∂r)`
in the original affine null coordinate chart. For negative (r),
the generator direction is reversed; both sides have the same
leading coefficient matrix. Its true Gram matrix extends smoothly
over the horizon by the actual radial division identities.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

local notation "GN" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockMat5
local notation "GNI" => TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockInvMat5

def horizonSectionPoint (z : E) : E4 := c.coord.symm (proj4 (radialScale 0 z))

def chartCalibration (Γ : E4→ℝ) (z : E) : ℝ := Γ (c.horizonSectionPoint z)

lemma horizonSectionPoint_mem {U : Set E} {R : ℝ}
    (hsub : radialCylinder U R⊆c.spacetimeDomain) {z : E} (hz : z∈radialCylinder U R) :
    c.horizonSectionPoint z∈S.crossSection := by
  have h := hsub (radialCylinder_scale_unit hz
    (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩))
  exact ⟨c.inverse_mem_shell h,(c.inverse_radius h).trans (by
    change radialScale 0 z 1=0
    simp)⟩

lemma chartCalibration_pos {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U : Set E} {R : ℝ}
    (hsub : radialCylinder U R⊆c.spacetimeDomain) {z : E} (hz : z∈radialCylinder U R) :
    0<c.chartCalibration Γ z := hg.pos_Γ _ (c.horizonSectionPoint_mem hsub hz)

lemma chartCalibration_smooth {Γ : E4→ℝ} (hΓ : ContDiffOn ℝ ∞ Γ S.U_shell)
    {U : Set E} {R : ℝ} (hsub : radialCylinder U R⊆c.spacetimeDomain) :
    ContDiffOn ℝ ∞ (c.chartCalibration Γ) (radialCylinder U R) := by
  have hs : ContDiff ℝ ∞ (radialScale 0 : E→E) :=
    radialScale_smooth.comp (contDiff_id.prodMk contDiff_const)
  exact hΓ.comp
    (c.smooth_inv.comp (contDiff_proj4.comp hs).contDiffOn (fun _ hz=>hsub
      (radialCylinder_scale_unit hz ⟨le_rfl,zero_le_one⟩)))
    (fun _ hz=>(c.horizonSectionPoint_mem hsub hz).1)

def chartScaledLapse (g : MetricField) (Γ : E4→ℝ) (z : E) : ℝ :=
  c.chartCalibration Γ z ^ 2 * radialDivision (radialDivision (fun y=>c.metric g y 0 0)) z

def chartScaledMixed (g : MetricField) (Γ : E4→ℝ) (z : E) (a : Fin 3) : ℝ :=
  c.chartCalibration Γ z * radialDivision (fun y=>c.metric g y 0 (angularIndex a)) z +
    D (angularIndex a) (c.chartCalibration Γ) z

def chartScaledFrame (Γ : E4→ℝ) (z : E) (i : I) : E :=
  if i=0 then (c.chartCalibration Γ z / z 1) • e 0
  else if i=1 then (-z 1) • e 1
  else e i+(z 1/c.chartCalibration Γ z*D i (c.chartCalibration Γ) z) • e 1

/-- The radial rescaling of an already established affine null
block with off-diagonal entry `-Γ`. -/
def chartScaledBlock (g : MetricField) (Γ : E4→ℝ) (z : E) : Matrix I I ℝ :=
  let d : I→ℝ := fun i=>if i=1 then -c.chartCalibration Γ z else 1
  Matrix.diagonal d * GN (c.chartScaledLapse g Γ z)
    (c.chartScaledMixed g Γ z) (c.angularMetric g z) * Matrix.diagonal d

lemma form_basis_pair (m : Matrix I I ℝ) (i j : I) :
    form m (e i) (e j)=m i j := by
  simp only [form,e,Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

-- The separate formulas follow directly from the radial row and
-- the already proved signed-radius division. Each uses only the
-- smooth true angular and lapse blocks.
theorem chartScaledBlock_is_gram {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U : Set E} {R : ℝ}
    (hU : IsOpen U) (hsub : radialCylinder U R⊆c.spacetimeDomain)
    {z : E} (hz : z∈radialCylinder U R) (hr : z 1≠0) :
    ∀ i j, c.chartScaledBlock g Γ z i j =
      form (c.metric g z) (c.chartScaledFrame Γ z i) (c.chartScaledFrame Γ z j) := by
  have hG := hg.toGaussianNullVacuumData4
  have hsym := c.metric_symmetric hG (hsub hz)
  have hrG (i : I) : c.metric g z 1 i=(e i) 0 := c.metric_radial_row hG (hsub hz) i
  have hGr (i : I) : c.metric g z i 1=(e i) 0 := by
    rw [show c.metric g z i 1=c.metric g z 1 i from congrFun (congrFun hsym 1) i]
    exact hrG i
  have hΓ := (c.chartCalibration_pos hg hsub hz).ne'
  obtain ⟨hb,_,hF⟩:=c.metric_radial_quotients hG hU hsub
  have hb' (a : Fin 3) : radialDivision (fun y=>c.metric g y 0 (angularIndex a)) z =
      c.metric g z 0 (angularIndex a)/z 1 :=
    (eq_div_iff_mul_eq hr).mpr (by linarith only [(hb a).2 z hz])
  have hF' : radialDivision (radialDivision (fun y=>c.metric g y 0 0)) z =
      c.metric g z 0 0/(z 1)^2 :=
    (eq_div_iff_mul_eq (pow_ne_zero _ hr)).mpr (by linarith only [hF z hz])
  have hb2 : radialDivision (fun y=>c.metric g y 0 2) z = c.metric g z 0 2/z 1 :=
    hb' 0
  have hb3 : radialDivision (fun y=>c.metric g y 0 3) z = c.metric g z 0 3/z 1 :=
    hb' 1
  have hb4 : radialDivision (fun y=>c.metric g y 0 4) z = c.metric g z 0 4/z 1 :=
    hb' 2
  have hs2 : c.metric g z 2 0=c.metric g z 0 2 := (congrFun (congrFun hsym 2) 0).symm
  have hs3 : c.metric g z 3 0=c.metric g z 0 3 := (congrFun (congrFun hsym 3) 0).symm
  have hs4 : c.metric g z 4 0=c.metric g z 0 4 := (congrFun (congrFun hsym 4) 0).symm
  have hadd (u v w : E) :
      form (c.metric g z) u (v+w)=form (c.metric g z) u v+form (c.metric g z) u w := by
    rw [form_symm hsym u,form_add_left,form_symm hsym v,form_symm hsym w]
  have hsmul (r : ℝ) (u v : E) :
      form (c.metric g z) u (r • v)=r*form (c.metric g z) u v := by
    rw [form_symm hsym u,form_smul_left,form_symm hsym v]
  have hnegL (u v:E) : form (c.metric g z) (-u) v = -form (c.metric g z) u v := by
    rw [←neg_one_smul ℝ u,form_smul_left,neg_one_mul]
  have hnegR (u v:E) : form (c.metric g z) u (-v) = -form (c.metric g z) u v := by
    rw [←neg_one_smul ℝ v,hsmul,neg_one_mul]
  have hbasis (i j:I) : form (c.metric g z) (Pi.single i 1) (Pi.single j 1)=c.metric g z i j :=
    form_basis_pair (c.metric g z) i j
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [chartScaledBlock,chartScaledFrame,Matrix.diagonal_mul,Matrix.mul_diagonal,
      TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockMat5,form_smul_left,hsmul,form_add_left,hadd,
      form_basis_pair,hbasis,hrG,hGr,chartScaledMixed,chartScaledLapse,angularMetric,angularIndex,e,
      hb2,hb3,hb4,hF',hs2,hs3,hs4,hnegL,hnegR] <;>
    try field_simp [hr,hΓ] <;> ring

/-- The complete scaled covariant metric coefficients are smooth
in the original affine radial coordinate up to and across zero. -/
theorem chartScaledBlock_smooth {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U : Set E} {R : ℝ}
    (hU : IsOpen U) (hsub : radialCylinder U R⊆c.spacetimeDomain) (i j : I) :
    ContDiffOn ℝ ∞ (fun z=>c.chartScaledBlock g Γ z i j) (radialCylinder U R) := by
  have hΓ := c.chartCalibration_smooth hg.smooth_Γ hsub
  obtain ⟨hb,hF,_⟩:=c.metric_radial_quotients hg.toGaussianNullVacuumData4 hU hsub
  have hF' : ContDiffOn ℝ ∞ (c.chartScaledLapse g Γ) (radialCylinder U R) :=
    (hΓ.pow 2).mul hF
  have hb' (a : Fin 3) : ContDiffOn ℝ ∞ (fun z=>c.chartScaledMixed g Γ z a)
      (radialCylinder U R) :=
    (hΓ.mul (hb a).1).add (D_smooth (radialCylinder_open hU R) hΓ _)
  have hq (a b : Fin 3) : ContDiffOn ℝ ∞ (fun z=>c.angularMetric g z a b)
      (radialCylinder U R) :=
    (c.metric_smooth hg.toGaussianNullVacuumData4 (angularIndex a) (angularIndex b)).mono hsub
  fin_cases i <;> fin_cases j <;>
    simp [chartScaledBlock,Matrix.diagonal_mul,Matrix.mul_diagonal,TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockMat5] <;>
    first | exact hF' | exact hb' _ | exact hq _ _ | exact hΓ.neg | exact contDiffOn_const

/-- Literal scaled inverse, reusing the canonical affine block
inverse. -/
theorem chartScaledBlock_inverse {Ω δ : ℝ} {g : MetricField} {Γ : E4→ℝ} {k : E4→E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {U : Set E} {R : ℝ}
    (hsub : radialCylinder U R⊆c.spacetimeDomain) {z : E} (hz : z∈radialCylinder U R) :
    let d : I→ℝ:=fun i=>if i=1 then (-c.chartCalibration Γ z)⁻¹ else 1
    (c.chartScaledBlock g Γ z)⁻¹=
      Matrix.diagonal d * GNI (c.chartScaledLapse g Γ z) (c.chartScaledMixed g Γ z)
        (c.angularMetric g z)⁻¹ * Matrix.diagonal d := by
  intro d
  let d₀ : I→ℝ:=fun i=>if i=1 then -c.chartCalibration Γ z else 1
  have hd (i : I) : d₀ i*d i=1 := by
    by_cases hi:i=1 <;> simp [d₀,d,hi,(c.chartCalibration_pos hg hsub hz).ne']
  have hd₀ : Matrix.diagonal d₀*Matrix.diagonal d=1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [hd,Matrix.diagonal_one]
  have hd₁ : Matrix.diagonal d*Matrix.diagonal d₀=1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_comm (d _) (d₀ _),hd,Matrix.diagonal_one]
  have hG:=hg.toGaussianNullVacuumData4
  have h := TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockMat5_mul_inv
    (c.chartScaledLapse g Γ z) (c.chartScaledMixed g Γ z) (c.angularMetric g z)
    (c.angularMetric_symmetric hG (hsub hz))
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (c.angularMetric_posDef hG (hsub hz)).isUnit))
  apply Matrix.inv_eq_right_inv
  change (Matrix.diagonal d₀ * _ * Matrix.diagonal d₀) *
    (Matrix.diagonal d * _ * Matrix.diagonal d)=1
  calc
    _ = Matrix.diagonal d₀ * GN (c.chartScaledLapse g Γ z)
      (c.chartScaledMixed g Γ z) (c.angularMetric g z) *
      (Matrix.diagonal d₀ * Matrix.diagonal d) *
      GNI (c.chartScaledLapse g Γ z) (c.chartScaledMixed g Γ z) (c.angularMetric g z)⁻¹ *
      Matrix.diagonal d := by noncomm_ring
    _ = Matrix.diagonal d₀ * (GN (c.chartScaledLapse g Γ z)
      (c.chartScaledMixed g Γ z) (c.angularMetric g z) *
      GNI (c.chartScaledLapse g Γ z) (c.chartScaledMixed g Γ z) (c.angularMetric g z)⁻¹) *
      Matrix.diagonal d := by rw [hd₀]; simp only [mul_one]; noncomm_ring
    _ = 1 := by rw [h,mul_one,hd₀]

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

