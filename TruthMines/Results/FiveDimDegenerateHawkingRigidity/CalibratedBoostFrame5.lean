/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHessianLinear5

@[expose] public noncomputable section

open Filter Set Function Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Global spatial part of the calibrated boost, on the true ambient
normal-tangent splitting. No tangent frame is selected at either axis.
The normal component is r∂r, and the tangent component is corrected by
ρ dΓ so it differentiates at constant calibrated radius ρ=r/Γ. -/
def calibratedBoostSpatial4 (S : CompactT2HorizonShell3) (X : Vec4)
    (Γ ρ : ℝ) (dΓ : Vec4→L[ℝ] ℝ) (w : Vec4) : Vec4 :=
  S.tangentProj4 X w+
    (Γ*ρ*⟪S.gradR4 X,w⟫_ℝ+ρ*dΓ (S.tangentProj4 X w)) • S.gradR4 X

def calibratedUnboostSpatial4 (S : CompactT2HorizonShell3) (X : Vec4)
    (Γ ρ : ℝ) (dΓ : Vec4→L[ℝ] ℝ) (w : Vec4) : Vec4 :=
  S.tangentProj4 X w+
    ((⟪S.gradR4 X,w⟫_ℝ-ρ*dΓ (S.tangentProj4 X w))/(Γ*ρ)) • S.gradR4 X

lemma tangentProj4_add_normal (S : CompactT2HorizonShell3) {X : Vec4}
    (hX : X∈S.U_shell) (w : Vec4) (c : ℝ) :
    S.tangentProj4 X (S.tangentProj4 X w+c • S.gradR4 X)=S.tangentProj4 X w := by
  rw [←tangentProj4CLM_apply,map_add,map_smul,tangentProj4CLM_normal S hX,smul_zero,add_zero]
  exact tangentProj4CLM_fixed S (S.inner_gradR4_tangentProj4 hX w)

lemma inner_gradR4_add_normal (S : CompactT2HorizonShell3) {X : Vec4}
    (hX : X∈S.U_shell) (w : Vec4) (c : ℝ) :
    ⟪S.gradR4 X,S.tangentProj4 X w+c • S.gradR4 X⟫_ℝ=c := by
  rw [inner_add_right,real_inner_smul_right,S.inner_gradR4_tangentProj4 hX,
    S.inner_gradR4_self hX,mul_one,zero_add]

lemma calibratedBoostSpatial4_left_inverse (S : CompactT2HorizonShell3) {X : Vec4}
    (hX : X∈S.U_shell) {Γ ρ : ℝ} (hΓ : Γ≠0) (hρ : ρ≠0)
    (dΓ : Vec4→L[ℝ] ℝ) :
    LeftInverse (calibratedUnboostSpatial4 S X Γ ρ dΓ)
      (calibratedBoostSpatial4 S X Γ ρ dΓ) := by
  intro w
  unfold calibratedUnboostSpatial4 calibratedBoostSpatial4
  rw [tangentProj4_add_normal S hX,inner_gradR4_add_normal S hX]
  have he : (Γ*ρ*⟪S.gradR4 X,w⟫_ℝ+ρ*dΓ (S.tangentProj4 X w)-
      ρ*dΓ (S.tangentProj4 X w))/(Γ*ρ)=⟪S.gradR4 X,w⟫_ℝ := by
    field_simp [hΓ,hρ]
    ring
  rw [he]
  unfold CompactT2HorizonShell3.tangentProj4
  abel

lemma calibratedBoostSpatial4_right_inverse (S : CompactT2HorizonShell3) {X : Vec4}
    (hX : X∈S.U_shell) {Γ ρ : ℝ} (hΓ : Γ≠0) (hρ : ρ≠0)
    (dΓ : Vec4→L[ℝ] ℝ) :
    RightInverse (calibratedUnboostSpatial4 S X Γ ρ dΓ)
      (calibratedBoostSpatial4 S X Γ ρ dΓ) := by
  intro w
  unfold calibratedBoostSpatial4 calibratedUnboostSpatial4
  rw [tangentProj4_add_normal S hX,inner_gradR4_add_normal S hX]
  have he : Γ*ρ*((⟪S.gradR4 X,w⟫_ℝ-ρ*dΓ (S.tangentProj4 X w))/(Γ*ρ))+
      ρ*dΓ (S.tangentProj4 X w)=⟪S.gradR4 X,w⟫_ℝ := by
    field_simp [hΓ,hρ]
    ring
  rw [he]
  unfold CompactT2HorizonShell3.tangentProj4
  abel

/-- The actual 5D calibrated boost and its explicit global inverse.
The first coordinate is the null generator divided by ρ, and the
remaining coordinates realize the normal/tangent bundle in ℝ⁴. -/
def calibratedBoostVector5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x w : Vec5) : Vec5 :=
  let X := proj4 x
  let Γ := collingFactor4 S g X
  let ρ := calR4 S g X
  let dΓ := fderiv ℝ (collingFactor4 S g) X
  embed4_5 (w 0/ρ) (calibratedBoostSpatial4 S X Γ ρ dΓ (proj4 w))

def calibratedUnboostVector5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (x w : Vec5) : Vec5 :=
  let X := proj4 x
  let Γ := collingFactor4 S g X
  let ρ := calR4 S g X
  let dΓ := fderiv ℝ (collingFactor4 S g) X
  embed4_5 (ρ*w 0) (calibratedUnboostSpatial4 S X Γ ρ dΓ (proj4 w))

lemma calibratedBoostVector5_isInverse (S : CompactT2HorizonShell3)
    (g : Sym2Field5) {x : Vec5} (hx : x∈S.collarDomain5)
    (hρ : calR5 S g x≠0) :
    LeftInverse (calibratedUnboostVector5 S g x) (calibratedBoostVector5 S g x) ∧
    RightInverse (calibratedUnboostVector5 S g x) (calibratedBoostVector5 S g x) := by
  have hΓ := (collingFactor4_pos S g (proj4 x)).ne'
  have hρ' : calR4 S g (proj4 x)≠0 := hρ
  have hL := calibratedBoostSpatial4_left_inverse S hx hΓ hρ' (fderiv ℝ (collingFactor4 S g) (proj4 x))
  have hR := calibratedBoostSpatial4_right_inverse S hx hΓ hρ' (fderiv ℝ (collingFactor4 S g) (proj4 x))
  constructor
  · intro w
    unfold calibratedUnboostVector5 calibratedBoostVector5
    simp only [proj4_embed4_5,embed4_5_zero]
    rw [hL (proj4 w)]
    have htime : calR4 S g (proj4 x)*(w 0/calR4 S g (proj4 x))=w 0 := by
      field_simp
    rw [htime]
    exact embed4_5_proj4 w
  · intro w
    unfold calibratedUnboostVector5 calibratedBoostVector5
    simp only [proj4_embed4_5,embed4_5_zero]
    rw [hR (proj4 w)]
    have htime : (calR4 S g (proj4 x)*w 0)/calR4 S g (proj4 x)=w 0 := by
      field_simp
    rw [htime]
    exact embed4_5_proj4 w

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
