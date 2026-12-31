/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonSpecializationFlow
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonSpecializationBound
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceMPVacuum
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EntryGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# All-spin bridge and literal reference nonvacuity

Only the lapse comparison for an arbitrary input collar is left as an
explicit input to the internal bridge. The reference metric itself
satisfies that calibration by its actual radial second derivative.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma mpCollar_rho_pos {r₀ : ℝ} (hr : r₀<1) {x : E} (hx : x∈mpCollar r₀) :
    0<rho4 x := lt_trans (by linarith) hx.1

lemma mpCov_radial_spatial (x w : E) :
    mpCov (mpN x) w=∑ k : I4,mpRadialDir x k.succ*w k.succ := by
  unfold mpCov
  rw [Fin.sum_univ_succ]
  simp only [mpN_time,zero_mul,zero_add]
  rfl

lemma mpShell_mem_of_collar {r₀ : ℝ} (h₀ : 0<r₀) (h₁ : r₀<1) {x : E}
    (hx : x∈mpCollar r₀) : proj4 x∈mpShellDomain r₀ := by
  rw [← mpShell_collar h₀ h₁ le_rfl] at hx
  exact hx.1

lemma mpShell_tangent_spatial {r₀ : ℝ} (h₀ : 0<r₀) (h₁ : r₀<1) {x : E}
    (hx : proj4 x∈mpShellDomain r₀) (w : E4) :
    dot4 ((mpShell r₀ h₀ h₁).gradR (proj4 x)) w=
      ∑ k : I4,mpRadialDir x k.succ*(embed4 0 w) k.succ := by
  simp only [dot4,embed4_succ_coord]
  apply Finset.sum_congr rfl
  intro i _
  change D4 i mpRadius (proj4 x)*w i=_
  rw [mpRadius_partial (mpRho_pos_of_mem h₁ hx),mpRho_proj4]
  simp [mpRadialDir,proj4]

theorem referenceMP_Extremal {a b Ω r₀ : ℝ} (ha : 0<a) (hb : 0<b) (h₀ : 0<r₀) (h₁ : r₀<1) :
    ExtremalMPHorizonCollarVacuum a b Ω r₀ (referenceMP a b) where
  rad_pos := h₀
  rad_lt_one := h₁
  smooth i j := (referenceMP_smooth ha hb i j).mono (fun _ hx=>mpCollar_rho_pos h₁ hx)
  symmetric x _ := referenceMP_symm a b x
  section_spacelike x hx w hw ht hn :=
    referenceMP_section_pos ha hb (mpCollar_rho_pos h₁ hx) hw (by rw [mpCov_radial_spatial]; exact ht) hn
  stationary_isometry s x _ u v := referenceMP_stationary a b Ω s x u v
  vacuum x hx i j := referenceMP_vacuum ha hb (mpCollar_rho_pos h₁ hx) i j
  gaussian_null x hx w := referenceMP_gaussian_null a b (mpCollar_rho_pos h₁ hx) w
  horizon_null x hx := by rw [mpReference00,show rho4 x=1 from hx];ring
  horizon_orthog x hx w hw ht := by
    rw [mpReference0w a b x w hw,mpCov_radial_spatial,show rho4 x=1 from hx,ht]
    ring
  zero_surface_gravity x hx := by
    have hx' : 0<rho4 x := by rw [show rho4 x=1 from hx];norm_num
    rw [mpReference_radial00 ha hb hx',show rho4 x=1 from hx]
    ring
  section_metric_match _ _ _ _ _ _ _ _ _ := rfl
  twist_match _ _ _ _ _ _ := rfl

lemma mpExtremal_sectionMatch {a b Ω r₀ : ℝ} {g : MetricField}
    (hg : ExtremalMPHorizonCollarVacuum a b Ω r₀ g) :
    MPSectionMatch (mpShell r₀ hg.rad_pos hg.rad_lt_one) g a b := by
  intro q hq u w hu hw
  let S := mpShell r₀ hg.rad_pos hg.rad_lt_one
  have hq0 : rho4 (embed4 0 q)=1 := by rw [mpRho_embed,mpSection_rho hq]
  have hproj : proj4 (embed4 0 q)∈mpShellDomain r₀ := by simpa using (show q∈mpShellDomain r₀ from hq.1)
  have hu' := mpShell_tangent_spatial hg.rad_pos hg.rad_lt_one hproj u
  have hw' := mpShell_tangent_spatial hg.rad_pos hg.rad_lt_one hproj w
  rw [proj4_embed4] at hu' hw'
  exact hg.section_metric_match (embed4 0 q) hq0 rfl (embed4 0 u) (embed4 0 w) rfl rfl
    (hu'.symm.trans hu) (hw'.symm.trans hw)

lemma mpExtremal_twistMatch {a b Ω r₀ : ℝ} {g : MetricField}
    (hg : ExtremalMPHorizonCollarVacuum a b Ω r₀ g) :
    ∀ q∈(mpShell r₀ hg.rad_pos hg.rad_lt_one).crossSection,∀ w : E4,
      dot4 ((mpShell r₀ hg.rad_pos hg.rad_lt_one).gradR q) w=0→
      (mpShell r₀ hg.rad_pos hg.rad_lt_one).radialDeriv
        (fun y=>form (g y) (e 0) (embed4 0 w)) (embed4 0 q)=
      (mpShell r₀ hg.rad_pos hg.rad_lt_one).radialDeriv
        (fun y=>form (referenceMP a b y) (e 0) (embed4 0 w)) (embed4 0 q) := by
  intro q hq w hw
  have hproj : proj4 (embed4 0 q)∈mpShellDomain r₀ := by simpa using (show q∈mpShellDomain r₀ from hq.1)
  have hq0 : rho4 (embed4 0 q)=1 := by rw [mpRho_embed,mpSection_rho hq]
  have htw := mpShell_tangent_spatial hg.rad_pos hg.rad_lt_one hproj w
  rw [proj4_embed4] at htw
  simp only [mpShell_radialDeriv hg.rad_pos hg.rad_lt_one hproj]
  exact hg.twist_match (embed4 0 q) hq0 rfl (embed4 0 w) rfl (htw.symm.trans hw)


lemma mpShell_twist_ref {a b r₀ : ℝ} (ha : 0<a) (hb : 0<b) {h₀ : 0<r₀} {h₁ : r₀<1}
    {q : E4} (hq : q∈(mpShell r₀ h₀ h₁).crossSection) (w : E4)
    (hw : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0) :
    (mpShell r₀ h₀ h₁).radialDeriv
      (fun y=>form (referenceMP a b y) (e 0) (embed4 0 w)) (embed4 0 q)=
      (sectionForm (referenceMP a b) q (mpCalK a b q) w-∑ i : I4,w i*D4 i (mpCalGamma a b) q)/
        mpCalGamma a b q := by
  have hx : rho4 (embed4 0 q)=1 := by rw [mpRho_embed,mpSection_rho hq]
  have hp : proj4 (embed4 0 q)∈mpShellDomain r₀ := by simpa using (show q∈mpShellDomain r₀ from hq.1)
  rw [mpShell_radialDeriv h₀ h₁ hp,mpReference_radial0w ha hb hx rfl,
    mpCov_H_difference,mpCalKFlat_eq ha hb hq hw,mpCalGamma_deriv h₁ hq.1]
  rfl

lemma mpShell_radial_radial_eq {r₀ : ℝ} (h₀ : 0<r₀) (h₁ : r₀<1)
    {x : E} (hx : x∈(mpShell r₀ h₀ h₁).collar r₀) (f : E→ℝ) :
    (mpShell r₀ h₀ h₁).radialDeriv ((mpShell r₀ h₀ h₁).radialDeriv f) x=
      mpRadialDeriv (mpRadialDeriv f) x := by
  rw [mpShell_radialDeriv h₀ h₁ hx.1]
  have he : (mpShell r₀ h₀ h₁).radialDeriv f=ᶠ[𝓝 x] mpRadialDeriv f := by
    filter_upwards [((mpShell r₀ h₀ h₁).collar_isOpen r₀).mem_nhds hx] with y hy
    exact mpShell_radialDeriv h₀ h₁ hy.1 f
  unfold mpRadialDeriv
  apply Finset.sum_congr rfl
  intro i _
  rw [show D i ((mpShell r₀ h₀ h₁).radialDeriv f) x=D i (mpRadialDeriv f) x from
    Coordinate.partialAlong_congr_nhds e he i]
  rfl

lemma mpShell_lapse_ref {a b r₀ : ℝ} (ha : 0<a) (hb : 0<b) {h₀ : 0<r₀} {h₁ : r₀<1}
    {q : E4} (hq : q∈(mpShell r₀ h₀ h₁).crossSection) :
    (1/2:ℝ)*(mpShell r₀ h₀ h₁).radialDeriv
      ((mpShell r₀ h₀ h₁).radialDeriv (fun y=>referenceMP a b y 0 0)) (embed4 0 q)=
      (sectionForm (referenceMP a b) q (mpCalK a b q) (mpCalK a b q)-mpCalGamma a b q)/
        (mpCalGamma a b q)^2 := by
  have hm : embed4 0 q∈(mpShell r₀ h₀ h₁).collar r₀ :=
    ⟨by rw [proj4_embed4];exact hq.1,by simpa [hq.2] using h₀⟩
  have hx : 0<rho4 (embed4 0 q) := by rw [mpRho_embed,mpSection_rho hq];norm_num
  rw [mpShell_radial_radial_eq h₀ h₁ hm,mpReference_radial_radial00 ha hb hx,
    mpCalKK_eq ha hb hq]
  unfold mpF mpCalGamma
  ring

/-- The nine actual affine Gaussian-null and vacuum entry facts
for an arbitrary Myers-Perry-matched collar. No lapse calibration
enters this structure. -/
theorem mpExtremal_gaussianNull {a b Ω r₀ : ℝ} {g : MetricField}
    (hg : ExtremalMPHorizonCollarVacuum a b Ω r₀ g) :
    GaussianNullVacuumData4 (mpShell r₀ hg.rad_pos hg.rad_lt_one) Ω g := by
  let S := mpShell r₀ hg.rad_pos hg.rad_lt_one
  have hc : S.collar r₀=mpCollar r₀ := mpShell_collar hg.rad_pos hg.rad_lt_one le_rfl
  have hh : S.horizon=mpHorizon := mpShell_horizon hg.rad_pos hg.rad_lt_one
  have hs i j : ContDiffOn ℝ ∞ (fun x=>g x i j) (S.collar r₀) := by rw [hc];exact hg.smooth i j
  refine {
    smooth := hs
    symmetric := fun x hx=>hg.symmetric x (hc ▸ hx)
    section_spacelike := ?_
    stationary_isometry := ?_
    vacuum := fun x hx i j=>hg.vacuum x (hc ▸ hx) i j
    gaussian_null := ?_
    horizon_null := fun x hx=>hg.horizon_null x (hh ▸ hx)
    horizon_orthog := ?_
    zero_surface_gravity := ?_ }
  · intro x hx w ht hn
    apply hg.section_spacelike x (hc ▸ hx) (embed4 0 w) rfl
    · exact (mpShell_tangent_spatial hg.rad_pos hg.rad_lt_one hx.1 w).symm ▸ ht
    · intro he
      exact hn (by have h := congrArg proj4 he;rw [proj4_embed4] at h;exact h.trans rfl)
  · intro s x hx u v
    rw [mpShell_stationary hg.rad_pos hg.rad_lt_one Ω s]
    exact hg.stationary_isometry s x (hc ▸ hx) u v
  · intro x hx u
    rw [mpShell_radialDir hg.rad_pos hg.rad_lt_one hx.1]
    exact hg.gaussian_null x (hc ▸ hx) u
  · intro x hx w ht
    apply hg.horizon_orthog x (hh ▸ hx) (embed4 0 w) rfl
    exact (mpShell_tangent_spatial hg.rad_pos hg.rad_lt_one hx.1 w).symm ▸ ht
  · intro x hx
    rw [mpShell_radialDeriv hg.rad_pos hg.rad_lt_one hx.1]
    exact hg.zero_surface_gravity x (hh ▸ hx)

theorem mpExtremal_to_subsonic_of_lapse {a b Ω r₀ : ℝ} {g : MetricField}
    (ha : 0<a) (hb : 0<b) (hg : ExtremalMPHorizonCollarVacuum a b Ω r₀ g)
    (hLapse : ∀ q∈(mpShell r₀ hg.rad_pos hg.rad_lt_one).crossSection,
      (1/2:ℝ)*(mpShell r₀ hg.rad_pos hg.rad_lt_one).radialDeriv
        ((mpShell r₀ hg.rad_pos hg.rad_lt_one).radialDeriv (fun y=>g y 0 0)) (embed4 0 q)=
      (sectionForm g q (mpCalK a b q) (mpCalK a b q)-mpCalGamma a b q)/(mpCalGamma a b q)^2) :
    SubsonicExtremalCollarVacuum (mpShell r₀ hg.rad_pos hg.rad_lt_one) Ω g
      (mpCalGamma a b) (mpCalK a b) (mpMargin a b) := by
  let S := mpShell r₀ hg.rad_pos hg.rad_lt_one
  have hm := mpExtremal_sectionMatch hg
  have hG := mpExtremal_gaussianNull hg
  refine {
    smooth := hG.smooth
    symmetric := hG.symmetric
    section_spacelike := hG.section_spacelike
    stationary_isometry := hG.stationary_isometry
    vacuum := hG.vacuum
    gaussian_null := hG.gaussian_null
    horizon_null := hG.horizon_null
    horizon_orthog := hG.horizon_orthog
    zero_surface_gravity := hG.zero_surface_gravity
    smooth_Γ := mpCalGamma_smooth a b r₀ hg.rad_lt_one
    smooth_k := fun i=>(contDiff_pi.1 (mpCalK_smooth a b) i).contDiffOn
    pos_Γ := fun q hq=>mpCalGamma_pos ha hb hg.rad_lt_one hq.1
    tangent_k := fun X hX=>mpCalK_tangent a b r₀ hg.rad_lt_one hX
    rot_invariant_Γ := fun θ q _=>mpCalGamma_rot_invariance a b r₀ hg.rad_pos hg.rad_lt_one θ q
    rot_equivariant_k := fun θ q _=>mpCalK_rot_equivariance a b r₀ hg.rad_pos hg.rad_lt_one θ q
    k_preserves_Γ := fun q hq=>mpCalK_preserves_Gamma hg.rad_lt_one hq.1
    k_killing_section := fun q hq u w hu hw=>mpCalK_killing_of_match hG.smooth hm hq u w hu hw
    twist_calibration := ?_
    lapse_calibration := hLapse
    margin_pos := mpMargin_pos ha hb
    subsonic_perp_twist := ?_ }
  · intro q hq w hw
    have hk := mpCalK_tangent a b r₀ hg.rad_lt_one hq.1
    rw [mpExtremal_twistMatch hg q hq w hw,hm q hq _ _ hk hw]
    exact mpShell_twist_ref ha hb hq w hw
  · intro q hq hZ w hw hZw
    have hk := mpCalK_tangent a b r₀ hg.rad_lt_one hq.1
    have hZt : dot4 (S.gradR q) (mpCalZ q)=0 := by
      unfold mpCalZ
      rw [dot4_eq_dotProduct,dotProduct_add,← dot4_eq_dotProduct,← dot4_eq_dotProduct,
        mpJ1_tangent hq,mpJ2_tangent hq,add_zero]
    rw [mpCalZ_eq hg.rad_pos hg.rad_lt_one] at hZw
    rw [hm q hq _ _ hZt hw] at hZw
    rw [hm q hq _ _ hk hw,hm q hq _ _ hw hw]
    exact mpSubsonic_reference ha hb hq w hw hZw

theorem referenceMP_subsonic {a b Ω r₀ : ℝ} (ha : 0<a) (hb : 0<b) (h₀ : 0<r₀) (h₁ : r₀<1) :
    SubsonicExtremalCollarVacuum (mpShell r₀ h₀ h₁) Ω (referenceMP a b)
      (mpCalGamma a b) (mpCalK a b) (mpMargin a b) :=
  mpExtremal_to_subsonic_of_lapse ha hb (referenceMP_Extremal ha hb h₀ h₁)
    (fun _ hq=>mpShell_lapse_ref ha hb hq)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
