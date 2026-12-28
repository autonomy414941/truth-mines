/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BoostHorizonCoefficients5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBoundedShell5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- The genuine radial dilation in the entire ambient tubular shell.
It avoids the need for a selected angular frame or a chart at a
polar axis. -/
def nativeDilation4 (S : CompactT2HorizonShell3) (h : ℝ) (X : Vec4) : Vec4 :=
  X+((h-1)*S.r_fn X) • S.gradR4 X

def nativeBoostDilation5 (S : CompactT2HorizonShell3) (h : ℝ) (x : Vec5) : Vec5 :=
  embed4_5 (x 0/h) (nativeDilation4 S h (proj4 x))

lemma nativeDilation4_retract_form (S : CompactT2HorizonShell3) {X : Vec4}
    (hx : X∈S.U_shell) (h : ℝ) :
    nativeDilation4 S h X=radialRay S (h*S.r_fn X) (retractSection S X) := by
  have hν := gradR4_retract_eq S hx
  unfold nativeDilation4 radialRay retractSection
  rw [←hν]
  ext i
  simp [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma nativeDilation4_maps (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1) :
    MapsTo (nativeDilation4 S h) S.U_shell S.U_shell := by
  intro X hx
  rw [nativeDilation4_retract_form S hx]
  have hr : |h*S.r_fn X|<S.r₀ := by
    rw [abs_mul]
    calc
      _≤1*|S.r_fn X| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ < _ := by simpa using S.r_bounds X hx
  exact radialRay_mem S (retractSection_mem S hx) (abs_lt.mp hr)

lemma nativeDilation4_radius (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1)
    {X : Vec4} (hx : X∈S.U_shell) :
    S.r_fn (nativeDilation4 S h X)=h*S.r_fn X := by
  rw [nativeDilation4_retract_form S hx]
  have hr : |h*S.r_fn X|<S.r₀ := by
    rw [abs_mul]
    calc
      _≤1*|S.r_fn X| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ < _ := by simpa using S.r_bounds X hx
  have hq := retractSection_mem S hx
  exact S.ray_r_fn _ hq.1 hq.2 _ (abs_lt.mp hr)

lemma nativeDilation4_normal (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1)
    {X : Vec4} (hx : X∈S.U_shell) :
    S.gradR4 (nativeDilation4 S h X)=S.gradR4 X := by
  rw [nativeDilation4_retract_form S hx]
  have hr : |h*S.r_fn X|<S.r₀ := by
    rw [abs_mul]
    calc
      _≤1*|S.r_fn X| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ < _ := by simpa using S.r_bounds X hx
  have hq := retractSection_mem S hx
  unfold radialRay
  rw [S.gradR4_ray_eq hq.1 hq.2 (abs_lt.mp hr)]
  exact (gradR4_retract_eq S hx).symm

lemma nativeDilation4_meridian (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1)
    {X : Vec4} (hx : X∈S.U_shell) :
    S.y_fn (nativeDilation4 S h X)=S.y_fn X := by
  rw [nativeDilation4_retract_form S hx]
  have hr : |h*S.r_fn X|<S.r₀ := by
    rw [abs_mul]
    calc
      _≤1*|S.r_fn X| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ < _ := by simpa using S.r_bounds X hx
  have hq := retractSection_mem S hx
  have he₁ := S.ray_y_fn (retractSection S X) hq.1 hq.2 (h*S.r_fn X) (abs_lt.mp hr)
  have he₂ := S.ray_y_fn (retractSection S X) hq.1 hq.2 (S.r_fn X) (abs_lt.mp (S.r_bounds X hx))
  change S.y_fn (radialRay S (S.r_fn X) (retractSection S X))=S.y_fn (retractSection S X) at he₂
  have her : radialRay S (S.r_fn X) (retractSection S X)=X := S.retract_ray_eq X hx
  rw [her] at he₂
  exact he₁.trans he₂.symm

lemma nativeDilation4_smooth (S : CompactT2HorizonShell3) (h : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nativeDilation4 S h) S.U_shell :=
  contDiffOn_id.add ((contDiffOn_const.mul S.smooth_r).smul S.contDiffOn_gradR4)

lemma nativeDilation4_deriv_normal (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1)
    {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    ⟪S.gradR4 (nativeDilation4 S h X),fderiv ℝ (nativeDilation4 S h) X w⟫_ℝ=
      h*⟪S.gradR4 X,w⟫_ℝ := by
  have hd := ((nativeDilation4_smooth S h).contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hr := (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hr' := (S.smooth_r.contDiffAt (S.isOpen_shell.mem_nhds (nativeDilation4_maps S hh hx))).differentiableAt (by simp)
  have hcomp := hr'.hasFDerivAt.comp X hd.hasFDerivAt
  have he : (S.r_fn ∘ nativeDilation4 S h)=ᶠ[nhds X] fun Y=>h*S.r_fn Y := by
    filter_upwards [S.isOpen_shell.mem_nhds hx] with Y hy
    exact nativeDilation4_radius S hh hy
  have hD := DFunLike.congr_fun ((hcomp.congr_of_eventuallyEq he.symm).unique (hr.hasFDerivAt.const_mul h)) w
  rw [ContinuousLinearMap.comp_apply,_root_.smul_apply,smul_eq_mul] at hD
  rw [←radialGradient_dot S,←radialGradient_dot S]
  exact hD

lemma nativeDilation4_inverse (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1) (hn : h≠0)
    {X : Vec4} (hx : X∈S.U_shell) :
    nativeDilation4 S h⁻¹ (nativeDilation4 S h X)=X := by
  unfold nativeDilation4 at *
  have hr := nativeDilation4_radius S hh hx
  have hν := nativeDilation4_normal S hh hx
  unfold nativeDilation4 at hr hν
  rw [hr,hν]
  ext i
  simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma nativeBoostDilation5_maps (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1) :
    MapsTo (nativeBoostDilation5 S h) S.collarDomain5 S.collarDomain5 := by
  intro x hx
  change proj4 (nativeBoostDilation5 S h x)∈S.U_shell
  unfold nativeBoostDilation5
  rw [proj4_embed4_5]
  exact nativeDilation4_maps S hh hx

lemma nativeBoostDilation5_smooth (S : CompactT2HorizonShell3) (h : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nativeBoostDilation5 S h) S.collarDomain5 :=
  contDiff_embed4_5.comp_contDiffOn
    ((((proj5CLM 0).contDiff.contDiffOn).div_const h).prodMk
      ((nativeDilation4_smooth S h).comp contDiff_proj4.contDiffOn (fun _ h=>h)))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
