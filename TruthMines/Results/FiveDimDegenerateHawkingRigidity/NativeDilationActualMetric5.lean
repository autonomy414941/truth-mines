/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationNondegenerate5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeBoostDilation5_left_inverse (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1)
    (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeBoostDilation5 S h⁻¹ (nativeBoostDilation5 S h x)=x := by
  unfold nativeBoostDilation5
  rw [proj4_embed4_5,embed4_5_zero,nativeDilation4_inverse S hh hn hx]
  have he : x 0/h/h⁻¹=x 0 := by field_simp
  rw [he]
  ext i; fin_cases i <;> simp [embed4_5,proj4,mkVec5,mkVec4]

lemma nativeBoostDilation5_deriv_injective (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1)
    (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5) :
    Function.Injective (fderiv ℝ (nativeBoostDilation5 S h) x) := by
  let F := nativeBoostDilation5 S h
  let G := nativeBoostDilation5 S h⁻¹
  have hy := nativeBoostDilation5_maps S hh hx
  have hF := (((nativeBoostDilation5_smooth S h).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hG := (((nativeBoostDilation5_smooth S h⁻¹).contDiffAt (S.isOpen_collarDomain5.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h := hG.comp x hF
  have he : G ∘ F=ᶠ[𝓝 x] id := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx] with z hz
    exact nativeBoostDilation5_left_inverse S hh hn hz
  have hD := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  intro u v huv
  have h₁ := DFunLike.congr_fun hD u
  have h₂ := DFunLike.congr_fun hD v
  change (fderiv ℝ G (F x)) ((fderiv ℝ F x) u)=u at h₁
  change (fderiv ℝ G (F x)) ((fderiv ℝ F x) v)=v at h₂
  rw [huv] at h₁
  exact h₁.symm.trans h₂

lemma nativeBoostDilation5_jacobian_det (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1)
    (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5) :
    (jacobianMat5 (nativeBoostDilation5 S h) x).det≠0 := by
  have hD := nativeBoostDilation5_deriv_injective S hh hn hx
  have hd := ((nativeBoostDilation5_smooth S h).contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
  have hJ : Function.Injective ((jacobianMat5 (nativeBoostDilation5 S h) x).mulVec) := by
    intro u v huv
    let U : Vec5 := (WithLp.equiv 2 (Fin 5→ℝ)).symm u
    let V : Vec5 := (WithLp.equiv 2 (Fin 5→ℝ)).symm v
    have he : (fderiv ℝ (nativeBoostDilation5 S h) x) U=(fderiv ℝ (nativeBoostDilation5 S h) x) V := by
      ext i
      have hu := congrFun (jacobianMat5_mulVec_deriv hd U) i
      have hv := congrFun (jacobianMat5_mulVec_deriv hd V) i
      change (jacobianMat5 (nativeBoostDilation5 S h) x *ᵥ u) i=_ at hu
      change (jacobianMat5 (nativeBoostDilation5 S h) x *ᵥ v) i=_ at hv
      rw [←hu,←hv,huv]
    exact congrArg WithLp.ofLp (hD he)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hJ))

lemma nativeBoostDilationMetric_smooth5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {h : ℝ} (hh : |h|≤1) (i j : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>pullbackSym2_5 (nativeBoostDilation5 S h) g x i j) S.collarDomain5 :=
  pullbackSym2_5_smooth S.isOpen_collarDomain5 (nativeBoostDilation5_smooth S h)
    hg.smooth (nativeBoostDilation5_maps S hh) i j

lemma nativeBoostDilationMetric_det5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {h : ℝ} (hh : |h|≤1)
    (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5) :
    (pullbackSym2_5 (nativeBoostDilation5 S h) g x).det≠0 := by
  unfold pullbackSym2_5
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero (nativeBoostDilation5_jacobian_det S hh hn hx)
    (hg.lorentzian _ (nativeBoostDilation5_maps S hh hx)).det_neg.ne)
    (nativeBoostDilation5_jacobian_det S hh hn hx)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
