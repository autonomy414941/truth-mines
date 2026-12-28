/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTubeJet5
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma stationaryFlow5_joint_smooth (Ω₁ Ω₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => stationaryFlow5 Ω₁ Ω₂ p.1 p.2) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => p.2 0+p.1) :=
    ((proj5CLM 0).contDiff.comp contDiff_snd).add contDiff_fst
  have hθ (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => p.1*a) :=
    contDiff_fst.mul contDiff_const
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => (p.1*Ω₁,p.1*Ω₂,proj4 p.2)) :=
    (hθ Ω₁).prodMk ((hθ Ω₂).prodMk (contDiff_proj4.comp contDiff_snd))
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5 => rotT2_4 (p.1*Ω₁) (p.1*Ω₂) (proj4 p.2)) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×ℝ×Vec4 => rotT2_4 p.1 p.2.1 p.2.2) ∘
      (fun p : ℝ×Vec5 => (p.1*Ω₁,p.1*Ω₂,proj4 p.2)))
    exact contDiff_rotT2_4.comp hp
  change ContDiff ℝ (⊤ : ℕ∞) ((fun p : ℝ×Vec4 => embed4_5 p.1 p.2) ∘
    (fun p : ℝ×Vec5 => (p.2 0+p.1,rotT2_4 (p.1*Ω₁) (p.1*Ω₂) (proj4 p.2))))
  exact contDiff_embed4_5.comp (hu.prodMk hr)

lemma stationaryFlow5_deriv_vector (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    HasDerivAt (fun t : ℝ => stationaryFlow5 Ω₁ Ω₂ t x) (stationaryGen5 Ω₁ Ω₂ x) 0 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)
  have h : HasDerivAt (fun t : ℝ => e (stationaryFlow5 Ω₁ Ω₂ t x)) (e (stationaryGen5 Ω₁ Ω₂ x)) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_stationaryFlow5_zero Ω₁ Ω₂ x i
  simpa [Function.comp_def,e] using e.symm.hasFDerivAt.comp_hasDerivAt 0 h

lemma stationaryGen5_time (Ω₁ Ω₂ : ℝ) (x : Vec5) : stationaryGen5 Ω₁ Ω₂ x 0=1 := by
  simp [stationaryGen5,horizonNullGen5,torusGen1_5,torusGen2_5,basisVec5,EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply]

lemma stationaryQuotient_deriv_stationary (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    fderiv ℝ (stationaryQuotient5 Ω₁ Ω₂) x (stationaryGen5 Ω₁ Ω₂ x)=0 := by
  have hd := (stationaryQuotient5_smooth Ω₁ Ω₂).differentiable (by simp) x
  have hd' : HasFDerivAt (stationaryQuotient5 Ω₁ Ω₂) (fderiv ℝ (stationaryQuotient5 Ω₁ Ω₂) x)
      (stationaryFlow5 Ω₁ Ω₂ 0 x) := by rw [stationaryFlow5_zero]; exact hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt 0 (stationaryFlow5_deriv_vector Ω₁ Ω₂ x)
  have he : (fun t : ℝ => stationaryQuotient5 Ω₁ Ω₂ (stationaryFlow5 Ω₁ Ω₂ t x))=
      fun _ => stationaryQuotient5 Ω₁ Ω₂ x := funext fun t => stationaryQuotient5_invariant Ω₁ Ω₂ t x
  change HasDerivAt (fun t : ℝ => stationaryQuotient5 Ω₁ Ω₂ (stationaryFlow5 Ω₁ Ω₂ t x)) _ 0 at h
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

lemma radialCovector_stationary {x : Vec5} (hx : x∈S.collarDomain5) :
    radialCovector5 S x (stationaryGen5 Ω₁ Ω₂ x)=0 := by
  have hd : DifferentiableAt ℝ (S.r_fn ∘ proj4) x :=
    (((S.smooth_r.comp contDiff_proj4.contDiffOn (fun _ h => h)).contDiffAt
      (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hd' : HasFDerivAt (S.r_fn ∘ proj4) (fderiv ℝ (S.r_fn ∘ proj4) x)
      (stationaryFlow5 Ω₁ Ω₂ 0 x) := by rw [stationaryFlow5_zero]; exact hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt 0 (stationaryFlow5_deriv_vector Ω₁ Ω₂ x)
  change HasDerivAt (fun t : ℝ => S.r_fn (proj4 (stationaryFlow5 Ω₁ Ω₂ t x))) _ 0 at h
  have he : (fun t : ℝ => S.r_fn (proj4 (stationaryFlow5 Ω₁ Ω₂ t x)))=
      fun _ => S.r_fn (proj4 x) := by
    funext t; exact S.rot_invariant_r _ _ _ hx
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

lemma clockCovector_stationary {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    {x : Vec5} (hx : x∈clockDomain5 S) :
    clockCovector5 w Ω₁ Ω₂ x (stationaryGen5 Ω₁ Ω₂ x)=1 := by
  have hd := (((clock5_smooth hw Ω₁ Ω₂).contDiffAt ((clockDomain5_open S).mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (clock5 w Ω₁ Ω₂) (fderiv ℝ (clock5 w Ω₁ Ω₂) x)
      (stationaryFlow5 Ω₁ Ω₂ 0 x) := by rw [stationaryFlow5_zero]; exact hd
  have h := hd'.comp_hasDerivAt 0 (stationaryFlow5_deriv_vector Ω₁ Ω₂ x)
  change HasDerivAt (fun t : ℝ => clock5 w Ω₁ Ω₂ (stationaryFlow5 Ω₁ Ω₂ t x)) _ 0 at h
  simp_rw [clock5_stationary] at h
  exact h.unique ((hasDerivAt_id (0:ℝ)).const_add _)

/-- The stationary quotient has exactly the one-dimensional orbit tangent
as its kernel. This follows from the explicit global orbit chart, with no
assumption about the metric on the quotient. -/
lemma stationaryQuotient_deriv_kernel (Ω₁ Ω₂ : ℝ) (x v : Vec5)
    (hv : fderiv ℝ (stationaryQuotient5 Ω₁ Ω₂) x v=0) :
    v=v 0 • stationaryGen5 Ω₁ Ω₂ x := by
  let Q := stationaryQuotient5 Ω₁ Ω₂
  let F := fun x : Vec5 => (x 0,Q x)
  let G := fun p : ℝ×Vec4 => stationaryFlow5 Ω₁ Ω₂ p.1 (embed4_5 0 p.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (proj5CLM 0).contDiff.prodMk (stationaryQuotient5_smooth Ω₁ Ω₂)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G :=
    (stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_fst.prodMk
      (contDiff_embed4_5.comp (contDiff_const.prodMk contDiff_snd)))
  have he : G ∘ F=id := funext fun y => stationaryQuotient5_inverse Ω₁ Ω₂ y
  have hd := (hG.differentiable (by simp) (F x)).hasFDerivAt.comp x (hF.differentiable (by simp) x).hasFDerivAt
  rw [he] at hd
  have hL := hd.unique (hasFDerivAt_id x)
  have hinj : Injective (fderiv ℝ F x) := by
    intro a b hab
    have ha : fderiv ℝ G (F x) (fderiv ℝ F x a)=a := DFunLike.congr_fun hL a
    have hb : fderiv ℝ G (F x) (fderiv ℝ F x b)=b := DFunLike.congr_fun hL b
    rw [←ha,←hb,hab]
  have hfd : ∀ a : Vec5, fderiv ℝ F x a=(a 0,fderiv ℝ Q x a) := by
    intro a
    have hh := (proj5CLM 0).hasFDerivAt.prodMk
      ((stationaryQuotient5_smooth Ω₁ Ω₂).differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun hh.fderiv a
  apply hinj
  rw [hfd,hfd,hv,map_smul,stationaryQuotient_deriv_stationary,smul_zero]
  congr 1
  simp [PiLp.smul_apply,stationaryGen5_time]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
