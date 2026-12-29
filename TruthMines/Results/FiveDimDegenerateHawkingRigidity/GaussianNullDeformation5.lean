/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.GaussianNullIKGauge5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma rotT2_5_push_radial (S : CompactT2HorizonShell3) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ (rotT2_5 a b) x (S.radialDir5 x)=S.radialDir5 (rotT2_5 a b x) := by
  have hR : ContDiff ℝ (⊤ : ℕ∞) (rotT2_5 a b) :=
    contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hγ : HasDerivAt (fun t : ℝ=>x+t • S.radialDir5 x) (S.radialDir5 x) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (S.radialDir5 x)).const_add x)
  have hh := (hR.differentiable (by simp) (x+(0:ℝ) • S.radialDir5 x)).hasFDerivAt.comp_hasDerivAt 0 hγ
  simp only [zero_smul,add_zero] at hh
  have he (t : ℝ) : rotT2_5 a b (x+t • S.radialDir5 x)=rotT2_5 a b x+t • S.radialDir5 (rotT2_5 a b x) := by
    have h0 : (x+t • S.radialDir5 x) 0=x 0 := by simp [CompactT2HorizonShell3.radialDir5]
    have hp : proj4 (x+t • S.radialDir5 x)=proj4 x+t • S.gradR4 (proj4 x) := by
      rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
      simp [CompactT2HorizonShell3.radialDir5]
    unfold rotT2_5
    rw [h0,hp,rotT2_4_linear_add,rotT2_4_linear_smul]
    unfold CompactT2HorizonShell3.radialDir5
    rw [proj4_embed4_5,S.gradR4_rotT2_4 _ _ hx]
    ext i; fin_cases i <;> simp [embed4_5,mkVec5]
  change HasDerivAt (fun t=>rotT2_5 a b (x+t • S.radialDir5 x)) _ 0 at hh
  rw [funext he] at hh
  exact hh.unique (by simpa using (((hasDerivAt_id (0:ℝ)).smul_const
    (S.radialDir5 (rotT2_5 a b x))).const_add (rotT2_5 a b x)))

lemma rotT2_5_push_timeCovector (a b : ℝ) (x v : Vec5) :
    fderiv ℝ (rotT2_5 a b) x v 0=v 0 := by
  have hR : ContDiff ℝ (⊤ : ℕ∞) (rotT2_5 a b) :=
    contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have h := DFunLike.congr_fun ((proj5CLM 0).hasFDerivAt.comp x
    (hR.differentiable (by simp) x).hasFDerivAt).fderiv v
  change fderiv ℝ (fun z=>proj5CLM 0 (rotT2_5 a b z)) x v=
    fderiv ℝ (rotT2_5 a b) x v 0 at h
  have he : (fun z=>proj5CLM 0 (rotT2_5 a b z))=proj5CLM 0 := rfl
  rw [he,ContinuousLinearMap.fderiv] at h
  exact h.symm

/-- The Gaussian-null deformation has no radial components.
This follows by differentiating the genuine torus pullbacks of the
Gaussian-null metric duality, not from an assumed transport gauge. -/
theorem gaussianNull_deformation_radial_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hGauge : ∀ x∈S.collarDomain5,∀ V : Vec5,bilinForm5 (g x) (S.radialDir5 x) V=V 0)
    (a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (j : Fin 5) :
    (∑ i : Fin 5,S.radialDir5 x i*lieDerivMetric5 (torusLinGen5 a b) g x i j)=0 := by
  let R := fun t : ℝ=>rotT2_5 (a*t) (b*t)
  let L := S.radialDir5
  have hconst (t : ℝ) :
      bilinForm5 (pullbackSym2_5 (R t) g x) (L x) (basisVec5 j)=basisVec5 j 0 := by
    have hR : ContDiff ℝ (⊤ : ℕ∞) (R t) :=
      contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hm : R t x∈S.collarDomain5 := by
      change proj4 (rotT2_5 (a*t) (b*t) x)∈S.U_shell
      unfold rotT2_5
      rw [proj4_embed4_5]
      exact S.rot_invariant_shell _ _ hx
    rw [bilinForm5_pullback (hR.differentiable (by simp) x)]
    change bilinForm5 (g (R t x)) (fderiv ℝ (rotT2_5 (a*t) (b*t)) x (L x))
      (fderiv ℝ (rotT2_5 (a*t) (b*t)) x (basisVec5 j))=_
    rw [rotT2_5_push_radial S _ _ hx,hGauge _ hm,rotT2_5_push_timeCovector]
  have he (t : ℝ) : (∑ i : Fin 5,L x i*pullbackSym2_5 (R t) g x i j)=basisVec5 j 0 := by
    have h := hconst t
    unfold bilinForm5 at h
    simpa [basisVec5,EuclideanSpace.single,mul_comm] using h
  have hd : HasDerivAt (fun t=>∑ i : Fin 5,L x i*pullbackSym2_5 (R t) g x i j)
      (∑ i : Fin 5,L x i*lieDerivMetric5 (torusLinGen5 a b) g x i j) 0 :=
    HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun i _=>
      (hasDerivAt_pullbackSym2_rotT2_5_zero S hg.smooth a b hx i j).const_mul _
  rw [funext he] at hd
  exact hd.unique (hasDerivAt_const (0:ℝ) (basisVec5 j 0))

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
