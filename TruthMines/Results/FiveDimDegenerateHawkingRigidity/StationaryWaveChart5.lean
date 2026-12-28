/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingStationaryFlowDifferential5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingPullbackVacuum5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ExitPackaging5

@[expose] public noncomputable section

open Filter Finset Set Function Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Genuine co-rotating coordinates: ordinary translation of the time
coordinate corresponds to the given stationary Killing flow, not to an
assumption that the original horizon field is already Killing. -/
def stationaryChart5 (Ω₁ Ω₂ : ℝ) (x : Vec5) : Vec5 :=
  embed4_5 (x 0) (rotT2_4 (x 0*Ω₁) (x 0*Ω₂) (proj4 x))

def stationaryChartInverse5 (Ω₁ Ω₂ : ℝ) (x : Vec5) : Vec5 :=
  embed4_5 (x 0) (stationaryQuotient5 Ω₁ Ω₂ x)

lemma stationaryChart5_as_flow (Ω₁ Ω₂ : ℝ) (x : Vec5) :
    stationaryChart5 Ω₁ Ω₂ x=stationaryFlow5 Ω₁ Ω₂ (x 0) (embed4_5 0 (proj4 x)) := by
  unfold stationaryChart5 stationaryFlow5
  rw [proj4_embed4_5,embed4_5_zero,zero_add]

lemma stationaryChart5_smooth (Ω₁ Ω₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stationaryChart5 Ω₁ Ω₂) := by
  rw [show stationaryChart5 Ω₁ Ω₂=(fun x => stationaryFlow5 Ω₁ Ω₂ (x 0) (embed4_5 0 (proj4 x))) from
    funext (stationaryChart5_as_flow Ω₁ Ω₂)]
  have hzero : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5=>embed4_5 0 (proj4 x)) :=
    contDiff_embed4_5.comp (contDiff_const.prodMk contDiff_proj4)
  exact (stationaryFlow5_joint_smooth Ω₁ Ω₂).comp ((proj5CLM 0).contDiff.prodMk hzero)

lemma stationaryChartInverse5_smooth (Ω₁ Ω₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stationaryChartInverse5 Ω₁ Ω₂) :=
  contDiff_embed4_5.comp ((proj5CLM 0).contDiff.prodMk (stationaryQuotient5_smooth Ω₁ Ω₂))

lemma stationaryChart5_left_inverse (Ω₁ Ω₂ : ℝ) :
    LeftInverse (stationaryChartInverse5 Ω₁ Ω₂) (stationaryChart5 Ω₁ Ω₂) := by
  intro x
  unfold stationaryChart5 stationaryChartInverse5 stationaryQuotient5
  rw [embed4_5_zero,proj4_embed4_5,←rotT2_4_add]
  rw [show -(x 0)*Ω₁+x 0*Ω₁=0 by ring,show -(x 0)*Ω₂+x 0*Ω₂=0 by ring,
    rotT2_4_zero,embed4_5_proj4]

lemma stationaryChart5_right_inverse (Ω₁ Ω₂ : ℝ) :
    RightInverse (stationaryChartInverse5 Ω₁ Ω₂) (stationaryChart5 Ω₁ Ω₂) := by
  intro x
  unfold stationaryChart5 stationaryChartInverse5 stationaryQuotient5
  rw [embed4_5_zero,proj4_embed4_5,←rotT2_4_add]
  rw [show x 0*Ω₁+ -(x 0)*Ω₁=0 by ring,show x 0*Ω₂+ -(x 0)*Ω₂=0 by ring,
    rotT2_4_zero,embed4_5_proj4]

lemma stationaryChart5_maps (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ) :
    MapsTo (stationaryChart5 Ω₁ Ω₂) S.collarDomain5 S.collarDomain5 := by
  intro x hx
  change proj4 (stationaryChart5 Ω₁ Ω₂ x)∈S.U_shell
  unfold stationaryChart5
  rw [proj4_embed4_5]
  exact S.rot_invariant_shell _ _ hx

lemma stationaryChartInverse5_maps (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ) :
    MapsTo (stationaryChartInverse5 Ω₁ Ω₂) S.collarDomain5 S.collarDomain5 := by
  intro x hx
  change proj4 (stationaryChartInverse5 Ω₁ Ω₂ x)∈S.U_shell
  unfold stationaryChartInverse5 stationaryQuotient5
  rw [proj4_embed4_5]
  exact S.rot_invariant_shell _ _ hx

lemma stationaryChart5_radius (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    S.r_fn (proj4 (stationaryChart5 Ω₁ Ω₂ x))=S.r_fn (proj4 x) := by
  unfold stationaryChart5
  rw [proj4_embed4_5,S.rot_invariant_r _ _ _ hx]

lemma stationaryChart5_meridian (S : CompactT2HorizonShell3) (Ω₁ Ω₂ : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    S.y_fn (proj4 (stationaryChart5 Ω₁ Ω₂ x))=S.y_fn (proj4 x) := by
  unfold stationaryChart5
  rw [proj4_embed4_5,S.rot_invariant_y _ _ _ hx]

lemma stationaryChart5_translation (Ω₁ Ω₂ s : ℝ) (x : Vec5) :
    stationaryChart5 Ω₁ Ω₂ (x+s • basisVec5 0)=
      stationaryFlow5 Ω₁ Ω₂ s (stationaryChart5 Ω₁ Ω₂ x) := by
  have hx0 : (x+s • basisVec5 0) 0=x 0+s := by simp [basisVec5,EuclideanSpace.single]
  have hproj : proj4 (x+s • basisVec5 0)=proj4 x := by
    ext i; fin_cases i <;> simp [proj4,mkVec4,basisVec5,EuclideanSpace.single]
  unfold stationaryChart5 stationaryFlow5
  rw [hx0,hproj,proj4_embed4_5,embed4_5_zero,←rotT2_4_add]
  rw [show (x 0+s)*Ω₁=s*Ω₁+x 0*Ω₁ by ring,
    show (x 0+s)*Ω₂=s*Ω₂+x 0*Ω₂ by ring]

lemma jacobianMat5_time_translation (s : ℝ) (x : Vec5) :
    jacobianMat5 (fun z : Vec5 => z+s • basisVec5 0) x=1 := by
  ext σ α
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec5 => proj5CLM σ (z + s • basisVec5 0)) :=
    (proj5CLM σ).contDiff.comp (contDiff_id.add contDiff_const)
  have hd1 := hasDerivAt_along_basis5 isOpen_univ hsm.contDiffOn (mem_univ x) α
  have hfn : (fun t : ℝ => proj5CLM σ ((x + t • basisVec5 α) + s • basisVec5 0)) =
      fun t : ℝ => (x σ + s * basisVec5 0 σ) + t * basisVec5 α σ := by
    ext t; simp [proj5CLM]; ring
  have hd2 : HasDerivAt (fun t : ℝ => (x σ + s * basisVec5 0 σ) + t * basisVec5 α σ)
      (basisVec5 α σ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec5 α σ)).const_add
      (x σ + s * basisVec5 0 σ)
  rw [hfn] at hd1
  have hval := hd1.unique hd2
  change Coordinate.partialAlong basisVec5 α (fun z => proj5CLM σ (z + s • basisVec5 0)) x = _
  have hval' : pderiv5 α (fun z => proj5CLM σ (z + s • basisVec5 0)) x = basisVec5 α σ := hval
  rw [show Coordinate.partialAlong basisVec5 α (fun z => proj5CLM σ (z + s • basisVec5 0)) x =
      pderiv5 α (fun z => proj5CLM σ (z + s • basisVec5 0)) x from rfl, hval']
  simp [basisVec5, EuclideanSpace.single, Matrix.one_apply]

def stationaryChartMetric5 (Ω₁ Ω₂ : ℝ) (g : Sym2Field5) : Sym2Field5 :=
  pullbackSym2_5 (stationaryChart5 Ω₁ Ω₂) g

theorem stationaryChartMetric5_vacuum
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) (Ω₁ Ω₂ : ℝ) :
    SatisfiesEinsteinVacuum5 (stationaryChartMetric5 Ω₁ Ω₂ g) S.collarDomain5 :=
  pullback_vacuum_of_inverse S.isOpen_collarDomain5
    (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn (stationaryChartInverse5_smooth Ω₁ Ω₂).contDiffOn
    (stationaryChart5_maps S Ω₁ Ω₂) (stationaryChartInverse5_maps S Ω₁ Ω₂)
    (fun x _ => stationaryChart5_left_inverse Ω₁ Ω₂ x)
    (fun x _ => stationaryChart5_right_inverse Ω₁ Ω₂ x) hg

/-- Exact time independence in the new coordinates follows from the
original stationary Killing equation, without imposing axial symmetry. -/
theorem stationaryChartMetric5_time_translation
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hT : IsKillingField5 (stationaryGen5 Ω₁ Ω₂) g S.collarDomain5)
    (s : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    stationaryChartMetric5 Ω₁ Ω₂ g (x+s • basisVec5 0)=
      stationaryChartMetric5 Ω₁ Ω₂ g x := by
  let F := stationaryChart5 Ω₁ Ω₂
  let U := fun z : Vec5 => z+s • basisVec5 0
  let T := stationaryFlow5 Ω₁ Ω₂ s
  have hU : MapsTo U S.collarDomain5 S.collarDomain5 := by
    intro z hz
    have he : proj4 (U z)=proj4 z := by
      ext i; fin_cases i <;> simp [U,proj4,mkVec4,basisVec5,EuclideanSpace.single]
    change proj4 (U z)∈S.U_shell
    rw [he]
    exact hz
  have hUsm : ContDiff ℝ (⊤ : ℕ∞) U := contDiff_id.add contDiff_const
  have hTsm : ContDiff ℝ (⊤ : ℕ∞) T :=
    (stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)
  have he : F ∘ U=T ∘ F := funext (stationaryChart5_translation Ω₁ Ω₂ s)
  have h1 := pullbackSym2_5_comp S.isOpen_collarDomain5 S.isOpen_collarDomain5
    hUsm.contDiffOn hU (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn g hx
  have h2 := pullbackSym2_5_comp S.isOpen_collarDomain5 S.isOpen_collarDomain5
    (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn (stationaryChart5_maps S Ω₁ Ω₂)
    hTsm.contDiffOn g hx
  rw [he,h2] at h1
  have hinv := pullbackSym2_5_stationaryFlow5_eq S S.isOpen_collarDomain5 hg.smooth hT s
    (F x) (stationaryChart5_maps S Ω₁ Ω₂ hx)
  change pullbackSym2_5 T g (F x)=g (F x) at hinv
  change (jacobianMat5 F x)ᵀ * pullbackSym2_5 T g (F x) * jacobianMat5 F x=
    (jacobianMat5 U x)ᵀ * pullbackSym2_5 F g (U x) * jacobianMat5 U x at h1
  have hJ : jacobianMat5 U x=1 := jacobianMat5_time_translation s x
  rw [hinv,hJ,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one] at h1
  exact h1.symm

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
