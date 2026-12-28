/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingQuotientInverse5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}

structure ReslicingOrbitChart (T : ReslicingGeodesicTube C) where
  ε : ℝ
  ε_pos : 0<ε
  ε_le : ε≤S.r₀/2
  ε_time : ε≤T.δ/2
  source_subset : ReslicingGeodesicTube.shellRadiusSet S ε⊆T.tubeDomain
  target_open : IsOpen (T.quotientTube '' ReslicingGeodesicTube.shellRadiusSet S ε)
  inj : InjOn T.quotientTube (ReslicingGeodesicTube.shellRadiusSet S ε)
  inv : Vec4→Vec4
  inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) inv (T.quotientTube '' ReslicingGeodesicTube.shellRadiusSet S ε)
  inv_maps : MapsTo inv (T.quotientTube '' ReslicingGeodesicTube.shellRadiusSet S ε)
    (ReslicingGeodesicTube.shellRadiusSet S ε)
  left_inv : LeftInvOn inv T.quotientTube (ReslicingGeodesicTube.shellRadiusSet S ε)
  right_inv : RightInvOn inv T.quotientTube (T.quotientTube '' ReslicingGeodesicTube.shellRadiusSet S ε)

theorem exists_reslicingOrbitChart (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (T : ReslicingGeodesicTube C) : Nonempty (ReslicingOrbitChart T) := by
  obtain ⟨ε,hε,hεr,hεδ,hsub,hO,hi,i,his,hm,hl,hr⟩ := T.quotientTube_uniform_inverse D
  exact ⟨⟨ε,hε,hεr,hεδ,hsub,hO,hi,i,his,hm,hl,hr⟩⟩

namespace ReslicingOrbitChart

variable (B : ReslicingOrbitChart T)

def spatialSource := ReslicingGeodesicTube.shellRadiusSet S B.ε

def spatialTarget := T.quotientTube '' B.spatialSource

def source := S.subcollarSet5 B.ε

def target := S.collarDomain5 ∩ (stationaryQuotient5 Ω₁ Ω₂) ⁻¹' B.spatialTarget

lemma source_open : IsOpen B.source := by
  change IsOpen (proj4 ⁻¹' B.spatialSource)
  exact (ReslicingGeodesicTube.shellRadiusSet_open S B.ε).preimage contDiff_proj4.continuous

lemma target_isOpen : IsOpen B.target :=
  S.isOpen_collarDomain5.inter (B.target_open.preimage (stationaryQuotient5_smooth Ω₁ Ω₂).continuous)

lemma spatialSource_rot {q : Vec4} (hq : q∈B.spatialSource) (a b : ℝ) :
    rotT2_4 a b q∈B.spatialSource := by
  refine ⟨S.rot_invariant_shell a b hq.1,?_⟩
  change |S.r_fn (rotT2_4 a b q)| < B.ε
  rw [S.rot_invariant_r a b q hq.1]
  exact hq.2

lemma section_subset_spatialSource : S.crossSectionSet3⊆B.spatialSource := by
  intro q hq
  exact ⟨hq.1,by change |S.r_fn q| < B.ε
                 rw [hq.2,abs_zero]; exact B.ε_pos⟩

lemma horizon_subset_source : S.horizonSet5⊆B.source := fun _ hx => B.section_subset_spatialSource hx


def forward (_B : ReslicingOrbitChart T) (x : Vec5) : Vec5 :=
  stationaryFlow5 Ω₁ Ω₂ (x 0) (T.tube0 (stationaryQuotient5 Ω₁ Ω₂ x))

def inverse (y : Vec5) : Vec5 :=
  let q := B.inv (stationaryQuotient5 Ω₁ Ω₂ y)
  let t := y 0-T.tube0 q 0
  embed4_5 t (rotT2_4 (t*Ω₁) (t*Ω₂) q)

lemma quotient_source {x : Vec5} (hx : x∈B.source) :
    stationaryQuotient5 Ω₁ Ω₂ x∈B.spatialSource :=
  B.spatialSource_rot (show proj4 x∈B.spatialSource from hx) _ _

lemma forward_maps : MapsTo B.forward B.source B.target := by
  intro x hx
  have hq := B.quotient_source hx
  have ht := T.tube0_mem (B.source_subset hq)
  refine ⟨?_,?_⟩
  · change rotT2_4 _ _ (proj4 (T.tube0 (stationaryQuotient5 Ω₁ Ω₂ x)))∈S.U_shell
    exact S.rot_invariant_shell _ _ ht
  · change stationaryQuotient5 Ω₁ Ω₂ (B.forward x)∈B.spatialTarget
    unfold forward
    rw [stationaryQuotient5_invariant]
    exact ⟨_,hq,rfl⟩

lemma inverse_maps : MapsTo B.inverse B.target B.source := by
  intro y hy
  let q := B.inv (stationaryQuotient5 Ω₁ Ω₂ y)
  let t := y 0-T.tube0 q 0
  change proj4 (embed4_5 t (rotT2_4 (t*Ω₁) (t*Ω₂) q))∈B.spatialSource
  rw [proj4_embed4_5]
  exact B.spatialSource_rot (B.inv_maps hy.2) _ _

lemma quotient_inverse (y : Vec5) :
    stationaryQuotient5 Ω₁ Ω₂ (B.inverse y)=B.inv (stationaryQuotient5 Ω₁ Ω₂ y) := by
  let q := B.inv (stationaryQuotient5 Ω₁ Ω₂ y)
  let t := y 0-T.tube0 q 0
  have h : B.inverse y=stationaryFlow5 Ω₁ Ω₂ t (embed4_5 0 q) := by
    unfold inverse stationaryFlow5
    rw [proj4_embed4_5,embed4_5_zero,zero_add]
  rw [h,stationaryQuotient5_invariant]
  simp [stationaryQuotient5,q,proj4_embed4_5,embed4_5_zero,rotT2_4_zero]

lemma full_left_inv {x : Vec5} (hx : x∈B.source) : B.inverse (B.forward x)=x := by
  let q := stationaryQuotient5 Ω₁ Ω₂ x
  have hq := B.quotient_source hx
  have he : B.inv (stationaryQuotient5 Ω₁ Ω₂ (B.forward x))=q := by
    unfold forward
    rw [stationaryQuotient5_invariant]
    exact B.left_inv hq
  unfold inverse
  rw [he]
  have ht : B.forward x 0-T.tube0 q 0=x 0 := by
    unfold forward stationaryFlow5
    rw [embed4_5_zero]
    change T.tube0 q 0+x 0-T.tube0 q 0=x 0
    ring
  change embed4_5 (B.forward x 0-T.tube0 q 0)
    (rotT2_4 ((B.forward x 0-T.tube0 q 0)*Ω₁) ((B.forward x 0-T.tube0 q 0)*Ω₂) q)=x
  rw [ht]
  simpa only [stationaryFlow5,embed4_5_zero,proj4_embed4_5,zero_add] using stationaryQuotient5_inverse Ω₁ Ω₂ x

lemma full_right_inv {y : Vec5} (hy : y∈B.target) : B.forward (B.inverse y)=y := by
  let q := B.inv (stationaryQuotient5 Ω₁ Ω₂ y)
  let t := y 0-T.tube0 q 0
  have hq : T.quotientTube q=stationaryQuotient5 Ω₁ Ω₂ y := B.right_inv hy.2
  unfold forward
  rw [B.quotient_inverse]
  have ht : B.inverse y 0=t := embed4_5_zero _ _
  rw [ht]
  calc
    stationaryFlow5 Ω₁ Ω₂ t (T.tube0 q) =
        stationaryFlow5 Ω₁ Ω₂ t (stationaryFlow5 Ω₁ Ω₂ (T.tube0 q 0)
          (embed4_5 0 (stationaryQuotient5 Ω₁ Ω₂ (T.tube0 q)))) :=
      congr_arg _ (stationaryQuotient5_inverse Ω₁ Ω₂ (T.tube0 q)).symm
    _ = y := by
      rw [←stationaryFlow5_add,show t+T.tube0 q 0=y 0 by dsimp [t]; ring]
      change stationaryFlow5 Ω₁ Ω₂ (y 0) (embed4_5 0 (T.quotientTube q))=y
      rw [hq,stationaryQuotient5_inverse]

lemma forward_equivariant (s : ℝ) (x : Vec5) :
    B.forward (stationaryFlow5 Ω₁ Ω₂ s x)=stationaryFlow5 Ω₁ Ω₂ s (B.forward x) := by
  unfold forward
  rw [stationaryQuotient5_invariant,show stationaryFlow5 Ω₁ Ω₂ s x 0=x 0+s from embed4_5_zero _ _,
    ←stationaryFlow5_add,add_comm]

lemma forward_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) B.forward B.source := by
  have hT := (T.tube0_smooth D).comp (stationaryQuotient5_smooth Ω₁ Ω₂).contDiffOn
    (fun _ hx => B.source_subset (B.quotient_source hx))
  exact (stationaryFlow5_joint_smooth Ω₁ Ω₂).comp_contDiffOn
    ((proj5CLM 0).contDiff.contDiffOn.prodMk hT)

lemma inverse_smooth (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) B.inverse B.target := by
  let q := fun y => B.inv (stationaryQuotient5 Ω₁ Ω₂ y)
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q B.target :=
    B.inv_smooth.comp (stationaryQuotient5_smooth Ω₁ Ω₂).contDiffOn (fun _ hy => hy.2)
  have hT := (T.tube0_smooth D).comp hq (fun _ hy => B.source_subset (B.inv_maps hy.2))
  let t := fun y : Vec5 => y 0-T.tube0 (q y) 0
  have ht : ContDiffOn ℝ (⊤ : ℕ∞) t B.target :=
    (proj5CLM 0).contDiff.contDiffOn.sub ((proj5CLM 0).contDiff.comp_contDiffOn hT)
  have hrot : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => rotT2_4 (t y*Ω₁) (t y*Ω₂) (q y)) B.target := by
    change ContDiffOn ℝ (⊤ : ℕ∞) ((fun p : ℝ×ℝ×Vec4 => rotT2_4 p.1 p.2.1 p.2.2) ∘
      (fun y => (t y*Ω₁,t y*Ω₂,q y))) B.target
    exact contDiff_rotT2_4.comp_contDiffOn ((ht.mul contDiffOn_const).prodMk ((ht.mul contDiffOn_const).prodMk hq))
  exact contDiff_embed4_5.comp_contDiffOn (ht.prodMk hrot)

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
