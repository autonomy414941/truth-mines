module

public import TruthMines.VacuumTrappedSurfaces.GaussianInitialPatches
public import TruthMines.Core.Geometry.Lorentzian.NeighborhoodGluing

/-! # One true bilinear tensor around the entire initial hypersurface

Local Gaussian developments agree as actual tangent tensors, rather than
only their coordinate entries. The closed-zero-section gluing theorem
then supplies a whole, possibly variable-width, open spacetime neighborhood.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle
open scoped ContDiff Manifold Topology
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Bilin" => (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

namespace GaussianInitialPatch
variable {a : VacuumInitialData Vec3 S}

/-- Each local development determines the actual bilinear tangent form on
the product spacetime by pullback along its real atlas chart. -/
def form (P : GaussianInitialPatch a) (z : ℝ × S) : Bilin :=
  let C := productChart P.c
  let J := mfderiv I₄ I₄ C z
  (matrixPair4 (P.h (C z))).bilinearComp J J

/-- The coordinate coincidence on overlaps is an actual ambient tensor
germ equality, via the chain rule for the genuine manifold derivatives. -/
theorem form_agree (P Q : GaussianInitialPatch a) (s : S)
    (hs : ((0:ℝ),s)∈P.domain) (ht : ((0:ℝ),s)∈Q.domain) :
    P.form =ᶠ[𝓝 ((0:ℝ),s)] Q.form := by
  let C := productChart P.c
  let D := productChart Q.c
  let F := C.symm.trans D
  let e := P.c.symm.trans Q.c
  have cA : C ∈ IsManifold.maximalAtlas I₄ ∞ (ℝ × S) := productChart_mem_maximalAtlas P.c P.atlas_mem
  have dA : D ∈ IsManifold.maximalAtlas I₄ ∞ (ℝ × S) := productChart_mem_maximalAtlas Q.c Q.atlas_mem
  have c3 : P.c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.subset_maximalAtlas P.atlas_mem
  have d3 : Q.c ∈ IsManifold.maximalAtlas I₃ ∞ S := IsManifold.subset_maximalAtlas Q.atlas_mem
  have sC : ContDiffOn ℝ ∞ (F : Vec4 → Vec4) F.source := by
    have E := liftSpatial_smooth (initialTransition_smooth P.c Q.c c3 d3)
    simpa only [F,C,D,productChart_transition,productChart_transition_source] using E
  have h0 : C (0,s) = initialSlice (P.c s) := by
    apply splitChart.injective
    rw [productChart_apply,splitChart.apply_symm_apply,split_initial]
  have E := P.coordinate_agree Q s hs ht
  have E' : P.h =ᶠ[𝓝 (C (0,s))] pullbackSym2_4 F Q.h := by
    rw [h0]
    exact E
  have ev := (C.continuousAt hs.1).tendsto.eventually E'
  filter_upwards [P.open_domain.mem_nhds hs,Q.open_domain.mem_nhds ht,ev] with z zp zq eq
  have zC : C z∈F.source := by
    refine ⟨C.map_source zp.1,?_⟩
    change C.symm (C z)∈D.source
    rw [C.left_inv zp.1]
    exact zq.1
  have Dv := (sC.contDiffAt (F.open_source.mem_nhds zC)).differentiableAt (by simp)
  have compos : ((F : Vec4 → Vec4) ∘ (C : ℝ × S → Vec4)) =ᶠ[𝓝 z] (D : ℝ × S → Vec4) := by
    filter_upwards [C.open_source.mem_nhds zp.1] with x hx
    change D (C.symm (C x)) = D x
    rw [C.left_inv hx]
  have chain (v : Vec4) : fderiv ℝ F (C z) (mfderiv I₄ I₄ C z v) = mfderiv I₄ I₄ D z v := by
    have E := mfderiv_comp_apply (g := (F : Vec4 → Vec4)) (f := (C : ℝ × S → Vec4)) z
      Dv.mdifferentiableAt ((contMDiffAt_of_mem_maximalAtlas cA zp.1).mdifferentiableAt (by simp)) v
    rw [compos.mfderiv_eq (I := I₄) (I' := I₄),mfderiv_eq_fderiv] at E
    exact E.symm
  have fz : F (C z) = D z := compos.self_of_nhds
  apply ContinuousLinearMap.ext; intro v
  apply ContinuousLinearMap.ext; intro w
  change matrixPair4 (P.h (C z)) (mfderiv I₄ I₄ C z v) (mfderiv I₄ I₄ C z w) =
    matrixPair4 (Q.h (D z)) (mfderiv I₄ I₄ D z v) (mfderiv I₄ I₄ D z w)
  have pull := pullbackSym2_4_to_bilinForm4 (g₁ := P.h) (g₂ := Q.h) Dv eq.symm
    (mfderiv I₄ I₄ C z v) (mfderiv I₄ I₄ C z w)
  rw [←matrixPair4_eq_bilinForm4,←matrixPair4_eq_bilinForm4,chain,chain,fz] at pull
  exact pull.symm

end GaussianInitialPatch

variable [T2Space S] [SecondCountableTopology S]

/-- Global germ gluing for arbitrary noncompact initial manifolds. The open
set includes every point of the initial slice, and each point of the open
set has a genuine local vacuum tensor representative. -/
theorem exists_glued_vacuum_tensor (a : VacuumInitialData Vec3 S) :
    ∃ (P : S → GaussianInitialPatch a) (N : TopologicalSpace.Opens (ℝ × S)) (B : (ℝ × S) → Bilin),
      (∀ s, ((0:ℝ),s)∈N) ∧
      (∀ z∈N, ∃ i, z∈(P i).domain ∧ B =ᶠ[𝓝 z] (P i).form) ∧
      (∀ s i, ((0:ℝ),s)∈(P i).domain → B =ᶠ[𝓝 ((0:ℝ),s)] (P i).form) := by
  classical
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace Vec3 S
  choose P hP using fun s : S => GaussianInitialPatch.exists_patch a s
  let A := Set.range (Prod.mk (0:ℝ) : S → ℝ × S)
  have eq : A = Prod.fst ⁻¹' ({0} : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨s,rfl⟩; rfl
    · intro h
      exact ⟨z.2,Prod.ext (Eq.symm (show z.1 = 0 from h)) rfl⟩
  have hA : IsClosed A := eq ▸ isClosed_singleton.preimage continuous_fst
  have cover : A ⊆ ⋃ i, (P i).domain := by
    rintro z ⟨s,rfl⟩
    exact Set.mem_iUnion_of_mem s (hP s)
  obtain ⟨N,B,oN,subN,loc,agrees⟩ := NeighborhoodGluing.glue_near_closed hA
    (fun i => (P i).domain) (fun i => (P i).open_domain) cover (fun i => (P i).form)
      (fun z ⟨s,hs⟩ i hi j hj => hs ▸ (P i).form_agree (P j) s (hs ▸ hi) (hs ▸ hj))
  exact ⟨P,⟨N,oN⟩,B,fun s => subN (mem_range_self s),loc,fun s i h => agrees _ (mem_range_self s) i h⟩

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
