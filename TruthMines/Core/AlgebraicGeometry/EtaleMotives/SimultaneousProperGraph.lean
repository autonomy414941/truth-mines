/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineNeighborhoodDescent
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveProjectiveGraph

/-! # Simultaneous proper graphs of regular coordinates at the generic point

A finite family of maps into proper (AF) schemes lives in a single proper
(AF) parameter scheme. The schematic closure of the generic graph is integral
and proper birational over the original variety. No projectivity or normality
of the original variety is required.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u v
set_option backward.isDefEq.respectTransparency false

private theorem affine_AF (B : Scheme.{u}) [IsAffine B] : HasFiniteAffineNeighborhoods B :=
  fun _ ↦ ⟨⊤,isAffineOpen_top _,fun _ _ ↦ trivial⟩

/-- A finite collection of maps over an affine base can be recorded in one
proper (AF) scheme, with each coordinate recovered by an actual morphism. -/
theorem finite_proper_coordinates {ι : Type v} {B T : Scheme.{u}} [IsAffine B]
    (b : T ⟶ B) {V : ι → Scheme.{u}} (s : ∀ i, V i ⟶ B) [∀ i, IsProper (s i)]
    (hV : ∀ i, HasFiniteAffineNeighborhoods (V i)) (c : ∀ i, T ⟶ V i)
    (hc : ∀ i, c i ≫ s i = b) (I : Finset ι) :
    ∃ (P : Scheme.{u}) (t : P ⟶ B) (_ : IsProper t) (_ : HasFiniteAffineNeighborhoods P)
      (v : T ⟶ P), v ≫ t = b ∧ ∀ i ∈ I, ∃ π : P ⟶ V i, π ≫ s i = t ∧ v ≫ π = c i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨B,𝟙 B,inferInstance,affine_AF B,b,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨P,t,ht,hP,v,hv,H⟩ := ih
    let π := pullback.fst t (s i)
    let ρ := pullback.snd t (s i)
    let a := pullback.lift v (c i) (hv.trans (hc i).symm)
    refine ⟨pullback t (s i),π ≫ t,inferInstanceAs (IsProper (pullback.fst t (s i) ≫ t)),
      finiteAffineNeighborhoods_pullback t (s i) hP (hV i),a,by simp [a,π,hv],?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨ρ,pullback.condition.symm,by simp [a,ρ]⟩
    · obtain ⟨q,hq,he⟩ := H j hj
      exact ⟨π ≫ q,by simp [hq],by simp [π,a,he]⟩

/-- Close the generic graph. The graph point dominates its integral image,
and its projection induces an isomorphism of the actual function fields. -/
theorem exists_proper_generic_graph {K : Type u} [Field K] {X P : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s]
    (t : P ⟶ Spec (.of K)) [IsProper t] (v : genericSpec X ⟶ P) (hv : v ≫ t = genericMap X ≫ s) :
    ∃ (G : Scheme.{u}) (_ : IsIntegral G) (_ : _root_.AlgebraicGeometry.IsNoetherian G)
      (j : G ⟶ pullback s t) (_ : IsClosedImmersion j) (a : genericSpec X ⟶ G)
      (_ : IsDominant a) (p : G ⟶ X) (_ : IsProper p) (_ : IsDominant p) (q : G ⟶ P),
      p = j ≫ pullback.fst s t ∧ q = j ≫ pullback.snd s t ∧ a ≫ p = genericMap X ∧
      a ≫ q = v ∧ Function.Bijective (functionFieldMapOfGeneric p (map_generic_of_dominant p)) := by
  let r := pullback.lift (genericMap X) v hv.symm
  have : QuasiCompact r := QuasiCompact.of_comp r (pullback.fst s t)
  let G := r.image
  have : IsIntegral G := integral_scheme_image r
  let a := r.toImage
  let p : G ⟶ X := r.imageι ≫ pullback.fst s t
  let q : G ⟶ P := r.imageι ≫ pullback.snd s t
  have : IsDominant a := inferInstanceAs (IsDominant r.toImage)
  have : IsProper p := inferInstanceAs (IsProper (r.imageι ≫ pullback.fst s t))
  have ep : a ≫ p = genericMap X := by
    simp only [a,p,Scheme.Hom.toImage_imageι_assoc]; exact pullback.lift_fst ..
  have eq : a ≫ q = v := by
    simp only [a,q,Scheme.Hom.toImage_imageι_assoc]; exact pullback.lift_snd ..
  obtain ⟨hp,hb⟩ := generic_factor_birational a p ep
  have : IsDominant p := dominant_of_hits_generic _ hp
  have : _root_.AlgebraicGeometry.IsNoetherian G := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (p ≫ s)
    __ := QuasiCompact.compactSpace_of_compactSpace (p ≫ s) }
  exact ⟨G,inferInstance,inferInstance,r.imageι,inferInstance,a,inferInstance,p,inferInstance,
    inferInstance,q,rfl,rfl,ep,eq,hb⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
