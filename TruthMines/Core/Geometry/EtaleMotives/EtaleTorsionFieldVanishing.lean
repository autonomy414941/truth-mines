/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.EtaleFieldGmDirectVanishing
public import TruthMines.Core.Geometry.EtaleMotives.FieldGaloisGeometricStalk
public import TruthMines.Core.FieldTheory.C1.CohomologicalDimension
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.PrimaryTorsionVanishing

/-!
# Torsion coefficient cohomology over C1 fields

The coefficient is an arbitrary abelian sheaf on the actual small étale
site whose geometric stalks are torsion groups. No uniformly bounded
exponent or constructibility hypothesis is imposed. The C1 bound on
each primary Galois cohomological dimension then gives vanishing in
degrees at least two, including the higher direct images into an
arbitrary scheme.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.Geometry.EtaleMotives.EtaleSplitCohomology
open TruthMines.Core.Geometry.EtaleMotives.EtaleFiniteGmVanishing
open TruthMines.Core.Geometry.EtaleMotives.EtaleFieldDirectGm
open TruthMines.Core.FieldTheory.C1
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace TruthMines.Core.Geometry.EtaleMotives.EtaleTorsionCohomology

universe u

/-- The usual étale torsion condition: each element of each actual
geometric stalk is killed by a positive integer. -/
def IsTorsionEtaleSheaf {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology Ab.{u}) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (a : ((Scheme.pointSmallEtale s).sheafFiber (A:=Ab.{u})).obj F),
    ∃ m : ℕ, 0 < m ∧ m • a = 0


section LocalTorsion
open TopologicalSpace IsLocalRing GrothendieckTopology
open TruthMines.Core.Geometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.Geometry.EtaleMotives.GeometricStrictHenselization
open TruthMines.Core.Geometry.EtaleMotives.StrictHenselization

/-- Local annihilation of a section by a positive natural number,
as a genuine sieve on the étale site. -/
def annihilatorSieve {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology Ab.{u})
    {V : X.Etale} (a : F.obj.obj (op V)) : Sieve V where
  arrows := fun W g => ∃ m : ℕ, 0 < m ∧ m • F.obj.map g.op a = 0
  downward_closed := by
    intro W U g hg f
    obtain ⟨m,hm,hzero⟩ := hg
    refine ⟨m,hm,?_⟩
    change m • F.obj.map (f ≫ g).op a = 0
    rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply,← map_nsmul,hzero,map_zero]

/-- The stalkwise torsion condition is exactly local annihilation of
sections on the actual étale site. There is no assumption that all
sections are killed by one common integer. -/
theorem torsion_iff_locally_annihilated {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology Ab.{u}) :
    IsTorsionEtaleSheaf F ↔
      ∀ (V : X.Etale) (a : F.obj.obj (op V)),
        annihilatorSieve F a ∈ X.smallEtaleTopology V := by
  constructor
  · intro hF V a
    let S := annihilatorSieve F a
    let I := Σ W : X.Etale, {g : W ⟶ V // S g}
    let W (i : I) := i.1
    let g (i : I) := i.2.val
    have eq : Sieve.ofArrows W g = S := by
      apply le_antisymm
      · rw [Sieve.ofArrows,Sieve.generate_le_iff]
        rintro _ _ ⟨i⟩
        exact i.2.property
      · intro U f hf
        exact Sieve.ofArrows_mk W g ⟨U,f,hf⟩
    rw [show annihilatorSieve F a = Sieve.ofArrows W g from eq.symm,
      Scheme.ofArrows_mem_smallEtaleTopology_iff,Set.eq_univ_iff_forall]
    intro y
    let Ω := ΩR (V.left.presheaf.stalk y)
    let t := canonicalPoint V.left y
    let s := t ≫ V.hom
    let v : (Φ s).fiber.obj V := Over.homMk t rfl
    obtain ⟨m,hm,hzero⟩ := hF Ω s ((Φ s).toPresheafFiber V v F.obj a)
    have hz : (Φ s).toPresheafFiber V v F.obj (m • a) =
        (Φ s).toPresheafFiber V v F.obj 0 := by
      rw [map_nsmul,hzero,map_zero]
    obtain ⟨U,d,w,hw,ha⟩ := ((Φ s).toPresheafFiber_eq_iff'
      (P:=F.obj) V v (m • a) 0).mp hz
    have ha' : S d := ⟨m,hm,by simpa only [map_nsmul,map_zero] using ha⟩
    have ht : w.left ≫ d.left = t := congrArg Over.Hom.left hw
    refine Set.mem_iUnion.2 ⟨⟨U,d,ha'⟩,w.left (closedPoint Ω),?_⟩
    exact (congrArg (fun f : Spec (.of Ω) ⟶ V.left => f (closedPoint Ω)) ht).trans
      (by
        calc
          t (closedPoint Ω) = t (default : Spec (.of Ω)) := congrArg t (Subsingleton.elim _ _)
          _ = y := canonicalPoint_x V.left y)
  · intro h Ω _ _ s x
    obtain ⟨V,v,a,rfl⟩ := (Φ s).toPresheafFiber_jointly_surjective (P:=F.obj) x
    obtain ⟨W,g,hg,w,hw⟩ := (Φ s).jointly_surjective _ (h V a) v
    obtain ⟨m,hm,ha⟩ := hg
    refine ⟨m,hm,?_⟩
    rw [← hw,← Point.toPresheafFiber_w,ConcreteCategory.comp_apply]
    change m • (Φ s).toPresheafFiber W w F.obj (F.obj.map g.op a) = 0
    rw [← map_nsmul,ha,map_zero]
end LocalTorsion

theorem inverseImage_torsion {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F : Sheaf X.smallEtaleTopology Ab.{u}} (hF : IsTorsionEtaleSheaf F) :
    IsTorsionEtaleSheaf ((etaleInverseImage f Ab.{u}).obj F) := by
  intro Ω _ _ s a
  let e := ((etaleInverseStalkIso f Ab.{u} s).app F).addCommGroupIsoToAddEquiv
  obtain ⟨m,hm,ha⟩ := hF Ω (s ≫ f) (e a)
  exact ⟨m,hm,e.injective (by simpa only [map_nsmul,map_zero] using ha)⟩

variable (K : Type) [Field K]

/-- The genuine small étale cohomology of a C1 field vanishes in degrees
at least two for all torsion abelian sheaves. -/
theorem fieldEtaleTorsionH_subsingleton (hK : IsC1Field K)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology Ab.{0})
    (hF : IsTorsionEtaleSheaf F) (n : ℕ) :
    Subsingleton (etaleH (Spec (.of K)) F (n+2)) := by
  let Ω := SeparableClosure K
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  let M := (fieldEtaleAbelianGaloisEquivalence K Ω).functor.obj F
  let e := (fieldEtaleStalkComparison K Ω F).addCommGroupIsoToAddEquiv
  have ht (a : M.obj) : ∃ m : ℕ, 0 < m ∧ m • a = 0 := by
    obtain ⟨m,hm,ha⟩ := hF Ω (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (e a)
    refine ⟨m,hm,e.injective ?_⟩
    rw [map_nsmul,map_zero,ha]
  letI : T2Space (Ω ≃ₐ[K] Ω) := krullTopology_t2
  haveI := torsionCohomology_succ_subsingleton (n+1)
    (G:= Ω ≃ₐ[K] Ω) (fun p hp A hpA hA => by
      letI : Fact p.Prime := ⟨hp⟩
      exact (hasPCohomologicalDimensionLE_of_isC1Field K Ω p hK) A hA
        (fun a => ⟨1, by simpa using hpA a⟩) (n+2) (by omega)) M.obj M.property ht
  exact (fieldEtaleContinuousCohomologyEquiv K Ω F (n+2)).injective.subsingleton

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of K)) [Etale g] [IsAffine Y]

include g in
theorem affineEtaleTorsionH_subsingleton (hK : IsC1Field K)
    (F : Sheaf Y.smallEtaleTopology Ab.{0}) (hF : IsTorsionEtaleSheaf F)
    (n : ℕ) : Subsingleton (etaleH Y F (n+2)) := by
  obtain ⟨I,hi,L,hL,hC1,⟨e⟩⟩ := affineEtaleC1Components K g hK
  letI := hL
  apply split_cohom_subsingleton (compEtale L Y e) (compArrow L Y e) e (fun i => rfl)
  intro i
  let i' := comp L Y e i
  exact fieldEtaleTorsionH_subsingleton (L i) (hC1 i) _
    (inverseImage_torsion i' hF) n

variable {X : Scheme.{0}} (f : Spec (.of K) ⟶ X)

theorem higherLocalTorsionZero (V : X.Etale) [IsAffine V.left] (hK : IsC1Field K)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology Ab.{0})
    (hF : IsTorsionEtaleSheaf F) (n : ℕ) :
    IsZero (((higherDirectImagePresheaf f (n+2)).obj F).obj (op V)) := by
  let W := (etaleBase f).obj V
  letI : Etale W.hom := W.prop
  letI : IsAffine W.left := affineBaseChange K f V
  letI : IsAffine ((𝟭 Scheme).obj W.left) := ‹IsAffine W.left›
  let e := (higherDirectImageLocalCohomNatIso f V (n+2)).app F
  exact (AddCommGrpCat.isZero_iff_subsingleton.2
    (affineEtaleTorsionH_subsingleton K W.hom hK _ (inverseImage_torsion W.hom hF) n)).of_iso e

/-- All higher direct images in degrees at least two of torsion étale
coefficients from a C1 field vanish, for an arbitrary structural map. -/
theorem higherFieldDirectTorsionZero (hK : IsC1Field K)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology Ab.{0})
    (hF : IsTorsionEtaleSheaf F) (n : ℕ) :
    IsZero (((etaleDirectImage (C:=Ab.{0}) f).rightDerived (n+2)).obj F) :=
  higherFieldDirectZero_of_affine K f F (n+2)
    (fun V _ => higherLocalTorsionZero K f V hK F hF n)

end TruthMines.Core.Geometry.EtaleMotives.EtaleTorsionCohomology
