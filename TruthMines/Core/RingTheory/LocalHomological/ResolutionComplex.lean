module

public import TruthMines.Core.RingTheory.LocalHomological.MinimalResolution
public import TruthMines.Core.RingTheory.LocalHomological.HomologyBasics
public import TruthMines.Core.RingTheory.LocalHomological.TensorSingle
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory Pretriangulated
open HomologicalComplex ComplexShape IsLocalRing CochainComplex
open ComplexTensor HomologyBasics

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace FiniteMod

/-- The actual finite free cochain resolution of a finite module. -/
def freeCpx (X : FiniteMod R) : FiniteFreeComplex R where
  obj := X.complex.extend embeddingDownNat
  finite i := by
    by_cases hi : 0 < i
    · letI := ModuleCat.subsingleton_of_isZero
        (X.complex.isZero_extend_X embeddingDownNat i (fun n h => by
          change -(n:ℤ)=i at h; omega))
      infer_instance
    · have h : embeddingDownNat.f (-i).toNat=i := by
        change -(((-i).toNat:ℕ):ℤ)=i
        omega
      exact (Module.Finite.equiv_iff (X.complex.extendXIso embeddingDownNat h).toLinearEquiv).mpr
        (show Module.Finite R (Fin (X.rank (-i).toNat) →₀ R) from inferInstance)
  zero i hi := X.complex.isZero_extend_X embeddingDownNat i (fun n h => by
    change -(n:ℤ)=i at h; omega)
  rank := X.rank
  termIso n := X.complex.extendXIso embeddingDownNat rfl

def pointCpx (X : FiniteMod R) : FiniteComplex R := FiniteComplex.single X.obj

/-- The honest augmentation, transported through the native extension
of a homological complex into the nonpositive cochain degrees. -/
def augmentation (X : FiniteMod R) : X.freeCpx.obj ⟶ X.pointCpx.obj :=
  HomologicalComplex.extendMap X.resolution.π embeddingDownNat ≫
    (HomologicalComplex.extendSingleIso embeddingDownNat X.obj 0 0 rfl).hom

instance (X : FiniteMod R) : QuasiIso X.augmentation := by
  haveI : QuasiIso (HomologicalComplex.extendMap X.resolution.π embeddingDownNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance
  unfold augmentation
  infer_instance

theorem freeCpx_rank_syzygy (X : FiniteMod R) (n j : ℕ) :
    (X.syzygy n).freeCpx.rank j = X.rank (n+j) := by
  change coverRank R ((X.syzygy n).syzygy j).obj = coverRank R (X.syzygy (n+j)).obj
  rw [X.syzygy_add]

/-- The actual short exact minimal-cover sequence. -/
def coverSequence (X : FiniteMod R) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk X.incl X.cover X.incl_cover

theorem coverSequence_shortExact (X : FiniteMod R) : X.coverSequence.ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 X.incl_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 X.cover_surjective
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    exact ⟨⟨y,hy⟩,rfl⟩

/-- The same exact sequence of actual modules as point complexes. -/
def coverPointSequence (X : FiniteMod R) : ShortComplex (Cpx R) :=
  X.coverSequence.map (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0)

theorem coverPointSequence_shortExact (X : FiniteMod R) :
    X.coverPointSequence.ShortExact :=
  X.coverSequence_shortExact.map_of_exact _

/-- Use the genuine augmentation of the next syzygy in the minimal
cover, to form a degreewise free cone resolving X itself. -/
def coverConeMap (X : FiniteMod R) :
    X.next.freeCpx.obj ⟶ (FiniteComplex.single X.free).obj :=
  X.next.augmentation ≫ X.coverPointSequence.f

def coverCone (X : FiniteMod R) : FiniteComplex R :=
  FiniteComplex.cone X.coverConeMap

/-- A commutative square of chain maps with quasi-isomorphisms on the
two vertical sides induces a quasi-isomorphism of the genuine cones.
The proof uses the native distinguished triangle in the derived category. -/
theorem coneMap_quasiIso {K L K' L' : Cpx R} (f : K ⟶ L) (g : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (h : f≫b=a≫g)
    [QuasiIso a] [QuasiIso b] :
    QuasiIso (mappingCone.map f g a b h) := by
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  let Qh := DerivedCategory.Qh (C := ModuleCat R)
  let Q₀ := HomotopyCategory.quotient (ModuleCat R) (.up ℤ)
  let T := Qh.mapTriangle.obj (mappingCone.triangleh f)
  let T' := Qh.mapTriangle.obj (mappingCone.triangleh g)
  let m : T ⟶ T' := Qh.mapTriangle.map (Q₀.mapTriangle.map
    (mappingCone.triangleMap f g a b h))
  have hT := Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
  have hT' := Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished g)
  have ha' : IsIso m.hom₁ := by
    change IsIso (Qh.map (Q₀.map a))
    apply (DerivedCategory.isIso_Qh_map_iff _).2
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff,HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  have hb' : IsIso m.hom₂ := by
    change IsIso (Qh.map (Q₀.map b))
    apply (DerivedCategory.isIso_Qh_map_iff _).2
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff,HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  have hm := Pretriangulated.isIso₃_of_isIso₁₂ m hT hT' ha' hb'
  change IsIso (Qh.map (Q₀.map (mappingCone.map f g a b h))) at hm
  have hm' := (DerivedCategory.isIso_Qh_map_iff _).1 hm
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 hm'

/-- The cone of the augmentation followed by the inclusion has the
usual augmentation to X and is a quasi-isomorphism. -/
def coverConeAugmentation (X : FiniteMod R) : X.coverCone.obj ⟶ X.pointCpx.obj :=
  mappingCone.map X.coverConeMap X.coverPointSequence.f X.next.augmentation
    (𝟙 _) (by simp [coverConeMap]) ≫ mappingCone.descShortComplex X.coverPointSequence

instance (X : FiniteMod R) : QuasiIso X.coverConeAugmentation := by
  haveI : QuasiIso (mappingCone.map X.coverConeMap X.coverPointSequence.f X.next.augmentation
      (𝟙 _) (by simp [coverConeMap])) :=
    coneMap_quasiIso _ _ _ _ (by simp [coverConeMap])
  haveI := mappingCone.quasiIso_descShortComplex X.coverPointSequence_shortExact
  unfold coverConeAugmentation
  infer_instance

end FiniteMod

namespace FiniteFreeComplex

/-- Finite free connective complexes are K-projective. -/
theorem kProjective (K : FiniteFreeComplex R) : K.obj.IsKProjective := by
  letI : K.obj.IsStrictlyLE (0:ℤ) := (CochainComplex.isStrictlyLE_iff _ _).2 K.zero
  letI (i : ℤ) : Projective (K.obj.X i) := by
    by_cases hi : (0:ℤ) < i
    · exact (K.zero i hi).projective
    · have h : -(((-i).toNat:ℕ):ℤ)=i := by omega
      rw [← h]
      exact Projective.of_iso (K.termIso (-i).toNat).symm inferInstance
  exact CochainComplex.isKProjective_of_projective _ 0

end FiniteFreeComplex

namespace FiniteMod

instance (X : FiniteMod R) : X.freeCpx.obj.IsKProjective := X.freeCpx.kProjective

instance (X : FiniteMod R) : X.coverCone.obj.IsKProjective := by
  letI : X.coverCone.obj.IsStrictlyLE (0:ℤ) :=
    (CochainComplex.isStrictlyLE_iff _ _).2 X.coverCone.zero
  letI (n : ℤ) : Projective (X.next.freeCpx.obj.X n) := by
    by_cases h : 0<n
    · exact (X.next.freeCpx.zero n h).projective
    · have hn : -(((-n).toNat:ℕ):ℤ)=n := by omega
      rw [← hn]
      exact Projective.of_iso (X.next.freeCpx.termIso (-n).toNat).symm inferInstance
  letI (n : ℤ) : Projective ((FiniteComplex.single X.free).obj.X n) := by
    by_cases h : n=0
    · subst n
      exact Projective.of_iso (singleObjXSelf (.up ℤ) 0 X.free).symm inferInstance
    · exact (isZero_single_obj_X (.up ℤ) 0 X.free n h).projective
  letI (n : ℤ) : Projective (X.coverCone.obj.X n) :=
    Projective.of_iso (homotopyCofiber.XIsoBiprod X.coverConeMap n (n+1) rfl).symm inferInstance
  exact CochainComplex.isKProjective_of_projective _ 0

/-- K-projective resolutions of the same complex are homotopy equivalent.
Here the derived isomorphism lifts first to the homotopy category and
then to an actual chain map, with no choice of a false chain isomorphism. -/
def homotopyEquivOfResolving {K L M : Cpx R} (f : K ⟶ M) (g : L ⟶ M)
    [K.IsKProjective] [L.IsKProjective] [QuasiIso f] [QuasiIso g] :
    HomotopyEquiv K L := by
  apply Classical.choice
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  let Q₀ := HomotopyCategory.quotient (ModuleCat R) (.up ℤ)
  let Qh := DerivedCategory.Qh (C := ModuleCat R)
  let e := (DerivedCategory.quotientCompQhIso (ModuleCat R)).app K ≪≫
    asIso (DerivedCategory.Q.map f) ≪≫ (asIso (DerivedCategory.Q.map g)).symm ≪≫
    ((DerivedCategory.quotientCompQhIso (ModuleCat R)).app L).symm
  obtain ⟨a,ha⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (Q₀.obj L)).2 e.hom
  obtain ⟨b,hb⟩ := Q₀.map_surjective a
  haveI : IsIso (Qh.map (Q₀.map b)) := by rw [hb,ha]; infer_instance
  have hq := (DerivedCategory.isIso_Qh_map_iff (Q₀.map b)).1 inferInstance
  haveI : QuasiIso b := (HomologicalComplex.mem_quasiIso_iff _).1 ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 hq)
  obtain ⟨e,he⟩ := (CochainComplex.IsKProjective.quasiIso_iff b).1 inferInstance
  exact ⟨e⟩

/-- The cone of the next syzygy and the ordinary minimal resolution of
X are actual homotopy-equivalent bounded-above projective complexes. -/
def coverConeEquiv (X : FiniteMod R) : HomotopyEquiv X.coverCone.obj X.freeCpx.obj :=
  homotopyEquivOfResolving X.coverConeAugmentation X.augmentation

end FiniteMod

namespace ComplexTensor

/-- Tensor with any complex preserves the native chain homotopy
equivalence in the first variable. -/
def tensorHomotopyEquiv {K L : Cpx R} (h : HomotopyEquiv K L) (W : Cpx R) :
    HomotopyEquiv (tensor K W) (tensor L W) where
  hom := map h.hom (𝟙 W)
  inv := map h.inv (𝟙 W)
  homotopyHomInvId := by
    have e := HomologicalComplex.mapBifunctorMapHomotopy₁ h.homotopyHomInvId
      (𝟙 W) (curriedTensor (ModuleCat R)) (.up ℤ)
    change Homotopy ((rightFunctor W).map (h.hom≫h.inv)) ((rightFunctor W).map (𝟙 K)) at e
    change Homotopy ((rightFunctor W).map h.hom ≫ (rightFunctor W).map h.inv) (𝟙 ((rightFunctor W).obj K))
    rw [← Functor.map_comp, ← (rightFunctor W).map_id K]
    exact e
  homotopyInvHomId := by
    have e := HomologicalComplex.mapBifunctorMapHomotopy₁ h.homotopyInvHomId
      (𝟙 W) (curriedTensor (ModuleCat R)) (.up ℤ)
    change Homotopy ((rightFunctor W).map (h.inv≫h.hom)) ((rightFunctor W).map (𝟙 L)) at e
    change Homotopy ((rightFunctor W).map h.inv ≫ (rightFunctor W).map h.hom) (𝟙 ((rightFunctor W).obj L))
    rw [← Functor.map_comp, ← (rightFunctor W).map_id L]
    exact e

end ComplexTensor

end TruthMines.Core.RingTheory.LocalHomological
