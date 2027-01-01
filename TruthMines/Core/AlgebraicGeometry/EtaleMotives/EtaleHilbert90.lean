module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleTorsorTriviality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleZariskiTorsors
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Geometric Hilbert 90: étale multiplicative torsors are Zariski locally trivial
A point of the base is first covered by an affine open and an affine étale
trivializing chart. The étale map is open, so the base may be shrunk to an
affine open entirely inside its image. Its affine base change is now a
single faithfully flat cover. The descended actual quasi-coherent module
becomes trivial on a basic open; the comparison of descent data produces
a matching torsor section, which glues. This works pointwise, without any
quasi-compactness assumption on the original scheme. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open CategoryTheory.Pseudofunctor
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))

theorem torsorEtaleChart {U : X.Etale} (x : U.left) :
    ∃ (V : X.Etale) (f : V ⟶ U) (y : V.left),
      f.left y = x ∧ Nonempty (T.carrier.obj.obj (op V)) := by
  let S := localChoiceSieve T.carrier.obj U
  have hs : S ∈ X.smallEtaleTopology U := T.locallyInhabited U
  obtain ⟨I,V,f,hf⟩ := S.exists_eq_ofArrows
  have hc : Sieve.ofArrows V f ∈ X.smallEtaleTopology U := hf ▸ hs
  have hcov := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).1 hc
  have H : x ∈ ⋃ i, Set.range (f i).left := hcov.symm ▸ Set.mem_univ x
  obtain ⟨i,y,hy⟩ := Set.mem_iUnion.1 H
  have hsec : S (f i) := by
    rw [hf]
    exact ⟨_,𝟙 _,_,⟨i⟩,Category.id_comp _⟩
  exact ⟨V i,f i,y,hy,hsec⟩

/-- A point of an actual affine base has an affine étale trivializing
chart. Its image need not yet be the whole base. -/
theorem torsorAffineChart {R : CommRingCat.{u}} (m : Spec R ⟶ X) [Etale m]
    (x : PrimeSpectrum R) :
    ∃ (B : CommRingCat.{u}) (φ : R ⟶ B) (_ : Etale (Spec.map φ)),
      (∃ y : PrimeSpectrum B, (Spec.map φ) y = x) ∧
        Nonempty (T.carrier.obj.obj (op (src m (Spec.map φ)))) := by
  obtain ⟨V,f,y,hy,⟨p⟩⟩ := torsorEtaleChart T (U := Scheme.Etale.mk m) x
  obtain ⟨B,j,hj,z,hz⟩ := Scheme.exists_Spec_apply_eq y
  letI : IsOpenImmersion j := hj
  let φ : R ⟶ B := (Scheme.Spec.preimage (j ≫ f.left)).unop
  have hφ : Spec.map φ = j ≫ f.left := Scheme.Spec.map_preimage _
  letI : Etale (Spec.map φ) := hφ.symm ▸ inferInstanceAs (Etale (j ≫ f.left))
  let e : src m (Spec.map φ) ⟶ V := MorphismProperty.Over.homMk j (by
    change j ≫ V.hom = Spec.map φ ≫ m
    rw [hφ, Category.assoc]
    exact congrArg (fun k : V.left ⟶ X => j ≫ k) (MorphismProperty.Over.w f).symm)
  refine ⟨B,φ,inferInstance,⟨z,?_⟩,⟨T.carrier.obj.map e.op p⟩⟩
  rw [hφ, Scheme.Hom.comp_apply, hz]
  exact hy

/-- The actual affine base change of a map of spectra along another
map of spectra is obtained from the native ring pushout. -/
theorem affineBaseChange_isPullback {R B C : CommRingCat.{u}} (φ : R ⟶ B) (ψ : R ⟶ C) :
    IsPullback (Spec.map (pushout.inl φ ψ)) (Spec.map (pushout.inr φ ψ))
      (Spec.map φ) (Spec.map ψ) :=
  (IsPullback.map Scheme.Spec (IsPushout.of_hasPushout φ ψ).op).flip

/-- Every point has an affine open neighborhood with a single
surjective affine étale cover carrying a torsor point. -/
theorem torsorSurjectiveAffineChart (x : X) :
    ∃ (R B : CommRingCat.{u}) (m : Spec R ⟶ X) (_ : IsOpenImmersion m)
      (φ : R ⟶ B) (_ : Etale (Spec.map φ)) (_ : Surjective (Spec.map φ)),
        (∃ z : PrimeSpectrum R, m z = x) ∧
          Nonempty (T.carrier.obj.obj (op (src m (Spec.map φ)))) := by
  obtain ⟨R,m,hm,z,hz⟩ := Scheme.exists_Spec_apply_eq x
  letI : IsOpenImmersion m := hm
  obtain ⟨B,φ,hφ,⟨y,hy⟩,⟨p⟩⟩ := torsorAffineChart T m z
  letI : Etale (Spec.map φ) := hφ
  let U : (Spec R).Opens := ⟨Set.range (Spec.map φ), (Spec.map φ).isOpenMap.isOpen_range⟩
  have hzu : z ∈ U := ⟨y,hy⟩
  obtain ⟨C,i,hi,⟨v,hv⟩,hr⟩ := Scheme.exists_affine_mem_range_and_range_subset hzu
  letI : IsOpenImmersion i := hi
  let ψ : R ⟶ C := (Scheme.Spec.preimage i).unop
  have hψ : Spec.map ψ = i := Scheme.Spec.map_preimage _
  let D := pushout φ ψ
  let a : C ⟶ D := pushout.inr φ ψ
  let j := Spec.map (pushout.inl φ ψ)
  have hpb := affineBaseChange_isPullback φ ψ
  haveI : Etale (Spec.map a) := MorphismProperty.of_isPullback hpb inferInstance
  letI : Surjective (Spec.map a) := ⟨fun t => by
    obtain ⟨b,hb⟩ := hr ⟨t,rfl⟩
    obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback hpb b t (by rw [hψ]; exact hb)
    exact ⟨w,hw⟩⟩
  have w : j ≫ Spec.map φ = Spec.map a ≫ i := by
    rw [← hψ]
    exact hpb.w
  let q := baseChangedPoint m (Spec.map φ) T p i (Spec.map a) j w
  exact ⟨C,D,i ≫ m,inferInstance,a,inferInstance,inferInstance,⟨v,by
    rw [Scheme.Hom.comp_apply,hv,hz]⟩,⟨q⟩⟩

/-- The actual geometric Hilbert 90 statement for any small-étale
multiplicative torsor. -/
theorem torsorZariskiLocallyInhabited :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (T.carrier.obj.obj (op ((opensEtale X).obj U))) := by
  intro x
  obtain ⟨R,B,m,hm,φ,hφ,hs,⟨z,hz⟩,⟨p⟩⟩ := torsorSurjectiveAffineChart T x
  letI : IsOpenImmersion m := hm
  letI : Etale (Spec.map φ) := hφ
  letI : Surjective (Spec.map φ) := hs
  have hfaith : φ.hom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff φ).1 ⟨inferInstance,inferInstance⟩
  obtain ⟨r,hr,⟨e⟩⟩ := torsorDescendedLocalFrame (T := T) φ m p hfaith z
  let C := CommRingCat.of (Localization.Away r)
  let i : Spec C ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R C))
  letI : IsOpenImmersion i := inferInstance
  obtain ⟨z',hz'⟩ : ∃ z' : PrimeSpectrum C, i z' = z := by
    change z ∈ Set.range (PrimeSpectrum.comap (algebraMap R C))
    rw [PrimeSpectrum.localization_away_comap_range C r]
    exact hr
  let a := Spec.map φ
  let a' := pullback.snd a i
  let j := pullback.fst a i
  have w : j ≫ a = a' ≫ i := pullback.condition
  let M := (torsorDescendedModule (T := T) φ m p hfaith).obj
  let d := torsorDescendedComparison (T := T) φ m p hfaith
  let d' := torsorDatumRebaseComparison m a T p i a' j w M d
  let F := schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a')
  let d₀ := F.mapIso e.symm ≪≫ d'
  obtain ⟨q⟩ := torsorPoint_of_trivialDescent (i ≫ m) a' T
    (baseChangedPoint m a T p i a' j w) d₀
  let f := i ≫ m
  let U := f.opensRange
  have hx : x ∈ U := ⟨z',by rw [Scheme.Hom.comp_apply,hz',hz]⟩
  let g : (opensEtale X).obj U ⟶ Scheme.Etale.mk f :=
    MorphismProperty.Over.homMk (IsOpenImmersion.lift f U.ι (by
      rintro _ ⟨t,rfl⟩
      exact t.prop)) (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨U,hx,⟨T.carrier.obj.map g.op q⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
