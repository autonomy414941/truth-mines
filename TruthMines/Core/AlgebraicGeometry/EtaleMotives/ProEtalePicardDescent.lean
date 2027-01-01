module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SiteUnitCocycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtalePicardCover

/-! # Zariski-local triviality of genuine pro-étale units torsors
Native faithfully flat affine module descent and local rank-one freeness
apply to the finite affine weakly étale cover. The original torsor point
is recovered by matching the actual descent units and the sheaf condition. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TruthMines.Core.CategoryTheory.DescentComparison
open TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

variable {X A V : Scheme.{u}}

def proE (U : X.ProEt) : Additive (Γ(U.left,⊤)ˣ) ≃+ (gmProEtaleSheaf X).obj.obj (op U) :=
  AddEquiv.ulift.symm

theorem proEN {U U' : X.ProEt} (f : U ⟶ U') (t : Γ(U'.left,⊤)ˣ) :
    (gmProEtaleSheaf X).obj.map f.op (proE U' (.ofMul t)) =
      proE U (.ofMul (Units.map f.left.appTop.hom.toMonoidHom t)) := rfl

def proTorsorCocycle (m : A ⟶ X) [WeaklyEtale m] (a : V ⟶ A) [WeaklyEtale a]
    (T : AdditiveSheafTorsor (Scheme.ProEt.topology X) (gmProEtaleSheaf X))
    (p : T.carrier.obj.obj (op (Scheme.ProEt.mk (a ≫ m)))) : UnitCocycle a :=
  SiteUnits.ofTorsor @WeaklyEtale m inferInstance a inferInstance proE proEN T p

variable {X : Scheme.{u}} (T : AdditiveSheafTorsor (Scheme.ProEt.topology X) (gmProEtaleSheaf X))

set_option maxHeartbeats 1500000 in
/-- The genuine pro-étale multiplicative torsor is Zariski locally inhabited. -/
theorem proTorsorZariskiLocallyInhabited :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (T.carrier.obj.obj (op (Scheme.ProEt.mk U.ι))) := by
  intro x
  obtain ⟨R,m,hm,z,hz⟩ := Scheme.exists_Spec_apply_eq x
  letI : IsOpenImmersion m := hm
  let U := Scheme.ProEt.mk m
  letI : IsAffine U.left := inferInstanceAs (IsAffine (Spec R))
  obtain ⟨Z,a,hZ,ha,hs,⟨p⟩⟩ := single_affine_chart (U := U) T
  letI : IsAffine Z.left := hZ
  letI : WeaklyEtale a.left := ha
  letI : Surjective a.left := hs
  let B := Γ(Z.left,⊤)
  let j₀ := Z.left.isoSpec.inv
  let f := j₀ ≫ a.left
  let φ : R ⟶ B := (Scheme.Spec.preimage f).unop
  have hφ : Spec.map φ = f := Scheme.Spec.map_preimage _
  letI : WeaklyEtale (Spec.map φ) := hφ.symm ▸ inferInstanceAs (WeaklyEtale f)
  letI : Surjective (Spec.map φ) := hφ.symm ▸ inferInstanceAs (Surjective f)
  let g₀ : Scheme.ProEt.mk (Spec.map φ ≫ m) ⟶ Z :=
    MorphismProperty.Over.homMk j₀ (by
      change j₀ ≫ Z.hom = Spec.map φ ≫ m
      rw [hφ,Category.assoc]
      exact congrArg (fun k : Z.left ⟶ X => j₀ ≫ k) (MorphismProperty.Over.w a).symm)
  let p₀ := T.carrier.obj.map g₀.op p
  have hfaith : φ.hom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff φ).1 ⟨inferInstance,inferInstance⟩
  let C := proTorsorCocycle m (Spec.map φ) T p₀
  let M := C.affineDescend φ hfaith
  let d := C.affineComparison φ hfaith
  obtain ⟨r,hr,⟨e⟩⟩ := affineLocalRankOne φ M hfaith (datumComponentIso (Spec.map φ) d) z
  let R' := CommRingCat.of (Localization.Away r)
  let i : Spec R' ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  letI : IsOpenImmersion i := inferInstance
  obtain ⟨z',hz'⟩ : ∃ z' : PrimeSpectrum R', i z' = z := by
    change z ∈ Set.range (PrimeSpectrum.comap (algebraMap R R'))
    rw [PrimeSpectrum.localization_away_comap_range R' r]
    exact hr
  let a' := pullback.snd (Spec.map φ) i
  let j := pullback.fst (Spec.map φ) i
  have w : j ≫ Spec.map φ = a' ≫ i := pullback.condition
  letI : WeaklyEtale a' := inferInstance
  letI : Surjective a' := inferInstance
  letI : QuasiCompact a' := inferInstance
  let p' := SiteUnits.basePoint @WeaklyEtale m (by infer_instance) (Spec.map φ)
    (by infer_instance) T p₀ i (by infer_instance) a' (by infer_instance) j w
  let C' := proTorsorCocycle (i ≫ m) a' T p'
  have hC' : C' = C.rebase i a' j w := by
    exact SiteUnits.cocycle_rebase @WeaklyEtale m inferInstance (Spec.map φ) inferInstance
      proE proEN T p₀ i inferInstance a' inferInstance j w
  let d' := C.datumRebaseComparison i a' j w M.obj d
  let F := schemeF.{u}.toDescentData (fun (_ : PUnit.{1}) => a')
  let d₀ : F.obj (unit (Spec R')) ≅ C'.datum :=
    (F.mapIso e.symm ≪≫ d') ≪≫ (eqToIso (congrArg UnitCocycle.datum hC').symm)
  have hc : Sieve.generate (Presieve.singleton
      (SiteUnits.coverArrow @WeaklyEtale (i ≫ m) inferInstance a' inferInstance)) ∈
      Scheme.ProEt.topology X (Scheme.ProEt.mk (i ≫ m)) := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_singleton]
    change Presieve.singleton a' ∈ Scheme.proetalePrecoverage (Spec R')
    exact Scheme.Hom.singleton_mem_propQCPrecoverage (P := @WeaklyEtale) (inferInstanceAs (WeaklyEtale a'))
  obtain ⟨q⟩ := SiteUnits.point_of_trivial @WeaklyEtale (i ≫ m) inferInstance a' inferInstance
    proE proEN T p' d₀ hc
  let g := i ≫ m
  let W := g.opensRange
  have hx : x ∈ W := ⟨z',by rw [Scheme.Hom.comp_apply,hz',hz]⟩
  let g' : Scheme.ProEt.mk W.ι ⟶ Scheme.ProEt.mk g :=
    MorphismProperty.Over.homMk (IsOpenImmersion.lift g W.ι (by
      rintro _ ⟨t,rfl⟩
      exact t.prop)) (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨W,hx,⟨T.carrier.obj.map g'.op q⟩⟩


end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
