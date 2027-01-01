module
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
/-!
# Étale-local splitting of finite étale schemes

Stacks Project, Étale Morphisms, Lemma 41.18.3: at every point,
a finite étale morphism becomes a finite disjoint union of copies of
an étale neighborhood. The actual Mathlib finite rank at each stalk
reduces the algebra to its existing constant-rank finite split theorem.
The affine split algebra is realized by a genuine scheme coproduct,
with its summands mapping by the identity to the base.
-/
@[expose] public section
open TensorProduct
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteEtaleLocalSplitting

theorem splitNear {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] (p : PrimeSpectrum R) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra.Etale R T),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R T)) ∧
      Algebra.IsFiniteSplit T (T ⊗[R] S) := by
  let : Module.FinitePresentation R S :=
    Module.FinitePresentation.of_finite_of_finitePresentation R S
  let n := Module.rankAtStalk (R := R) S p
  have h : IsOpen { q : PrimeSpectrum R | Module.rankAtStalk (R := R) S q = n } :=
    Module.isLocallyConstant_rankAtStalk.isOpen_fiber n
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (show p ∈ { q : PrimeSpectrum R | Module.rankAtStalk (R := R) S q = n } from rfl) h
  let A := Localization.Away r
  let B := A ⊗[R] S
  have hB : Module.rankAtStalk (R := A) B = n := by
    ext q
    rw [Module.rankAtStalk_baseChange]
    change Module.rankAtStalk S (PrimeSpectrum.comap (algebraMap R A) q) = n
    apply hsub
    change PrimeSpectrum.comap (algebraMap R A) q ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))
    rw [← PrimeSpectrum.localization_away_comap_range A r]
    exact ⟨q,rfl⟩
  obtain ⟨T, cT, aT, hff, hfin, het, hsplit⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hB
  let : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.Etale R T := Algebra.Etale.comp R A T
  have hpA : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R A)) := by
    rw [PrimeSpectrum.localization_away_comap_range A r]; exact hr
  obtain ⟨q,hq⟩ := hpA
  obtain ⟨t,ht⟩ := (PrimeSpectrum.comap_surjective_of_faithfullyFlat (A:=A) (B:=T)) q
  refine ⟨T, cT, inferInstance, inferInstance, ⟨t,?_⟩, ?_⟩
  · change PrimeSpectrum.comap ((algebraMap A T).comp (algebraMap R A)) t = p
    rw [PrimeSpectrum.comap_comp, Function.comp_apply, ht, hq]
  · exact Algebra.IsFiniteSplit.of_algEquiv
      (Algebra.TensorProduct.cancelBaseChange R A T T S)

open _root_.AlgebraicGeometry CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T]
abbrev specMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

theorem splitAffine (h : Algebra.IsFiniteSplit T (T ⊗[R] S)) :
    ∃ (n : ℕ) (e : (∐ fun _ : ULift.{u} (Fin n) => Spec (.of T)) ≅
      pullback (specMap R T) (specMap R S)),
      e.hom ≫ pullback.fst _ _ = Sigma.desc (fun _ => 𝟙 _) := by
  obtain ⟨n,⟨e0⟩⟩ := h.nonempty_algEquiv_fun
  let e := e0.trans (AlgEquiv.piCongrLeft' T (fun _ : Fin n => T) (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)))
  let P : ULift.{u} (Fin n) → CommRingCat.{u} := fun _ => CommRingCat.of T
  let : Finite (ULift.{u} (Fin n)) := inferInstance
  have : IsIso (sigmaSpec P) := inferInstance
  let E := asIso (sigmaSpec P) ≪≫
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫ (pullbackSpecIso R T S).symm
  refine ⟨n,E,?_⟩
  apply Sigma.hom_ext
  intro i
  change Sigma.ι (fun _ : ULift.{u} (Fin n) => Spec (.of T)) i ≫ E.hom ≫ pullback.fst _ _ = Sigma.ι (fun _ : ULift.{u} (Fin n) => Spec (.of T)) i ≫ Sigma.desc (fun _ : ULift.{u} (Fin n) => 𝟙 (Spec (.of T)))
  simp only [E, P, Iso.trans_hom, Category.assoc, asIso_hom, ι_sigmaSpec_assoc, Iso.symm_hom,
    pullbackSpecIso_inv_fst', Sigma.ι_comp_desc]
  have h₁ : CommRingCat.ofHom (algebraMap T (T ⊗[R] S)) ≫
      e.toRingEquiv.toCommRingCatIso.hom ≫ CommRingCat.ofHom (Pi.evalRingHom (fun _ : ULift.{u} (Fin n) => T) i) =
      𝟙 (CommRingCat.of T) := by
    ext t
    change e (algebraMap T (T ⊗[R] S) t) i = t
    rw [e.commutes]; rfl
  change Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ULift.{u} (Fin n) => T) i)) ≫
    Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[R] S))) = _
  erw [← Spec.map_comp, ← Spec.map_comp, Category.assoc, h₁, Spec.map_id]


theorem affineLocalSplit {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine X] [IsAffine Y]
    [IsFinite f] [Etale f] (y : Y) :
    ∃ (V : Scheme.{u}) (g : V ⟶ Y) (_ : Etale g) (n : ℕ)
      (e : (∐ fun _ : ULift.{u} (Fin n) => V) ≅ pullback g f),
      y ∈ Set.range g ∧ e.hom ≫ pullback.fst g f = Sigma.desc (fun _ => 𝟙 V) := by
  let R := Γ(Y, ⊤)
  let S := Γ(X, ⊤)
  letI : Algebra R S := f.appTop.hom.toAlgebra
  have : Module.Finite R S := (RingHom.finite_algebraMap).1 f.finite_appTop
  have : Algebra.Etale R S := RingHom.etale_algebraMap.1
    ((HasRingHomProperty.iff_of_isAffine (P := @Etale)).1 (show Etale f from inferInstance))
  let y' : PrimeSpectrum R := Y.isoSpec.hom y
  obtain ⟨T, cT, aT, hT, ht, hs⟩ := splitNear (R:=R) (S:=S) y'
  obtain ⟨n,E,hE⟩ := splitAffine hs
  let V := Spec (.of T)
  let g := specMap R T ≫ Y.isoSpec.inv
  have : Etale (specMap R T) := (HasRingHomProperty.Spec_iff (P := @Etale)).2
    (RingHom.etale_algebraMap.2 hT)
  let : Etale g := inferInstance
  let m : pullback g f ⟶ pullback (specMap R T) (specMap R S) :=
    pullback.map _ _ _ _ (𝟙 _) X.isoSpec.hom Y.isoSpec.hom
      (by simp [g]) (Scheme.isoSpec_hom_naturality f).symm
  let A := E ≪≫ (asIso m).symm
  refine ⟨V,g,inferInstance,n,A,?_ ,?_⟩
  · obtain ⟨t,ht⟩ := ht
    refine ⟨t, ?_⟩
    change Y.isoSpec.inv (PrimeSpectrum.comap (algebraMap R T) t) = y
    rw [ht]
    exact congrArg (fun k : Y ⟶ Y => k y) Y.isoSpec.hom_inv_id
  · have hm : m ≫ pullback.fst _ _ = pullback.fst g f := by simp [m]
    have hm' : (asIso m).inv ≫ pullback.fst g f = pullback.fst _ _ := by
      rw [← hm]
      change (asIso m).inv ≫ (asIso m).hom ≫ pullback.fst _ _ = _
      exact (asIso m).inv_hom_id_assoc _
    change E.hom ≫ (asIso m).inv ≫ pullback.fst g f = _
    rw [hm', hE]

theorem locallySplit {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Etale f] (y : Y) :
    ∃ (V : Scheme.{u}) (g : V ⟶ Y) (_ : Etale g) (n : ℕ)
      (e : (∐ fun _ : ULift.{u} (Fin n) => V) ≅ pullback g f),
      y ∈ Set.range g ∧ e.hom ≫ pullback.fst g f = Sigma.desc (fun _ => 𝟙 V) := by
  let i := Y.affineCover.idx y
  let W := Y.affineCover.X i
  let u := Y.affineCover.f i
  obtain ⟨y0,hy0⟩ := Y.affineCover.covers y
  let X' := pullback f u
  let f' := pullback.snd f u
  have : IsAffine X' := inferInstance
  obtain ⟨V,g0,hg0,n,E,hy,hE⟩ := affineLocalSplit f' y0
  let g := g0 ≫ u
  let A := (pullbackSymmetry g f ≪≫ (pullbackLeftPullbackSndIso f u g0).symm ≪≫
      pullbackSymmetry f' g0).symm
  refine ⟨V,g,inferInstance,n,E ≪≫ A,?_ ,?_⟩
  · obtain ⟨z,hz⟩ := hy
    exact ⟨z,by change u (g0 z) = y; rw [hz]; exact hy0⟩
  · have hA : A.hom ≫ pullback.fst g f = pullback.fst g0 f' := by
      simp [A, g, f']
    change E.hom ≫ A.hom ≫ pullback.fst g f = _
    rw [hA,hE]
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteEtaleLocalSplitting
