/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousTupleComplex
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCochainLimit
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousCochainSurjectivity
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Long exact sequence of discrete continuous group cohomology

The actual coefficient cochain maps form a degreewise short exact
sequence, using the already existing continuous lifting and the native
tuple evaluation. The usual homology connecting maps consequently
give the long exact sequence of native continuous cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open NativeBar

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

abbrev nativeDiscreteCochains (A : Rep.{0,0,0} k G) :=
  algebraicContinuousCochains (discreteTopRep A)

abbrev nativeDiscreteCochainMap {A B : Rep.{0,0,0} k G} (f : A ⟶ B) :
    nativeDiscreteCochains A ⟶ nativeDiscreteCochains B :=
  algebraicNativeCochainMap (discreteTopHom (f := MonoidHom.id G) f)

set_option backward.isDefEq.respectTransparency false in
theorem nativeDiscreteCochainMap_eval {A B : Rep.{0,0,0} k G} (f : A ⟶ B) (n : ℕ)
    (a : (nativeDiscreteCochains A).X n) (v : Fin (n+1) → G) :
    (nativeContinuousTupleEval B n ((nativeDiscreteCochainMap f).f n a)).val v =
      f.hom ((nativeContinuousTupleEval A n a).val v) := by
  change resolutionEval (discreteTopRep B) (n+1)
    ((resolutionMap (ContinuousMonoidHom.id G)
      (discreteTopHom (f := MonoidHom.id G) f) (n+1)).hom a.val) v = _
  rw [resolutionEval_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual continuous cochain complex as a functor of the algebraic
discrete coefficient representation. -/
def nativeDiscreteCochainsFunctor : Rep.{0,0,0} k G ⥤ CochainComplex (ModuleCat k) ℕ where
  obj := nativeDiscreteCochains
  map := nativeDiscreteCochainMap
  map_id A := by
    unfold nativeDiscreteCochainMap algebraicNativeCochainMap
    have h : discreteTopHom (f := MonoidHom.id G) (𝟙 A) = 𝟙 (discreteTopRep A) := by
      ext x
      rfl
    rw [h, _root_.ContinuousCohomology.cochainsMap_id]
    exact CategoryTheory.Functor.map_id _ _
  map_comp f g := by
    unfold nativeDiscreteCochainMap algebraicNativeCochainMap
    rw [← Functor.map_comp, ← _root_.ContinuousCohomology.cochainsMap_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
instance nativeDiscreteCochainsFunctor_additive :
    (nativeDiscreteCochainsFunctor (k := k) (G := G)).Additive where
  map_add := by
    intro A B f g
    ext n : 1
    ext : 1
    apply LinearMap.ext
    intro a
    apply (nativeContinuousTupleEquiv _ n).injective
    apply Subtype.ext
    funext v
    change (nativeContinuousTupleEval _ n ((nativeDiscreteCochainMap (f+g)).f n a)).val v =
      (nativeContinuousTupleEval _ n
        ((nativeDiscreteCochainMap f).f n a + (nativeDiscreteCochainMap g).f n a)).val v
    rw [map_add, nativeDiscreteCochainMap_eval]
    change f.hom ((nativeContinuousTupleEval _ n a).val v) +
      g.hom ((nativeContinuousTupleEval _ n a).val v) = _
    exact congrArg₂ (·+·) (nativeDiscreteCochainMap_eval f n a v).symm
      (nativeDiscreteCochainMap_eval g n a v).symm

set_option backward.isDefEq.respectTransparency false in
theorem nativeDiscreteCochainMap_injective {A B : Rep.{0,0,0} k G} (f : A ⟶ B)
    (hf : Function.Injective f.hom) (n : ℕ) :
    Function.Injective ((nativeDiscreteCochainMap f).f n) := by
  intro a b e
  apply (nativeContinuousTupleEquiv A n).injective
  apply Subtype.ext
  funext v
  apply hf
  change f.hom ((nativeContinuousTupleEval A n a).val v) = f.hom ((nativeContinuousTupleEval A n b).val v)
  rw [← nativeDiscreteCochainMap_eval f, ← nativeDiscreteCochainMap_eval f, e]

theorem nativeDiscreteCochainMap_surjective {A B : Rep.{0,0,0} k G} (f : A ⟶ B)
    (hf : Function.Surjective f.hom)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) (n : ℕ) :
    Function.Surjective ((nativeDiscreteCochainMap f).f n) :=
  cochainsMap_surjective_of_discrete (discreteTopHom (f := MonoidHom.id G) f) hf
    (discreteTopRep_action_continuous A hA) n

set_option backward.isDefEq.respectTransparency false in
theorem nativeDiscreteCochainMap_exact {X : ShortComplex (Rep.{0,0,0} k G)} (hX : X.ShortExact) (n : ℕ) :
    Function.Exact ((nativeDiscreteCochainMap X.f).f n) ((nativeDiscreteCochainMap X.g).f n) := by
  have hf := (Rep.mono_iff_injective X.f).1 hX.mono_f
  have hcoeff := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hX.exact.map (forget₂ (Rep.{0,0,0} k G) (ModuleCat k)))
  change Function.Exact X.f.hom X.g.hom at hcoeff
  intro a
  constructor
  · intro ha
    let b := nativeContinuousTupleEval X.X₂ n a
    have hz (v : Fin (n+1) → G) : X.g.hom (b.val v) = 0 := by
      rw [← nativeDiscreteCochainMap_eval X.g n a v, ha, map_zero]
      rfl
    choose c hc using fun v => (hcoeff (b.val v)).1 (hz v)
    have hLC : IsLocallyConstant c :=
      IsLocallyConstant.desc c X.f.hom (show IsLocallyConstant (X.f.hom ∘ c) from by
        have he : X.f.hom ∘ c = b.val := funext hc
        rw [he]
        exact b.prop.1) hf
    have heq (g : G) (v : Fin (n+1) → G) :
        c (fun i => g • v i) = X.X₁.ρ g (c v) := by
      apply hf
      rw [hc, Rep.hom_comm_apply, hc, b.prop.2]
    let q : equivariantTupleSubmodule X.X₁ G n := ⟨c,hLC,heq⟩
    let x := (nativeContinuousTupleEquiv X.X₁ n).symm q
    refine ⟨x, ?_⟩
    apply (nativeContinuousTupleEquiv X.X₂ n).injective
    apply Subtype.ext
    funext v
    change (nativeContinuousTupleEval X.X₂ n ((nativeDiscreteCochainMap X.f).f n x)).val v = b.val v
    rw [nativeDiscreteCochainMap_eval]
    change X.f.hom (((nativeContinuousTupleEquiv X.X₁ n) x).val v) = b.val v
    rw [LinearEquiv.apply_symm_apply]
    exact hc v
  · rintro ⟨x,rfl⟩
    apply (nativeContinuousTupleEquiv X.X₃ n).injective
    apply Subtype.ext
    funext v
    change (nativeContinuousTupleEval X.X₃ n
      ((nativeDiscreteCochainMap X.g).f n ((nativeDiscreteCochainMap X.f).f n x))).val v =
        (nativeContinuousTupleEval X.X₃ n 0).val v
    rw [nativeDiscreteCochainMap_eval, nativeDiscreteCochainMap_eval,map_zero]
    exact (hcoeff _).2 ⟨_,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A short exact sequence of discrete continuous representations yields
the actual short exact sequence of native continuous cochain complexes. -/
theorem nativeDiscreteCochains_shortExact {X : ShortComplex (Rep.{0,0,0} k G)} (hX : X.ShortExact)
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b)) :
    (X.map (nativeDiscreteCochainsFunctor (k := k) (G := G))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => {
    exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (nativeDiscreteCochainMap_exact hX n)
    mono_f := (ModuleCat.mono_iff_injective _).2
      (nativeDiscreteCochainMap_injective X.f ((Rep.mono_iff_injective X.f).1 hX.mono_f) n)
    epi_g := (ModuleCat.epi_iff_surjective _).2
      (nativeDiscreteCochainMap_surjective X.g ((Rep.epi_iff_surjective X.g).1 hX.epi_g) hB n) }


/-- The genuine native coefficient map, as a linear map, in every degree. -/
abbrev nativeDiscreteCohomologyMap {A B : Rep.{0,0,0} k G} (f : A ⟶ B) (n : ℕ) :
    (continuousCohomology n (discreteTopRep A) : Type) →ₗ[k]
      (continuousCohomology n (discreteTopRep B) : Type) :=
  (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id G)
    (discreteTopHom (f := MonoidHom.id G) f) n).hom.toLinearMap

/-- The actual native homology comparison with the algebraic cochain complex. -/
abbrev nativeDiscreteHomologyEquiv (A : Rep.{0,0,0} k G) (n : ℕ) :
    (continuousCohomology n (discreteTopRep A) : Type) ≃ₗ[k]
      (nativeDiscreteCochains A).homology n :=
  nativeAlgebraicContinuousHomologyEquiv (discreteTopRep A) n

theorem nativeDiscreteHomologyEquiv_natural {A B : Rep.{0,0,0} k G}
    (f : A ⟶ B) (n : ℕ) (x : continuousCohomology n (discreteTopRep A)) :
    nativeDiscreteHomologyEquiv B n (nativeDiscreteCohomologyMap f n x) =
      homologyMap (nativeDiscreteCochainMap f) n (nativeDiscreteHomologyEquiv A n x) :=
  nativeAlgebraicContinuousHomologyEquiv_natural (discreteTopHom (f := MonoidHom.id G) f) n x

variable {X : ShortComplex (Rep.{0,0,0} k G)} (hX : X.ShortExact)
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))

/-- The connecting homomorphism of actual continuous cohomology induced
by the short exact sequence of native continuous cochain complexes. -/
def nativeContinuousConnecting (n : ℕ) :
    (continuousCohomology n (discreteTopRep X.X₃) : Type) →ₗ[k]
      (continuousCohomology (n+1) (discreteTopRep X.X₁) : Type) :=
  (nativeDiscreteHomologyEquiv X.X₁ (n+1)).symm.toLinearMap ∘ₗ
    ((nativeDiscreteCochains_shortExact hX hB).δ n (n+1) rfl).hom ∘ₗ
    (nativeDiscreteHomologyEquiv X.X₃ n).toLinearMap

theorem nativeContinuousConnecting_compare (n : ℕ)
    (x : continuousCohomology n (discreteTopRep X.X₃)) :
    nativeDiscreteHomologyEquiv X.X₁ (n+1) (nativeContinuousConnecting hX hB n x) =
      (nativeDiscreteCochains_shortExact hX hB).δ n (n+1) rfl
        (nativeDiscreteHomologyEquiv X.X₃ n x) := by
  unfold nativeContinuousConnecting
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

private theorem exact_of_linear_equiv {U V W U' V' W' : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module k U] [Module k V] [Module k W]
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W'] [Module k U'] [Module k V'] [Module k W']
    (eU : U ≃ₗ[k] U') (eV : V ≃ₗ[k] V') (eW : W ≃ₗ[k] W')
    {f : U → V} {g : V → W} {f' : U' → V'} {g' : V' → W'}
    (hf : ∀ x, eV (f x) = f' (eU x)) (hg : ∀ x, eW (g x) = g' (eV x))
    (he : Function.Exact f' g') : Function.Exact f g := by
  intro y
  constructor
  · intro hy
    have hz : g' (eV y) = 0 := by rw [← hg,hy,map_zero]
    obtain ⟨x,hx⟩ := (he _).1 hz
    refine ⟨eU.symm x,eV.injective ?_⟩
    rw [hf,LinearEquiv.apply_symm_apply,hx]
  · rintro ⟨x,rfl⟩
    apply eW.injective
    rw [hg,hf,map_zero]
    exact (he _).2 ⟨_,rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Exactness at all three successive positions of the long exact
sequence, with the actual native coefficient maps and connecting map. -/
theorem nativeContinuousLongExact (n : ℕ) :
    Function.Exact (nativeDiscreteCohomologyMap X.f n)
      (nativeDiscreteCohomologyMap X.g n) ∧
    Function.Exact (nativeDiscreteCohomologyMap X.g n)
      (nativeContinuousConnecting hX hB n) ∧
    Function.Exact (nativeContinuousConnecting hX hB n)
      (nativeDiscreteCohomologyMap X.f (n+1)) := by
  let S := X.map (nativeDiscreteCochainsFunctor (k := k) (G := G))
  let hS := nativeDiscreteCochains_shortExact hX hB
  refine ⟨?_,?_,?_⟩
  · apply exact_of_linear_equiv (nativeDiscreteHomologyEquiv X.X₁ n)
      (nativeDiscreteHomologyEquiv X.X₂ n) (nativeDiscreteHomologyEquiv X.X₃ n)
      (nativeDiscreteHomologyEquiv_natural X.f n) (nativeDiscreteHomologyEquiv_natural X.g n)
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.homology_exact₂ n)
  · apply exact_of_linear_equiv (nativeDiscreteHomologyEquiv X.X₂ n)
      (nativeDiscreteHomologyEquiv X.X₃ n) (nativeDiscreteHomologyEquiv X.X₁ (n+1))
      (nativeDiscreteHomologyEquiv_natural X.g n) (nativeContinuousConnecting_compare hX hB n)
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.homology_exact₃ n (n+1) rfl)
  · apply exact_of_linear_equiv (nativeDiscreteHomologyEquiv X.X₃ n)
      (nativeDiscreteHomologyEquiv X.X₁ (n+1)) (nativeDiscreteHomologyEquiv X.X₂ (n+1))
      (nativeContinuousConnecting_compare hX hB n) (nativeDiscreteHomologyEquiv_natural X.f (n+1))
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hS.homology_exact₁ n (n+1) rfl)

set_option backward.isDefEq.respectTransparency false in
include hX hB in
theorem nativeContinuousLongExact_zero_injective :
    Function.Injective (nativeDiscreteCohomologyMap X.f 0) := by
  let hS := nativeDiscreteCochains_shortExact hX hB
  letI : Mono ((nativeDiscreteCochainMap X.f).f 0) :=
    (ModuleCat.mono_iff_injective _).2 (nativeDiscreteCochainMap_injective _
      ((Rep.mono_iff_injective _).1 hX.mono_f) 0)
  have hm : Mono (homologyMap (nativeDiscreteCochainMap X.f) 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ _ (fun i hi => by
      change i+1 = 0 at hi
      omega)
  intro a b h
  apply (nativeDiscreteHomologyEquiv X.X₁ 0).injective
  apply (ModuleCat.mono_iff_injective _).1 hm
  rw [← nativeDiscreteHomologyEquiv_natural, ← nativeDiscreteHomologyEquiv_natural, h]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the all-degree connecting homomorphism in the
short exact sequence of discrete continuous coefficient modules. -/
theorem nativeContinuousConnecting_natural {Y : ShortComplex (Rep.{0,0,0} k G)}
    (hY : Y.ShortExact) (hYB : ∀ b : Y.X₂, IsLocallyConstant (fun g : G => Y.X₂.ρ g b))
    (T : X ⟶ Y) (n : ℕ) (x : continuousCohomology n (discreteTopRep X.X₃)) :
    nativeDiscreteCohomologyMap T.τ₁ (n+1) (nativeContinuousConnecting hX hB n x) =
      nativeContinuousConnecting hY hYB n (nativeDiscreteCohomologyMap T.τ₃ n x) := by
  apply (nativeDiscreteHomologyEquiv Y.X₁ (n+1)).injective
  rw [nativeDiscreteHomologyEquiv_natural,nativeContinuousConnecting_compare,
    nativeContinuousConnecting_compare,nativeDiscreteHomologyEquiv_natural]
  let φ := (nativeDiscreteCochainsFunctor (k := k) (G := G)).mapShortComplex.map T
  have h := HomologicalComplex.HomologySequence.δ_naturality φ
    (nativeDiscreteCochains_shortExact hX hB) (nativeDiscreteCochains_shortExact hY hYB)
    n (n+1) rfl
  exact congrArg (fun f => f (nativeDiscreteHomologyEquiv X.X₃ n x)) h

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
