/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact

/-! Change of group for the actual continuous-cohomology connecting
homomorphism: every compatible continuous group homomorphism and
coefficient diagram induces a morphism of the native short exact
cochain complexes. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open NativeBar

variable {k G H : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

/-- The actual group-and-coefficient cochain map with topology forgotten,
generalizing the existing coefficient-only specialization. -/
def nativeDiscreteGroupCochainMap {A : Rep.{0} k G} {B : Rep.{0} k H}
    (φ : H →ₜ* G) (f : Rep.res φ A ⟶ B) :
    nativeDiscreteCochains A ⟶ nativeDiscreteCochains B :=
  ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (ContinuousCohomology.cochainsMap φ (discreteTopHom f))

set_option backward.isDefEq.respectTransparency false in
theorem nativeDiscreteGroupCochainMap_eval {A : Rep.{0} k G} {B : Rep.{0} k H}
    (φ : H →ₜ* G) (f : Rep.res φ A ⟶ B) (n : ℕ)
    (a : (nativeDiscreteCochains A).X n) (v : Fin (n+1) → H) :
    (nativeContinuousTupleEval B n ((nativeDiscreteGroupCochainMap φ f).f n a)).val v =
      f.hom ((nativeContinuousTupleEval A n a).val (φ ∘ v)) := by
  change resolutionEval (discreteTopRep B) (n+1)
    ((resolutionMap φ (discreteTopHom f) (n+1)).hom a.val) v = _
  rw [resolutionEval_map]
  rfl

/-- Naturality of the actual algebraic native homology comparison under
a change of group and its compatible coefficient morphism. -/
theorem nativeDiscreteHomologyEquiv_group_natural {A : Rep.{0} k G} {B : Rep.{0} k H}
    (φ : H →ₜ* G) (f : Rep.res φ A ⟶ B) (n : ℕ)
    (x : continuousCohomology n (discreteTopRep A)) :
    nativeDiscreteHomologyEquiv B n (ContinuousCohomology.map φ (discreteTopHom f) n x) =
      homologyMap (nativeDiscreteGroupCochainMap φ f) n
        (nativeDiscreteHomologyEquiv A n x) := by
  let ψ := (HomologicalComplex.shortComplexFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
    (cochainsMap φ (discreteTopHom f))
  exact congr($(ShortComplex.mapHomologyIso_inv_naturality
    (F := forget₂ (TopModuleCat k) (ModuleCat k)) ψ) x)

set_option backward.isDefEq.respectTransparency false in
theorem nativeDiscreteGroupCochainMap_comm
    {A B : Rep.{0} k G} {C D : Rep.{0} k H} (φ : H →ₜ* G)
    (f : A ⟶ B) (g : C ⟶ D) (s : Rep.res φ A ⟶ C) (t : Rep.res φ B ⟶ D)
    (h : (Rep.resFunctor φ.toMonoidHom).map f ≫ t = s ≫ g) :
    nativeDiscreteCochainMap f ≫ nativeDiscreteGroupCochainMap φ t =
      nativeDiscreteGroupCochainMap φ s ≫ nativeDiscreteCochainMap g := by
  ext n : 1
  apply ModuleCat.hom_ext
  ext c : 1
  apply (nativeContinuousTupleEquiv D n).injective
  apply Subtype.ext
  funext v
  change (nativeContinuousTupleEval D n
      ((nativeDiscreteGroupCochainMap φ t).f n ((nativeDiscreteCochainMap f).f n c))).val v =
    (nativeContinuousTupleEval D n
      ((nativeDiscreteCochainMap g).f n ((nativeDiscreteGroupCochainMap φ s).f n c))).val v
  rw [nativeDiscreteGroupCochainMap_eval,nativeDiscreteCochainMap_eval,
    nativeDiscreteCochainMap_eval,nativeDiscreteGroupCochainMap_eval]
  exact congrArg (fun F => F.hom ((nativeContinuousTupleEval A n c).val (φ ∘ v))) h

variable {X : ShortComplex (Rep.{0} k G)} {Y : ShortComplex (Rep.{0} k H)}
variable (φ : H →ₜ* G)

/-- The actual induced morphism of native cochain sequences. -/
def nativeDiscreteGroupCochainSequenceMap
    (T : X.map (Rep.resFunctor φ.toMonoidHom) ⟶ Y) :
    X.map (nativeDiscreteCochainsFunctor (G := G)) ⟶
      Y.map (nativeDiscreteCochainsFunctor (G := H)) where
  τ₁ := nativeDiscreteGroupCochainMap φ T.τ₁
  τ₂ := nativeDiscreteGroupCochainMap φ T.τ₂
  τ₃ := nativeDiscreteGroupCochainMap φ T.τ₃
  comm₁₂ := (nativeDiscreteGroupCochainMap_comm φ X.f Y.f T.τ₁ T.τ₂ T.comm₁₂.symm).symm
  comm₂₃ := (nativeDiscreteGroupCochainMap_comm φ X.g Y.g T.τ₂ T.τ₃ T.comm₂₃.symm).symm

variable (hX : X.ShortExact) (hY : Y.ShortExact)
    (hXB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
    (hYB : ∀ b : Y.X₂, IsLocallyConstant (fun g : H => Y.X₂.ρ g b))


/-- Passage of connecting-map naturality through the canonical native
homology equivalences. The two maps are specified by their actual chain
map on the short exact sequence of native complexes. -/
theorem nativeContinuousConnecting_of_cochainMap
    (T : X.map (nativeDiscreteCochainsFunctor (G := G)) ⟶
      Y.map (nativeDiscreteCochainsFunctor (G := H)))
    (n : ℕ)
    (f₁ : continuousCohomology (n+1) (discreteTopRep X.X₁) →
      continuousCohomology (n+1) (discreteTopRep Y.X₁))
    (f₃ : continuousCohomology n (discreteTopRep X.X₃) →
      continuousCohomology n (discreteTopRep Y.X₃))
    (hf₁ : ∀ a, nativeDiscreteHomologyEquiv Y.X₁ (n+1) (f₁ a) =
      homologyMap T.τ₁ (n+1) (nativeDiscreteHomologyEquiv X.X₁ (n+1) a))
    (hf₃ : ∀ a, nativeDiscreteHomologyEquiv Y.X₃ n (f₃ a) =
      homologyMap T.τ₃ n (nativeDiscreteHomologyEquiv X.X₃ n a))
    (x : continuousCohomology n (discreteTopRep X.X₃)) :
    f₁ (nativeContinuousConnecting hX hXB n x) =
      nativeContinuousConnecting hY hYB n (f₃ x) := by
  apply (nativeDiscreteHomologyEquiv Y.X₁ (n+1)).injective
  rw [hf₁,nativeContinuousConnecting_compare,nativeContinuousConnecting_compare,hf₃]
  have h := HomologicalComplex.HomologySequence.δ_naturality T
    (nativeDiscreteCochains_shortExact hX hXB) (nativeDiscreteCochains_shortExact hY hYB)
    n (n+1) rfl
  exact congrArg (fun m => m (nativeDiscreteHomologyEquiv X.X₃ n x)) h

set_option backward.isDefEq.respectTransparency false in
/-- The connecting map commutes with every compatible continuous change
of group: in particular restriction, conjugation, and inflation for
the exact invariant-coefficient sequence. -/
theorem nativeContinuousConnecting_group_natural
    (T : X.map (Rep.resFunctor φ.toMonoidHom) ⟶ Y)
    (n : ℕ) (x : continuousCohomology n (discreteTopRep X.X₃)) :
    ContinuousCohomology.map φ (discreteTopHom T.τ₁) (n+1)
        (nativeContinuousConnecting hX hXB n x) =
      nativeContinuousConnecting hY hYB n
        (ContinuousCohomology.map φ (discreteTopHom T.τ₃) n x) := by
  exact nativeContinuousConnecting_of_cochainMap hX hY hXB hYB
    (nativeDiscreteGroupCochainSequenceMap φ T) n
    (ContinuousCohomology.map φ (discreteTopHom T.τ₁) (n+1))
    (ContinuousCohomology.map φ (discreteTopHom T.τ₃) n)
    (nativeDiscreteHomologyEquiv_group_natural φ T.τ₁ (n+1))
    (nativeDiscreteHomologyEquiv_group_natural φ T.τ₃ n) x

include hX in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of representations preserves the actual short exact
sequence, since the underlying modules and maps are unchanged. -/
theorem nativeRestrictedSequence_shortExact :
    (X.map (Rep.resFunctor φ.toMonoidHom)).ShortExact := by
  let Z := X.map (Rep.resFunctor φ.toMonoidHom)
  have he : Function.Exact X.f.hom X.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hX.exact.map (forget₂ (Rep.{0} k G) (ModuleCat k)))
  refine ShortComplex.ShortExact.mk'
    ((forget₂ (Rep.{0} k H) (ModuleCat k)).reflects_exact_of_faithful Z ?_) ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 he
  · exact (Rep.mono_iff_injective _).2 ((Rep.mono_iff_injective X.f).1 hX.mono_f)
  · exact (Rep.epi_iff_surjective _).2 ((Rep.epi_iff_surjective X.g).1 hX.epi_g)

include hXB in
/-- The discrete continuity of the middle coefficient action persists
under any continuous group homomorphism. -/
theorem nativeRestrictedSequence_locallyConstant
    (b : (X.map (Rep.resFunctor φ.toMonoidHom)).X₂) :
    IsLocallyConstant (fun g : H => (X.map (Rep.resFunctor φ.toMonoidHom)).X₂.ρ g b) :=
  (hXB b).comp_continuous φ.continuous_toFun

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary restriction commutes with the actual connecting map. -/
theorem nativeContinuousConnecting_restriction (n : ℕ)
    (x : continuousCohomology n (discreteTopRep X.X₃)) :
    ContinuousCohomology.map φ (discreteTopHom (f := φ.toMonoidHom) (X := X.X₁) (Y := Rep.res φ.toMonoidHom X.X₁) (𝟙 _)) (n+1)
        (nativeContinuousConnecting hX hXB n x) =
      nativeContinuousConnecting (nativeRestrictedSequence_shortExact φ hX)
        (nativeRestrictedSequence_locallyConstant φ hXB) n
        (ContinuousCohomology.map φ (discreteTopHom (f := φ.toMonoidHom) (X := X.X₃) (Y := Rep.res φ.toMonoidHom X.X₃) (𝟙 _)) n x) :=
  nativeContinuousConnecting_group_natural (Y := X.map (Rep.resFunctor φ.toMonoidHom))
    φ hX (nativeRestrictedSequence_shortExact φ hX)
    hXB (nativeRestrictedSequence_locallyConstant φ hXB) (𝟙 _) n x

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
