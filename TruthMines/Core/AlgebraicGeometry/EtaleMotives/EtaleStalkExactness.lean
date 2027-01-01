module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleSite
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Abelian.Exact
/-!
# Exactness detected by genuine geometric stalks

For abelian sheaves on the small étale site of any scheme, the sufficient
family of geometric points detects zero objects and short exact sequences.
This is the exactness criterion of Stacks, Theorem 59.29.10 (03PU).
In particular maps whose geometric stalks form one of the two split
short exact sequences compose to zero and form a short exact sequence.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite
open scoped ZeroObject
universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStalkExactness
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}}
theorem zero_of_geometricStalks {F : Sheaf X.smallEtaleTopology Ab.{u}}
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F)) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyFaithful Ab.{u}).map_injective
  rintro ⟨Φ,⟨p⟩⟩
  let s := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
    ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u})
  change Φ.map (𝟙 F) = Φ.map 0
  rw [Φ.map_id, Φ.map_zero]
  exact (IsZero.iff_id_eq_zero _).1 (h s)

/-- The sufficient family of actual geometric points detects short exactness. -/
theorem shortExact_of_geometricStalks (S : ShortComplex (Sheaf X.smallEtaleTopology Ab.{u}))
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      (S.map ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u}))).ShortExact) : S.ShortExact := by
  have hmono : Mono S.f := by
    rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms Ab.{u}).mono_iff]
    rintro ⟨Φ,⟨p⟩⟩
    exact (h _).mono_f
  have hepi : Epi S.g := by
    rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectEpimorphisms Ab.{u}).epi_iff]
    rintro ⟨Φ,⟨p⟩⟩
    exact (h _).epi_g
  refine ShortComplex.ShortExact.mk' ((S.exact_iff_isZero_homology).2 ?_) hmono hepi
  apply zero_of_geometricStalks
  intro Ω _ _ s
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u})
  exact (((S.map Φ).exact_iff_isZero_homology).1 (h s).exact).of_iso (S.mapHomologyIso Φ).symm


variable {F₀ F₁ F₂ : Sheaf X.smallEtaleTopology Ab.{u}}
    (f : F₀ ⟶ F₁) (g : F₁ ⟶ F₂)
variable (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
  (IsIso ((Scheme.pointSmallEtale s).sheafFiber.map f) ∧
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F₂)) ∨
  (IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F₀) ∧
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map g)))

include h in
/-- Composition vanishes if at each geometric stalk one outer object is zero. -/
lemma stalkSplit_comp_zero : f ≫ g = 0 := by
  apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyFaithful Ab.{u}).map_injective
  rintro ⟨Φ,⟨p⟩⟩
  let s := (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField p)) X).symm
    ⟨p, CommRingCat.ofHom (algebraMap (X.residueField p) _)⟩
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u})
  change Φ.map (f ≫ g) = Φ.map 0
  rw [Φ.map_comp, Φ.map_zero]
  rcases h s with ⟨_, h₂⟩ | ⟨h₀, _⟩
  · exact h₂.eq_of_tgt _ _
  · exact h₀.eq_of_src _ _

include h in
/-- The two stalkwise split cases imply short exactness of the actual maps. -/
theorem stalkSplit_shortExact :
    (ShortComplex.mk f g (stalkSplit_comp_zero f g h)).ShortExact := by
  apply shortExact_of_geometricStalks
  intro Ω _ _ s
  let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u})
  let S := (ShortComplex.mk f g (stalkSplit_comp_zero f g h)).map Φ
  change S.ShortExact
  rcases h s with ⟨hf, h₂⟩ | ⟨h₀, hg⟩
  · have hzero : S.g = 0 := h₂.eq_of_tgt _ _
    have : IsIso S.f := hf
    exact ShortComplex.ShortExact.mk' ((S.exact_iff_epi hzero).2 inferInstance)
      inferInstance (h₂.epi _)
  · have hzero : S.f = 0 := h₀.eq_of_src _ _
    have : IsIso S.g := hg
    exact ShortComplex.ShortExact.mk' ((S.exact_iff_mono hzero).2 inferInstance)
      (h₀.mono _) inferInstance

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStalkExactness
