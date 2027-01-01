/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTautologicalQuotient
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackGenerators
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! # Functoriality of the actual projective twisting sheaf

Pulling homogeneous fractions along a degree-preserving homomorphism of
graded rings gives the canonical map on twisting sheaves. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousIdeal
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
universe u
variable {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A] [SetLike τ B]
  [AddSubgroupClass σ A] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
  [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The ordinary localization map underlying the homogeneous shift. -/
def fiberMap (y : ProjectiveSpectrum ℬ) :
    fiber 𝒜 (ProjectiveSpectrum.comap f hf y) →+* fiber ℬ y :=
  @Localization.localRingHom A _ B _ _ (ProjectiveSpectrum.comapFun f hf y).isPrime
    _ y.isPrime f.toRingHom rfl

variable (n : ℕ) (U : (Proj 𝒜).Opens)

/-- On every inverse-image open, regular fractions of degree n remain regular
of the same degree after application of the given graded homomorphism. -/
def mapTwistSection (v : sections 𝒜 n (op U)) :
    sections ℬ n (op ((Proj.map f hf) ⁻¹ᵁ U)) := by
  refine ⟨fun y ↦ fiberMap f hf y.val (v.val ⟨ProjectiveSpectrum.comap f hf y.val,y.prop⟩),?_⟩
  intro y
  obtain ⟨W,hy,j,d,a,b,hb,e⟩ := v.prop ⟨ProjectiveSpectrum.comap f hf y.val,y.prop⟩
  let V := W.comap (ProjectiveSpectrum.comap f hf)
  refine ⟨V,hy,homOfLE (fun x hx ↦ j.le hx),d,
    f.gradedAddHom (d+n) a,f.gradedAddHom d b,fun z ↦ hb ⟨ProjectiveSpectrum.comap f hf z.val,z.prop⟩,?_⟩
  intro z
  change fiberMap f hf z.val (v.val (j ⟨ProjectiveSpectrum.comap f hf z.val,z.prop⟩)) = _
  have eq := e ⟨ProjectiveSpectrum.comap f hf z.val,z.prop⟩
  dsimp only at eq
  rw [eq]
  let : z.val.asHomogeneousIdeal.toIdeal.IsPrime := z.val.isPrime
  exact Localization.localRingHom_mk (z.val.asHomogeneousIdeal.toIdeal.comap f.toRingHom) z.val.asHomogeneousIdeal.toIdeal f.toRingHom rfl _ _

theorem mapTwistSection_smul (v : sections 𝒜 n (op U)) (r : Γ(Proj 𝒜,U)) :
    mapTwistSection f hf n U (r • v) = (Proj.map f hf).app U r • mapTwistSection f hf n U v := by
  apply Subtype.ext
  funext y
  change fiberMap f hf y.val ((r.val ⟨ProjectiveSpectrum.comap f hf y.val,y.prop⟩).val * _) =
    (HomogeneousLocalization.localRingHom f _ _ rfl (r.val ⟨ProjectiveSpectrum.comap f hf y.val,y.prop⟩)).val * _
  rw [map_mul,HomogeneousLocalization.val_localRingHom]
  rfl

/-- The native sheaf morphism before the scheme-module pullback adjunction. -/
def mapBeforePullback : moduleSheaf 𝒜 n ⟶ (Scheme.Modules.pushforward (Proj.map f hf)).obj (moduleSheaf ℬ n) where
  val.app := by
    rintro ⟨U⟩
    let t : Γ(moduleSheaf 𝒜 n,U) →+ Γ(moduleSheaf ℬ n,(Proj.map f hf) ⁻¹ᵁ U) :=
      { toFun := mapTwistSection f hf n U
        map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _) }
    refine ModuleCat.homMk (AddCommGrpCat.ofHom t) ?_
    intro r
    ext v
    exact (mapTwistSection_smul f hf n U v r).symm
  val.naturality := by
    rintro ⟨U⟩ ⟨V⟩ i
    ext v
    rfl

/-- Canonical morphism (Proj f)^*O(n) → O(n). -/
def mapPullback : (Scheme.Modules.pullback (Proj.map f hf)).obj (moduleSheaf 𝒜 n) ⟶ moduleSheaf ℬ n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map f hf)).homEquiv _ _).symm (mapBeforePullback f hf n)

/-- This morphism takes the pulled homogeneous sections to the sections
of their actual images under the graded ring map. -/
theorem mapPullback_section (a : 𝒜 n) :
    (mapPullback f hf n).app ((Proj.map f hf) ⁻¹ᵁ U)
      (pullModuleSection (Proj.map f hf) _ U (polynomialSection 𝒜 n (op U) a)) =
      polynomialSection ℬ n _ (f.gradedAddHom n a) := by
  let g := Proj.map f hf
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  have hh : adj.unit.app _ ≫ (Scheme.Modules.pushforward g).map (mapPullback f hf n) = mapBeforePullback f hf n :=
    (adj.homEquiv_unit _ _ (mapPullback f hf n)).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  have h := congrArg (fun h : moduleSheaf 𝒜 n ⟶ (Scheme.Modules.pushforward g).obj (moduleSheaf ℬ n) ↦
    h.app U (polynomialSection 𝒜 n (op U) a)) hh
  apply h.trans
  apply Subtype.ext
  funext y
  let : y.val.asHomogeneousIdeal.toIdeal.IsPrime := y.val.isPrime
  exact Localization.localRingHom_to_map (y.val.asHomogeneousIdeal.toIdeal.comap f.toRingHom) y.val.asHomogeneousIdeal.toIdeal f.toRingHom rfl a.val

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
