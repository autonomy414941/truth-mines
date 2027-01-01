/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OpenSectionAdjunction

/-! # Direct images of the projective twisting sheaves on a common scheme

Using fractions in local rings makes the identity and cocycle laws independent
of transports between the inverse-image opens of the charts. -/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry HomogeneousIdeal Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
universe u
variable {A B C σ τ ψ : Type u} [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [SetLike τ B] [SetLike ψ C] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  [AddSubgroupClass ψ C] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ψ}
  [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
  (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The local ring map at explicitly identified source and target points. -/
def atPoint (x : ProjectiveSpectrum 𝒜) (y : ProjectiveSpectrum ℬ)
    (e : ProjectiveSpectrum.comap f hf y = x) : fiber 𝒜 x →+* fiber ℬ y :=
  @Localization.localRingHom A _ B _ _ x.isPrime _ y.isPrime f.toRingHom (by subst x; rfl)

theorem atPoint_id (x : ProjectiveSpectrum 𝒜) (e) :
    atPoint (GradedRingHom.id 𝒜) (by simp) x x e = RingHom.id _ :=
  @Localization.localRingHom_id _ _ x.asHomogeneousIdeal.toIdeal x.isPrime

theorem atPoint_comp (g : ℬ →+*ᵍ 𝒞) (hg : 𝒞₊ ≤ ℬ₊.map g)
    (x : ProjectiveSpectrum 𝒜) (y : ProjectiveSpectrum ℬ) (z : ProjectiveSpectrum 𝒞)
    (e₁ : ProjectiveSpectrum.comap f hf y = x) (e₂ : ProjectiveSpectrum.comap g hg z = y) (e₃) :
    atPoint (g.comp f) (irrelevant_le_map_comp hf hg) x z e₃ =
      (atPoint g hg y z e₂).comp (atPoint f hf x y e₁) := by
  subst x; subst y
  exact @Localization.localRingHom_comp _ _ _ _ _ (ProjectiveSpectrum.comapFun f hf _).isPrime
    _ _ _ (ProjectiveSpectrum.comapFun g hg z).isPrime _ z.isPrime f.toRingHom rfl g.toRingHom rfl

variable {Z : Scheme.{u}} (n : ℕ)

/-- A transition on twisting sheaves viewed as modules on the common scheme. -/
def pushedMap (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z) (e : Proj.map f hf ≫ i = j) :
    (Scheme.Modules.pushforward i).obj (moduleSheaf 𝒜 n) ⟶ (Scheme.Modules.pushforward j).obj (moduleSheaf ℬ n) :=
  (Scheme.Modules.pushforward i).map (mapBeforePullback f hf n) ≫
    (Scheme.Modules.pushforwardComp (Proj.map f hf) i).hom.app _ ≫ (Scheme.Modules.pushforwardCongr e).hom.app _

theorem pushedMap_value (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z) (e : Proj.map f hf ≫ i = j)
    (W : Z.Opens) (t : Γ((Scheme.Modules.pushforward i).obj (moduleSheaf 𝒜 n),W))
    (x : ProjectiveSpectrum 𝒜) (y : ProjectiveSpectrum ℬ) (hxy : ProjectiveSpectrum.comap f hf y = x)
    (hx : i x ∈ W) (hy : j y ∈ W) :
    (((pushedMap f hf n i j e).app W t).val ⟨y,hy⟩) = atPoint f hf x y hxy (t.val ⟨x,hx⟩) := by
  subst j; subst x
  rfl

theorem pushedMap_id (i : Proj 𝒜 ⟶ Z) (e) :
    pushedMap (GradedRingHom.id 𝒜) (by simp) n i i e = 𝟙 _ := by
  apply Scheme.Modules.hom_ext; intro W
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro t
  apply Subtype.ext; funext y
  have eq : ProjectiveSpectrum.comap (GradedRingHom.id 𝒜) (by simp) y.val = y.val :=
    congrArg (fun q : Proj 𝒜 ⟶ Proj 𝒜 ↦ q y.val) Proj.map_id
  have he := pushedMap_value (GradedRingHom.id 𝒜) (by simp) n i i e W t y.val y.val eq y.prop y.prop
  rw [atPoint_id] at he
  exact he

theorem pushedMap_comp (g : ℬ →+*ᵍ 𝒞) (hg : 𝒞₊ ≤ ℬ₊.map g)
    (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z) (k : Proj 𝒞 ⟶ Z)
    (e₁ : Proj.map f hf ≫ i = j) (e₂ : Proj.map g hg ≫ j = k) (e₃) :
    pushedMap f hf n i j e₁ ≫ pushedMap g hg n j k e₂ =
      pushedMap (g.comp f) (irrelevant_le_map_comp hf hg) n i k e₃ := by
  apply Scheme.Modules.hom_ext; intro W
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro t
  apply Subtype.ext; funext z
  let y := ProjectiveSpectrum.comap g hg z.val
  let x := ProjectiveSpectrum.comap f hf y
  have hy : j y ∈ W := by change (Proj.map g hg ≫ j) z.val ∈ W; rw [e₂]; exact z.prop
  have hx : i x ∈ W := by change (Proj.map f hf ≫ i) y ∈ W; rw [e₁]; exact hy
  have eq : ProjectiveSpectrum.comap (g.comp f) (irrelevant_le_map_comp hf hg) z.val = x :=
    congrArg (fun q : Proj 𝒞 ⟶ Proj 𝒜 ↦ q z.val) (Proj.map_comp f g hf hg)
  have a := pushedMap_value f hf n i j e₁ W t x y rfl hx hy
  have b := pushedMap_value g hg n j k e₂ W ((pushedMap f hf n i j e₁).app W t)
    y z.val rfl hy z.prop
  have c := pushedMap_value (g.comp f) (irrelevant_le_map_comp hf hg) n i k e₃ W
    t x z.val eq hx z.prop
  rw [a] at b
  rw [atPoint_comp f hf g hg x y z.val rfl rfl eq,RingHom.comp_apply] at c
  exact b.trans c.symm

theorem pushedMap_isoOn (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z) (e : Proj.map f hf ≫ i = j)
    [IsOpenImmersion (Proj.map f hf)] [IsIso (mapPullback f hf n)] (W : Z.Opens)
    (hW : i ⁻¹ᵁ W ≤ (Proj.map f hf).opensRange) : IsIso ((pushedMap f hf n i j e).app W) := by
  have hb := (ChartDescent.isIso_chartAdjoint_iff (Proj.map f hf) (mapBeforePullback f hf n)).mp
    (show IsIso (mapPullback f hf n) from inferInstance) (i ⁻¹ᵁ W) hW
  unfold pushedMap
  simp only [Scheme.Modules.Hom.comp_app,Scheme.Modules.pushforward_map_app]
  infer_instance

theorem pushedMap_id_of_eq (g : 𝒜 →+*ᵍ 𝒜) (hg : 𝒜₊ ≤ 𝒜₊.map g)
    (h : g = GradedRingHom.id 𝒜) (i : Proj 𝒜 ⟶ Z) (e) :
    pushedMap g hg n i i e = 𝟙 _ := by
  subst g; exact pushedMap_id n i e

theorem pushedMap_comp_of_eq (g : ℬ →+*ᵍ 𝒞) (hg : 𝒞₊ ≤ ℬ₊.map g)
    (t : 𝒜 →+*ᵍ 𝒞) (ht : 𝒞₊ ≤ 𝒜₊.map t) (h : t = g.comp f)
    (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z) (k : Proj 𝒞 ⟶ Z) (e₁ e₂ e₃) :
    pushedMap t ht n i k e₃ = pushedMap f hf n i j e₁ ≫ pushedMap g hg n j k e₂ := by
  subst t; exact (pushedMap_comp f hf n g hg i j k e₁ e₂ e₃).symm

/-- Direct image transitions preserve homogeneous polynomial sections on every open. -/
theorem pushedMap_polynomialSection (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z)
    (e : Proj.map f hf ≫ i = j) (W : Z.Opens) (a : 𝒜 n) :
    (pushedMap f hf n i j e).app W (polynomialSection 𝒜 n (op (i ⁻¹ᵁ W)) a) =
      polynomialSection ℬ n (op (j ⁻¹ᵁ W)) (f.gradedAddHom n a) := by
  subst j
  apply Subtype.ext; funext x
  exact Localization.localRingHom_to_map _ _ _ _ a.val

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
