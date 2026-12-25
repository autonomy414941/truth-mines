/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveTwistDirectImage

/-! # Compatibility of the affine twisting map with a further direct image

The comparison is checked on actual homogeneous fractions. It therefore
applies along arbitrary morphisms, not just immersions of projective charts.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousIdeal Opposite
namespace TruthMines.Core.Geometry.EtaleMotives.ProjTwist
universe u
variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem pushedMap_post {Z T : Scheme.{u}} (n : ℕ) (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z)
    (e : Proj.map f hf ≫ i = j) (k : Z ⟶ T) (e' : Proj.map f hf ≫ i ≫ k = j ≫ k) :
    (Scheme.Modules.pushforwardComp i k).inv.app _ ≫
      (Scheme.Modules.pushforward k).map (pushedMap f hf n i j e) ≫
      (Scheme.Modules.pushforwardComp j k).hom.app _ = pushedMap f hf n (i ≫ k) (j ≫ k) e' := by
  subst j
  apply Scheme.Modules.hom_ext; intro W
  simp only [Scheme.Modules.Hom.comp_app,Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app,Scheme.Modules.pushforwardComp_inv_app_app,
    Category.id_comp]
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro t
  apply Subtype.ext; funext y
  let x := ProjectiveSpectrum.comap f hf y.val
  have ht : i x ∈ k ⁻¹ᵁ W := y.prop
  have a := pushedMap_value f hf n i (Proj.map f hf ≫ i) rfl (k ⁻¹ᵁ W) t x y.val rfl ht y.prop
  have b := pushedMap_value f hf n (i ≫ k) ((Proj.map f hf ≫ i) ≫ k) e' W t x y.val rfl ht y.prop
  exact a.trans b.symm

/-- A square of actual maps of graded rings induces a commuting square of
positive twists on any common target. -/
theorem pushedMap_square {C D ψ ω : Type u} [CommRing C] [CommRing D]
    [SetLike ψ C] [SetLike ω D] [AddSubgroupClass ψ C] [AddSubgroupClass ω D]
    {𝒞 : ℕ → ψ} {𝒟 : ℕ → ω} [GradedRing 𝒞] [GradedRing 𝒟]
    (g : ℬ →+*ᵍ 𝒟) (hg : 𝒟₊ ≤ ℬ₊.map g)
    (a : 𝒜 →+*ᵍ 𝒞) (ha : 𝒞₊ ≤ 𝒜₊.map a) (b : 𝒞 →+*ᵍ 𝒟) (hb : 𝒟₊ ≤ 𝒞₊.map b)
    (comm : g.comp f = b.comp a) (n : ℕ) {Z : Scheme.{u}}
    (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z) (k : Proj 𝒞 ⟶ Z) (l : Proj 𝒟 ⟶ Z)
    (ef : Proj.map f hf ≫ i = j) (eg : Proj.map g hg ≫ j = l)
    (ea : Proj.map a ha ≫ i = k) (eb : Proj.map b hb ≫ k = l) :
    pushedMap f hf n i j ef ≫ pushedMap g hg n j l eg =
      pushedMap a ha n i k ea ≫ pushedMap b hb n k l eb := by
  let hw := irrelevant_le_map_comp hf hg
  have ew : Proj.map (g.comp f) hw ≫ i = l := by
    rw [Proj.map_comp f g hf hg,Category.assoc,ef,eg]
  exact (pushedMap_comp_of_eq f hf n g hg (g.comp f) hw rfl i j l ef eg ew).symm.trans
    (pushedMap_comp_of_eq a ha n b hb (g.comp f) hw comm i k l ea eb ew)

private theorem conjugateSquare {C : Type*} [Category* C] {A B U V U' V' : C}
    (r : A ⟶ B) (a : B ⟶ V) (b : A ⟶ U) (t : U ⟶ V) (q : U' ⟶ V')
    (u : U' ≅ U) (v : V' ≅ V) (h : r ≫ a = b ≫ t) (z : u.inv ≫ q ≫ v.hom = t) :
    r ≫ (a ≫ v.inv) = (b ≫ u.inv) ≫ q := by
  rw [← Category.assoc r a, h, ← z]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option maxHeartbeats 25000 in
/-- Restriction of the actual homogeneous-fraction maps on all four sides
when the bottom two charts are further pushed along a morphism of schemes. -/
theorem pushedMap_square_post {C D ψ ω : Type u} [CommRing C] [CommRing D]
    [SetLike ψ C] [SetLike ω D] [AddSubgroupClass ψ C] [AddSubgroupClass ω D]
    {𝒞 : ℕ → ψ} {𝒟 : ℕ → ω} [GradedRing 𝒞] [GradedRing 𝒟]
    (g : ℬ →+*ᵍ 𝒟) (hg : 𝒟₊ ≤ ℬ₊.map g)
    (a : 𝒜 →+*ᵍ 𝒞) (ha : 𝒞₊ ≤ 𝒜₊.map a) (b : 𝒞 →+*ᵍ 𝒟) (hb : 𝒟₊ ≤ 𝒞₊.map b)
    (comm : g.comp f = b.comp a) (n : ℕ) {Z T : Scheme.{u}}
    (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z) (k : Proj 𝒞 ⟶ T) (l : Proj 𝒟 ⟶ T) (p : T ⟶ Z)
    (ef : Proj.map f hf ≫ i = j) (eg : Proj.map g hg ≫ j = l ≫ p)
    (ea : Proj.map a ha ≫ i = k ≫ p) (eb : Proj.map b hb ≫ k = l) :
    pushedMap f hf n i j ef ≫ (pushedMap g hg n j (l ≫ p) eg ≫
      (Scheme.Modules.pushforwardComp l p).inv.app (moduleSheaf 𝒟 n)) =
    (pushedMap a ha n i (k ≫ p) ea ≫ (Scheme.Modules.pushforwardComp k p).inv.app (moduleSheaf 𝒞 n)) ≫
      (Scheme.Modules.pushforward p).map (pushedMap b hb n k l eb) := by
  have eb' : Proj.map b hb ≫ k ≫ p = l ≫ p := (Category.assoc ..).symm.trans (congrArg (· ≫ p) eb)
  exact conjugateSquare
    (pushedMap f hf n i j ef) (pushedMap g hg n j (l ≫ p) eg) (pushedMap a ha n i (k ≫ p) ea)
    (pushedMap b hb n (k ≫ p) (l ≫ p) eb') ((Scheme.Modules.pushforward p).map (pushedMap b hb n k l eb))
    ((Scheme.Modules.pushforwardComp k p).app (moduleSheaf 𝒞 n))
    ((Scheme.Modules.pushforwardComp l p).app (moduleSheaf 𝒟 n))
    (pushedMap_square f hf g hg a ha b hb comm n i j (k ≫ p) (l ≫ p) ef eg ea eb')
    (pushedMap_post b hb n k l eb p eb')


/-- The chart object after an optional common direct image.  Giving this
object a uniform presentation keeps morphism transports independent of the
order in which the two direct image functors are evaluated. -/
def entryImage {Z : Scheme.{u}} (i : Proj 𝒜 ⟶ Z) {D : Type*} [Category* D]
    (P : Z.Modules ⥤ D) (n : ℕ) : D :=
  P.obj ((Scheme.Modules.pushforward i).obj (moduleSheaf 𝒜 n))

/-- Restriction of a chart entry in its fixed object presentation. -/
def entryArrow {Z : Scheme.{u}} (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z)
    (e : Proj.map f hf ≫ i = j) {D : Type*} [Category* D] (P : Z.Modules ⥤ D) (n : ℕ) :
    entryImage i P n ⟶ entryImage j P n := P.map (pushedMap f hf n i j e)

/-- Change of base, expressed between the very same chart objects as the
restriction arrows, including the canonical composition comparison. -/
def entryChange {Z T : Scheme.{u}} (i : Proj 𝒜 ⟶ Z) (k : Proj ℬ ⟶ T) (p : T ⟶ Z)
    (e : Proj.map f hf ≫ i = k ≫ p) (n : ℕ) :
    entryImage i (𝟭 Z.Modules) n ⟶ entryImage k (Scheme.Modules.pushforward p) n :=
  pushedMap f hf n i (k ≫ p) e ≫ (Scheme.Modules.pushforwardComp k p).inv.app (moduleSheaf ℬ n)

set_option maxHeartbeats 25000 in
theorem entrySquare {C D ψ ω : Type u} [CommRing C] [CommRing D]
    [SetLike ψ C] [SetLike ω D] [AddSubgroupClass ψ C] [AddSubgroupClass ω D]
    {𝒞 : ℕ → ψ} {𝒟 : ℕ → ω} [GradedRing 𝒞] [GradedRing 𝒟]
    (g : ℬ →+*ᵍ 𝒟) (hg : 𝒟₊ ≤ ℬ₊.map g)
    (a : 𝒜 →+*ᵍ 𝒞) (ha : 𝒞₊ ≤ 𝒜₊.map a) (b : 𝒞 →+*ᵍ 𝒟) (hb : 𝒟₊ ≤ 𝒞₊.map b)
    (comm : g.comp f = b.comp a) (n : ℕ) {Z T : Scheme.{u}}
    (i : Proj 𝒜 ⟶ Z) (j : Proj ℬ ⟶ Z) (k : Proj 𝒞 ⟶ T) (l : Proj 𝒟 ⟶ T) (p : T ⟶ Z)
    (ef : Proj.map f hf ≫ i = j) (eg : Proj.map g hg ≫ j = l ≫ p)
    (ea : Proj.map a ha ≫ i = k ≫ p) (eb : Proj.map b hb ≫ k = l) :
    entryArrow f hf i j ef (𝟭 Z.Modules) n ≫ entryChange g hg j l p eg n =
    entryChange a ha i k p ea n ≫ entryArrow b hb k l eb (Scheme.Modules.pushforward p) n :=
  pushedMap_square_post f hf g hg a ha b hb comm n i j k l p ef eg ea eb

end TruthMines.Core.Geometry.EtaleMotives.ProjTwist
