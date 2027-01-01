/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothDiagonalChart
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
/-! # The native regular diagonal of a smooth separated morphism -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X S : Scheme.{u}}
private theorem chart_cartesian {T A : Scheme.{u}} (f : X ⟶ S) (j : A ⟶ X) [Mono j]
    (c : T ⟶ pullback f f) [Mono c] (v : A ⟶ T) (l : T ⟶ A)
    (w : v ≫ c = j ≫ pullback.diagonal f)
    (l₁ : c ≫ pullback.fst f f = l ≫ j) :
    IsPullback v j c (pullback.diagonal f) := by
  apply IsPullback.mk' w
  · intro Z a b _ h
    exact (cancel_mono j).mp h
  · intro Z a b h
    have t : (a ≫ l) ≫ j = b := by
      rw [Category.assoc, ←l₁, ←Category.assoc, h, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    exact ⟨a ≫ l,(cancel_mono c).mp (by rw [Category.assoc,w,←Category.assoc,t,h]),t⟩

variable (f : X ⟶ S) (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
variable (i : Spec (.of R) ⟶ S) [IsOpenImmersion i] (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
  (w : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ i)

include i w in
/-- An étale polynomial chart of relative dimension d cuts out the genuine
diagonal on an affine open of the fibre square containing all its points
above this chart. The base chart need only be open. -/
theorem chart_equations (d : ℕ) [Algebra (PolynomialHKR.Poly R d) B] [IsScalarTower R (PolynomialHKR.Poly R d) B]
    [Algebra.Etale (PolynomialHKR.Poly R d) B] [IsSeparated f] :
    ∃ (U : CommRingCat.{u}) (c : Spec U ⟶ pullback f f) (_ : IsOpenImmersion c) (rs : List U),
      Set.range (j ≫ pullback.diagonal f) ⊆ Set.range c ∧ rs.length = d ∧
        RingTheory.Sequence.IsWeaklyRegular U rs ∧ affineIdeal ((pullback.diagonal f).ker.comap c) = Ideal.ofList rs := by
  let A := PolynomialHKR.Poly R d
  obtain ⟨t,_,ht⟩ := exists_liftedEtaleDiagonal R A B
  let T := Envelope R B
  let U := Localization.Away t
  let u := algebraMap T U
  let a := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let m := multiplication R B
  let m' := localizedMultiplication R A B t ht
  let c₀ := (pullbackSpecIso R B B).inv ≫ pullback.map a a f f j j i w.symm w.symm
  let c := Spec.map (CommRingCat.ofHom u) ≫ c₀
  let v := Spec.map (CommRingCat.ofHom m')
  let l₀ := Spec.map (CommRingCat.ofHom (S:=T) Algebra.TensorProduct.includeLeftRingHom)
  let l := Spec.map (CommRingCat.ofHom u) ≫ l₀
  have cw : Spec.map (CommRingCat.ofHom m) ≫ c₀ = j ≫ pullback.diagonal f := by
    have h : pullback.diagonal a ≫ pullback.map a a f f j j i w.symm w.symm = j ≫ pullback.diagonal f := by
      apply pullback.hom_ext <;> simp
    change pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫ _ = _ at h
    rw [_root_.AlgebraicGeometry.diagonal_SpecMap, Category.assoc] at h
    exact h
  have uw : v ≫ c = j ≫ pullback.diagonal f := by
    rw [←cw]
    change _ ≫ _ ≫ _ = _ ≫ _
    rw [←Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
    exact congrArg (fun q : T →+* B ↦ Spec.map (CommRingCat.ofHom q) ≫ c₀)
      (localizedMultiplication_comp R A B t ht)
  have wl : c ≫ pullback.fst f f = l ≫ j := by simp [c,l,c₀,l₀,a]
  have sq := chart_cartesian f j c v l uw wl
  let rs := (List.ofFn (PolynomialHKR.difference R d)).map (localizedEnvelopeMap R A B t)
  refine ⟨.of U,c,inferInstance,rs,?_,by simp [rs],chart_difference_regular R d B t,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨v x,congrArg (fun h : Spec (.of B) ⟶ pullback f f ↦ h x) uw⟩
  · rw [ker_comap_open_square _ _ _ _ sq,ZeroSection.affineIdeal_specMap]
    exact chart_difference_ideal R d B t ht

/-- The diagonal of a separated smooth morphism of constant relative
dimension d is cut out on open affine neighbourhoods of its entire
centre by regular sequences of length d. No Noetherian hypothesis. -/
theorem locallyRegularSequence_diagonal (d : ℕ) [SmoothOfRelativeDimension d f] [IsSeparated f] :
    LocallyRegularSequence (pullback.diagonal f).ker d := by
  let δ := pullback.diagonal f
  intro z
  let x := (inv δ.toImage) z
  have wx : δ x = δ.ker.subschemeι z := by
    have w : inv δ.toImage ≫ δ = δ.imageι := by
      exact (congrArg (inv δ.toImage ≫ ·) δ.toImage_imageι.symm).trans (IsIso.inv_hom_id_assoc _ _)
    exact congrArg (fun q : δ.image ⟶ pullback f f ↦ q z) w
  obtain ⟨U,hU,V,hV,hx,e,hα⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n:=d) (f:=f) x
  let α := (f.appLE U V e).hom
  let _ : Algebra Γ(S,U) Γ(X,V) := α.toAlgebra
  obtain ⟨a,wa,ha⟩ := hα.exists_etale_mvPolynomial
  let _ : Algebra (PolynomialHKR.Poly Γ(S,U) d) Γ(X,V) := a.toAlgebra
  have : IsScalarTower Γ(S,U) (PolynomialHKR.Poly Γ(S,U) d) Γ(X,V) := IsScalarTower.of_algebraMap_eq' wa.symm
  have : Algebra.Etale (PolynomialHKR.Poly Γ(S,U) d) Γ(X,V) := RingHom.etale_algebraMap.mp ha
  obtain ⟨T,c,ho,rs,hc,hd,hr,hi⟩ :=
    chart_equations f Γ(S,U) Γ(X,V) hU.fromSpec hV.fromSpec (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV e).symm d
  refine ⟨T,c,ho,rs,?_,hd,hr,hi⟩
  obtain ⟨y,hy⟩ : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hx
  apply hc
  exact ⟨y,(congrArg δ hy).trans wx⟩

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
