/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SimultaneousProperGraph

/-! # Affine coordinates as a jointly monic family of projective-line maps

A finite set of generators of an affine variety's coordinate ring separates
all scheme-valued points over the ground field, including nonreduced tests.
Only the usual affine chart of the projective line is used. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Polynomial
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false

private abbrev specSections {R : CommRingCat.{u}} {T : Scheme.{u}} (f : T ⟶ Spec R) :
    R ⟶ Γ(T, ⊤) := (Scheme.ΓSpecIso R).inv ≫ f.appTop

private theorem specSections_comp {R S : CommRingCat.{u}} {T : Scheme.{u}}
    (f : T ⟶ Spec R) (a : S ⟶ R) :
    specSections (f ≫ Spec.map a) = a ≫ specSections f := by
  simp only [specSections,Scheme.Hom.comp_appTop,Scheme.ΓSpecIso_inv_naturality_assoc]

private theorem spec_coordinates {R : CommRingCat.{u}} (φ : CommRingCat.of K ⟶ R)
    (hφ : φ.hom.FiniteType) :
    ∃ (I : Type u) (_ : Fintype I) (c : I → (Spec R ⟶ ProjectiveLine.lineScheme K)),
      (∀ i, c i ≫ ProjectiveLine.toBase K = Spec.map φ) ∧
      ∀ {T : Scheme.{u}} (f g : T ⟶ Spec R), f ≫ Spec.map φ = g ≫ Spec.map φ →
        (∀ i, f ≫ c i = g ≫ c i) → f = g := by
  classical
  let := φ.hom.toAlgebra
  obtain ⟨S,hS⟩ := hφ
  let E (x : R) : CommRingCat.of K[X] ⟶ R :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom φ.hom x)
  let c (x : S) := Spec.map (E x.val) ≫ ProjectiveLine.chartMap K false
  refine ⟨S,inferInstance,c,?_,?_⟩
  · intro x
    change (Spec.map (E x.val) ≫ ProjectiveLine.chartMap K false) ≫ _ = _
    rw [Category.assoc,ProjectiveLine.chartMap_toBase,← Spec.map_comp]
    congr 1; ext z; exact Polynomial.eval₂_C ..
  · intro T f g hbase hc
    have hb := congrArg specSections hbase
    rw [specSections_comp,specSections_comp] at hb
    have hj (x : R) (hx : x ∈ S) : specSections f x = specSections g x := by
      have h := hc ⟨x,hx⟩
      change f ≫ Spec.map (E x) ≫ _ = g ≫ Spec.map (E x) ≫ _ at h
      rw [← Category.assoc,← Category.assoc,cancel_mono] at h
      have H := congrArg specSections h
      rw [specSections_comp,specSections_comp] at H
      have HH := congrArg (fun e : CommRingCat.of K[X] ⟶ Γ(T,⊤) ↦ e Polynomial.X) H
      change specSections f ((E x) Polynomial.X) = specSections g ((E x) Polynomial.X) at HH
      rwa [show (E x) Polynomial.X = x from Polynomial.eval₂_X ..] at HH
    apply ext_of_isAffine
    apply (cancel_epi (Scheme.ΓSpecIso R).inv).mp
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    have hr : r ∈ Algebra.adjoin K (S : Set R) := by rw [hS]; exact trivial
    change specSections f r = specSections g r
    induction hr using Algebra.adjoin_induction with
    | mem x hx => exact hj x hx
    | algebraMap x => exact congrArg (fun e : CommRingCat.of K ⟶ Γ(T,⊤) ↦ e x) hb
    | add x y _ _ ha hb => exact ((specSections f).hom.map_add x y).trans ((congrArg₂ (· + ·) ha hb).trans ((specSections g).hom.map_add x y).symm)
    | mul x y _ _ ha hb => exact ((specSections f).hom.map_mul x y).trans ((congrArg₂ (· * ·) ha hb).trans ((specSections g).hom.map_mul x y).symm)

theorem exists_joint_projective_coordinates {U : Scheme.{u}} [IsAffine U]
    (s : U ⟶ Spec (.of K)) [LocallyOfFiniteType s] :
    ∃ (I : Type u) (_ : Fintype I) (c : I → (U ⟶ ProjectiveLine.lineScheme K)),
      (∀ i, c i ≫ ProjectiveLine.toBase K = s) ∧
      ∀ {T : Scheme.{u}} (f g : T ⟶ U), f ≫ s = g ≫ s → (∀ i, f ≫ c i = g ≫ c i) → f = g := by
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (U.isoSpec.inv ≫ s)
  have hs : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstanceAs (LocallyOfFiniteType (U.isoSpec.inv ≫ s))
  obtain ⟨I,hI,c,hc,H⟩ := spec_coordinates φ ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hs)
  refine ⟨I,hI,fun i ↦ U.isoSpec.hom ≫ c i,fun i ↦ by simp [hc,hφ],?_⟩
  intro T f g hb he
  apply (cancel_mono U.isoSpec.hom).mp
  apply H
  · simpa [Category.assoc,hφ] using hb
  · simpa [Category.assoc] using he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
