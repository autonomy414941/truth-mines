/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistingModule
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-! # The genuine quotient line on projective space

The variables give actual sections of the positive twisting module. The resulting
map from the free sheaf is an epimorphism, including over nonreduced base rings.
Its pullback remains an epimorphism on every relative free projective bundle. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopCat TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
section
variable {X : Scheme.{u}} {ι : Type u} (M : X.Modules) (t : ι → M.sections)
  (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤)

include hU in
/-- The map from a free sheaf onto a line is epi if the indexed global sections
span it on their corresponding open charts. No assertion about surjectivity
on arbitrary opens is needed. -/
theorem epi_free_of_chart_generators
    (gen : ∀ (i : ι) (W : X.Opens), W ≤ U i → ∀ y : M.val.obj (op W),
      ∃ r : Γ(X,W), r • PresheafOfModules.sections.eval (M := M.val) (t i) (op W) = y) :
    Epi (M.freeHomEquiv.symm t) := by
  constructor
  intro N f g h
  have ht (i : ι) : SheafOfModules.sectionsMap f (t i) = SheafOfModules.sectionsMap g (t i) := by
    have e := congrArg (fun b : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ N ↦
      N.freeHomEquiv b i) h
    simpa only [SheafOfModules.freeHomEquiv_comp_apply,Equiv.apply_symm_apply] using e
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  let W (i : ι) := V.unop ⊓ U i
  let j (i : ι) := Opens.infLELeft V.unop (U i)
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨N.val.presheaf,N.isSheaf⟩
  have hc : V.unop ≤ iSup W := by
    intro x hx
    have hx' : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx'
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  apply F.eq_of_locally_eq' W V.unop j hc
  intro i
  change N.val.map (j i).op (f.val.app V y) = N.val.map (j i).op (g.val.app V y)
  rw [← PresheafOfModules.naturality_apply,← PresheafOfModules.naturality_apply]
  obtain ⟨r,hr⟩ := gen i (W i) inf_le_right (M.val.map (j i).op y)
  have hi := congrArg (fun z : N.sections ↦ z.val (op (W i))) (ht i)
  change f.val.app (op (W i)) ((t i).val _) = g.val.app (op (W i)) ((t i).val _) at hi
  rw [← hr]
  change (f.val.app (op (W i))).hom (r • _) = (g.val.app (op (W i))).hom (r • _)
  rw [map_smul,map_smul,hi]

end

namespace ProjTwist
variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {ι : Type u} (a : ι → 𝒜 1)

/-- The global section associated to a genuine homogeneous element. -/
def homogeneousSection (n : ℕ) (v : 𝒜 n) : (moduleSheaf 𝒜 n).sections :=
  PresheafOfModules.sectionsMk (M := presheaf 𝒜 n) (fun V ↦ polynomialSection 𝒜 n V v) (by intros; rfl)

/-- A cover by degree-one standard opens makes the standard twist invertible. -/
theorem isLine (h : ⨆ i, ProjectiveSpectrum.basicOpen 𝒜 (a i).val = ⊤) (n : ℕ) :
    IsRankOneSchemeModule (moduleSheaf 𝒜 n) := by
  intro x
  have hx : x ∈ ⨆ i, ProjectiveSpectrum.basicOpen 𝒜 (a i).val := by rw [h]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨_,hi,⟨coordinateFrame 𝒜 n (a i)⟩⟩

/-- The canonical map taking basis vectors to their degree-one sections. -/
def quotient : SheafOfModules.free (R := (Proj 𝒜).ringCatSheaf) ι ⟶ moduleSheaf 𝒜 1 :=
  (moduleSheaf 𝒜 1).freeHomEquiv.symm (fun i ↦ homogeneousSection 𝒜 1 (a i))

theorem epi_quotient (h : ⨆ i, ProjectiveSpectrum.basicOpen 𝒜 (a i).val = ⊤) :
    Epi (quotient 𝒜 a) := by
  apply epi_free_of_chart_generators (moduleSheaf 𝒜 1)
    (fun i ↦ homogeneousSection 𝒜 1 (a i)) _ h
  intro i W hW y
  obtain ⟨r,hr⟩ := (scaleOn_bijective 𝒜 1 (op W) (a i) hW).surjective y
  refine ⟨r,?_⟩
  have e : (⟨(a i).val^1,power_degree 𝒜 1 (a i)⟩ : 𝒜 1) = a i := Subtype.ext (pow_one _)
  rw [e] at hr
  apply Subtype.ext
  funext x
  exact congrArg (fun q : sections 𝒜 1 (op W) ↦ q.val x) hr

end ProjTwist

namespace ProjectiveSpace
variable (ι R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

def coordinate (i : ι) : homogeneous R ι 1 := ⟨MvPolynomial.X i,MvPolynomial.isHomogeneous_X ..⟩

/-- The tautological positive line bundle on the genuine projective scheme. -/
abbrev twistOne := ProjTwist.moduleSheaf (homogeneous R ι) 1

theorem twistOne_rankOne : IsRankOneSchemeModule (twistOne ι R) :=
  ProjTwist.isLine _ (coordinate ι R) (cover R) 1

/-- The quotient-line convention on projective space: the actual coordinates
give an epimorphism from the native free sheaf to O(1). -/
def tautologicalQuotient : SheafOfModules.free (R := (scheme ι R).ringCatSheaf) ι ⟶ twistOne ι R :=
  ProjTwist.quotient _ (coordinate ι R)

instance : Epi (tautologicalQuotient ι R) := ProjTwist.epi_quotient _ (coordinate ι R) (cover R)

end ProjectiveSpace
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
