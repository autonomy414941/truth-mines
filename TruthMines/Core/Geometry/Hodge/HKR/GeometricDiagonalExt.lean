module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# The geometric diagonal Hochschild cohomology source

Take Ext in the category of all modules on the actual scheme fiber square.
For a scheme section its direct image on modules is fully faithful: a
morphism between direct images is determined on inverse images of opens
under the retraction. This identifies the degree-zero Ext on the square
without making any quasi-coherence assumption on the coefficient.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Modules

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

universe u

variable {X Y S : Scheme.{u}}

private theorem section_preimage (s : X ⟶ Y) (r : Y ⟶ X) (e : s ≫ r = 𝟙 X)
    (U : X.Opens) : s ⁻¹ᵁ (r ⁻¹ᵁ U) = U := by
  change (s ≫ r) ⁻¹ᵁ U = U
  rw [e]; rfl

private theorem restriction_iso_of_eq (s : X ⟶ Y) (M : X.Modules)
    {U V : Y.Opens} (i : U ⟶ V) (h : s ⁻¹ᵁ U = s ⁻¹ᵁ V) :
    IsIso (((pushforward s).obj M).presheaf.map i.op) := by
  rw [pushforward_obj_presheaf_map]
  have eq : (Opens.map s.base).map i = eqToHom h := Subsingleton.elim _ _
  rw [eq, eqToHom_op]
  exact (M.presheaf.mapIso (eqToIso (congrArg Opposite.op h.symm))).isIso_hom

private theorem section_detects (s : X ⟶ Y) (r : Y ⟶ X) (e : s ≫ r = 𝟙 X)
    {M N : X.Modules} {a b : (pushforward s).obj M ⟶ (pushforward s).obj N}
    (h : (pushforward r).map a = (pushforward r).map b) : a = b := by
  apply Scheme.Modules.hom_ext
  intro U
  let V := r ⁻¹ᵁ (s ⁻¹ᵁ U)
  let W := U ⊓ V
  have hV : s ⁻¹ᵁ V = s ⁻¹ᵁ U := section_preimage s r e _
  have hW : s ⁻¹ᵁ W = s ⁻¹ᵁ U := by simp only [W, Scheme.Hom.preimage_inf, hV, inf_idem]
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  have := restriction_iso_of_eq s M j (hW.trans hV.symm)
  have := restriction_iso_of_eq s N i hW
  have haV : a.app V = b.app V :=
    congrArg (fun g => Scheme.Modules.Hom.app g (s ⁻¹ᵁ U)) h
  have nat (c : (pushforward s).obj M ⟶ (pushforward s).obj N)
      {T T' : Y.Opens} (l : T ⟶ T') :
      ((pushforward s).obj M).presheaf.map l.op ≫ c.app T =
        c.app T' ≫ ((pushforward s).obj N).presheaf.map l.op :=
    c.mapPresheaf.naturality l.op
  have haW : a.app W = b.app W := by
    apply (cancel_epi (((pushforward s).obj M).presheaf.map j.op)).mp
    rw [nat, nat, haV]
  apply (cancel_mono (((pushforward s).obj N).presheaf.map i.op)).mp
  rw [← nat, ← nat, haW]

/-- The scalar-linear direct image along a section of a scheme morphism is
fully faithful on all sheaves of modules, with no quasi-coherence condition. -/
@[no_expose]
def sectionPushforwardFullyFaithful (s : X ⟶ Y) (r : Y ⟶ X) (e : s ≫ r = 𝟙 X) :
    (pushforward s).FullyFaithful := by
  let η : pushforward s ⋙ pushforward r ≅ 𝟭 _ :=
    pushforwardComp s r ≪≫ pushforwardCongr e ≪≫ pushforwardId X
  let F := (Functor.FullyFaithful.id _).ofIso η.symm
  exact
    { preimage := fun h => F.preimage ((pushforward r).map h)
      map_preimage := fun h => section_detects s r e (F.map_preimage _)
      preimage_map := fun h => F.preimage_map h }

/-- The coefficient on the scheme fiber square is the actual direct image
of the given structure module under the diagonal map. -/
abbrev diagonalPushforward (f : X ⟶ S) : X.Modules ⥤ (pullback f f).Modules :=
  Scheme.Modules.pushforward (pullback.diagonal f)

/-- Geometric Hochschild cohomology as native abelian-category Ext on
the fiber square, with arbitrary (not necessarily quasi-coherent) coefficients. -/
abbrev diagonalHochschildExt (f : X ⟶ S) (M : X.Modules) (i : ℕ) : Type u :=
  Abelian.Ext ((diagonalPushforward f).obj (SheafOfModules.unit X.ringCatSheaf))
    ((diagonalPushforward f).obj M) i

/-- In degree zero there are no new maps along the diagonal. -/
def diagonalHochschildExtZero (f : X ⟶ S) (M : X.Modules) :
    diagonalHochschildExt f M 0 ≃ (SheafOfModules.unit X.ringCatSheaf ⟶ M) :=
  Abelian.Ext.addEquiv₀.toEquiv.trans
    (sectionPushforwardFullyFaithful (pullback.diagonal f) (pullback.fst f f)
       (pullback.diagonal_fst f)).homEquiv.symm

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
