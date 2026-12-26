/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.RelativeQuotientTwist
public import TruthMines.Core.Geometry.EtaleMotives.HigherChowChernClasses

/-! # Chern operations are independent of the representative of a vector bundle

An actual sheaf isomorphism induces inverse projective morphisms and identifies
the marked positive twists. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.Projectivization
open Relative ProjectiveSpace
universe u
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Quotient

private abbrev swapIndex (A : Index E F e f) : Index F E f e := ⟨A.src,A.tgt.property⟩

private theorem section_inverse (q : E ≅ F) (U : X.Opens) :
    (linearGraded (sections q.hom U)).comp (linearGraded (sections q.inv U)) = GradedRingHom.id _ := by
  apply DFunLike.ext; intro z
  change linearGraded (sections q.hom U) (linearGraded (sections q.inv U) z) = z
  induction z using SymmetricAlgebra.induction with
  | algebraMap r => rw [linearGraded_scalar,linearGraded_scalar]
  | ι v =>
    rw [linearGraded_generator,linearGraded_generator]
    exact congrArg (ι _ _) ((schemeModuleIsoEquiv q U).apply_symm_apply v)
  | mul _ _ l r => simp [map_mul,l,r]
  | add _ _ l r => simp [map_add,l,r]

variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f)

theorem map_iso_comp (q : E ≅ F) :
    map he hf q.hom ≫ map hf he q.inv = 𝟙 _ := by
  apply Scheme.hom_ext_of_forall
  intro z
  obtain ⟨_,⟨A,rfl⟩,hA,_⟩ := Opens.isBasis_iff_nbhd.mp (index_basis he hf) (Opens.mem_top (projection F f hf z))
  let j := chartIn F f hf A.src
  have h : chart he hf q.hom A ≫ chart hf he q.inv (swapIndex A) = 𝟙 _ := by
    change Proj.map _ _ ≫ Proj.map _ _ = 𝟙 _
    rw [← Proj.map_comp, ← Proj.map_id]
    congr 1
    exact section_inverse q A.tgt.val.val
  refine ⟨j.opensRange,?_,?_⟩
  · rw [show j.opensRange = _ from chartRange _ _ _ A.src]; exact hA
  · rw [← j.isoOpensRange_inv_comp]
    simp only [Category.assoc]
    apply congrArg (j.isoOpensRange.inv ≫ ·)
    rw [show j ≫ map he hf q.hom ≫ _ = _ from map_on_chart_assoc he hf q.hom A _,
      show chartIn E e he A.tgt ≫ map hf he q.inv = _ from map_on_chart hf he q.inv (swapIndex A),
      ← Category.assoc,h]
    change (𝟙 _) ≫ j = j ≫ 𝟙 _
    simp

/-- The canonical isomorphism of the genuine projective schemes. -/
def ofIso (q : E ≅ F) : projectivization F f hf ≅ projectivization E e he where
  hom := map he hf q.hom
  inv := map hf he q.inv
  hom_inv_id := map_iso_comp he hf q
  inv_hom_id := map_iso_comp hf he q.symm

end Quotient

namespace Relative
variable {K : Type u} [Field K] (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
  (r : ℕ) (he : HasLocalFrames E r) (hf : HasLocalFrames F r)

omit [IsSeparated s] in
private theorem familyPush_id (a : fieldChowFamily s) :
    letI := noetherianOverField s
    Graded.push (𝟙 X) s s (Category.id_comp s) a = a := by
  have := noetherianOverField s
  funext p
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective _ (a p)
  change ChowPush.properChowPushOver (𝟙 X) s s (Category.id_comp s) p (a p) = a p
  rw [← hc]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact AlgebraicCycle.map_id _ _

/-- Isomorphic finite locally free sheaves act by identical signed
higher Chern operations on all integral Chow groups of the base. -/
theorem chowChernFamily_iso (q : E ≅ F) (i : ℕ) :
    chowChernFamily E s r he i = chowChernFamily F s r hf i := by
  cases i with
  | zero => simp
  | succ j =>
    by_cases hj : j < r
    · cases r with
      | zero => omega
      | succ n =>
        have := noetherianOverField s
        have : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
        let π := projection E (n+1) he
        let ρ := projection F (n+1) hf
        let H := isPolarizedBundle E n he s
        let G := isPolarizedBundle F n hf s
        have : IsProper π := (H.proper_flat n K π s _).1
        have : Flat π := (H.proper_flat n K π s _).2
        have : IsProper ρ := (G.proper_flat n K ρ s _).1
        have : Flat ρ := (G.proper_flat n K ρ s _).2
        have := noetherianOverField (π ≫ s)
        have := noetherianOverField (ρ ≫ s)
        let l := (Quotient.ofIso he hf q).hom
        have sq : IsPullback l ρ π (𝟙 X) := IsPullback.of_horiz_isIso ⟨by
          rw [Category.comp_id]; exact Quotient.map_over he hf q.hom⟩
        let z : Fin (n+1) := ⟨j,hj⟩
        change chowChernFamily E s (n+1) he (z.val+1) = chowChernFamily F s (n+1) hf (z.val+1)
        rw [chowChernFamily_succ E s he z,chowChernFamily_succ F s hf z]
        apply AddMonoidHom.ext; intro a
        have eq := ChowChern.positive_proper ρ π s s G H (𝟙 X) l sq (Category.id_comp s) (Quotient.twistIso he hf q.hom) z a
        rw [familyPush_id s,familyPush_id s] at eq
        exact eq.symm
    · have hi : r < j+1 := by omega
      simp only [chowChernFamily_above_rank E s r he hi,chowChernFamily_above_rank F s r hf hi]

end Relative
end TruthMines.Core.Geometry.EtaleMotives.Projectivization
