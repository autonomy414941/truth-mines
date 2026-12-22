import CasselsPGroupIdeleClassH1Scratch
import CasselsNativeFiniteGroupTransferScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

set_option autoImplicit false
noncomputable section

namespace CasselsGlobalIdeleClassH1Scratch

open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdeleSequenceScratch CasselsPGroupIdeleClassH1Scratch
open CasselsNativeFiniteGroupTransferScratch
open CategoryTheory Rep groupCohomology IntermediateField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

local instance : MulDistribMulAction Gal(L/K) (Classes L) := classAction K L

/-- The restriction to an arbitrary subgroup is the genuine idele class
action of the upper extension of its fixed field. Normality is not
needed for this comparison. -/
def subgroupCohomologyIso (P : Subgroup Gal(L/K)) (n : ℕ) :
    groupCohomology (res P.subtype (classRep K L)) n ≅
      groupCohomology (classRep (fixedField P) L) n := by
  let F := fixedField P
  let e := subgroupEquivAlgEquiv P
  letI : MulDistribMulAction Gal(L/F) (Classes L) := classAction F L
  refine groupCohomology.mapIso e (LinearEquiv.refl ℤ (classRep K L)) ?_ n
  intro g
  apply LinearMap.ext
  intro a
  let a₀ : Classes L := Additive.toMul (show Additive (Classes L) from a)
  change Additive.ofMul (g.val • a₀) = Additive.ofMul ((e g) • a₀)
  apply congrArg Additive.ofMul
  obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range a₀
  have hb' : projection L b = a₀ := hb
  rw [← hb',← projection_smul,← projection_smul]
  rfl

/-- Finite global class-formation vanishing in degree one, proved
without a global Brauer exact sequence. The Sylow step uses the
previously checked native finite-group transfer. -/
theorem global_classH1_subsingleton : Subsingleton (H1 (classRep K L)) := by
  let A := classRep K L
  have hZero (x : H1 A) : x = 0 := by
    by_contra hx
    have horder : addOrderOf x ≠ 1 :=
      fun h => hx (AddMonoid.addOrderOf_eq_one_iff.1 h)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd horder
    letI : Fact p.Prime := ⟨hp⟩
    let T : Sylow p Gal(L/K) := Classical.ofNonempty
    let P := T.toSubgroup
    let F := fixedField P
    have hPow : IsPGroup p Gal(L/F) := T.isPGroup'.of_equiv (subgroupEquivAlgEquiv P)
    have hF := classH1_pGroup p F L hPow
    let E := subgroupCohomologyIso P 1
    have hP : Subsingleton (H1 (res P.subtype A)) := ⟨fun a b =>
      (ModuleCat.mono_iff_injective E.hom).1 inferInstance (hF.elim _ _)⟩
    have hz : groupCohomology.map P.subtype (𝟙 (res P.subtype A)) 1 x = 0 := hP.elim _ _
    letI : Fintype (Gal(L/K) ⧸ P) := Fintype.ofFinite _
    let d := Fintype.card (Gal(L/K) ⧸ P)
    have hi : d = T.index := Nat.card_eq_fintype_card.symm.trans P.index_eq_card.symm
    have hh := congrArg (fun z : H1 A ⟶ H1 A => z.hom x)
      (restriction_transfer_index P A 1)
    have hk : d • x = 0 := by
      change (nativeTransfer P A 1).hom
        (groupCohomology.map P.subtype (𝟙 (res P.subtype A)) 1 x) =
        (d • (LinearMap.id : H1 A →ₗ[ℤ] H1 A)) x at hh
      rw [hz,map_zero,LinearMap.smul_apply,LinearMap.id_apply] at hh
      exact hh.symm
    exact T.not_dvd_index (hi ▸ dvd_trans hd (addOrderOf_dvd_iff_nsmul_eq_zero.2 hk))
  exact ⟨fun a b => (hZero a).trans (hZero b).symm⟩

/-- Relative field-unit H² injects into actual idele H², by the genuine
idele-class exact sequence and the degree-one vanishing. This is not
the yet-unproved decomposition into local invariants. -/
theorem relative_brauer_injects_ideles :
    Function.Injective ((groupCohomology.functor ℤ Gal(L/K) 2).map
      (principalRepMap (K := K) (L := L))) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let S := mapShortComplex₁ (ideleShortExact (K := K) (L := L)) (i := 1) (j := 2) rfl
  have he : Function.Exact S.f S.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (mapShortComplex₁_exact (ideleShortExact (K := K) (L := L)) rfl)
  obtain ⟨a,ha⟩ := (he x).1 hx
  have hA : a = 0 := (global_classH1_subsingleton (K := K) (L := L)).elim _ _
  rw [hA,map_zero] at ha
  exact ha.symm

#print axioms global_classH1_subsingleton
#print axioms relative_brauer_injects_ideles

end CasselsGlobalIdeleClassH1Scratch
