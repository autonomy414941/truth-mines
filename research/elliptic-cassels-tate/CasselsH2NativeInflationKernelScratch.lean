import CasselsH2QuotientFactorScratch
import Mathlib.GroupTheory.GroupAction.OfQuotient
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

open CategoryTheory Rep groupCohomology
open CasselsH2DescentCochainScratch CasselsH2MixedGaugeScratch CasselsH2QuotientFactorScratch

set_option autoImplicit false
noncomputable section

namespace CasselsH2NativeInflationKernelScratch

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
variable (N : Subgroup G) [N.Normal]

def fixedA : AddSubgroup A where
  carrier := MulAction.fixedPoints N A
  zero_mem' := fun _ => smul_zero _
  add_mem' := fun hx hy n => (smul_add _ _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  neg_mem' := fun hx n => (smul_neg _ _).trans (congrArg Neg.neg (hx n))

instance : DistribMulAction (G ⧸ N) (fixedA (A := A) N) where
  __ := (inferInstance : MulAction (G ⧸ N) (MulAction.fixedPoints N A))
  smul_zero g := g.induction_on fun u => Subtype.ext (smul_zero u)
  smul_add g x y := g.induction_on fun u => Subtype.ext (smul_add u x.val y.val)

abbrev wholeRep : Rep ℤ G := Rep.ofDistribMulAction ℤ G A

abbrev subgroupRep : Rep ℤ N := Rep.ofDistribMulAction ℤ N A

abbrev quotientFixedRep : Rep ℤ (G ⧸ N) := Rep.ofDistribMulAction ℤ (G ⧸ N) (fixedA (A := A) N)

def restrictionCoeff : res N.subtype (wholeRep (G := G) (A := A)) ⟶ subgroupRep (A := A) N :=
  Rep.ofHom ⟨LinearMap.id,fun _ => rfl⟩

def inflationCoeff : res (quotientMap N) (quotientFixedRep (A := A) N) ⟶ wholeRep (G := G) (A := A) :=
  Rep.ofHom ⟨(fixedA (A := A) N).subtype.toIntLinearMap,fun _ => rfl⟩

abbrev nativeRestriction :
    H2 (wholeRep (G := G) (A := A)) ⟶ H2 (subgroupRep (A := A) N) :=
  groupCohomology.map N.subtype (restrictionCoeff (A := A) N) 2

abbrev nativeInflation :
    H2 (quotientFixedRep (A := A) N) ⟶ H2 (wholeRep (G := G) (A := A)) :=
  groupCohomology.map (quotientMap N) (inflationCoeff (A := A) N) 2

/-- Ordinary H² inflation reaches every actual restriction-kernel class
when H¹ of the kernel vanishes. The quotient acts on the true fixed
module via Mathlib's native quotient action. -/
theorem native_H2_kernel_le_inflation_range
    (h90 : ∀ d : N → A, IsCocycle₁ d → IsCoboundary₁ d)
    (x : H2 (wholeRep (G := G) (A := A))) (hx : nativeRestriction (A := A) N x = 0) :
    ∃ y : H2 (quotientFixedRep (A := A) N), nativeInflation (A := A) N y = x := by
  revert hx
  induction x using H2_induction_on with
  | _ c =>
    intro hx
    let cN := mapCocycles₂ N.subtype (restrictionCoeff (A := A) N) c
    have hzN : H2π (subgroupRep (A := A) N) cN = 0 :=
      (H2π_comp_map_apply N.subtype (restrictionCoeff (A := A) N) c).symm.trans hx
    let cA : G × G → A := c
    have hcN : IsCoboundary₂ (fun p : N × N => cA (p.1.val,p.2.val)) :=
      isCoboundary₂_of_mem_coboundaries₂ (k := ℤ) (G := N) (A := A) _
        ((H2π_eq_zero_iff cN).1 hzN)
    have hc : IsCocycle₂ cA :=
      isCocycle₂_of_mem_cocycles₂ (k := ℤ) (G := G) (A := A) _ c.prop
    obtain ⟨b,d,hd,hFix,hCoc⟩ := relative_H2_kernel_at_cochain N cA hc hcN h90
    let d₀ (p : (G ⧸ N) × (G ⧸ N)) : fixedA (A := A) N := ⟨d p, fun n => hFix n p.1 p.2⟩
    have hd₀ : IsCocycle₂ d₀ := by
      intro g h j
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
      obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N h
      obtain ⟨j,rfl⟩ := QuotientGroup.mk'_surjective N j
      apply Subtype.ext
      exact hCoc g h j
    let D : cocycles₂ (quotientFixedRep (A := A) N) := cocyclesOfIsCocycle₂ hd₀
    let iD := mapCocycles₂ (quotientMap N) (inflationCoeff (A := A) N) D
    have he : H2π (wholeRep (G := G) (A := A)) c =
        H2π (wholeRep (G := G) (A := A)) iD := by
      apply (H2π_eq_iff c iD).2
      have hCb : IsCoboundary₂ (fun p : G × G =>
          cA p - d (quotientMap N p.1,quotientMap N p.2)) := by
        refine ⟨b,fun g h => ?_⟩
        change delta b (g,h) = cA (g,h) - d (quotientMap N g,quotientMap N h)
        rw [hd]
        change delta b (g,h) = cA (g,h) - (cA (g,h) - delta b (g,h))
        abel
      exact (coboundariesOfIsCoboundary₂ (k := ℤ) (G := G) (A := A) hCb).prop
    exact ⟨H2π _ D, (H2π_comp_map_apply _ _ D).trans he.symm⟩

#print axioms native_H2_kernel_le_inflation_range

end CasselsH2NativeInflationKernelScratch
