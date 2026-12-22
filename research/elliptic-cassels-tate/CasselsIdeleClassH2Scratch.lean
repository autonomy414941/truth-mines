import CasselsIdeleClassDescentScratch

open TruthMines.Core.NumberTheory.Arith
open CategoryTheory groupCohomology Rep Rep.FiniteCyclicGroup
open scoped Classical

set_option autoImplicit false

noncomputable section
namespace CasselsIdeleClassH90Scratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)
local notation "i" => algebraMap K L
local notation "C" => IdeleClasses
local notation "πK" => classProjection K
local notation "πL" => classProjection L

/-- The restricted-product action on the quotient by principal idèles. -/
def classMAction : MAction G (C L) where
  toFun := classEnd
  map_one' := MonoidHom.ext fun x => one_smul G x
  map_mul' g h := MonoidHom.ext fun x => mul_smul g h x

def baseIdeleToClass : Idele K →* C L := classMap.comp πK

theorem baseIdeleToClass_surjective_on_fixed (x : C L) (hx : x ∈ (classMAction (K := K) (L := L)).fixed) :
    ∃ j : Idele K, baseIdeleToClass j = x := by
  obtain ⟨y,hy⟩ := fixed_class_descent x hx
  obtain ⟨j,rfl⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := K)).range y
  exact ⟨j,hy⟩

theorem smul_baseIdeleToClass (g : G) (x : Idele K) :
    g • baseIdeleToClass (L := L) x = baseIdeleToClass x := by
  change g • classMap (πK x) = classMap (πK x)
  rw [classMap_project,class_smul_project,Idele.smul_map]

section Cyclic

variable [IsCyclic Gal(L/K)]
local instance : CommGroup G := IsCyclic.commGroup
local notation "A" => ideleClassRep K L

abbrev fixedCycles (g : G) :=
  LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap

def baseCycle (g : G) : Additive (Idele K) →+ fixedCycles g where
  toFun x := ⟨(show A from Additive.ofMul (baseIdeleToClass x.toMul)), by
    apply LinearMap.mem_ker.mpr
    change (A).ρ g _ - _ = 0
    exact sub_eq_zero.mpr (congrArg Additive.ofMul (smul_baseIdeleToClass g x.toMul))⟩
  map_zero' := Subtype.ext (congrArg Additive.ofMul (map_one (baseIdeleToClass (K := K) (L := L))))
  map_add' x y := Subtype.ext (congrArg Additive.ofMul
    (map_mul (baseIdeleToClass (K := K) (L := L)) x.toMul y.toMul))

theorem baseCycle_surjective (g : G) (hg : ∀ z : G, z ∈ Subgroup.zpowers g) :
    Function.Surjective (baseCycle g) := by
  intro z
  have hz := LinearMap.mem_ker.mp z.prop
  change (A).ρ g z.val - z.val = 0 at hz
  let u : Additive (C L) := z.val
  have hfix : u.toMul ∈ (classMAction (K := K) (L := L)).fixed := by
    rw [← MAction.ker_D _ hg]
    change (classMAction (K := K) (L := L)).D g u.toMul = 1
    exact (MAction.D_apply (classMAction (K := K) (L := L)) g u.toMul).trans
      (div_eq_one.mpr (congrArg Additive.toMul (sub_eq_zero.mp hz).symm))
  obtain ⟨b,hb⟩ := baseIdeleToClass_surjective_on_fixed u.toMul hfix
  exact ⟨Additive.ofMul b, Subtype.ext (congrArg Additive.ofMul hb)⟩

abbrev classToRep (z : C L) : A := (show Additive (C L) from Additive.ofMul z)

abbrev repToClass (z : A) : C L := (show Additive (C L) from z).toMul

theorem norm_of_idele_class (x : Idele L) :
    (A).norm.asHom.hom.toLinearMap (classToRep (K := K) (πL x)) =
      classToRep (K := K) (baseIdeleToClass (Idele.normMap i x)) := by
  have hsum : (A).norm.asHom.hom.toLinearMap (classToRep (K := K) (πL x)) =
      ∑ g : G, classToRep (K := K) (g • πL x) := by
    change (∑ g : G, (A).ρ g) (classToRep (K := K) (πL x)) = _
    rw [LinearMap.sum_apply]
    rfl
  rw [hsum]
  have hProd : (∏ g : G, g • πL x) = baseIdeleToClass (Idele.normMap i x) := by
    change (∏ g : G, g • πL x) = classMap (πK (Idele.normMap i x))
    rw [classMap_project,Idele.map_normMap,map_prod]
    simp only [class_smul_project]
  exact (ofMul_prod (s := Finset.univ) (f := fun g : G => g • πL x)).symm.trans
    (congrArg (classToRep (K := K)) hProd)

def cyclicGlobalClass (g : G) (hg : ∀ z : G, z ∈ Subgroup.zpowers g) :
    Additive (Idele K) →+ groupCohomology A 2 :=
  (groupCohomologyπEven A g hg 2 (by decide)).hom.toAddMonoidHom.comp (baseCycle g)

theorem cyclicGlobalClass_surjective (g : G) (hg : ∀ z : G, z ∈ Subgroup.zpowers g) :
    Function.Surjective (cyclicGlobalClass g hg) := by
  let S := Rep.FiniteCyclicGroup.normHomCompSub A g
  have h₁ := (ModuleCat.epi_iff_surjective (ShortComplex.moduleCatCyclesIso S).inv).1
    (inferInstance : Epi (ShortComplex.moduleCatCyclesIso S).inv)
  have h₂ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance
  let e := groupCohomologyIsoEven A g hg 2 (by decide : Even 2)
  have h₃ := (ModuleCat.epi_iff_surjective e.inv).1 inferInstance
  exact (h₃.comp (h₂.comp h₁)).comp (baseCycle_surjective g hg)

theorem cyclicGlobalClass_eq_zero_iff (g : G) (hg : ∀ z : G, z ∈ Subgroup.zpowers g)
    (x : Additive (Idele K)) :
    cyclicGlobalClass g hg x = 0 ↔
      x.toMul ∈ (Idele.diag (K := K)).range ⊔ (Idele.normMap i).range := by
  change groupCohomologyπEven A g hg 2 (by decide) (baseCycle g x) = 0 ↔ _
  rw [groupCohomologyπEven_eq_zero_iff]
  change (∃ y : A, (A).norm.asHom.hom.toLinearMap y =
    classToRep (K := K) (baseIdeleToClass (L := L) x.toMul)) ↔ _
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨j,hj⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range (repToClass y)
    have hj' : classToRep (K := K) (πL j) = y := congrArg (classToRep (K := K)) hj
    have hNorm : baseIdeleToClass (Idele.normMap i j) = baseIdeleToClass (L := L) x.toMul := by
      apply congrArg (repToClass (K := K)) (Eq.trans (norm_of_idele_class j).symm _)
      exact (congrArg ((A).norm.asHom.hom.toLinearMap) hj').trans hy
    have hQ : πK (Idele.normMap i j) = πK x.toMul := classMap_injective hNorm
    have hm : x.toMul / Idele.normMap i j ∈ (Idele.diag (K := K)).range := by
      apply (QuotientGroup.eq_one_iff _).1
      change πK (x.toMul / Idele.normMap i j) = 1
      rw [map_div,hQ,div_self']
    let N := (Idele.diag (K := K)).range ⊔ (Idele.normMap i).range
    have hL : x.toMul / Idele.normMap i j ∈ N := Subgroup.mem_sup_left hm
    have hR : Idele.normMap i j ∈ N := Subgroup.mem_sup_right ⟨j,rfl⟩
    have hx := N.mul_mem hL hR
    simpa only [div_mul_cancel] using hx
  · intro hx
    obtain ⟨p,hp,_,⟨j,rfl⟩,hn⟩ := Subgroup.mem_sup_of_normal_left.1 hx
    have hπ : πK p = 1 := (QuotientGroup.eq_one_iff _).2 hp
    refine ⟨classToRep (K := K) (πL j), (norm_of_idele_class j).trans ?_⟩
    apply congrArg (classToRep (K := K))
    rw [← hn,map_mul]
    have hp' : baseIdeleToClass (L := L) p = 1 := by
      change classMap (πK p) = 1
      rw [hπ,map_one]
    rw [hp']
    exact (one_mul (baseIdeleToClass (L := L) (Idele.normMap i j))).symm

def cyclicGlobalClassMul (g : G) (hg : ∀ z : G, z ∈ Subgroup.zpowers g) :
    Idele K →* Multiplicative (groupCohomology A 2) where
  toFun x := Multiplicative.ofAdd (cyclicGlobalClass g hg (Additive.ofMul x))
  map_one' := congrArg Multiplicative.ofAdd (map_zero (cyclicGlobalClass g hg))
  map_mul' x y := congrArg Multiplicative.ofAdd
    (map_add (cyclicGlobalClass g hg) (Additive.ofMul x) (Additive.ofMul y))

theorem cyclicGlobalClassMul_ker (g : G) (hg : ∀ z : G, z ∈ Subgroup.zpowers g) :
    (cyclicGlobalClassMul g hg).ker = (Idele.diag (K := K)).range ⊔ (Idele.normMap i).range :=
  SetLike.ext fun x => cyclicGlobalClass_eq_zero_iff g hg (Additive.ofMul x)

def cyclicGlobalH2EquivNormQuotient (g : G) (hg : ∀ z : G, z ∈ Subgroup.zpowers g) :
    (Idele K ⧸ ((Idele.diag (K := K)).range ⊔ (Idele.normMap i).range)) ≃*
      Multiplicative (groupCohomology A 2) := by
  exact (QuotientGroup.quotientMulEquivOfEq (cyclicGlobalClassMul_ker g hg).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (cyclicGlobalClassMul g hg)
      (cyclicGlobalClass_surjective g hg))

/-- The actual cyclic idèle-class H² group has extension-degree order. -/
theorem cyclicGlobalH2_card (g : G) (hg : ∀ z : G, z ∈ Subgroup.zpowers g) :
    Nat.card (groupCohomology A 2) = Module.finrank K L := by
  have h := Nat.card_congr (cyclicGlobalH2EquivNormQuotient g hg).toEquiv
  change ((Idele.diag (K := K)).range ⊔ (Idele.normMap i).range).index =
    Nat.card (groupCohomology A 2) at h
  exact h.symm.trans CasselsHasseNormScratch.cyclic_norm_index

#print axioms cyclicGlobalH2EquivNormQuotient
#print axioms cyclicGlobalH2_card

end Cyclic
end CasselsIdeleClassH90Scratch
