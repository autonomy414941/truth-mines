import CasselsHasseNormBridgeScratch
import CasselsIdeleH90OrbitScratch

open TruthMines.Core.NumberTheory.Arith
open CategoryTheory groupCohomology Rep Rep.FiniteCyclicGroup

set_option autoImplicit false

noncomputable section
namespace CasselsIdeleClassH90Scratch

abbrev IdeleClasses (F : Type) [Field F] [NumberField F] :=
  Idele F ⧸ (Idele.diag (K := F)).range

abbrev classProjection (F : Type) [Field F] [NumberField F] : Idele F →* IdeleClasses F :=
  QuotientGroup.mk' (Idele.diag (K := F)).range

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

local notation "G" => Gal(L/K)
local notation "π" => classProjection L

def classEnd (g : G) : IdeleClasses L →* IdeleClasses L :=
  QuotientGroup.map (Idele.diag (K := L)).range (Idele.diag (K := L)).range
    (Idele.map (g : L →+* L)) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨Units.map (g : L →+* L).toMonoidHom a,(Idele.map_diag _ a).symm⟩)

theorem classEnd_project (g : G) (x : Idele L) :
    classEnd g (π x) = π (g • x) :=
  rfl

instance : MulDistribMulAction G (IdeleClasses L) where
  smul g := classEnd g
  one_smul x := by
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range x
    change classEnd (1 : G) (π z) = π z
    rw [classEnd_project,one_smul]
  mul_smul g h x := by
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range x
    change classEnd (g*h) (π z) = classEnd g (classEnd h (π z))
    simp only [classEnd_project,mul_smul]
  smul_one g := map_one (classEnd g)
  smul_mul g := map_mul (classEnd g)

theorem class_smul_project (g : G) (x : Idele L) :
    g • π x = π (g • x) :=
  classEnd_project g x

/-- Every genuine norm-one idèle class for a cyclic extension is a
generator coboundary, by the actual idèle witness and the principal
adjustment supplied by Hasse's norm theorem. -/
theorem cyclic_idele_class_hilbert90 [IsCyclic G] (g : G)
    (hg : ∀ s : G, s ∈ Subgroup.zpowers g) (x : IdeleClasses L)
    (hx : (∏ s : G, s • x) = 1) :
    ∃ y : IdeleClasses L, (g • y) / y = x := by
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := L)).range x
  have hz : (∏ s : G, s • z) ∈ (Idele.diag (K := L)).range := by
    apply (QuotientGroup.eq_one_iff _).1
    change π (∏ s : G, s • z) = 1
    rw [map_prod]
    simpa only [class_smul_project] using hx
  obtain ⟨a,ha⟩ := CasselsHasseNormScratch.norm_one_idele_lift (K := K) z hz
  obtain ⟨b,hb⟩ := CasselsIdeleH90OrbitScratch.cyclic_idele_hilbert90 g hg
    (z / Idele.diag a) ha
  have hπa : π (Idele.diag a) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨a,rfl⟩
  refine ⟨π b,?_⟩
  have hy := congrArg π hb
  simpa only [map_div,← class_smul_project,hπa,div_one] using hy

abbrev ideleClassRep (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] : Rep ℤ Gal(L/K) :=
  Rep.ofMulDistribMulAction Gal(L/K) (IdeleClasses L)

/-- The cyclic idèle-class vanishing in the native first group cohomology,
the cyclic case of the first global class-formation axiom. -/
theorem cyclic_idele_class_H1_zero [IsCyclic G]
    (x : groupCohomology.H1 (ideleClassRep K L)) : x = 0 := by
  letI : CommGroup G := IsCyclic.commGroup
  let A := ideleClassRep K L
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  have hodd : Odd (1 : ℕ) := by decide
  let D := Rep.FiniteCyclicGroup.subCompNormHom A g
  let e := groupCohomologyIsoOdd A g hg 1 hodd
  have h₁ := (ModuleCat.epi_iff_surjective (ShortComplex.moduleCatCyclesIso D).inv).1
    (inferInstance : Epi (ShortComplex.moduleCatCyclesIso D).inv)
  have h₂ := (ModuleCat.epi_iff_surjective D.homologyπ).1 inferInstance
  have h₃ := (ModuleCat.epi_iff_surjective e.inv).1 inferInstance
  have hπ : Function.Surjective (groupCohomologyπOdd A g hg 1 hodd) :=
    h₃.comp (h₂.comp h₁)
  obtain ⟨z,rfl⟩ := hπ x
  apply (groupCohomologyπOdd_eq_zero_iff A g hg 1 hodd z).2
  let z₀ : Additive (IdeleClasses L) := z.val
  have hNorm : (∑ s : G, Additive.ofMul (s • z₀.toMul)) = 0 := by
    calc
      _ = A.norm.asHom.hom.toLinearMap z.val := by
        change _ = (∑ s : G, A.ρ s) z₀
        rw [LinearMap.sum_apply]
        rfl
      _ = 0 := z.prop
  have hz : (∏ s : G, s • z₀.toMul) = 1 := by
    rw [← ofMul_prod] at hNorm
    exact congrArg Additive.toMul hNorm
  obtain ⟨b,hb⟩ := cyclic_idele_class_hilbert90 g hg z₀.toMul hz
  let b₀ : A := Additive.ofMul b
  refine ⟨b₀,?_⟩
  change A.ρ g b₀ - b₀ = z.val
  exact congrArg Additive.ofMul hb

#print axioms cyclic_idele_class_hilbert90
#print axioms cyclic_idele_class_H1_zero

end CasselsIdeleClassH90Scratch
