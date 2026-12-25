/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittInvariants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.ContinuousExact

/-!
# Artin–Schreier–Witt, degree one

The native Artin–Schreier–Witt connecting homomorphism gives the
canonical description of the cyclic p-power degree-one cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] [CharP L p]

local notation "AG" => (L ≃ₐ[K] L)
local notation "W" => TruncatedWittVector p
local notation "V" n => truncatedWittGaloisRep (K := K) (L := L) p n
local notation "F" n => Rep.trivial ℤ AG (ZMod (p^n))

/-- The genuine Artin–Schreier–Witt complex of Galois modules. -/
def artinSchreierWittSequence (n : ℕ) : ShortComplex (Rep ℤ AG) :=
  ShortComplex.mk (truncatedWittPrimeHom (K := K) (L := L) p n)
    (truncatedWittDifferenceHom (K := K) (L := L) p n) (by
      apply Rep.hom_ext
      apply DFunLike.ext
      intro a
      let f := truncatedWittPrimeInclusion (R := L) p n
      have h : (truncatedWittFrobenius p n).comp f = f := RingHom.ext_zmod _ _
      change truncatedWittDifference p n (f a) = 0
      apply sub_eq_zero.mpr
      exact congrArg (fun j : ZMod (p^n) →+* W n L => j a) h)

private theorem artinSchreierWittSequence_exact_of_base
    (hAS : Function.Surjective (fun x : L => x^p-x))
    (hf : ∀ x : L, x^p = x ↔ x ∈ Set.range (ZMod.castHom (m := p) (n := p) (by rfl) L))
    (n : ℕ) : (artinSchreierWittSequence (K := K) (L := L) p n).ShortExact := by
  let S := artinSchreierWittSequence (K := K) (L := L) p n
  refine ShortComplex.ShortExact.mk'
    ((forget₂ (Rep ℤ AG) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    exact truncatedWittDifference_exact_of_base p hf n
  · apply (Rep.mono_iff_injective _).2
    change Function.Injective (truncatedWittPrimeInclusion (R := L) p n)
    let f : ZMod p →+* L := ZMod.castHom (m := p) (n := p) (by rfl) L
    have hf : Function.Injective (truncatedWittMap (p := p) n f) := truncatedWittMap_injective (p := p) n f f.injective
    exact hf.comp (TruncatedWittVector.zmodEquivTrunc p n).injective
  · exact (Rep.epi_iff_surjective _).2 (truncatedWittDifference_surjective_of_base p hAS n)

variable [CharP K p]
variable (n : ℕ)

local notation "S" => artinSchreierWittSequence (K := K) (L := L) p n
local notation "e" => truncatedWittBaseInvariantsEquiv (K := K) (L := L) p n
local notation "hA" => truncatedWittPrimeRep_orbit (K := K) (L := L) p n
local notation "hB" => truncatedWittGaloisRep_orbit (K := K) (L := L) p n

/-- The native connecting homomorphism, evaluated on actual Witt vectors
over the base field. -/
def artinSchreierWittConnecting (hS : (S).ShortExact) : W n K →ₗ[ℤ] nativeH1 (F n) :=
  (nativeConnecting hS hA hB).comp (e).toLinearMap

private theorem artinSchreierWittConnecting_surjective (hS : (S).ShortExact)
    (hvan : Subsingleton (nativeH1 (V n))) :
    Function.Surjective (artinSchreierWittConnecting p n hS) := by
  have he := (nativeConnecting_exact hS hA hB hB).2.1
  intro x
  obtain ⟨a,ha⟩ := (he x).1 (hvan.elim _ _)
  refine ⟨(e).symm a,?_⟩
  change nativeConnecting hS hA hB (e ((e).symm a)) = x
  rwa [LinearEquiv.apply_symm_apply]

private theorem artinSchreierWittConnecting_ker (hS : (S).ShortExact) :
    LinearMap.ker (artinSchreierWittConnecting p n hS) =
      LinearMap.range (truncatedWittDifference (R := K) p n) := by
  have he := (nativeConnecting_exact hS hA hB hB).1
  ext a
  constructor
  · intro ha
    change nativeConnecting hS hA hB (e a) = 0 at ha
    obtain ⟨b,hb⟩ := (he (e a)).1 ha
    refine ⟨(e).symm b,(e).injective ?_⟩
    rw [← truncatedWittDifference_invariants,LinearEquiv.apply_symm_apply]
    exact hb
  · rintro ⟨b,rfl⟩
    change nativeConnecting hS hA hB (e (truncatedWittDifference p n b)) = 0
    apply (he _).2
    exact ⟨e b,truncatedWittDifference_invariants p n b⟩

private def artinSchreierWittH1Equiv_aux (hS : (S).ShortExact)
    (hvan : Subsingleton (nativeH1 (V n))) :
    (W n K ⧸ LinearMap.range (truncatedWittDifference (R := K) p n)) ≃ₗ[ℤ] nativeH1 (F n) :=
  (Submodule.quotEquivOfEq _ _ (artinSchreierWittConnecting_ker p n hS).symm).trans
    ((artinSchreierWittConnecting p n hS).quotKerEquivOfSurjective
      (artinSchreierWittConnecting_surjective p n hS hvan))


private theorem artinSchreierWittConnecting_cocycle_aux (hS : (S).ShortExact)
    (a : W n K) (b : W n L)
    (hb : truncatedWittDifference p n b = truncatedWittMap n (algebraMap K L) a) :
    ∃ z : groupCohomology.cocycles₁ (F n),
      (∀ g : AG, truncatedWittPrimeInclusion p n (z g) =
        truncatedWittMap n g.toRingHom b - b) ∧
      groupCohomology.H1π (F n) z =
        (discreteH1Comparison (F n) hA (artinSchreierWittConnecting p n hS a)).val := by
  let f := e a
  have hb' : (S).g.hom b = f.val := hb
  have hgb (g : AG) : (S).g.hom ((V n).ρ g b-b) = 0 := by
    rw [map_sub]
    have hcomm := Rep.hom_comm_apply (S).g g b
    change (S).g.hom ((V n).ρ g b) = (V n).ρ g ((S).g.hom b) at hcomm
    rw [hcomm,hb',f.prop,sub_self]
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hS.exact.map (forget₂ (Rep ℤ AG) (ModuleCat ℤ)))
  change Function.Exact (S).f.hom (S).g.hom at he
  choose t ht using fun g => (he ((V n).ρ g b-b)).1 (hgb g)
  have hd : (S).f.hom ∘ t = groupCohomology.d₀₁ (S).X₂ b := funext ht
  let z : groupCohomology.cocycles₁ (F n) :=
    ⟨t,groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ hS hd⟩
  refine ⟨z,ht,?_⟩
  have hδ := groupCohomology.δ₀_apply hS f b hb' t hd
  have hcomp : (discreteH1Comparison (F n) hA (nativeConnecting hS hA hB f)).val =
      groupCohomology.δ hS 0 1 rfl ((groupCohomology.H0Iso (S).X₃).inv f) := by
    unfold nativeConnecting
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    change ((discreteH1Comparison (S).X₁ hA)
      ((discreteH1Comparison (S).X₁ hA).symm _)).val = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  exact hδ.symm.trans hcomp.symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
