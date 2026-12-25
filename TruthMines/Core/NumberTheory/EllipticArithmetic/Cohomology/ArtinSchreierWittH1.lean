/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittInvariants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittAcyclic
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

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Marginal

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
    have hf : Function.Injective (WittPacking.map (q := p) (e := n) f) := truncatedWittMap_injective (p := p) n f f.injective
    exact hf.comp (TruncatedWittVector.zmodEquivTrunc p n).injective
  · exact (Rep.epi_iff_surjective _).2 (truncatedWittDifference_surjective_of_base p hAS n)

/-- The Artin–Schreier–Witt short exact sequence for every length over
a separably closed field of characteristic p. -/
theorem artinSchreierWittSequence_shortExact [IsSepClosed L] (n : ℕ) :
    (artinSchreierWittSequence (K := K) (L := L) p n).ShortExact := by
  apply artinSchreierWittSequence_exact_of_base
  · exact artinSchreierDifference_surjective p L
  · intro x
    have hx : x^p-x = 0 ↔ x ∈ Set.range (ZMod.castHom (m := p) (n := p) (by rfl) L) :=
      artinSchreier_exact p L x
    simpa only [sub_eq_zero] using hx

variable [CharP K p]
variable (n : ℕ)

local notation "S" => artinSchreierWittSequence (K := K) (L := L) p n
local notation "baseE" => truncatedWittBaseInvariantsEquiv (K := K) (L := L) p n
local notation "hA" => truncatedWittPrimeRep_orbit (K := K) (L := L) p n
local notation "hB" => truncatedWittGaloisRep_orbit (K := K) (L := L) p n

/-- The native connecting homomorphism, evaluated on actual Witt vectors
over the base field. -/
def artinSchreierWittConnecting (hS : (S).ShortExact) : W n K →ₗ[ℤ] nativeH1 (F n) :=
  (nativeConnecting hS hA hB).comp (baseE).toLinearMap

theorem artinSchreierWittConnecting_surjective (hS : (S).ShortExact)
    (hvan : Subsingleton (nativeH1 (V n))) :
    Function.Surjective (artinSchreierWittConnecting p n hS) := by
  have he := (nativeConnecting_exact hS hA hB hB).2.1
  intro x
  obtain ⟨a,ha⟩ := (he x).1 (hvan.elim _ _)
  refine ⟨(baseE).symm a,?_⟩
  change nativeConnecting hS hA hB (baseE ((baseE).symm a)) = x
  rwa [LinearEquiv.apply_symm_apply]

theorem artinSchreierWittConnecting_ker (hS : (S).ShortExact) :
    LinearMap.ker (artinSchreierWittConnecting p n hS) =
      LinearMap.range (truncatedWittDifference (R := K) p n) := by
  have he := (nativeConnecting_exact hS hA hB hB).1
  ext a
  constructor
  · intro ha
    change nativeConnecting hS hA hB (baseE a) = 0 at ha
    obtain ⟨b,hb⟩ := (he (baseE a)).1 ha
    refine ⟨(baseE).symm b,(baseE).injective ?_⟩
    rw [← truncatedWittDifference_invariants,LinearEquiv.apply_symm_apply]
    exact hb
  · rintro ⟨b,rfl⟩
    change nativeConnecting hS hA hB (baseE (truncatedWittDifference p n b)) = 0
    apply (he _).2
    exact ⟨baseE b,truncatedWittDifference_invariants p n b⟩

/-- Artin–Schreier–Witt theory: over a characteristic-p field, the
actual continuous H1 with constant Z/(p^n) coefficients is the
length-n Witt-vector quotient by Frobenius minus identity. -/
def artinSchreierWittH1Equiv [IsSepClosed L] :
    (W n K ⧸ LinearMap.range (truncatedWittDifference (R := K) p n)) ≃ₗ[ℤ] nativeH1 (F n) :=
  let hS := artinSchreierWittSequence_shortExact (K := K) (L := L) p n
  (Submodule.quotEquivOfEq _ _ (artinSchreierWittConnecting_ker p n hS).symm).trans
    ((artinSchreierWittConnecting p n hS).quotKerEquivOfSurjective
      (artinSchreierWittConnecting_surjective p n hS
        (truncatedWittGaloisCohomology_succ_subsingleton (K := K) (L := L) p n 0)))

theorem artinSchreierWittH1Equiv_mk [IsSepClosed L] (a : W n K) :
    artinSchreierWittH1Equiv (K := K) (L := L) p n (Submodule.Quotient.mk a) =
      artinSchreierWittConnecting p n (artinSchreierWittSequence_shortExact (K := K) (L := L) p n) a := by
  rw [artinSchreierWittH1Equiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]


private theorem artinSchreierWittConnecting_cocycle_aux (hS : (S).ShortExact)
    (a : W n K) (b : W n L)
    (hb : truncatedWittDifference p n b = WittPacking.map (q := p) (e := n) (algebraMap K L) a) :
    ∃ z : groupCohomology.cocycles₁ (F n),
      (∀ g : AG, truncatedWittPrimeInclusion p n (z g) =
        WittPacking.map (q := p) (e := n) g.toRingHom b - b) ∧
      groupCohomology.H1π (F n) z =
        (discreteH1Comparison (F n) hA (artinSchreierWittConnecting p n hS a)).val := by
  let f := baseE a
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


/-- The canonical quotient class has the actual Witt root-cocycle
representative g ↦ g(b)−b whenever F(b)−b is the base Witt vector. -/
theorem artinSchreierWittH1Equiv_cocycle [IsSepClosed L] (a : W n K) (b : W n L)
    (hb : truncatedWittDifference p n b = WittPacking.map (q := p) (e := n) (algebraMap K L) a) :
    ∃ z : groupCohomology.cocycles₁ (F n),
      (∀ g : AG, truncatedWittPrimeInclusion p n (z g) =
        WittPacking.map (q := p) (e := n) g.toRingHom b - b) ∧
      groupCohomology.H1π (F n) z =
        (discreteH1Comparison (F n) hA
          (artinSchreierWittH1Equiv (K := K) (L := L) p n (Submodule.Quotient.mk a))).val := by
  rw [artinSchreierWittH1Equiv_mk]
  exact artinSchreierWittConnecting_cocycle_aux p n
    (artinSchreierWittSequence_shortExact (K := K) (L := L) p n) a b hb

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
