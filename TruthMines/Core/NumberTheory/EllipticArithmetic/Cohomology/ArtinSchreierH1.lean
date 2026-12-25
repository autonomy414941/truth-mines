/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierSequence
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.ContinuousExact

/-!
# The Artin–Schreier description of H1

The actual connecting homomorphism identifies continuous degree-one Galois
cohomology with prime-field constant coefficients with the quotient of
the base field by Frobenius minus identity.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]
variable {K L : Type} [Field K] [CharP K p] [Field L] [Algebra K L]
    [IsGalois K L] [CharP L p] [IsSepClosed L]

local notation "AG" => (L ≃ₐ[K] L)
local notation "B" => Rep.ofAlgebraAut K L
local notation "F" => Rep.trivial ℤ AG (ZMod p)

local instance artinSchreierFieldAlgebra (E : Type) [Field E] [CharP E p] :
    Algebra (ZMod p) E := ZMod.algebra E p

/-- The canonical equivariant inclusion of constant prime-field coefficients
in the actual additive Galois module. -/
def artinSchreierGaloisInclusion : F ⟶ B :=
  Rep.ofHom {
    toLinearMap := (artinSchreierInclusion p L).toAddMonoidHom.toIntLinearMap
    isIntertwining' := fun g => by
      ext a
      change algebraMap (ZMod p) L a = g (algebraMap (ZMod p) L a)
      exact congrArg (fun f : ZMod p →+* L => f a)
        (Subsingleton.elim _ (g.toRingHom.comp (algebraMap (ZMod p) L))) }

/-- The additive Frobenius-minus-identity map commutes with Galois action. -/
def artinSchreierGaloisDifference : B ⟶ B :=
  Rep.ofHom {
    toLinearMap := (artinSchreierDifference p L).toAddMonoidHom.toIntLinearMap
    isIntertwining' := fun g => by
      ext a
      change (g a)^p-g a = g (a^p-a)
      rw [map_sub,map_pow] }

/-- The native Artin–Schreier short complex. -/
def artinSchreierGaloisSequence : ShortComplex (Rep ℤ AG) :=
  ShortComplex.mk (artinSchreierGaloisInclusion (K := K) (L := L) p)
    (artinSchreierGaloisDifference (K := K) (L := L) p) (by
      apply Rep.hom_ext
      apply DFunLike.ext
      intro a
      change artinSchreierDifference p L (artinSchreierInclusion p L a) = 0
      exact (artinSchreier_exact p L _).2 ⟨a,rfl⟩)

theorem artinSchreierGaloisSequence_shortExact :
    (artinSchreierGaloisSequence (K := K) (L := L) p).ShortExact := by
  let S := artinSchreierGaloisSequence (K := K) (L := L) p
  refine ShortComplex.ShortExact.mk' ((forget₂ (Rep ℤ AG) (ModuleCat ℤ)).reflects_exact_of_faithful S ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    exact artinSchreier_exact p L
  · exact (Rep.mono_iff_injective _).2 (artinSchreierInclusion_injective p L)
  · exact (Rep.epi_iff_surjective _).2 (artinSchreierDifference_surjective p L)

theorem artinSchreierPrimeConstant_orbit (a : F) :
    IsLocallyConstant (fun g : AG => (F).ρ g a) := IsLocallyConstant.const a

/-- The additive base field is precisely the native fixed coefficient module. -/
def baseAdditiveEquivInvariants : K ≃ₗ[ℤ] (B).ρ.invariants := by
  let f : K →+ (B).ρ.invariants :=
    { toFun := fun x => ⟨algebraMap K L x,fun g => g.commutes x⟩
      map_zero' := by apply Subtype.ext; exact map_zero _
      map_add' := fun x y => by apply Subtype.ext; exact map_add _ _ _ }
  apply (AddEquiv.ofBijective f ?_).toIntLinearEquiv
  constructor
  · intro a b h
    exact (algebraMap K L).injective (congrArg Subtype.val h)
  · intro x
    have hx : ∀ g : AG, g (x.val : L) = x.val := fun g => x.prop g
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (K := L) (x.val : L)).2 hx
    exact ⟨a,Subtype.ext ha⟩

/-- The actual Frobenius-minus-identity map on the base field, over the integers. -/
abbrev baseArtinSchreier : K →ₗ[ℤ] K :=
  (artinSchreierDifference p K).toAddMonoidHom.toIntLinearMap

private theorem artinSchreier_invariantDifference (a : K) :
    (Rep.invariantsFunctor ℤ AG).map (artinSchreierGaloisDifference (K := K) (L := L) p)
      (baseAdditiveEquivInvariants (K := K) (L := L) a) =
        baseAdditiveEquivInvariants (K := K) (L := L) (baseArtinSchreier p a) := by
  apply Subtype.ext
  change (algebraMap K L a)^p-algebraMap K L a = algebraMap K L (a^p-a)
  rw [map_sub,map_pow]

/-- The canonical Artin–Schreier connecting homomorphism from the base field. -/
def artinSchreierConnecting : K →ₗ[ℤ] nativeH1 F :=
  (nativeConnecting (artinSchreierGaloisSequence_shortExact (K := K) (L := L) p)
    (artinSchreierPrimeConstant_orbit (K := K) (L := L) p) (additiveGaloisOrbit_locallyConstant K L)).comp
    (baseAdditiveEquivInvariants (K := K) (L := L)).toLinearMap

theorem artinSchreierConnecting_surjective :
    Function.Surjective (artinSchreierConnecting (K := K) (L := L) p) := by
  let S := artinSchreierGaloisSequence (K := K) (L := L) p
  let hS := artinSchreierGaloisSequence_shortExact (K := K) (L := L) p
  let e := baseAdditiveEquivInvariants (K := K) (L := L)
  let hA := artinSchreierPrimeConstant_orbit (K := K) (L := L) p
  let hB := additiveGaloisOrbit_locallyConstant K L
  have he := (nativeConnecting_exact hS hA hB hB).2.1
  have hz := additiveGaloisCohomology_succ_subsingleton K L 0
  intro x
  obtain ⟨a,ha⟩ := (he x).1 (hz.elim _ _)
  refine ⟨e.symm a,?_⟩
  change nativeConnecting hS hA hB (e (e.symm a)) = x
  rwa [LinearEquiv.apply_symm_apply]

theorem artinSchreierConnecting_ker :
    LinearMap.ker (artinSchreierConnecting (K := K) (L := L) p) =
      LinearMap.range (baseArtinSchreier (K := K) p) := by
  let S := artinSchreierGaloisSequence (K := K) (L := L) p
  let hS := artinSchreierGaloisSequence_shortExact (K := K) (L := L) p
  let e := baseAdditiveEquivInvariants (K := K) (L := L)
  let hA := artinSchreierPrimeConstant_orbit (K := K) (L := L) p
  let hB := additiveGaloisOrbit_locallyConstant K L
  have he := (nativeConnecting_exact hS hA hB hB).1
  ext a
  constructor
  · intro ha
    change nativeConnecting hS hA hB (e a) = 0 at ha
    obtain ⟨b,hb⟩ := (he (e a)).1 ha
    refine ⟨e.symm b,e.injective ?_⟩
    rw [← artinSchreier_invariantDifference,LinearEquiv.apply_symm_apply]
    exact hb
  · rintro ⟨b,rfl⟩
    change nativeConnecting hS hA hB (e (baseArtinSchreier (K := K) p b)) = 0
    apply (he _).2
    exact ⟨e b,artinSchreier_invariantDifference p b⟩

/-- Artin–Schreier theory: the base-field quotient by Frobenius minus
identity is the actual continuous H1 of the constant prime-field module. -/
def artinSchreierH1Equiv :
    (K ⧸ LinearMap.range (baseArtinSchreier (K := K) p)) ≃ₗ[ℤ] nativeH1 F :=
  (Submodule.quotEquivOfEq _ _ (artinSchreierConnecting_ker (K := K) (L := L) p).symm).trans
    ((artinSchreierConnecting (K := K) (L := L) p).quotKerEquivOfSurjective
      (artinSchreierConnecting_surjective (K := K) (L := L) p))

theorem artinSchreierH1Equiv_mk (a : K) :
    artinSchreierH1Equiv (K := K) (L := L) p (Submodule.Quotient.mk a) =
      artinSchreierConnecting (K := K) (L := L) p a := by
  change _ = _
  rw [artinSchreierH1Equiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]


/-- The canonical Artin–Schreier class of a base-field element is
represented by the prime-field-valued cocycle g ↦ g(b) − b for any
root b of the Artin–Schreier polynomial of that element. -/
theorem artinSchreierH1Equiv_cocycle (a : K) (b : L)
    (hb : b^p-b = algebraMap K L a) :
    ∃ z : groupCohomology.cocycles₁ F,
      (∀ g : AG, artinSchreierInclusion p L (z g) = g b-b) ∧
      groupCohomology.H1π F z =
        (discreteH1Comparison F (artinSchreierPrimeConstant_orbit (K := K) (L := L) p)
          (artinSchreierH1Equiv (K := K) (L := L) p (Submodule.Quotient.mk a))).val := by
  let S := artinSchreierGaloisSequence (K := K) (L := L) p
  let hS := artinSchreierGaloisSequence_shortExact (K := K) (L := L) p
  let hA := artinSchreierPrimeConstant_orbit (K := K) (L := L) p
  let hB := additiveGaloisOrbit_locallyConstant K L
  let f := baseAdditiveEquivInvariants (K := K) (L := L) a
  have hb' : S.g.hom b = f.val := hb
  have hgb (g : AG) :
      artinSchreierDifference p L (g b-b) = 0 := by
    rw [map_sub]
    change (g b)^p-g b-(b^p-b) = 0
    calc
      _ = g (b^p-b)-(b^p-b) := by rw [map_sub,map_pow]
      _ = 0 := by rw [hb,g.commutes,sub_self]
  choose t ht using fun g => (artinSchreier_exact p L (g b-b)).1 (hgb g)
  have hd : S.f.hom ∘ t = groupCohomology.d₀₁ S.X₂ b := funext ht
  let z : groupCohomology.cocycles₁ F :=
    ⟨t,groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ hS hd⟩
  refine ⟨z,ht,?_⟩
  rw [artinSchreierH1Equiv_mk]
  have hδ := groupCohomology.δ₀_apply hS f b hb' t hd
  have hcomp : (discreteH1Comparison F hA (nativeConnecting hS hA hB f)).val =
      groupCohomology.δ hS 0 1 rfl ((groupCohomology.H0Iso S.X₃).inv f) := by
    unfold nativeConnecting
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    change ((discreteH1Comparison S.X₁ hA) ((discreteH1Comparison S.X₁ hA).symm _)).val = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  exact hδ.symm.trans hcomp.symm

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
