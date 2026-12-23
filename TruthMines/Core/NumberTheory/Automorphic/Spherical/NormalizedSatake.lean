/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LaurentEquivalence
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.ExponentScale

/-!
# Normalized local Satake transform

The volume-one spherical Hecke algebra goes to the true permutation-fixed
Laurent algebra. The normalization records the positive residue root
on actual minuscule double cosets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke
open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def satakeNormalizationUnit (v : FinPlace K) (i : Fin n) : ℂˣ :=
  residueCardSqrt v ^ ((n-i.val)*((n+1)-(n-i.val)))

theorem satakeNormalizationUnit_val (v : FinPlace K) (i : Fin n) :
    (satakeNormalizationUnit v i : ℂ) =
      (residueCardSqrt v : ℂ) ^ ((n-i.val)*((n+1)-(n-i.val))) := by
  simp [satakeNormalizationUnit]

def normalizedSatake (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)] :
    LocalHecke (n+1) v ≃ₐ[ℂ] SymmetricLaurent (n+1) :=
  (minusculePresentation v).symm.trans
    ((exponentScale (satakeNormalizationUnit v)).trans (exponentSymmetricLaurentEquiv n))

theorem normalizedSatake_central (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)] (m : ℤ) :
    normalizedSatake v (cartanOperator v (constantCartanWeight (n+1) m)) =
      uniformLaurent (n+1) m := by
  change exponentSymmetricLaurentEquiv n
    (exponentScale (satakeNormalizationUnit v) ((minusculePresentation v).symm
      (cartanOperator v (constantCartanWeight (n+1) m)))) = _
  rw [← minusculePresentation_central,AlgEquiv.symm_apply_apply,exponentScale_central]
  exact exponentToSymmetricLaurent_central n m

theorem normalizedSatake_noncentral (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (i : Fin n) :
    normalizedSatake v (cartanOperator v (jumpCartanWeight i)) =
      (satakeNormalizationUnit v i : ℂ) • elementaryLaurent (n+1) (n-i.val) := by
  change exponentSymmetricLaurentEquiv n
    (exponentScale (satakeNormalizationUnit v) ((minusculePresentation v).symm
      (cartanOperator v (jumpCartanWeight i)))) = _
  rw [← minusculePresentation_noncentral,AlgEquiv.symm_apply_apply,exponentScale_noncentral]
  change exponentToSymmetricLaurent n
    (AddMonoidAlgebra.single ((Pi.single i 1,0) : SatakeExponents n)
      (satakeNormalizationUnit v i : ℂ)) = _
  calc
    _ = (satakeNormalizationUnit v i : ℂ) • exponentToSymmetricLaurent n
          (AddMonoidAlgebra.single ((Pi.single i 1,0) : SatakeExponents n) 1) := by
      rw [← map_smul,AddMonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    _ = _ := by rw [exponentToSymmetricLaurent_noncentral]

/-- The same transform on the existing Mathlib carrier, not a substitute
double-coset type. Its multiplication is the actual finite convolution. -/
def normalizedSatakeMathlib (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)] :
    HeckeRing (⊤ : Submonoid (FinitePlaceGL (n+1) v)) (Hyperspecial (n+1) v) ℂ ≃
      SymmetricLaurent (n+1) :=
  (mathlibHeckeCoordinates (Hyperspecial (n+1) v) (sphericalCosetSupport_finite v)).symm.trans
    (normalizedSatake v).toEquiv

theorem normalizedSatakeMathlib_mul (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (s t : HeckeRing (⊤ : Submonoid (FinitePlaceGL (n+1) v)) (Hyperspecial (n+1) v) ℂ) :
    normalizedSatakeMathlib v
      (mathlibConvolution (Hyperspecial (n+1) v) (sphericalCosetSupport_finite v) s t) =
      normalizedSatakeMathlib v s * normalizedSatakeMathlib v t := by
  simp only [normalizedSatakeMathlib,Equiv.trans_apply,mathlibConvolution,Equiv.symm_apply_apply]
  exact map_mul (normalizedSatake v) _ _

theorem minusculeTail_card {r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun (i : Fin n) => n-r ≤ i.val)).card = r := by
  let e : Fin r ↪ Fin n := ⟨fun j => ⟨n-r+j.val, by have := j.isLt; omega⟩,
    fun i j h => Fin.ext (by
      have he := congrArg Fin.val h
      change n-r+i.val = n-r+j.val at he
      omega)⟩
  have he : Finset.univ.filter (fun (i : Fin n) => n-r ≤ i.val) =
      (Finset.univ : Finset (Fin r)).map e := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hi
      have hlt : i.val-(n-r) < r := by have := i.isLt; omega
      refine ⟨⟨i.val-(n-r),hlt⟩,Fin.ext ?_⟩
      change n-r+(i.val-(n-r)) = i.val
      omega
    · rintro ⟨j,rfl⟩
      change n-r ≤ n-r+j.val
      omega
  rw [he]
  simp

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
