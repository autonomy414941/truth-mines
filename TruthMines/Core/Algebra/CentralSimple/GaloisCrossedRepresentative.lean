/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.GaloisFactorSet

/-!
# Full-degree Galois embeddings are crossed products

The actual factor set and homogeneous basis of a full-degree Galois
field embedding reproduce the complete multiplication table of the
ambient algebra. This identifies it by a genuine algebra equivalence
with the native crossed product.
-/

@[expose] public noncomputable section

open scoped BigOperators
open Module CategoryTheory groupCohomology
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.CentralSimple

universe u
variable {K L A : Type u} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [IsSimpleRing A] [Algebra.IsCentral K A]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _

variable (j : L →ₐ[K] A)

omit [IsSimpleRing A] [Algebra.IsCentral K A] in
/-- A homogeneous implementing family with the actual factor set
and full-degree field embedding gives a crossed-product presentation.
This version uses the specified units and factor set, so it is
compatible with an explicit change of splitting field. -/
theorem exists_crossedProduct_equiv_of_factorSet [Nontrivial A] (w : Gal(L/K) → Aˣ)
    (z : FactorSet K L) (ht : ∀ g a, (w g : A)*j a = j (g a)*(w g : A))
    (hp : ∀ g h, (w g : A)*(w h : A) = j (factor z g h)*(w (g*h) : A))
    (hd : Module.finrank K A = Module.finrank K L ^ 2) :
    ∃ e : algebra z ≃ₐ[K] A, ∀ a : L, e (fieldEmbedding z a) = j a := by
  let F := (coordinates z).symm.trans (galoisHomogeneousEquiv j w ht hd)
  have hF (g : Gal(L/K)) (a : L) : F (mono z g a) = j a * (w g : A) := by
    change galoisHomogeneousEquiv j w ht hd ((coordinates z).symm (coordinates z (Pi.single g a))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact galoisHomogeneousMap_single j w g a
  have hmul (x y : algebra z) : F (x*y) = F x*F y := by
    have hm (g h : Gal(L/K)) (a b : L) :
        F (mono z g a * mono z h b) = F (mono z g a)*F (mono z h b) := by
      rw [mono_mul,hF,hF,hF,map_mul,map_mul]
      calc
        j a*j (g b)*j (factor z g h)*(w (g*h) : A) =
            j a*j (g b)*((w g : A)*(w h : A)) := by rw [mul_assoc (j a*j (g b)),← hp]
        _ = (j a*(w g : A))*(j b*(w h : A)) := by
          calc
            j a * j (g b) * ((w g : A) * (w h : A)) =
                j a * (j (g b) * (w g : A)) * (w h : A) := by simp [mul_assoc]
            _ = (j a * (w g : A)) * (j b * (w h : A)) := by rw [← ht]; simp [mul_assoc]
    obtain ⟨a,rfl⟩ := (coordinates z).surjective x
    obtain ⟨b,rfl⟩ := (coordinates z).surjective y
    rw [← sum_mono z a,← sum_mono z b]
    simp only [Finset.sum_mul,Finset.mul_sum,map_sum,hm]
  have hone_unit : (w 1 : A) = j (factor z 1 1) := by
    have h := hp 1 1
    rw [one_mul] at h
    have h' := congrArg (fun a : A => a * ((w 1)⁻¹ : Aˣ).val) h
    simpa [mul_assoc] using h'
  have hfield (a : L) : F (fieldEmbedding z a) = j a := by
    rw [fieldEmbedding_eq_mono,hF,hone_unit,← map_mul,div_mul_cancel₀ _ (factor_ne_zero z 1 1)]
  let e := AlgEquiv.ofLinearEquiv F (by simpa only [map_one] using hfield 1) hmul
  exact ⟨e,hfield⟩

/-- A full-degree embedded Galois field gives a genuine crossed-product
presentation, using its actual cohomology factor set and preserving
the embedded field. -/
theorem exists_crossedProduct_equiv (hd : Module.finrank K A = Module.finrank K L ^ 2) :
    ∃ (z : FactorSet K L) (e : algebra z ≃ₐ[K] A), ∀ a : L, e (fieldEmbedding z a) = j a := by
  obtain ⟨w,z,ht,hp⟩ := exists_galois_factorSet j hd
  obtain ⟨e,he⟩ := exists_crossedProduct_equiv_of_factorSet j w z ht hp hd
  exact ⟨z,e,he⟩

end TruthMines.Core.Algebra.CentralSimple
