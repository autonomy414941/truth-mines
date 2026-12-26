module

public import TruthMines.Results.SparseLehmer.GaloisReduction
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Conjugate sets of algebraic units

We retain a single finite set of algebraic integers, with a transitive
Galois action, for both finite and infinite place estimates.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Polynomial Finset
open scoped Classical

/-- The properties of the conjugates used below. -/
structure Orbit (s : Finset O) : Prop where
  inhabited : s.Nonempty
  unit : ∀ x ∈ s, IsUnit x
  stable : ∀ (σ : G), ∀ x ∈ s, act σ x ∈ s
  transitive : ∀ x ∈ s, ∀ y ∈ s, ∃ σ : G, act σ x = y

def poly (s : Finset O) : O[X] := ∏ x ∈ s, (X - C x)

lemma poly_degree (s : Finset O) : (poly s).natDegree = #s := by
  rw [poly, natDegree_prod_of_monic _ _ (fun x _ ↦ monic_X_sub_C x)]
  simp

lemma poly_aeval {P : ℤ[X]} {s : Finset O} (h : P.map (algebraMap ℤ O) = poly s)
    (x : O) : aeval x P = ∏ y ∈ s, (x - y) := by
  rw [aeval_def, ← eval_map, h]
  simp [poly, eval_prod]

private lemma root_set_prod (P : ℤ[X]) (hm : P.Monic) (hi : Irreducible P) :
    P.map (algebraMap ℤ O) = poly (P.aroots O).toFinset := by
  have hir : Irreducible (P.map (algebraMap ℤ ℚ)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hsep : (P.map (algebraMap ℤ K)).Separable := by
    rw [IsScalarTower.algebraMap_eq ℤ ℚ K, ← Polynomial.map_map]
    exact hir.separable.map
  have hval : Function.Injective (algebraMap O K) := Subtype.val_injective
  have hs : ((P.aroots O).toFinset.image (algebraMap O K)) = (P.aroots K).toFinset := by
    ext x
    simp only [mem_image, Multiset.mem_toFinset, mem_aroots, and_iff_right hm.ne_zero]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change aeval ((IsScalarTower.toAlgHom ℤ O K) y) P = 0
      rw [aeval_algHom_apply, hy, map_zero]
    · intro hx
      let y : O := ⟨x, show IsIntegral ℤ x from ⟨P, hm, hx⟩⟩
      refine ⟨y, hval ?_, rfl⟩
      change (IsScalarTower.toAlgHom ℤ O K) (aeval y P) = _
      rw [← aeval_algHom_apply, map_zero]
      exact hx
  apply Polynomial.map_injective _ hval
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ O K, poly, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [← prod_image (f := fun x ↦ X - C x) hval.injOn, hs, aroots_def]
  have he := (IsAlgClosed.splits (P.map (algebraMap ℤ K))).eq_prod_roots_of_monic
    (hm.map _)
  convert he using 1
  change (Multiset.map _ (Multiset.toFinset _).val).prod = _
  rw [Multiset.toFinset_val, (nodup_roots hsep).dedup]

theorem exists_orbit {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hu : IsUnit (P.coeff 0)) :
    ∃ s : Finset O, Orbit s ∧ P.map (algebraMap ℤ O) = poly s := by
  let s := (P.aroots O).toFinset
  have h : P.map (algebraMap ℤ O) = poly s := root_set_prod P hm hi
  have hs (x : O) : x ∈ s ↔ aeval x P = 0 := by
    simp only [s, Multiset.mem_toFinset, mem_aroots, and_iff_right hm.ne_zero]
  have hs' (x : O) (hx : x ∈ s) :
      aeval (x : K) (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval ((IsScalarTower.toAlgHom ℤ O K) x) P = 0
    rw [aeval_algHom_apply, (hs x).mp hx, map_zero]
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, h⟩
  · have hpos : 0 < P.natDegree :=
      hm.natDegree_pos.mpr fun he ↦ hi.not_isUnit (he ▸ isUnit_one)
    rw [← hm.natDegree_map (algebraMap ℤ O), h, poly_degree] at hpos
    exact card_pos.mp hpos
  · intro x hx
    have hu' := hu.map (algebraMap ℤ O)
    rw [← coeff_map, coeff_zero_eq_eval_zero, h, poly, eval_prod] at hu'
    have hux := isUnit_of_dvd_unit (dvd_prod_of_mem _ hx) hu'
    simpa using hux
  · intro σ x hx
    rw [hs, aeval_algHom_apply, (hs _).mp hx, map_zero]
  · intro x hx y hy
    have hir : Irreducible (P.map (algebraMap ℤ ℚ)) :=
      hm.irreducible_iff_irreducible_map_fraction_map.mp hi
    have hmin := minpoly.eq_of_irreducible_of_monic hir (hs' y hy) (hm.map _)
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y : K))
      (show aeval (x : K) _ = 0 by rw [← hmin]; exact hs' x hx)
    exact ⟨σ, Subtype.ext ((act_val σ x).trans hσ)⟩

namespace Orbit
variable {s : Finset O} (hs : Orbit s)
include hs

lemma ne_zero {x : O} (hx : x ∈ s) : x ≠ 0 := (hs.unit x hx).ne_zero

lemma moved (σ : G) : s.image (act σ) = s := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr (hs.stable σ)) ?_
  rw [card_image_of_injective _ (act σ).injective]

lemma prod_act (σ : G) {M : Type*} [CommMonoid M] (f : O → M) :
    ∏ x ∈ s, f (act σ x) = ∏ x ∈ s, f x := by
  rw [← prod_image (act σ).injective.injOn, hs.moved]

end Orbit
end TruthMines.Results.SparseLehmer
