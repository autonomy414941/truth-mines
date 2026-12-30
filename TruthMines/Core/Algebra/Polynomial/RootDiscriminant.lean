/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Separable

/-! # Exact root-difference product for a monic separable discriminant

This is the existing resultant/derivative calculation formerly repeated
in the uniform (abc) and two hyperelliptic formalizations. It uses
the native polynomial discriminant and actual roots in a splitting field.
-/

@[expose] public section

noncomputable section

open scoped Classical Finset BigOperators Polynomial
open Polynomial

namespace TruthMines.Core.Algebra.Polynomial

lemma multiset_map_prod_eq_finset_prod {α β : Type*} [DecidableEq α] [CommMonoid β]
    {s : Multiset α} (hs : s.Nodup) (f : α → β) :
    (s.map f).prod = ∏ a ∈ s.toFinset, f a := by
  change (s.map f).prod = (s.toFinset.val.map f).prod
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hs]

private lemma multiset_erase_toFinset_of_nodup {α : Type*} [DecidableEq α]
    {s : Multiset α} (hs : s.Nodup) (a : α) :
    (s.erase a).toFinset = s.toFinset.erase a := by
  ext x
  simp only [Multiset.mem_toFinset, Finset.mem_erase]
  by_cases hxa : x = a
  · subst hxa
    have hcnt : Multiset.count x (s.erase x) = 0 := by
      have hle : Multiset.count x s ≤ 1 := Multiset.nodup_iff_count_le_one.mp hs x
      rw [Multiset.count_erase_self]
      omega
    simp [Multiset.count_eq_zero.mp hcnt]
  · simp [hxa, Multiset.mem_erase_of_ne hxa]

lemma prod_root_diffs_eq_sign_mul_discr
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {P : K[X]} (hmon : P.Monic) (hsep : P.Separable) (hdeg1 : 1 ≤ P.natDegree)
    (hsp : (P.map (algebraMap K L)).Splits) :
    let φ := algebraMap K L
    let P_L := P.map φ
    let R := P_L.roots.toFinset
    let m := P.natDegree
    (∏ α ∈ R, ∏ β ∈ R.erase α, (α - β)) =
      (-1 : L) ^ (m * (m - 1) / 2) * φ P.discr := by
  intro φ P_L R m
  have hdeg_pos : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg1
  have hres_K := Polynomial.resultant_deriv hdeg_pos
  change Polynomial.resultant P P.derivative m (m - 1) =
    (-1 : K) ^ (m * (m - 1) / 2) * P.leadingCoeff * P.discr at hres_K
  rw [hmon.leadingCoeff, mul_one] at hres_K
  have hmap_res :
      Polynomial.resultant P_L P_L.derivative m (m - 1) =
        (-1 : L) ^ (m * (m - 1) / 2) * φ P.discr := by
    have hderiv_map : P_L.derivative = P.derivative.map φ := Polynomial.derivative_map P φ
    dsimp only [P_L] at hderiv_map ⊢
    rw [hderiv_map, Polynomial.resultant_map_map, hres_K, map_mul, map_pow, map_neg, map_one]
  have hm_L : P_L.natDegree = m := P.natDegree_map_eq_of_injective φ.injective
  have hmon_L : P_L.Monic := hmon.map φ
  have hnodup : P_L.roots.Nodup := Polynomial.nodup_roots hsep.map
  have hderiv_deg : P_L.derivative.natDegree ≤ m - 1 := by
    have h := Polynomial.natDegree_derivative_le P_L
    omega
  have hres_L := Polynomial.resultant_eq_prod_eval P_L P_L.derivative (m - 1) hderiv_deg hsp
  rw [hm_L, hmon_L.leadingCoeff, one_pow, one_mul,
    multiset_map_prod_eq_finset_prod hnodup] at hres_L
  have hinner :
      (∏ α ∈ R, P_L.derivative.eval α) = ∏ α ∈ R, ∏ β ∈ R.erase α, (α - β) := by
    refine Finset.prod_congr rfl fun α hα => ?_
    have hα_mem : α ∈ P_L.roots := Multiset.mem_toFinset.mp hα
    rw [hsp.eval_root_derivative hmon_L hα_mem,
      multiset_map_prod_eq_finset_prod (hnodup.erase α),
      multiset_erase_toFinset_of_nodup hnodup α]
  rw [← hinner, ← hres_L, hmap_res]

end TruthMines.Core.Algebra.Polynomial
