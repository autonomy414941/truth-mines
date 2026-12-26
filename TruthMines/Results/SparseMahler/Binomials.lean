module

public import TruthMines.Results.SparseMahler.TorsionExpansion
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Realizing the signed expansion by binomial products

Separate positive and negative integer weights and clear denominators.
The resulting identity of monic polynomials is checked by matching roots
with multiplicity.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)
open scoped Classical

/-- Roots left after removing roots of unity. We will apply this to polynomials
with nonzero constant coefficient. -/
def freeRoots (Q : ℂ[X]) := Q.roots.filter fun z ↦ ¬ IsOfFinOrder z

def remainderPoly (Q : ℂ[X]) := ((freeRoots Q).map fun z ↦ X - C z).prod

def binomials (s : Finset ℕ) (c : ℕ → ℤ) : ℂ[X] :=
  ∏ n ∈ s, (X ^ n - C (1 : ℂ)) ^ (c n).toNat

variable {s : Finset ℕ} {c : ℕ → ℤ} {n : ℕ} {P : ℤ[X]} {Q R : ℂ[X]}

lemma remainder_monic (Q : ℂ[X]) : (remainderPoly Q).Monic :=
  monic_multisetProd_X_sub_C _

lemma remainder_roots (Q : ℂ[X]) : (remainderPoly Q).roots = freeRoots Q :=
  roots_multiset_prod_X_sub_C _

lemma remainder_degree (Q : ℂ[X]) :
    (remainderPoly Q).natDegree = (freeRoots Q).card :=
  ((IsAlgClosed.splits _).natDegree_eq_card_roots).trans (congrArg _ (remainder_roots Q))

lemma remainder_free (Q : ℂ[X]) : freeRoots (remainderPoly Q) = freeRoots Q := by
  unfold freeRoots
  rw [remainder_roots]
  simp [freeRoots,Multiset.filter_filter]

lemma binomials_monic (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℤ) : (binomials s c).Monic :=
  monic_prod_of_monic _ _ fun n hn ↦ (monic_X_pow_sub_C _ (hs n hn).ne').pow _

lemma binomials_degree (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℤ) :
    (binomials s c).natDegree = ∑ n ∈ s, (c n).toNat * n := by
  rw [binomials, natDegree_prod_of_monic _ _
    (fun n hn ↦ (monic_X_pow_sub_C _ (hs n hn).ne').pow _)]
  simp only [natDegree_pow,natDegree_X_pow_sub_C]

lemma binomials_roots (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℤ) :
    (binomials s c).roots = ∑ n ∈ s, (c n).toNat • nthRoots n (1 : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [binomials]
  | @insert n s hn ih =>
    have hs' := fun i hi ↦ hs i (mem_insert_of_mem hi : i ∈ insert n s)
    have hne := (binomials_monic hs c).ne_zero
    have he : binomials (insert n s) c =
        (X ^ n - C (1 : ℂ)) ^ (c n).toNat * binomials s c := prod_insert hn
    rw [he] at hne ⊢
    rw [roots_mul hne, roots_pow, ih hs', sum_insert hn]
    rfl

lemma binomials_torsion (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℤ) {z : ℂ}
    (hz : z ∈ (binomials s c).roots) : IsOfFinOrder z := by
  rw [binomials_roots hs] at hz
  obtain ⟨n,hn,hm⟩ := Multiset.mem_sum.mp hz
  have hm' := (Multiset.mem_nsmul.mp hm).2
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hs n hn,(mem_nthRoots (hs n hn)).mp hm'⟩

lemma free_mul (hne : Q*R ≠ 0) : freeRoots (Q*R) = freeRoots Q + freeRoots R := by
  rw [freeRoots,roots_mul hne,Multiset.filter_add]
  rfl

lemma free_binomials (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℤ) :
    freeRoots (binomials s c) = 0 := by
  exact Multiset.eq_zero_of_forall_notMem fun z hz ↦
    (Multiset.mem_filter.mp hz).2 (binomials_torsion hs c (Multiset.mem_filter.mp hz).1)

lemma monic_torsion_mahler (hm : Q.Monic) (ht : ∀ z ∈ Q.roots, IsOfFinOrder z) :
    Q.mahlerMeasure = 1 := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hm.leadingCoeff, norm_one, one_mul]
  exact Multiset.prod_eq_one fun z hz ↦ by
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    simp [(ht y hy).norm_eq_one]

lemma binomials_mahler (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℤ) :
    (binomials s c).mahlerMeasure = 1 :=
  monic_torsion_mahler (binomials_monic hs c) fun _ hz ↦ binomials_torsion hs c hz


private def copies (z : ℂ) : Multiset ℂ →+ ℤ where
  toFun t := (t.count z : ℤ)
  map_zero' := by simp
  map_add' := by simp

private lemma copies_nthRoots (hn : 0 < n) (z : ℂ) :
    copies z (nthRoots n 1) = polygon n z := by
  change ((nthRoots n 1).count z : ℤ) = _
  unfold polygon
  split_ifs with h
  · have hnod := (Complex.isPrimitiveRoot_exp n hn.ne').nthRoots_nodup (one_ne_zero : (1:ℂ) ≠ 0)
    rw [Multiset.count_eq_one_of_mem hnod ((mem_nthRoots hn).mpr h), Nat.cast_one]
  · rw [Multiset.count_eq_zero.mpr (mt (mem_nthRoots hn).mp h), Nat.cast_zero]

private lemma copies_diff (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℤ) (z : ℂ) :
    copies z (binomials s c).roots - copies z (binomials s (-c)).roots =
    ∑ n ∈ s, c n * polygon n z := by
  rw [binomials_roots hs, binomials_roots hs, map_sum, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [map_nsmul, map_nsmul, copies_nthRoots (hs n hn), Pi.neg_apply, nsmul_eq_mul,
    nsmul_eq_mul, ← sub_mul, Int.toNat_sub_toNat_neg]

private lemma copies_torsion (P : ℤ[X]) (z : ℂ) :
    copies z (overC P).roots - copies z (freeRoots (overC P)) = torsionCount P z := by
  simp only [copies, AddMonoidHom.coe_mk, ZeroHom.coe_mk, freeRoots,
    Multiset.count_filter, count_roots, torsionCount]
  by_cases h : IsOfFinOrder z <;> simp [h]

theorem signed_roots (hs : ∀ n ∈ s, 0 < n)
    (he : ∀ z, torsionCount P z = ∑ n ∈ s, c n * polygon n z) :
    (overC P).roots + (binomials s (-c)).roots =
      freeRoots (overC P) + (binomials s c).roots := by
  apply Multiset.ext.mpr
  intro z
  have hh : copies z ((overC P).roots + (binomials s (-c)).roots) =
      copies z (freeRoots (overC P) + (binomials s c).roots) := by
    rw [map_add, map_add]
    linarith only [copies_diff hs c z, copies_torsion P z, he z]
  exact_mod_cast (show (((overC P).roots + (binomials s (-c)).roots).count z : ℤ) =
      ((freeRoots (overC P) + (binomials s c).roots).count z : ℤ) from hh)

theorem signed_identity (hm : P.Monic) (hs : ∀ n ∈ s, 0 < n)
    (he : ∀ z, torsionCount P z = ∑ n ∈ s, c n * polygon n z) :
    overC P * binomials s (-c) = remainderPoly (overC P) * binomials s c := by
  have hL := (hm.map (Int.castRingHom ℂ)).mul (binomials_monic hs (-c))
  have hR := (remainder_monic (overC P)).mul (binomials_monic hs c)
  have heq : (overC P * binomials s (-c)).roots =
      (remainderPoly (overC P) * binomials s c).roots := by
    rw [roots_mul hL.ne_zero, roots_mul hR.ne_zero, remainder_roots, signed_roots hs he]
  exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic hL).trans
    ((congrArg (fun t : Multiset ℂ ↦ (t.map fun z ↦ X - C z).prod) heq).trans
      ((IsAlgClosed.splits _).eq_prod_roots_of_monic hR).symm)

end TruthMines.Results.SparseMahler
