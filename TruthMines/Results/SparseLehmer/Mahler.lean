module

public import TruthMines.Results.SparseLehmer.OrbitBound
public import Mathlib.NumberTheory.MahlerMeasure

/-!
# An inverse-cubic sparse Mahler gap

For a monic irreducible integer polynomial with `k` nonzero coefficients
and Mahler measure larger than one, the measure is at least
`1 + 1/(10^17 k³)`. The comparison is with E. Dobrowolski, *Mahler's
measure of a polynomial in terms of the number of its monomials*,
Acta Arith. 123 (2006), Proposition 1.

The proof below removes common factors from the exponents and handles
nonunits. The main quantitative argument is in `orbit_bound`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Core.NumberTheory.MahlerMeasure.LogKernel Real Polynomial Finset

private lemma binomial_mahler {n : ℕ} (hn : 0 < n) (z : ℂ) :
    (X ^ n - C z).mahlerMeasure = size z := by
  let Q : ℂ[X] := X ^ n - C z
  have hm : Q.Monic := monic_X_pow_sub_C _ hn.ne'
  have hc : Q.roots.card = n :=
    (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm.trans natDegree_X_pow_sub_C
  have he : (Q.roots.map (fun x ↦ size x ^ n)) = Q.roots.map (fun _ ↦ size z) := by
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    have h := (mem_roots hm.ne_zero).mp hx
    rw [IsRoot, show Q = X ^ n - C z from rfl, eval_sub, eval_pow, eval_X, eval_C,
      sub_eq_zero] at h
    rw [← size_pow, h]
  apply (pow_left_inj₀ (mahlerMeasure_pos_of_ne_zero hm.ne_zero).le (size_pos z).le hn.ne').mp
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hm.leadingCoeff, norm_one, one_mul]
  change ((Q.roots.map size).prod) ^ n = _
  rw [← Multiset.prod_map_pow, he, Multiset.map_const', Multiset.prod_replicate, hc]

private lemma mahler_expand_prod {n : ℕ} (hn : 0 < n) (s : Multiset ℂ) :
    (expand ℂ n (s.map (fun x ↦ X - C x)).prod).mahlerMeasure =
      (s.map (fun x ↦ X - C x)).prod.mahlerMeasure := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, expand_X, expand_C,
      mahlerMeasure_mul, mahlerMeasure_mul, binomial_mahler hn, mahlerMeasure_X_sub_C, ih]
    rfl

lemma mahler_expand {P : ℤ[X]} (hm : P.Monic) {n : ℕ} (hn : 0 < n) :
    ((expand ℤ n P).map (Int.castRingHom ℂ)).mahlerMeasure =
      (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  rw [map_expand, (IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map (Int.castRingHom ℂ))]
  exact mahler_expand_prod hn _

private lemma mahler_complex_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ x ∈ s, (X - C (f x))).mahlerMeasure = ∏ x ∈ s, size (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, mahlerMeasure_mul, mahlerMeasure_X_sub_C, ih]
    rfl

private lemma orbit_mahler {P : ℤ[X]} {s : Finset O}
    (hP : P.map (algebraMap ℤ O) = poly s) (φ : O →+* ℂ) :
    log (P.map (Int.castRingHom ℂ)).mahlerMeasure = logMass s φ := by
  have he : P.map (Int.castRingHom ℂ) = ∏ x ∈ s, (X - C (φ x)) := by
    rw [RingHom.ext_int (Int.castRingHom ℂ) (φ.comp (algebraMap ℤ O)),
      ← Polynomial.map_map, hP, poly, Polynomial.map_prod]
    simp
  rw [he, mahler_complex_prod, log_prod (fun x _ ↦ (size_pos _).ne')]
  rfl

private lemma support_bounds {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) :
    1 ≤ #P.support ∧ #P.support ≤ 2 * P.natDegree := by
  have hpos : 0 < P.natDegree := hm.natDegree_pos.mpr fun h ↦ hi.not_isUnit (h ▸ isUnit_one)
  have he : P.support ⊆ range (P.natDegree + 1) :=
    fun _ hi ↦ mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hi)))
  have hb := card_le_card he
  rw [card_range] at hb
  exact ⟨card_pos.mpr (support_nonempty.mpr hm.ne_zero), by omega⟩

private lemma main_unit {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hu : IsUnit (P.coeff 0)) {m : ℕ} (hsize : 100000 * #P.support ≤ m)
    (hH : 0 < log (P.map (Int.castRingHom ℂ)).mahlerMeasure) :
    1 / (100 * (m : ℝ) ^ 3) ≤ log (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hred : ∀ p : ℕ, p.Prime → #P.support < p → expand ℤ p (contract p P) ≠ P
    · obtain ⟨s, hs, hP⟩ := exists_orbit hm hi hu
      let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
      let φ := e.toRingHom.comp (algebraMap O K)
      have hφ : Function.Injective φ := e.injective.comp Subtype.val_injective
      have hd : P.natDegree = #s := by
        rw [← hm.natDegree_map (algebraMap ℤ O), hP, poly_degree]
      obtain ⟨hk, hkd⟩ := support_bounds hm hi
      rw [hd] at hkd
      rw [orbit_mahler hP φ] at hH ⊢
      exact orbit_bound hs hP φ hφ hH rfl hk hkd (by exact_mod_cast hsize) hred
    · push Not at hred
      obtain ⟨p, hp, _, he⟩ := hred
      have hm' := (monic_expand_iff (f := contract p P) hp.pos).mp (by rwa [he])
      have hi' := of_irreducible_expand (f := contract p P) hp.ne_zero (by rwa [he])
      have hu' : IsUnit ((contract p P).coeff 0) := by simpa [coeff_contract hp.ne_zero]
      have hdeg : (contract p P).natDegree < n := by
        have hpos := hm'.natDegree_pos.mpr fun h ↦ hi'.not_isUnit (h ▸ isUnit_one)
        rw [← hn, ← he, natDegree_expand, contract_expand p hp.ne_zero]
        exact lt_mul_of_one_lt_right hpos hp.one_lt
      have hmass := mahler_expand hm' hp.pos
      rw [he] at hmass
      rw [hmass] at hH ⊢
      exact ih _ hdeg hm' hi' hu' ((Nat.mul_le_mul_left _
        (support_contract_le hp.ne_zero P)).trans hsize) hH rfl

private lemma nonunit_mahler {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (hu : ¬ IsUnit (P.coeff 0)) (h : 1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure) :
    (2 : ℝ) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h0 : P.coeff 0 ≠ 0 := by
    intro he
    have hX := eq_of_monic_of_associated monic_X hm
      (irreducible_X.associated_of_dvd hi (X_dvd_iff.mpr he))
    have hx : (X : ℂ[X]).mahlerMeasure = 1 := by simpa using mahlerMeasure_X_sub_C (0 : ℂ)
    rw [← hX, map_X, hx] at h
    exact lt_irrefl _ h
  have h2 : (2 : ℤ) ≤ |P.coeff 0| := by
    rw [Int.isUnit_iff_abs_eq] at hu
    have := Int.one_le_abs h0
    omega
  have hc := norm_coeff_le_choose_mul_mahlerMeasure 0 (P.map (Int.castRingHom ℂ))
  rw [coeff_map, Int.coe_castRingHom, Complex.norm_intCast, Nat.choose_zero_right,
    Nat.cast_one, one_mul] at hc
  exact le_trans (by exact_mod_cast h2) hc

/-- **Sparse Mahler gap.** For monic irreducible `P` of measure larger than
one, the gap is bounded below by the inverse cube of its number of terms,
uniformly over degrees and coefficient heights. -/
theorem sparse_mahler_gap_proof {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P)
    (h : 1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure) :
    1 + 1 / (10 ^ 17 * (#P.support : ℝ) ^ 3) ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hh : 1 / (10 ^ 17 * (#P.support : ℝ) ^ 3) ≤ log (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
    by_cases hu : IsUnit (P.coeff 0)
    · have hunit := main_unit hm hi hu le_rfl (log_pos h)
      push_cast at hunit
      rwa [show (10 : ℝ) ^ 17 * (#P.support : ℝ) ^ 3 =
        100 * (100000 * (#P.support : ℝ)) ^ 3 by ring]
    · have hk : (1 : ℝ) ≤ #P.support := by exact_mod_cast (support_bounds hm hi).1
      refine le_trans ?_ (log_two_lower.trans (log_le_log (by norm_num)
        (nonunit_mahler hm hi hu h)))
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      linarith [one_le_pow₀ hk (n := 3)]
  linarith [log_le_sub_one_of_pos (zero_lt_one.trans h)]

end TruthMines.Results.SparseLehmer
