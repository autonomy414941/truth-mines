module

public import TruthMines.Results.SparseMahler.Binomials
public import TruthMines.Results.SparseMahler.DivisorModes
public import TruthMines.Results.SparseLehmer.Angular

/-!
# An interval free of binomial exponents

Combine the finite Bessel bound for all the roots with the power sums of
roots of unity. Each remaining root costs at most one per angular moment,
regardless of its distance from the circle.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset Core.NumberTheory.MahlerMeasure.LogKernel SparseLehmer
open Core.NumberTheory.MahlerMeasure.SeriesFilter (overC overC_ne_zero)
open scoped Classical

variable {s : Finset ℕ} {c : ℕ → ℤ} {n k : ℕ} {P : ℤ[X]}

private def angular (m : ℕ) : Multiset ℂ →+ ℂ where
  toFun t := (t.map fun x ↦ phase x ^ m).sum
  map_zero' := by simp
  map_add' := by simp

private lemma angular_norm (m : ℕ) (t : Multiset ℂ) : ‖angular m t‖ ≤ t.card := by
  refine (norm_multiset_sum_le (t.map fun x ↦ phase x ^ m)).trans ?_
  rw [Multiset.map_map]
  apply (Multiset.sum_map_le_sum_map _ (fun _ ↦ (1 : ℝ)) ?_).trans
  · simp
  · intro x _
    rw [Function.comp_apply, norm_pow]
    by_cases h : x = 0
    · simp [h, phase, pow_le_one₀]
    · rw [phase_norm h, one_pow]

private lemma angular_polygon (hn : 0 < n) (m : ℕ) :
    angular m (nthRoots n 1) = if n ∣ m then (n : ℂ) else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have he (i : ℕ) : phase (z ^ i * 1) ^ m = (z ^ m) ^ i := by
    have hu := (hz.isOfFinOrder hn.ne').norm_eq_one
    simp [phase, norm_pow, hu, pow_right_comm z i m]
  change ((nthRoots n (1:ℂ)).map fun x ↦ phase x ^ m).sum = _
  rw [hz.nthRoots_eq (one_pow n), Multiset.map_map, ← range_val, ← sum_eq_multiset_sum]
  simp only [Function.comp_apply, he]
  split_ifs with h
  · rw [(hz.pow_eq_one_iff_dvd m).mpr h]
    simp
  · rw [geom_sum_eq (mt (hz.pow_eq_one_iff_dvd m).mp h), pow_right_comm, hz.pow_eq_one]
    simp

private lemma polygon_identity (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℤ) (m : ℕ) :
    angular m (binomials s c).roots - angular m (binomials s (-c)).roots =
    polygonSum s c m := by
  rw [binomials_roots hs, binomials_roots hs, map_sum, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [map_nsmul, map_nsmul, angular_polygon (hs n hn), Pi.neg_apply, nsmul_eq_mul,
    nsmul_eq_mul, ← sub_mul]
  have h : ((c n).toNat : ℂ) - ((-c n).toNat : ℂ) = c n := by
    exact_mod_cast Int.toNat_sub_toNat_neg (c n)
  rw [h]
  split_ifs <;> simp [mul_comm]

private lemma polygon_estimate (hs : ∀ n ∈ s, 0 < n)
    (he : ∀ z, torsionCount P z = ∑ n ∈ s, c n * polygon n z) (m : ℕ) :
    ‖polygonSum s c m‖ ≤ ‖angular m (overC P).roots‖ + (freeRoots (overC P)).card := by
  have hh := congrArg (angular m) (signed_roots hs he)
  rw [map_add, map_add] at hh
  have heq : polygonSum s c m = angular m (overC P).roots - angular m (freeRoots (overC P)) := by
    rw [← polygon_identity hs]
    linear_combination -hh
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (angular_norm m _))

private lemma angular_estimate (hm : P.Monic) (h0 : P.coeff 0 ≠ 0) (hk : #P.support ≤ k)
    (u : ℕ) :
    ∑ m ∈ Ico 1 u, ‖angular m (overC P).roots / (m : ℂ)‖ ^ 2 ≤ 64 * (k : ℝ)^2 := by
  let L := (overC P).roots.toList
  let f := L.get
  have hl : (univ.val.map f) = (overC P).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have he : ∏ i, (X - C (f i)) = overC P := by
    rw [(IsAlgClosed.splits (overC P)).eq_prod_roots_of_monic (hm.map _), ← hl,
      Multiset.map_map]
    rfl
  have hne (i) (_ : i ∈ univ) : f i ≠ 0 := by
    have hi : f i ∈ (overC P).roots := by
      rw [← hl]; exact Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩
    intro h
    have hr := (mem_roots (overC_ne_zero hm.ne_zero)).mp hi
    rw [IsRoot,h,← coeff_zero_eq_eval_zero,overC,coeff_map,Int.coe_castRingHom,Int.cast_eq_zero] at hr
    exact h0 hr
  have hs : #(∏ i, (X - C (f i))).support ≤ k := by
    rw [he]
    exact (card_le_card (support_map_subset _ _)).trans hk
  have h := sparse_bessel hne hs (Ico 1 u) (fun _ hm ↦ (mem_Ico.mp hm).1)
  have ha (m : ℕ) : angular m (overC P).roots = moment univ (phase ∘ f) m := by
    rw [← hl]
    change ((univ.val.map f).map (fun x ↦ phase x ^ m)).sum = _
    rw [Multiset.map_map]
    rfl
  simp only [ha]
  refine h.trans ?_
  have hk1 : 1 ≤ (k : ℝ) := by
    exact_mod_cast (card_pos.mpr (support_nonempty.mpr hm.ne_zero)).trans_le hk
  have hb : (k + 1 : ℝ) * Real.pi ≤ 8 * (k : ℝ) := by nlinarith [Real.pi_lt_four]
  nlinarith [pow_le_pow_left₀ (by positivity) hb 2]


/-- Clear the signed denominator and leave a gap between small binomial
exponents and large ones. The endpoints are relative to the number of roots
left after discarding all the roots of unity. -/
theorem binomial_gap (hm : P.Monic) (h0 : P.coeff 0 ≠ 0) (hk : #P.support ≤ k)
    (hg : 0 < (freeRoots (overC P)).card) {B : ℕ} (ht : Signed (torsionCount P) B) :
    ∃ (s : Finset ℕ) (c : ℕ → ℤ) (L : ℕ), (∀ n ∈ s, 0 < n) ∧
      (∑ n ∈ s, (c n).natAbs ≤ B) ∧
      overC P * binomials s (-c) = remainderPoly (overC P) * binomials s c ∧
      (freeRoots (overC P)).card ≤ L ∧ ratio k B * L ≤ spanFactor k B * (freeRoots (overC P)).card ∧
      ∀ n ∈ s, n < 4*B*L ∨ ratio k B * L ≤ n := by
  obtain ⟨s,c,hs,hB,he⟩ := ht
  have hk' := (card_pos.mpr (support_nonempty.mpr hm.ne_zero)).trans_le hk
  obtain ⟨L,hl,hu,hgap⟩ := exponent_gap (fun m ↦ angular m (overC P).roots) hs hB
    (fun m _ ↦ polygon_estimate hs he m) hk' hg (angular_estimate hm h0 hk)
  let t := s.filter (fun n ↦ c n ≠ 0)
  have ht' : t ⊆ s := filter_subset _ _
  have ht (n : ℕ) (hn : n ∈ t) := hs n (ht' hn)
  have he' (z : ℂ) : torsionCount P z = ∑ n ∈ t, c n * polygon n z := by
    rw [he]
    exact (sum_subset ht' fun n hn h ↦ by
      have h0 : c n = 0 := by_contra fun hne ↦ h (mem_filter.mpr ⟨hn,hne⟩)
      rw [h0,zero_mul]).symm
  exact ⟨t,c,L,ht,(sum_le_sum_of_subset ht').trans hB,signed_identity hm ht he',hl,hu,
    fun n hn ↦ hgap n (ht' hn) (mem_filter.mp hn).2⟩

end TruthMines.Results.SparseMahler
