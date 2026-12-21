module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import TruthMines.Core.NumberTheory.MahlerMeasure.PowerSeriesFilter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Root data, first discrepancy, and radial Blaschke masks

Relates an integer polynomial `p` via its complex image `overC p` and Mahler
measure to its ordered root tuple `RootData`, its first coefficient
discrepancy `first_difference`, and the contractive Blaschke mask `mask z S`
folding roots of modulus `> S^(1/d)` inside the unit circle.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.MahlerMeasure.SeriesFilter

open scoped Classical ComplexConjugate
open Finset PowerSeries

abbrev overC (p : Polynomial ℤ) : Polynomial ℂ := p.map (Int.castRingHom ℂ)
def reciprocal (p : Polynomial ℤ) : Series := (overC p).reverse
def powers {d : ℕ} (z : Fin d → ℂ) : Series := ∑ i, moment (z i)

lemma overC_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) : overC p ≠ 0 :=
  (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr hp

theorem overC_degree (p : Polynomial ℤ) : (overC p).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective _

theorem overC_lead (p : Polynomial ℤ) : (overC p).leadingCoeff = (p.leadingCoeff : ℂ) :=
  Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective _

private theorem reciprocal_coeff {d n : ℕ} {p : Polynomial ℤ} (hp : p.natDegree = d)
    (hn : n ≤ d) : coeff n (reciprocal p) = (p.coeff (d - n) : ℂ) := by
  rw [reciprocal, Polynomial.coeff_coe, Polynomial.coeff_reverse, overC_degree, hp,
    Polynomial.revAt_le hn, overC, Polynomial.coeff_map]
  rfl

theorem reciprocal_constant (p : Polynomial ℤ) :
    constantCoeff (reciprocal p) = (p.leadingCoeff : ℂ) := by
  rw [reciprocal, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, overC_lead]

private theorem linear_reverse (a : ℂ) :
    ((Polynomial.X - Polynomial.C a).reverse : Series) = ray a := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
  rcases n with _ | _ | n
  · simp [Polynomial.revAt_le, ray]
  · simp [Polynomial.revAt_le, ray]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    simp [ray, coeff_one, Polynomial.coeff_X]

private theorem product_data (r : Multiset ℂ) (d : ℕ) (hr : r.card = d) :
    ∃ z : Fin d → ℂ,
      (↑((r.map (fun x ↦ Polynomial.X - Polynomial.C x)).prod.reverse) : Series) =
        ∏ i, ray (z i) ∧
      (r.map (fun x ↦ max 1 ‖x‖)).prod = (∏ i, max 1 ‖z i‖) ∧
      univ.val.map z = r := by
  induction r using Multiset.induction_on generalizing d with
  | empty =>
    simp at hr
    subst d
    have hone : (1 : Polynomial ℂ).reverse = 1 := by
      simpa using Polynomial.reverse_C (1 : ℂ)
    exact ⟨fun _ ↦ 0, by simp [hone], by simp, by simp⟩
  | @cons a r ih =>
    rw [Multiset.card_cons] at hr
    subst d
    obtain ⟨z, h, h', hz⟩ := ih _ rfl
    refine ⟨Fin.cons a z, ?_, ?_, ?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain,
        Polynomial.coe_mul, linear_reverse, h, Fin.prod_univ_succ]
      simp
    · rw [Multiset.map_cons, Multiset.prod_cons, h', Fin.prod_univ_succ]
      simp
    · rw [Fin.univ_succ]
      change (a ::ₘ ((univ.val.map (Fin.succ : Fin _ → Fin _)).map (Fin.cons a z))) = _
      rw [Multiset.map_map]
      simpa [Function.comp_def] using congrArg (fun s ↦ a ::ₘ s) hz

theorem euler_prod {ι : Type*} (s : Finset ι) (f m : ι → Series)
    (h : ∀ i ∈ s, f i * m i = -euler (f i)) :
    (∏ i ∈ s, f i) * (∑ i ∈ s, m i) = -euler (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [euler]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, euler_mul]
    linear_combination
      (∏ j ∈ s, f j) * h i (mem_insert_self ..) +
      f i * ih (fun j hj ↦ h j (mem_insert_of_mem hj))

/-- Ordered root tuple of an integer polynomial bounded in Mahler measure. -/
structure RootData (d : ℕ) (T : ℝ) (p : Polynomial ℤ) where
  z : Fin d → ℂ
  degree : p.natDegree = d
  lead : p.leadingCoeff ≠ 0
  bounded : ‖(p.leadingCoeff : ℂ)‖ ≤ T
  budget : ∏ i, max 1 ‖z i‖ ≤ T
  trace_eq : reciprocal p * powers z = -euler (reciprocal p)

theorem root_data_with_roots {d : ℕ} {T : ℝ} {p : Polynomial ℤ} (hn : p ≠ 0)
    (hp : p.natDegree = d) (hT : (overC p).mahlerMeasure ≤ T) :
    ∃ P : RootData d T p, univ.val.map P.z = (overC p).roots := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  have hc : 1 ≤ ‖(overC p).leadingCoeff‖ := by
    rw [overC_lead, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hl
  have hs := IsAlgClosed.splits (overC p)
  obtain ⟨z, hpoly, hprod, hz⟩ := product_data (overC p).roots d
    (hs.natDegree_eq_card_roots.symm.trans ((overC_degree p).trans hp))
  refine ⟨⟨z, hp, hl, ?_, ?_, ?_⟩, hz⟩
  · rw [← overC_lead]
    exact (Polynomial.leadingCoeff_le_mahlerMeasure _).trans hT
  · rw [← hprod]
    exact (Polynomial.prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hc).trans hT
  · have hform : reciprocal p = C (overC p).leadingCoeff * ∏ i, ray (z i) := by
      unfold reciprocal
      nth_rw 1 [hs.eq_prod_roots]
      rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, Polynomial.coe_mul,
        Polynomial.coe_C, hpoly]
    rw [hform, mul_assoc, powers, euler_prod _ _ _ (fun i _ ↦ ray_log (z i)), euler_mul]
    simp [euler]

def ZeroBelow (n : ℕ) (u : Series) : Prop := ∀ j < n, coeff j u = 0

theorem ZeroBelow.nth {n : ℕ} {u : Series} (h : ZeroBelow n u) (v : Series) :
    coeff n (u * v) = coeff n u * constantCoeff v := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i u * coeff j v), sum_range_succ]
  rw [sum_eq_zero (fun k hk ↦ by rw [h k (mem_range.mp hk), zero_mul])]
  simp

theorem zeroBelow_of_mul {n : ℕ} {u v : Series} (hv : constantCoeff v ≠ 0)
    (h : ZeroBelow n (u * v)) : ZeroBelow n u := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hu : ZeroBelow k u := fun j hj ↦ ih j hj (hj.trans hk)
    exact (mul_eq_zero.mp ((hu.nth v).symm.trans (h _ hk))).resolve_right hv

private theorem leading {f g u v : Series} {n : ℕ} (h : ZeroBelow n (f - g))
    (hf : constantCoeff f ≠ 0) (hv : constantCoeff v = 0)
    (hu : f * u = -euler f) (hw : g * v = -euler g) (b : Series) :
    coeff n (b * (u - v)) * constantCoeff f =
    -(coeff n (f - g) * n) * constantCoeff b := by
  have he : (u - v) * f = -euler (f - g) - (f - g) * v := by
    rw [show euler (f - g) = euler f - euler g by simp [euler, mul_sub]]
    linear_combination hu - hw
  have hc : ∀ i, ZeroBelow i (f - g) →
      coeff i ((u - v) * f) = -(coeff i (f - g) * i) := by
    intro i hi
    rw [he, map_sub, map_neg, coeff_euler, hi.nth, hv, mul_zero, sub_zero]
  have h' : ZeroBelow n (u - v) := by
    apply zeroBelow_of_mul hf
    intro j hj
    rw [hc _ (fun k hk ↦ h k (hk.trans hj)), h j hj, zero_mul, neg_zero]
  have hh := hc n h
  rw [h'.nth f] at hh
  rw [mul_comm b, h'.nth, ← hh]
  ring

theorem first_difference {d n : ℕ} {T : ℝ} {p q : Polynomial ℤ}
    (P : RootData d T p) (Q : RootData d T q) (b : Series)
    (hn : n ≤ d) (he : ∀ k < n, p.coeff (d - k) = q.coeff (d - k)) :
    ‖coeff n (b * (powers P.z - powers Q.z))‖ * ‖(p.leadingCoeff : ℂ)‖ =
      |((p.coeff (d - n) - q.coeff (d - n) : ℤ) : ℝ)| * n * ‖constantCoeff b‖ := by
  have h : ZeroBelow n (reciprocal p - reciprocal q) := by
    intro j hj
    rw [map_sub, reciprocal_coeff P.degree (hj.le.trans hn),
      reciprocal_coeff Q.degree (hj.le.trans hn), he j hj, sub_self]
  have hc : constantCoeff (reciprocal p) ≠ 0 := by
    rw [reciprocal_constant]
    exact_mod_cast P.lead
  have hz : constantCoeff (powers Q.z) = 0 := by
    simp [powers, ← coeff_zero_eq_constantCoeff, coeff_moment]
  have hh := congrArg (fun x : ℂ ↦ ‖x‖) (leading h hc hz P.trace_eq Q.trace_eq b)
  rw [reciprocal_constant, map_sub, reciprocal_coeff P.degree hn,
    reciprocal_coeff Q.degree hn, ← Int.cast_sub] at hh
  simpa only [norm_mul, norm_neg, Complex.norm_intCast, Complex.norm_natCast] using hh

theorem initial_index {d : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree = d) (hq : q.natDegree = d)
    (hl : p.leadingCoeff = q.leadingCoeff) (hne : p ≠ q) :
    ∃ n, 0 < n ∧ n ≤ d ∧ p.coeff (d - n) ≠ q.coeff (d - n) ∧
      ∀ k < n, p.coeff (d - k) = q.coeff (d - k) := by
  have hex : ∃ n, n ≤ d ∧ p.coeff (d - n) ≠ q.coeff (d - n) := by
    by_contra! h
    apply hne
    ext i
    by_cases hi : i ≤ d
    · simpa [Nat.sub_sub_self hi] using h (d - i) (Nat.sub_le _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hs.1, hs.2, fun j hj ↦ ?_⟩
  · apply Nat.pos_of_ne_zero
    intro h0
    apply hs.2
    rw [h0, Nat.sub_zero]
    simpa [Polynomial.leadingCoeff, hp, hq] using hl
  · by_contra h
    exact (Nat.not_lt_of_le (Nat.find_min' hex ⟨hj.le.trans hs.1, h⟩)) hj

variable {d : ℕ} (z : Fin d → ℂ) (S : ℕ)

def large : Finset (Fin d) := univ.filter (fun i ↦ (S : ℝ) < ‖z i‖ ^ d)
def folded (i : Fin d) : ℂ :=
  if i ∈ large z S then conj (z i)⁻¹ else z i
def mask : Series := ∏ i ∈ large z S, discFactor (z i)⁻¹

variable {S}

theorem large_gt (hS : 1 ≤ S) {i : Fin d} (hi : i ∈ large z S) : 1 < ‖z i‖ := by
  by_contra! h
  have hh : (1 : ℝ) ≤ S := by exact_mod_cast hS
  exact ((mem_filter.mp hi).2).not_ge ((pow_le_one₀ (norm_nonneg _) h).trans hh)

theorem large_inv (hS : 1 ≤ S) {i : Fin d} (hi : i ∈ large z S) :
    ‖(z i)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (large_gt z hS hi).le

theorem mask_contractive (hS : 1 ≤ S) : Contractive (mask z S) :=
  Contractive.prod _ _ fun _ hi ↦ contractive_discFactor (large_inv z hS hi)

theorem mask_lower {T : ℝ} (hT : ∏ i, max 1 ‖z i‖ ≤ T) (hS : 1 ≤ S) :
    1 ≤ T * ‖constantCoeff (mask z S)‖ := by
  have hp : (∏ i ∈ large z S, ‖z i‖) ≤ T := by
    refine le_trans ?_ hT
    exact prod_le_prod_of_subset_of_one_le₀ (f := fun i ↦ max 1 ‖z i‖) (subset_univ (large z S))
      (fun i _ ↦ le_trans zero_le_one (le_max_left ..))
      (fun i _ _ ↦ le_max_left 1 ‖z i‖) |>.trans' (prod_le_prod₀
        (fun i _ ↦ norm_nonneg (z i)) fun i _ ↦ le_max_right 1 _)
  have hn : ∀ i ∈ large z S, ‖z i‖ ≠ 0 :=
    fun i hi ↦ (zero_lt_one.trans (large_gt z hS hi)).ne'
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (norm_nonneg (constantCoeff (mask z S))))
  simp only [mask, map_prod, constant_discFactor, norm_prod, norm_inv, ← prod_mul_distrib]
  exact one_le_prod₀ fun i hi ↦ by rw [mul_inv_cancel₀ (hn i hi)]

theorem folded_bound (hS : 1 ≤ S) (i : Fin d) (k : ℕ) (hk : k ≤ d) :
    ‖folded z S i‖ ^ k ≤ S := by
  have h : (1 : ℝ) ≤ S := by exact_mod_cast hS
  by_cases hi : i ∈ large z S
  · rw [folded, ite_eq_left hi, RCLike.norm_conj]
    exact (pow_le_one₀ (norm_nonneg _) (large_inv z hS hi)).trans h
  · rw [folded, ite_eq_right hi]
    by_cases hz : 1 ≤ ‖z i‖
    · exact (pow_le_pow_right₀ hz hk).trans (not_lt.mp fun hlt ↦
        hi (mem_filter.mpr ⟨mem_univ _, hlt⟩))
    exact (pow_le_one₀ (norm_nonneg _) (le_of_not_ge hz)).trans h

theorem mask_log (hS : 1 ≤ S) :
    mask z S * (powers z - powers (folded z S)) = -euler (mask z S) := by
  have hsum : powers z - powers (folded z S) =
      ∑ i ∈ large z S, (moment (z i) - moment (conj (z i)⁻¹)) := by
    rw [powers, powers, ← sum_sub_distrib]
    refine (sum_subset (subset_univ (large z S)) ?_).symm.trans ?_
    · intro i _ hi
      simp [folded, hi]
    · exact sum_congr rfl fun i hi ↦ by rw [folded, ite_eq_left hi]
  rw [hsum]
  exact euler_prod _ _ _ (fun i hi ↦ discFactor_log
    (norm_pos_iff.mp (zero_lt_one.trans (large_gt z hS hi))))

end TruthMines.Core.NumberTheory.MahlerMeasure.SeriesFilter
