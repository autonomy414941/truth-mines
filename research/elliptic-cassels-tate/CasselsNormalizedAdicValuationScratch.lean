import Mathlib.RingTheory.DedekindDomain.AdicValuation

set_option autoImplicit false
noncomputable section

namespace CasselsNormalizedAdicValuationScratch

open IsDedekindDomain
open scoped WithZero

variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
variable [Algebra R K] [IsFractionRing R K] (p : HeightOneSpectrum R)
variable (v : Valuation K ℤᵐ⁰)

private def vLog (w : Valuation K ℤᵐ⁰) : Additive Kˣ →+ ℤ where
  toFun x := WithZero.log (w (x.toMul : K))
  map_zero' := by
    change WithZero.log (w (1 : K)) = 0
    rw [map_one,WithZero.log_one]
  map_add' x y := by
    change WithZero.log (w ((x.toMul : K) * (y.toMul : K))) = _
    rw [map_mul,WithZero.log_mul ((map_ne_zero w).2 x.toMul.ne_zero) ((map_ne_zero w).2 y.toMul.ne_zero)]

private theorem eq_one_of_same_center
    (hBound : ∀ a : R, v (algebraMap R K a) ≤ 1)
    (hCenter : ∀ a : R, v (algebraMap R K a) < 1 ↔ a ∈ p.asIdeal)
    (z : K) (hz : p.valuation K z = 1) : v z = 1 := by
  have hv1 (a : R) (ha : a ∉ p.asIdeal) : v (algebraMap R K a) = 1 :=
    le_antisymm (hBound a) (not_lt.mp ((hCenter a).not.mpr ha))
  obtain ⟨a,d,e | e⟩ := p.exists_primeCompl_mul_eq_or_mul_eq (K := K) z
  all_goals
    have hd : (d : R) ∉ p.asIdeal := d.prop
    have hd' := (p.valuation_eq_one_iff_notMem (K := K)).mpr hd
    have hp := congrArg (p.valuation K) e
    have hv := congrArg v e
    simp only [map_mul,hz,hd',one_mul,mul_one] at hp
    have ha : a ∉ p.asIdeal := (p.valuation_eq_one_iff_notMem (K := K)).mp
      (by first | exact hp | exact hp.symm)
    simpa only [map_mul,hv1 _ hd,hv1 _ ha,mul_one] using hv

/-- A normalized integer-valued valuation with the actual same center
as a height-one prime agrees with the actual adic valuation. The
normalization condition is that exponent -1 occurs, not that a
particular arbitrary uniformizer was chosen. -/
theorem eq_adic_of_normalized_and_center
    (hBound : ∀ a : R, v (algebraMap R K a) ≤ 1)
    (hCenter : ∀ a : R, v (algebraMap R K a) < 1 ↔ a ∈ p.asIdeal)
    (hNorm : ∃ x : K, v x = WithZero.exp (-1 : ℤ)) :
    v = p.valuation K := by
  let w := p.valuation K
  have hker (z : Additive Kˣ) (h : vLog w z = 0) : vLog v z = 0 := by
    change WithZero.log (w (z.toMul : K)) = 0 at h
    have hw := WithZero.exp_log ((map_ne_zero w).2 z.toMul.ne_zero)
    rw [h,WithZero.exp_zero] at hw
    change WithZero.log (v (z.toMul : K)) = 0
    rw [eq_one_of_same_center p v hBound hCenter _ hw.symm,WithZero.log_one]
  obtain ⟨a,ha⟩ := p.valuation_exists_uniformizer' K
  let a' := algebraMap R K a
  have hwa : w a' = WithZero.exp (-1 : ℤ) := ha
  have hnea : a' ≠ 0 := by
    intro h
    rw [h,map_zero] at hwa
    exact WithZero.exp_ne_zero hwa.symm
  have ha_lt : v a' < 1 := (hCenter a).2 ((p.valuation_lt_one_iff_mem (K := K) a).1
    (by rw [ha,← WithZero.exp_zero]; decide))
  let π : Additive Kˣ := Additive.ofMul (Units.mk0 a' hnea)
  let k := vLog v π
  have hk : k < 0 := by
    change WithZero.log (v a') < 0
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log ((map_ne_zero v).2 hnea) one_ne_zero).2 ha_lt
  have hπ : vLog w π = -1 := by
    change WithZero.log (w a') = -1
    rw [hwa,WithZero.log_exp]
  have hscale (z : Additive Kˣ) : vLog v z + (vLog w z) * k = 0 := by
    have hw : vLog w (z + (vLog w z) • π) = 0 := by
      rw [map_add,map_zsmul,hπ,zsmul_eq_mul,mul_neg_one]
      exact add_neg_cancel _
    have hv := hker _ hw
    rw [map_add,map_zsmul,zsmul_eq_mul] at hv
    exact hv
  obtain ⟨b,hb⟩ := hNorm
  have hneb : b ≠ 0 := by
    intro h
    rw [h,map_zero] at hb
    exact WithZero.exp_ne_zero hb.symm
  let t : Additive Kˣ := Additive.ofMul (Units.mk0 b hneb)
  have ht : vLog v t = -1 := by
    change WithZero.log (v b) = -1
    rw [hb,WithZero.log_exp]
  have hunit : (vLog w t) * k = 1 := by have h := hscale t; rw [ht] at h; omega
  have htneg : vLog w t < 0 := by
    by_contra! ht'
    have hprod := mul_nonpos_of_nonneg_of_nonpos ht' hk.le
    rw [hunit] at hprod
    omega
  have hk₁ : k = -1 := by
    by_contra hk'
    have h₁ : 2 ≤ -k := by omega
    have h₂ : 1 ≤ -(vLog w t) := by omega
    have hprod : 2 ≤ (-(vLog w t)) * (-k) := calc
      _ ≤ 1 * (-k) := by simpa only [one_mul] using h₁
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by omega)
    rw [neg_mul_neg,hunit] at hprod
    omega
  ext z
  by_cases hz : z = 0
  · simp [hz]
  let u : Additive Kˣ := Additive.ofMul (Units.mk0 z hz)
  have he := hscale u
  rw [hk₁,mul_neg_one,add_neg_eq_zero] at he
  change WithZero.log (v z) = WithZero.log (w z) at he
  exact (WithZero.exp_log ((map_ne_zero v).2 hz)).symm.trans
    ((congrArg WithZero.exp he).trans (WithZero.exp_log ((map_ne_zero w).2 hz)))

#print axioms eq_adic_of_normalized_and_center

end CasselsNormalizedAdicValuationScratch
