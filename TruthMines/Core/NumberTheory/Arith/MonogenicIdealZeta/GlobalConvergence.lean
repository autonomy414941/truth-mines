-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalIdealZeta

/-! # Absolute convergence and exact Dedekind Euler evaluation -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField Polynomial IsDedekindDomain UniqueFactorizationMonoid Function Filter
open scoped BigOperators Classical Polynomial Topology
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory

variable {K : Type} [Field K] [NumberField K]

theorem primeDVR_map_ne (v w : FinPlace K) (h : w ≠ v) :
    Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) w.asIdeal = ⊤ := by
  have hn : ¬ w.asIdeal ≤ v.asIdeal := fun hle =>
    h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hle))
  obtain ⟨x, hx, hnx⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  exact (Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) w.asIdeal).eq_top_of_isUnit_mem (Ideal.mem_map_of_mem _ hx)
    ((IsLocalization.AtPrime.isUnit_to_map_iff (PrimeDVR v) v.asIdeal x).mpr hnx)

theorem primeDVR_map_ideal {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (v : FinPlace K) :
    Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) m =
    IsLocalRing.maximalIdeal (PrimeDVR v) ^ idealExponents m v := by
  let e := idealExponents m
  calc
    _ = Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) (idealFromExponents e) := by
      rw [idealFromExponents_exponents hm]
    _ = ∏ w ∈ e.support, Ideal.map (algebraMap (𝓞 K) (PrimeDVR v)) (w.asIdeal ^ e w) :=
      map_idealFromExponents e
    _ = _ := by
      rw [Finset.prod_eq_single v]
      · rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal v.asIdeal]
      · intro w _ hw
        rw [Ideal.map_pow, primeDVR_map_ne v w hw, ← Ideal.one_eq_top, one_pow]
      · intro hv
        simp [Finsupp.notMem_support_iff.mp hv, Ideal.one_eq_top, Ideal.map_top]

omit [NumberField K] in
theorem primeDVR_algebraMap_injective (v : FinPlace K) :
    Function.Injective (algebraMap (𝓞 K) (PrimeDVR v)) :=
  IsLocalization.injective (PrimeDVR v) v.asIdeal.primeCompl_le_nonZeroDivisors

theorem primeDVR_det_multiplicity (v : FinPlace K) {c : 𝓞 K} (hc : c ≠ 0) :
    multiplicity (IsLocalRing.maximalIdeal (PrimeDVR v))
      (Ideal.span {algebraMap (𝓞 K) (PrimeDVR v) c}) =
      multiplicity v.asIdeal (Ideal.span {c}) := by
  let P := IsLocalRing.maximalIdeal (PrimeDVR v)
  have hne : P ≠ ⊥ := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (PrimeDVR v)
    change IsLocalRing.maximalIdeal (PrimeDVR v) ≠ ⊥
    rw [hπ.maximalIdeal_eq]
    exact Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero
  have hp : Irreducible P := (Ideal.prime_of_isPrime hne ((IsLocalRing.maximalIdeal.isMaximal _).isPrime)).irreducible
  have h := primeDVR_map_ideal (Ideal.span_singleton_eq_bot.not.mpr hc) v
  rw [Ideal.map_span, Set.image_singleton, idealExponents_apply (Ideal.span_singleton_eq_bot.not.mpr hc)] at h
  rw [h, multiplicity_eq_count_normalizedFactors hp (pow_ne_zero _ hne),
    normalizedFactors_of_irreducible_pow hp, normalize_eq, Multiset.count_replicate_self]

/-- The actual Dirichlet term of each averaged prime-power series. -/
def primeSeriesTerm (n : ℕ) (c : 𝓞 K) (z : ℂ) (v : FinPlace K) (k : ℕ) : ℂ :=
  averagedPrimeCoeff n c v k * (v.asIdeal.absNorm : ℂ) ^ (-(k : ℂ) * z)

def primeFactorValue (n : ℕ) (c : 𝓞 K) (z : ℂ) (v : FinPlace K) : ℂ :=
  (∏ j ∈ Finset.Icc 2 n,
      (1 - (v.asIdeal.absNorm : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
      (1 - (v.asIdeal.absNorm : ℂ) ^ (-((j : ℂ) * z)))) *
    qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
      ((v.asIdeal.absNorm : ℂ) ^ (-z))

theorem primeSeries_hasSum {n : ℕ} (hn : 2 ≤ n) {c : 𝓞 K} (hc : c ≠ 0)
    {z : ℂ} (hz : 0 < z.re) (v : FinPlace K) :
    HasSum (primeSeriesTerm n c z v) (primeFactorValue n c z v) := by
  have hc' : algebraMap (𝓞 K) (PrimeDVR v) c ≠ 0 :=
    by simpa only [map_zero] using (primeDVR_algebraMap_injective v).ne hc
  have h := all_rank_local_averaged_monogenic_ideal_zeta_holds (PrimeDVR v) inferInstance hn hc'
    (primeRep v) (primeRep_mk v) z hz
  change HasSum (fun k => averagedPrimeCoeff n c v k * (v.asIdeal.absNorm : ℂ) ^ (-(k : ℂ) * z)) _
  simpa only [averagedPrimeCoeff, averagedLocalReducedIdealCoeff, primeFactorValue,
    primeDVR_residueCard, primeDVR_det_multiplicity v hc] using h

theorem primeSeries_zero {n : ℕ} (hn : 2 ≤ n) {c : 𝓞 K} (hc : c ≠ 0)
    (z : ℂ) (v : FinPlace K) : primeSeriesTerm n c z v 0 = 1 := by
  have hc' : algebraMap (𝓞 K) (PrimeDVR v) c ≠ 0 :=
    by simpa only [map_zero] using (primeDVR_algebraMap_injective v).ne hc
  unfold primeSeriesTerm averagedPrimeCoeff
  rw [averagedLocalReducedIdealCoeff_zero hn hc' _ (primeRep_mk v)]
  simp

theorem norm_primeSeriesTerm (n : ℕ) (c : 𝓞 K) (z : ℂ) (v : FinPlace K) (k : ℕ) :
    ‖primeSeriesTerm n c z v k‖ =
      ‖averagedPrimeCoeff n c v k‖ * ((v.asIdeal.absNorm : ℝ) ^ (-z.re)) ^ k := by
  rw [primeSeriesTerm, norm_mul, Complex.norm_natCast_cpow_of_pos
    (zero_lt_one.trans (absNorm_prime_gt_one v)), ← Real.rpow_mul_natCast (by positivity)]
  simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.neg_im, neg_zero, zero_mul, sub_zero]
  congr 2
  ring

theorem shifted_polynomial_geometric_summable (d b : ℕ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k + b : ℕ) : ℝ) ^ d * r ^ k) := by
  have h := (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ d * r ^ k) b).mpr
    (summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hr.le]))
  refine (h.mul_left (r ^ b)⁻¹).congr fun k => ?_
  rw [pow_add]
  have hne : r ^ b ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp [hne]

/-- The entire family of absolute positive-degree tails is summable on the
half-plane Re(z)>1/2. The first coefficient's cancellation is essential. -/
theorem primeSeries_tail_summable {n : ℕ} (hn : 2 ≤ n) {c : 𝓞 K} (hc : c ≠ 0)
    {z : ℂ} (hz : (1 : ℝ) / 2 < z.re) :
    Summable (fun v : FinPlace K => ∑' k : ℕ, ‖primeSeriesTerm n c z v (k + 1)‖) := by
  let σ := z.re
  let ρ := (2 : ℝ) ^ (-σ)
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hσ)
  let maj (k : ℕ) := (2 : ℝ) ^ (n - 1) * (((k + 3 : ℕ) : ℝ) ^ (n - 1) * ρ ^ k)
  have hm : Summable maj := (shifted_polynomial_geometric_summable (n - 1) 3 hρ0 hρ1).mul_left _
  let C := ∑' k, maj k
  have hCn : 0 ≤ C := tsum_nonneg fun _ => by positivity
  let tail (v : FinPlace K) := ∑' k : ℕ, ‖primeSeriesTerm n c z v (k + 1)‖
  let bad := (idealExponents (Ideal.span {c})).support
  have htail (v : FinPlace K) (hv : v ∉ bad) :
      tail v ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 + σ)) +
        C * (v.asIdeal.absNorm : ℝ) ^ (-(2 * σ)) := by
    let q := (v.asIdeal.absNorm : ℝ)
    let r := q ^ (-σ)
    have hq : 2 ≤ q := by
      change (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ)
      exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from absNorm_prime_gt_one v)
    have hq0 : 0 < q := by linarith
    have hr : 0 ≤ r := Real.rpow_nonneg hq0.le _
    have hrρ : r ≤ ρ := Real.rpow_le_rpow_of_nonpos (by norm_num) hq (neg_nonpos.mpr hσ.le)
    have hc' : algebraMap (𝓞 K) (PrimeDVR v) c ≠ 0 :=
      by simpa only [map_zero] using (primeDVR_algebraMap_injective v).ne hc
    have hval : multiplicity (IsLocalRing.maximalIdeal (PrimeDVR v))
        (Ideal.span {algebraMap (𝓞 K) (PrimeDVR v) c}) = 0 := by
      rw [primeDVR_det_multiplicity v hc,
        ← idealExponents_apply (Ideal.span_singleton_eq_bot.not.mpr hc)]
      exact Finsupp.notMem_support_iff.mp hv
    obtain ⟨h1, hpoly⟩ := averagedLocalReducedIdealCoeff_unramified_props hn hc' hval _
      (primeRep_mk v)
    have hfirst : ‖primeSeriesTerm n c z v 1‖ = q ^ (-(1 + σ)) := by
      rw [norm_primeSeriesTerm, averagedPrimeCoeff, h1, primeDVR_residueCard, norm_neg,
        norm_inv, Complex.norm_natCast, pow_one]
      change q⁻¹ * q ^ (-σ) = _
      rw [← Real.rpow_neg_one, ← Real.rpow_add hq0]
      congr 1
      ring
    have hr2 : r ^ 2 = q ^ (-(2 * σ)) := by
      rw [← Real.rpow_mul_natCast hq0.le]
      congr 1
      ring
    have hrest (k : ℕ) : ‖primeSeriesTerm n c z v (k + 2)‖ ≤ r ^ 2 * maj k := by
      rw [norm_primeSeriesTerm]
      change ‖averagedPrimeCoeff n c v (k + 2)‖ * r ^ (k + 2) ≤ _
      have hb := hpoly (k + 2)
      change ‖averagedPrimeCoeff n c v (k + 2)‖ ≤ _ at hb
      refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hr _)).trans ?_
      rw [pow_add]
      dsimp only [maj]
      calc
        _ ≤ ((2 : ℝ) ^ (n - 1) * (((k + 3 : ℕ) : ℝ) ^ (n - 1))) *
            (ρ ^ k * r ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrρ _) (pow_nonneg hr _))
            (by positivity)
        _ = _ := by ring
    have habs := (primeSeries_hasSum hn hc hσ v).summable.norm
    have hs := (summable_nat_add_iff (f := fun k => ‖primeSeriesTerm n c z v k‖) 1).mpr habs
    have hs2 := (summable_nat_add_iff (f := fun k => ‖primeSeriesTerm n c z v k‖) 2).mpr habs
    change (∑' k : ℕ, ‖primeSeriesTerm n c z v (k + 1)‖) ≤ _
    rw [hs.tsum_eq_zero_add]
    change ‖primeSeriesTerm n c z v 1‖ + (∑' k : ℕ, ‖primeSeriesTerm n c z v (k + 2)‖) ≤ _
    rw [hfirst, ← hr2, mul_comm C]
    change q ^ (-(1 + σ)) + _ ≤ q ^ (-(1 + σ)) + r ^ 2 * C
    exact add_le_add (le_refl _) ((hs2.tsum_le_tsum hrest (hm.mul_left (r ^ 2))).trans_eq (hm.tsum_mul_left _))
  have hs₁ := FinPlace.summable_absNorm K (s := 1 + σ) (by linarith)
  have hs₂ := (FinPlace.summable_absNorm K (s := 2 * σ) (by dsimp [σ]; linarith)).mul_left C
  have hbad : Summable (fun v : FinPlace K => if v ∈ bad then tail v else 0) :=
    summable_of_ne_finset_zero (s := bad) fun v hv => by simp [hv]
  refine (hs₁.add (hs₂.add hbad)).of_nonneg_of_le (fun v => tsum_nonneg fun _ => norm_nonneg _) ?_
  intro v
  by_cases hv : v ∈ bad
  · simp only [hv, ↓reduceIte]
    have h₁ : 0 ≤ (v.asIdeal.absNorm : ℝ) ^ (-(1 + σ)) := Real.rpow_nonneg (by positivity) _
    have h₂ : 0 ≤ C * (v.asIdeal.absNorm : ℝ) ^ (-(2 * σ)) := by positivity
    change tail v ≤ _
    linarith
  · simpa [hv, add_assoc] using htail v hv

/-! ## The evaluated product over all finite places -/

theorem dedekindZeta_ne_zero_right {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K s ≠ 0 := by
  intro h
  have H := Artin.Dedekind.excise_tendsto K hs
  simp only [h, mul_zero] at H
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds H)

theorem primeFactor_hasProd {n : ℕ} (_hn : 2 ≤ n) {c : 𝓞 K} (hc : c ≠ 0)
    {z : ℂ} (hz : (1 : ℝ) / 2 < z.re) :
    HasProd (primeFactorValue n c z)
      ((∏ j ∈ Finset.Icc 2 n, NumberField.dedekindZeta K ((j : ℂ) * z) /
        NumberField.dedekindZeta K ((((j - 1 : ℕ) : ℂ) * z) + 1)) *
        ∏' v : FinPlace K, qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
          ((v.asIdeal.absNorm : ℂ) ^ (-z))) := by
  have hre1 (j : ℕ) (hj : j ∈ Finset.Icc 2 n) : 1 < ((j : ℂ) * z).re := by
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    nlinarith
  have hre2 (j : ℕ) (hj : j ∈ Finset.Icc 2 n) : 1 < ((((j - 1 : ℕ) : ℂ) * z) + 1).re := by
    have hj' : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast
      (show 1 ≤ j - 1 by have := (Finset.mem_Icc.mp hj).1; omega)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    nlinarith
  have H (j : ℕ) (hj : j ∈ Finset.Icc 2 n) :
      HasProd (fun v : FinPlace K =>
        (1 - (v.asIdeal.absNorm : ℂ) ^ (-((((j - 1 : ℕ) : ℂ) * z) + 1))) /
        (1 - (v.asIdeal.absNorm : ℂ) ^ (-((j : ℂ) * z))))
        (NumberField.dedekindZeta K ((j : ℂ) * z) /
          NumberField.dedekindZeta K ((((j - 1 : ℕ) : ℂ) * z) + 1)) := by
    refine ((Artin.Dedekind.euler K (hre1 j hj)).div₀
      (Artin.Dedekind.euler K (hre2 j hj)) (dedekindZeta_ne_zero_right (hre2 j hj))).congr_fun ?_
    intro v
    simp [Artin.Dedekind.weight, div_eq_mul_inv, mul_comm]
  let bad := (idealExponents (Ideal.span {c})).support
  let Q (v : FinPlace K) := qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
    ((v.asIdeal.absNorm : ℂ) ^ (-z))
  have HQ : Multipliable Q := multipliable_of_ne_finset_one (s := bad) fun v hv => by
    have hzero := Finsupp.notMem_support_iff.mp hv
    unfold Q
    rw [← idealExponents_apply (Ideal.span_singleton_eq_bot.not.mpr hc), hzero, qBinom_zero_left]
  exact (hasProd_prod H).mul HQ.hasProd

theorem ideal_weight_eq_prod (e : FinPlace K →₀ ℕ) (z : ℂ) :
    ((idealFromExponents e).absNorm : ℂ) ^ (-z) =
      ∏ v ∈ e.support, (v.asIdeal.absNorm : ℂ) ^ (-(e v : ℂ) * z) := by
  rw [idealFromExponents_norm, Nat.cast_prod]
  have H (s : Finset (FinPlace K)) :
      (∏ v ∈ s, ((v.asIdeal.absNorm ^ e v : ℕ) : ℂ)) ^ (-z) =
        ∏ v ∈ s, (v.asIdeal.absNorm : ℂ) ^ (-(e v : ℂ) * z) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv, ← Nat.cast_prod,
        Complex.natCast_mul_natCast_cpow, Nat.cast_prod, ih, Nat.cast_pow,
        ← Complex.natCast_cpow_natCast_mul]
      congr 2
      ring
  exact H e.support

theorem globalSeries_hasSum {n : ℕ} (hn : 2 ≤ n) {c : 𝓞 K} (hc : c ≠ 0)
    (rep : ∀ m : Ideal (𝓞 K), (𝓞 K ⧸ m) → 𝓞 K)
    (hrep : ∀ m x, Ideal.Quotient.mk m (rep m x) = x)
    {z : ℂ} (hz : (1 : ℝ) / 2 < z.re) :
    HasSum (fun m : {m : Ideal (𝓞 K) // m ≠ ⊥} =>
      globalAverage K n c rep m.1 * (m.1.absNorm : ℂ) ^ (-z))
      ((∏ j ∈ Finset.Icc 2 n, NumberField.dedekindZeta K ((j : ℂ) * z) /
        NumberField.dedekindZeta K ((((j - 1 : ℕ) : ℂ) * z) + 1)) *
        ∏' v : FinPlace K, qBinom (multiplicity v.asIdeal (Ideal.span {c})) (n - 1)
          ((v.asIdeal.absNorm : ℂ) ^ (-z))) := by
  have hσ : 0 < z.re := by linarith
  let E : (FinPlace K →₀ ℕ) ≃ {m : Ideal (𝓞 K) // m ≠ ⊥} :=
    { toFun := fun e => ⟨idealFromExponents e, idealFromExponents_ne_bot _⟩
      invFun := fun m => idealExponents m.1
      left_inv := idealExponents_from
      right_inv := fun m => Subtype.ext (idealFromExponents_exponents m.2) }
  apply E.hasSum_iff.mp
  have H (v : FinPlace K) := primeSeries_hasSum hn hc hσ v
  have hprod (v : FinPlace K) : (∑' k, primeSeriesTerm n c z v k) = primeFactorValue n c z v :=
    (H v).tsum_eq
  have hE := hasSum_finsupp_euler (primeSeriesTerm n c z) (primeSeries_zero hn hc z)
    (fun v => (H v).summable.norm) (primeSeries_tail_summable hn hc hz)
    (by simpa only [hprod] using primeFactor_hasProd hn hc hz)
  refine hE.congr_fun fun e => ?_
  change globalAverage K n c rep (idealFromExponents e) *
    ((idealFromExponents e).absNorm : ℂ) ^ (-z) = e.prod (primeSeriesTerm n c z)
  rw [globalAverage_eq_prod n c rep hrep (idealFromExponents_ne_bot e),
    idealExponents_from, ideal_weight_eq_prod, ← Finset.prod_mul_distrib]
  rfl

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
