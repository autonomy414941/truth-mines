module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEuler
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.SprungChromaticConjectures.EllipticCurveAndHasse
public import TruthMines.SprungChromaticConjectures.CuspFormSignedExistence

/-!
# Direct `WeierstrassCurve.LFunction` Bridge to `CuspForm (Gamma0 N) 2` and Period-Free
  Chromatic Signed `p`-Adic `L`-Pairs

Connects Mathlib's canonical global Euler product `WeierstrassCurve.LFunction` on any rational
elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) directly to the period-free cusp-form
signed interpolation engine (`0 sorry`):

1. **`RationalEuler`**: Uses the Core transport of Mathlib's Dedekind-spectrum `localEulerFactor` across
   `Rat.HeightOneSpectrum.adicCompletion.padicEquiv` to `ℤ_[p]` minimal models and proves
   `W.LFunction (p ^ k) = coeff k ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p])`.
2. **`EulerBounds`**: Combines the reciprocal local Euler energy identity
   `u_{k+1}^2 - a_p u_{k+1} u_k + p u_k^2 = p^{k+1}` with Hasse's inequality `a_p^2 ≤ 4 p` from
   `EllipticCurveAndHasse` to prove uniform polynomial growth
   `|(W.LFunction n : ℝ)|^8 ≤ ((8 : ℝ)^256)^8 * n^5` and the exact good-prime Hecke `T_p`
   recursion `Hecke p (apTrace W p) (fromCurve W)` with zero external growth or Euler hypotheses.
3. **`WeierstrassSigned`**: Under classical modularity alone
   (`∀ j ≠ 0, coeff j (qExpansion 1 f) = W.LFunction j` and `Fricke f w` on
   `f : CuspForm (Gamma0 N) 2`, `¬ p ∣ N`), constructs the unique bounded signed pair
   `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧` interpolating `W`'s intrinsic modular-symbol table
   `symbols W N w η` across all `(p, apTrace W p) ∈ {(2, ±2), (3, ±3)}` and all tame characters
   `η : TameDelta p →* ℤ_[p]ˣ`, proves two-way (`↔`) rigid-analytic `sprungLogMatrix`
   primitive-root evaluation equivalence, and proves simultaneous nonvanishing (`V.1 ≠ 0`,
   `V.2 ≠ 0`) and `ℂ_[p]`-linear independence (`exceptional_with_cubic`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungChromaticConjectures

section RationalEulerSection

open Filter Topology Polynomial NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open scoped Classical BigOperators

namespace RationalEuler

open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler

section GlobalMinimalEulerProductAndRecurrence

theorem card_adicCompletionIntegers_rat_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  rw [Nat.card_congr
    (ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).toEquiv]
  exact natCard_residueField_padicInt p.1

instance instNorthcottCardResidueAdicRat :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) where
  finite_le B := by
    let f : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
      fun v ↦ (Rat.HeightOneSpectrum.primesEquiv v).1
    have hf_inj : Function.Injective f :=
      Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    have hset : {v : HeightOneSpectrum (𝓞 ℚ) |
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ B} =
        f ⁻¹' Set.Iic B := by
      ext v
      simp [f, card_adicCompletionIntegers_rat_eq_prime]
    rw [hset]
    exact (Set.finite_Iic B).preimage hf_inj.injOn

theorem dvr_constantCoeff_localPowerSeries
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W_loc : WeierstrassCurve K) :
    (W_loc.localPowerSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, WeierstrassCurve.localPowerSeries,
    PowerSeries.coeff_invOfUnit]
  simp

theorem ratLFunction_isMultiplicative (W : WeierstrassCurve ℚ) :
    ArithmeticFunction.IsMultiplicative W.LFunction := by
  unfold WeierstrassCurve.LFunction
  refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v ↦ ?_
  unfold WeierstrassCurve.localEulerFactor
  refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _
    (dvr_constantCoeff_localPowerSeries _ _)
  rw [card_adicCompletionIntegers_rat_eq_prime]
  exact (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow

theorem ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    W.LFunction (p ^ k) = ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p]).coeff k := by
  let q_fn : HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun v ↦ Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
  let ps_fn : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ :=
    fun v ↦ (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let ef_fn : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ :=
    fun v ↦ ArithmeticFunction.ofPowerSeries (q_fn v) (ps_fn v)
  have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q_fn ps_fn
    (fun v ↦ dvr_constantCoeff_localPowerSeries _ _) (p ^ k)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.1⟩
  have hv₀_prime : Rat.HeightOneSpectrum.primesEquiv v₀ = ⟨p, hp.1⟩ :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp.1⟩
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ S₀
  have hS_ge : S₀ ≤ S := Finset.subset_insert v₀ S₀
  have hprod_eq : (∏ v ∈ S, ef_fn v) (p ^ k) = W.LFunction (p ^ k) := hS₀ S hS_ge
  have hef_other : ∀ {v : HeightOneSpectrum (𝓞 ℚ)}, v ≠ v₀ →
      ∀ {d : ℕ}, d ∣ p ^ k → ef_fn v d = if d = 1 then 1 else 0 := by
    intro v hv_ne d hdvd
    by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl]
      dsimp [ef_fn]
      rw [ArithmeticFunction.ofPowerSeries_apply_one]
      exact dvr_constantCoeff_localPowerSeries _ _
    · rw [ite_eq_right hd1]
      by_cases hd0 : d = 0
      · subst hd0; simp [ef_fn]
      · have hqv_eq : q_fn v = (Rat.HeightOneSpectrum.primesEquiv v).1 :=
          card_adicCompletionIntegers_rat_eq_prime v
        have hqv_prime : (q_fn v).Prime := hqv_eq ▸ (Rat.HeightOneSpectrum.primesEquiv v).2
        have hqv_ne_p : q_fn v ≠ p := by
          intro heq
          apply hv_ne
          apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
          rw [hv₀_prime]
          exact Subtype.ext (hqv_eq.symm.trans heq)
        dsimp [ef_fn]
        rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt,
          Function.extend_apply', Pi.zero_apply]
        rintro ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0; simp at hj; exact hd1 hj.symm
        · have hqv_dvd_d : q_fn v ∣ d := hj ▸ dvd_pow_self (q_fn v) hj0
          have hqv_dvd_p : q_fn v ∣ p := hqv_prime.dvd_of_dvd_pow (dvd_trans hqv_dvd_d hdvd)
          exact hqv_ne_p ((hp.1.eq_one_or_self_of_dvd (q_fn v) hqv_dvd_p).resolve_left
            hqv_prime.ne_one)
  have hfin_other : ∀ (T : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ T →
      ∀ {d : ℕ}, d ∣ p ^ k → (∏ v ∈ T, ef_fn v) d = if d = 1 then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ d _
      by_cases hd1 : d = 1
      · subst hd1; simp
      · rw [Finset.prod_empty, ite_eq_right hd1, ArithmeticFunction.one_apply_ne hd1]
    | @insert v T hv_notMem ih =>
      intro hv₀_notMem d hdvd
      have hv_ne : v ≠ v₀ := fun h ↦ hv₀_notMem (h ▸ Finset.mem_insert_self v T)
      have hv₀_notT : v₀ ∉ T := fun h ↦ hv₀_notMem (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hv_notMem, ArithmeticFunction.mul_apply]
      by_cases hd1 : d = 1
      · subst hd1
        rw [ite_eq_left rfl, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          hef_other hv_ne (one_dvd _), ih hv₀_notT (one_dvd _)]
        simp
      · rw [ite_eq_right hd1]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hmul_ab : ab.1 * ab.2 = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha_dvd : ab.1 ∣ p ^ k := dvd_trans ⟨ab.2, hmul_ab.symm⟩ hdvd
        have hb_dvd : ab.2 ∣ p ^ k := dvd_trans ⟨ab.1, by rw [mul_comm, hmul_ab]⟩ hdvd
        rw [hef_other hv_ne ha_dvd, ih hv₀_notT hb_dvd]
        by_cases ha1 : ab.1 = 1
        · have hb_ne1 : ab.2 ≠ 1 := fun hb1 ↦ hd1 (by rw [← hmul_ab, ha1, hb1, one_mul])
          simp [ha1, hb_ne1]
        · simp [ha1]
  have hv₀_mem : v₀ ∈ S := Finset.mem_insert_self v₀ S₀
  rw [← hprod_eq, ← Finset.mul_prod_erase S ef_fn hv₀_mem, ArithmeticFunction.mul_apply]
  have herase : v₀ ∉ S.erase v₀ := Finset.notMem_erase v₀ S
  have hpair_mem : (p ^ k, 1) ∈ (p ^ k).divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one (p ^ k), (pow_pos hp.1.pos k).ne'⟩
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · rw [hfin_other (S.erase v₀) herase (one_dvd _), ite_eq_left rfl, mul_one]
    have hef_eq : ef_fn v₀ = (W.baseChange ℚ_[p]).localEulerFactor ℤ_[p] := by
      have htr := (localEulerFactor_adicCompletion_eq_padic W v₀).2.2
      have haux : ∀ (q_pr : Nat.Primes), Rat.HeightOneSpectrum.primesEquiv v₀ = q_pr →
          letI : Fact q_pr.1.Prime := ⟨q_pr.2⟩
          ef_fn v₀ = (W.baseChange ℚ_[q_pr.1]).localEulerFactor ℤ_[q_pr.1] := by
        intro q_pr hq
        subst hq
        exact htr.symm
      exact haux ⟨p, hp.1⟩ hv₀_prime
    rw [hef_eq]
    unfold WeierstrassCurve.localEulerFactor
    rw [natCard_residueField_padicInt p, ArithmeticFunction.ofPowerSeries_apply_pow hp.1.one_lt]
  · intro ab hab hne
    have hmul_ab : ab.1 * ab.2 = p ^ k := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hb_dvd : ab.2 ∣ p ^ k := ⟨ab.1, by rw [mul_comm, hmul_ab]⟩
    have hb_ne1 : ab.2 ≠ 1 := by
      intro hb1
      apply hne
      have ha_eq : ab.1 = p ^ k := by rw [← hmul_ab, hb1, mul_one]
      exact Prod.ext ha_eq hb1
    rw [hfin_other (S.erase v₀) herase hb_dvd, ite_eq_right hb_ne1, mul_zero]
  · intro hnot
    exact (hnot hpair_mem).elim

end GlobalMinimalEulerProductAndRecurrence

end RationalEuler

end RationalEulerSection

section EulerBoundsSection

open Finset PowerSeries

namespace EulerBounds

variable {p n k : ℕ} {W : WeierstrassCurve ℚ}

def part (W : WeierstrassCurve ℚ) (p k : ℕ) : ℤ :=
  if h : p.Prime then
    let _ : Fact p.Prime := ⟨h⟩
    coeff k ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p])
  else 1

def Rec (u : ℕ → ℤ) (a q : ℤ) : Prop :=
  u 0 = 1 ∧ u 1 = a ∧ ∀ k, u (k + 2) = a * u (k + 1) - q * u k

lemma rec_inv {a q : ℤ} {f : ℤ⟦X⟧}
    (h : f = 1 - C a * X + C q * X ^ 2) :
    Rec (fun k => coeff k (invOfUnit f 1)) a q := by
  let g := invOfUnit f 1
  have h0 : g * f = 1 := invOfUnit_mul f 1 (by simp [h])
  have h1 : g - g * C a * X + g * C q * X ^ 2 = 1 := by
    rw [h, mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc] at h0
    exact h0
  have hg : constantCoeff g = 1 := by
    simpa using congrArg constantCoeff h1
  have ht : coeff 1 g = a := by
    have hh := congrArg (coeff 1) h1
    rw [map_add, map_sub, coeff_mul_X_pow'] at hh
    simp only [show ¬2 ≤ 1 by decide, ite_false, add_zero] at hh
    rw [show 1 = 0 + 1 by rfl, coeff_succ_mul_X, coeff_zero_eq_constantCoeff_apply,
      map_mul, hg, constantCoeff_C, one_mul] at hh
    simpa [sub_eq_zero] using hh
  refine ⟨by change coeff 0 g = _; rwa [coeff_zero_eq_constantCoeff_apply], ht, ?_⟩
  intro k
  have hh := congrArg (coeff (k + 2)) h1
  rw [map_add, map_sub, coeff_mul_X_pow, coeff_succ_mul_X, coeff_mul_C, coeff_mul_C, coeff_one,
    ite_eq_right (by omega)] at hh
  change coeff (k + 2) g = a * coeff (k + 1) g - q * coeff k g
  linear_combination hh

variable [Fact p.Prime]

lemma part_eq (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] :
    part W p = fun k => coeff k ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p]) := by
  funext k
  exact dite_eq_left (Fact.out : p.Prime)

lemma good (h : HasGoodReductionAt W p) : Rec (part W p) (apTrace W p) p := by
  rw [part_eq, WeierstrassCurve.localPowerSeries]
  apply rec_inv
  unfold HasGoodReductionAt at h
  unfold WeierstrassCurve.localPolynomial
  rw [ite_eq_left h, natCard_residueField_padicInt]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, apTrace]

lemma bad (h : ¬ HasGoodReductionAt W p) :
    ∃ a : ℤ, (a = 0 ∨ a = 1 ∨ a = -1) ∧ Rec (part W p) a 0 := by
  rw [part_eq, WeierstrassCurve.localPowerSeries]
  unfold HasGoodReductionAt at h
  unfold WeierstrassCurve.localPolynomial
  rw [ite_eq_right h]
  split
  · refine ⟨1, Or.inr (Or.inl rfl), rec_inv ?_⟩
    simp
  split
  · refine ⟨-1, Or.inr (Or.inr rfl), rec_inv ?_⟩
    simp
  exact ⟨0, Or.inl rfl, rec_inv (by simp)⟩

lemma part_zero (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : part W p 0 = 1 := by
  by_cases h : HasGoodReductionAt W p
  · exact (good h).1
  obtain ⟨a, _, ha⟩ := bad h
  exact ha.1

omit [Fact p.Prime] in
lemma energy {u : ℕ → ℤ} {a q : ℤ} (h : Rec u a q) (k : ℕ) :
    (u (k + 1)) ^ 2 - a * u (k + 1) * u k + q * (u k) ^ 2 = q ^ (k + 1) := by
  induction k with
  | zero => rw [h.1, h.2.1]; ring
  | succ k ih =>
    rw [h.2.2 k, pow_succ _ (k + 1)]
    linear_combination q * ih

omit [Fact p.Prime] in
lemma estimate {u : ℕ → ℤ} {a q : ℤ} (h : Rec u a q) (ha : a ^ 2 ≤ 4 * q) (k : ℕ) :
    |(u k : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt q) ^ k := by
  have hq : 0 ≤ (q : ℝ) := by exact_mod_cast (by nlinarith : 0 ≤ q)
  have h₀ : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast ha
  let s := Real.sqrt (q : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : s ^ 2 = q := Real.sq_sqrt hq
  have hx : |(a : ℝ)| ≤ 2 * s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, he]
    linarith
  induction k with
  | zero => simp [h.1]
  | succ k ih =>
    have ht : (u (k + 1) : ℝ) ^ 2 - a * (u (k + 1) : ℝ) * u k + q * (u k : ℝ) ^ 2 =
        (q : ℝ) ^ (k + 1) := by
      exact_mod_cast energy h k
    have hl : |2 * (u (k + 1) : ℝ) - (a : ℝ) * u k| ≤ 2 * s ^ (k + 1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs, mul_pow 2, ← pow_mul, mul_comm (k + 1) 2, pow_mul, he]
      have hq0 := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (u k : ℝ))
      nlinarith
    have hm : |(a : ℝ) * u k| ≤ 2 * s * ((k + 1 : ℝ) * s ^ k) := by
      rw [abs_mul]
      exact mul_le_mul hx ih (abs_nonneg _) (by positivity)
    have hsum := (abs_add_le (2 * (u (k + 1) : ℝ) - (a : ℝ) * u k) ((a : ℝ) * u k)).trans
      (add_le_add hl hm)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ] at hsum
    change |(u (k + 1) : ℝ)| ≤ ((↑(k + 1 : ℕ) : ℝ) + 1) * s ^ (k + 1)
    rw [Nat.cast_succ, pow_succ]
    linarith

lemma part_bound (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    |(part W p k : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k := by
  by_cases h : HasGoodReductionAt W p
  · simpa using estimate (good h) (apTrace_sq_le_four_mul_prime _ _ h) k
  obtain ⟨a, ha, hr⟩ := bad h
  have hl : |(part W p k : ℝ)| ≤ 1 := by
    have hb (i : ℕ) : part W p i ∈ ({-1, 0, 1} : Set ℤ) := by
      induction i using Nat.twoStepInduction with
      | zero => simp [hr.1]
      | one => simp [hr.2.1]; rcases ha with rfl | rfl | rfl <;> simp
      | more i _ ih =>
        rw [hr.2.2]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
        rcases ha with rfl | rfl | rfl <;> rcases ih with hi | hi | hi <;> simp [hi]
    have he := hb k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he | he <;> simp [he]
  apply hl.trans
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  exact one_le_mul_of_one_le_of_one_le (by simp)
    (one_le_pow₀ (Real.one_le_sqrt.mpr hp))

omit [Fact p.Prime] in
lemma divisor_local (hp : 2 ≤ p) (k : ℕ) :
    (k + 1) ^ 8 ≤ (if p < 256 then 8 else 1) ^ 8 * p ^ k := by
  split
  · have h : k + 1 ≤ 8 * 2 ^ (k / 8) := by
      have h0 := Nat.lt_two_pow_self (n := k / 8)
      omega
    apply (Nat.pow_le_pow_left h 8).trans
    rw [mul_pow, ← pow_mul]
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_right (by decide) (show k / 8 * 8 ≤ k by omega)).trans
      (Nat.pow_le_pow_left hp _)
  · rename_i h
    rw [one_pow, one_mul]
    have he : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    apply (Nat.pow_le_pow_left he 8).trans
    rw [← pow_mul, mul_comm k 8, pow_mul]
    exact Nat.pow_le_pow_left (show 2 ^ 8 ≤ p by omega) k

def weight (p : ℕ) : ℝ := if p < 256 then 8 else 1

lemma part_eighth (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    |(part W p k : ℝ)| ^ 8 ≤ (weight p) ^ 8 * ((p : ℝ) ^ k) ^ 5 := by
  have h0 : ((k : ℝ) + 1) ^ 8 ≤ (weight p) ^ 8 * (p : ℝ) ^ k := by
    have h := divisor_local (Fact.out : p.Prime).two_le k
    unfold weight
    split <;> rename_i ht <;> simp only [ht, ite_true, ite_false] at h <;> exact_mod_cast h
  have hs : (Real.sqrt (p : ℝ) ^ k) ^ 8 = ((p : ℝ) ^ k) ^ 4 := by
    rw [show 8 = 2 * 4 by decide, pow_mul, ← pow_mul (Real.sqrt (p : ℝ)) k 2,
      mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ((k + 1 : ℝ) * Real.sqrt p ^ k) ^ 8 :=
      pow_le_pow_left₀ (abs_nonneg _) (part_bound W p k) _
    _ = ((k : ℝ) + 1) ^ 8 * ((p : ℝ) ^ k) ^ 4 := by rw [mul_pow, hs]
    _ ≤ (weight p) ^ 8 * (p : ℝ) ^ k * ((p : ℝ) ^ k) ^ 4 :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    _ = _ := by ring

lemma weights (S : Finset ℕ) : ∏ p ∈ S, weight p ≤ (8 : ℝ) ^ 256 := by
  have he : ∏ p ∈ S, weight p = ∏ p ∈ S.filter (· < 256), (8 : ℝ) := by
    rw [Finset.prod_filter]
    rfl
  have hs : S.filter (· < 256) ⊆ range 256 :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  rw [he, Finset.prod_const]
  exact pow_le_pow_right₀ (by norm_num) ((card_le_card hs).trans (by rw [card_range]))

def globalCoeff (W : WeierstrassCurve ℚ) (n : ℕ) : ℤ :=
  ∏ q ∈ n.primeFactors, part W q (n.factorization q)

theorem bound (W : WeierstrassCurve ℚ) {n : ℕ} (hn : n ≠ 0) :
    |(globalCoeff W n : ℝ)| ^ 8 ≤ ((8 : ℝ) ^ 256) ^ 8 * (n : ℝ) ^ 5 := by
  have he : ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have hw : 0 ≤ ∏ p ∈ n.primeFactors, weight p :=
    Finset.prod_nonneg (fun i _ => by unfold weight; split <;> norm_num)
  rw [globalCoeff, Int.cast_prod, Finset.abs_prod, ← Finset.prod_pow]
  apply le_trans (b := ∏ q ∈ n.primeFactors, (weight q) ^ 8 * ((q : ℝ) ^ (n.factorization q)) ^ 5)
  · apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro q hq
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    exact part_eighth W q _
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow, he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw (weights _) 8) (by positivity)

def away (W : WeierstrassCurve ℚ) (p n : ℕ) : ℤ :=
  ∏ q ∈ n.primeFactors.erase p, part W q (n.factorization q)

lemma decompose (W : WeierstrassCurve ℚ) (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    globalCoeff W n = part W p (n.factorization p) * away W p n := by
  unfold globalCoeff away
  by_cases hp : p ∣ n
  · exact (Finset.mul_prod_erase _ (fun q => part W q (n.factorization q))
      (Nat.mem_primeFactors.mpr ⟨Fact.out, hp, hn⟩)).symm
  rw [Nat.factorization_eq_zero_of_not_dvd hp, part_zero, one_mul,
    Finset.erase_eq_of_notMem (fun hm => hp (Nat.mem_primeFactors.mp hm).2.1)]

lemma away_mul (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    away W p (p * n) = away W p n := by
  have hp := (Fact.out : p.Prime)
  have hs : (p * n).primeFactors.erase p = n.primeFactors.erase p := by
    rw [Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors, Finset.singleton_union]
    ext q
    simp
  unfold away
  rw [hs]
  apply Finset.prod_congr rfl
  intro q hq
  have hqp := (Finset.mem_erase.mp hq).1
  rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply, hp.factorization,
    Finsupp.single_eq_of_ne hqp, zero_add]

lemma val_mul (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    (p * n).factorization p = n.factorization p + 1 := by
  have hp := (Fact.out : p.Prime)
  rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply, hp.factorization_self, add_comm]

theorem relation (h : HasGoodReductionAt W p) (hn : n ≠ 0) :
    globalCoeff W (p * n) = apTrace W p * globalCoeff W n -
      if p ∣ n then (p : ℤ) * globalCoeff W (n / p) else 0 := by
  have hp := (Fact.out : p.Prime)
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hn
    rw [Nat.mul_div_cancel_left _ hp.pos, decompose W p _ (mul_ne_zero hp.ne_zero hn),
      decompose W p _ hn, decompose W p _ hm, away_mul W p hn, away_mul W p hm,
      val_mul p hn, val_mul p hm, (good h).2.2]
    ring
  rw [ite_eq_right hd, sub_zero, decompose W p _ (mul_ne_zero hp.ne_zero hn), decompose W p _ hn,
    away_mul W p hn, val_mul p hn, Nat.factorization_eq_zero_of_not_dvd hd,
    part_zero, one_mul, (good h).2.1]

open FrickeForms FrickeInterpolation SplitSymbol HeckeTrace UpperHalfPlane

variable {N : ℕ} {f : S2 N} {w e : ℂ}

def Matches (W : WeierstrassCurve ℚ) (f : S2 N) : Prop :=
  ∀ j : ℕ, j ≠ 0 → PowerSeries.coeff j (qExpansion 1 f) = (globalCoeff W j : ℂ)

lemma Matches.coeff (h : Matches W f) (n : ℕ) :
    coeffs f n = (globalCoeff W (n + 1) : ℂ) / (↑(n + 1 : ℕ) : ℂ) := by
  unfold coeffs
  rw [h _ (Nat.succ_ne_zero n), Nat.cast_succ]

lemma Matches.growth (h : Matches W f) : Coeff (coeffs f) ((8 : ℝ) ^ 256) := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [h.coeff]
    simp [globalCoeff]
  intro n
  have hh := bound W (Nat.succ_ne_zero n)
  rw [h.coeff, norm_div, Complex.norm_natCast, Complex.norm_intCast,
    ← Nat.cast_succ, div_pow, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [mul_assoc, ← pow_add]

lemma Matches.padded (h : Matches W f) {j : ℕ} (hj : j ≠ 0) :
    pad (coeffs f) j = (globalCoeff W j : ℂ) / (j : ℂ) := by
  cases j with
  | zero => exact (hj rfl).elim
  | succ j => exact h.coeff j

lemma Matches.at_good (h : Matches W f) (hg : HasGoodReductionAt W p) :
    Hecke p (apTrace W p) (coeffs f) := by
  intro k
  by_cases hk : k = 0
  · simp [hk, pad]
  have hp := (Fact.out : p.Prime)
  have h0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [h.padded (mul_ne_zero hp.ne_zero hk), h.padded hk, Nat.cast_mul,
    relation hg hk]
  by_cases hd : p ∣ k
  · have he := Nat.mul_div_cancel' hd
    have hd0 : k / p ≠ 0 := right_ne_zero_of_mul (show p * (k / p) ≠ 0 by rwa [he])
    rw [ite_eq_left hd, ite_eq_left hd, h.padded hd0]
    push_cast
    have hh : (k : ℂ) = p * (↑(k / p) : ℂ) := by exact_mod_cast he.symm
    rw [hh]
    have h2 : (↑(k / p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    field_simp
  rw [ite_eq_right hd, ite_eq_right hd]
  push_cast
  field_simp
  simp

open CuspSigned PeriodLift

variable [NeZero N]

theorem elliptic_with_cubic (h : Matches W f) (hf : Fricke f w) (hw : Sign w) (he : Sign e)
    (hN : ¬ p ∣ N) (hss : HasGoodSupersingularReductionAt W p)
    (hn : apTrace W p ≠ 0) (ι : ℂ →+* ℂ_[p]) :
    let c := if p = 2 then 2 else 1
    let F := cuspTable p (coeffs f) (kappa N) w e N (1 + p ^ c) c
    ∃ V : SeriesPair p,
      Interpolation F ι (apTrace W p) V ∧
      (∀ U, Interpolation F ι (apTrace W p) U → U = V) ∧
      V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
      ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
        C c₁ * V.1 + C c₂ * V.2 ≠ 0 := by
  have hp : FrickeInterpolation.Small p (if p = 2 then 2 else 1) := by
    rcases nonzero_supersingular_trace_classification _ _ hss hn with h' | h' <;>
      simp [FrickeInterpolation.Small, h'.1]
  exact CuspSigned.signed_with_cubic hp (canonical hp) hf h.growth
    hw he hN (h.at_good hss.1) hss.2 hn ι

end EulerBounds

end EulerBoundsSection

section WeierstrassSignedSection

open Finset PowerSeries Matrix RationalEuler EulerBounds UpperHalfPlane
open FrickeForms FrickeInterpolation CuspSigned PeriodLift

namespace WeierstrassSigned

variable {p N n : ℕ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
open scoped Classical

theorem local_product (W : WeierstrassCurve ℚ) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    W.LFunction n = globalCoeff W n := by
  rw [(ratLFunction_isMultiplicative W).multiplicative_factorization _ hn]
  apply Finset.prod_congr n.support_factorization
  intro q hq
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  rw [part_eq]
  exact ratLFunction_prime_pow_eq_padic_localPowerSeries_coeff W q _

private lemma units_zmod4_eq_one_or_neg_one : ∀ u : (ZMod 4)ˣ, u = 1 ∨ u = -1 := by
  decide

private lemma units_zmod3_eq_one_or_neg_one : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by
  decide

def fromCurve (W : WeierstrassCurve ℚ) (n : ℕ) : ℂ :=
  (W.LFunction (n + 1) : ℂ) / ((n : ℂ) + 1)

variable [Fact p.Prime]

def tame (η : TameDelta p →* ℤ_[p]ˣ) : ℂ := if η (-1) = 1 then 1 else -1

lemma tame_sign (η : TameDelta p →* ℤ_[p]ˣ) : Sign (tame η) := by
  unfold tame
  split <;> simp [Sign]

/-- At `p ∈ {2, 3}`, `TameDelta p` has order `2` and consists strictly of `{1, -1}`, so every tame
character `η : TameDelta p →* G` is uniquely determined by `η (-1)`. -/
lemma tameDelta_eq_one_or_neg_one {W : WeierstrassCurve ℚ}
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    (u : TameDelta p) : u = 1 ∨ u = -1 := by
  rcases nonzero_supersingular_trace_classification W p hss hne with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact units_zmod4_eq_one_or_neg_one u
  · exact units_zmod3_eq_one_or_neg_one u

def symbols (W : WeierstrassCurve ℚ) (N : ℕ) (w : ℂ)
    (η : TameDelta p →* ℤ_[p]ˣ) : Table p ℂ :=
  let c := if p = 2 then 2 else 1
  cuspTable p (fromCurve W) (kappa N) w (tame η) N (1 + p ^ c) c

variable [NeZero N] {f : S2 N} {w : ℂ}

/-- Internal elliptic-curve bridge lemma connecting `W.LFunction` and a matching weight-2 Fricke
cusp form `f : CuspForm (Gamma0 N) 2` (`¬ p ∣ N`) to `CuspSigned.signed_with_cubic` and
`rigid_sprungLogMatrix_bounded_interpolation_iff`. -/
theorem exceptional_with_cubic
    (hg : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0) (hN : ¬ p ∣ N)
    (hw : Sign w) (hf : Fricke f w)
    (hm : ∀ j : ℕ, j ≠ 0 → PowerSeries.coeff j (qExpansion 1 f) = (W.LFunction j : ℂ))
    (η : TameDelta p →* ℤ_[p]ˣ) (ι : ℂ →+* ℂ_[p]) :
    ∃ V : SeriesPair p,
      Interpolation (symbols W N w η) ι (apTrace W p) V ∧
      (∀ U, Interpolation (symbols W N w η) ι (apTrace W p) U → U = V) ∧
      (∀ (α β : ℂ_[p]), α + β = (apTrace W p : ℂ_[p]) → α * β = (p : ℂ_[p]) → α ≠ β →
        (Interpolation (symbols W N w η) ι (apTrace W p) V ↔
          ∃ hB : CuspSigned.Bounded V,
            ∀ (m : ℕ) (v : ZMod (p ^ (m + 1))) (hv : IsUnit v),
              let hs := SignedReciprocity.root_small
                (((FrickeInterpolation.root_char v hv).map_of_injective ι.injective).pow_eq_one)
              ![evalDiscHom hs (boundedFirstToDisc hB),
                  evalDiscHom hs (boundedSecondToDisc hB)] ᵥ*
                  (sprungLogMatrix ℂ_[p] p (apTrace W p) (Fact.out : p.Prime)
                    (padicComplex_norm_p p) hg.2 α β).map (evalDiscHom hs) =
                ![(α⁻¹) ^ (m + 1 + sprungCExp p) *
                    ι (FrickeInterpolation.dft (symbols W N w η (m + 1)) v),
                  (β⁻¹) ^ (m + 1 + sprungCExp p) *
                    ι (FrickeInterpolation.dft (symbols W N w η (m + 1)) v)])) ∧
      V.1 ≠ 0 ∧ V.2 ≠ 0 ∧
      ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
        C c₁ * V.1 + C c₂ * V.2 ≠ 0 := by
  have hm' : Matches W f := fun j hj => by rw [hm j hj, local_product W hj]
  have hF : fromCurve W = coeffs f := by
    funext j
    rw [fromCurve, coeffs, hm _ (Nat.succ_ne_zero j)]
  have hsym : symbols W N w η =
      cuspTable p (coeffs f) (kappa N) w (tame η) N
        (1 + p ^ (if p = 2 then 2 else 1)) (if p = 2 then 2 else 1) := by
    unfold symbols
    rw [hF]
  obtain ⟨V, hV, hU, h1, h2, hlin⟩ :=
    elliptic_with_cubic hm' hf hw (tame_sign η) hN hg hne ι
  rw [← hsym] at hV hU
  refine ⟨V, hV, hU, ?_, h1, h2, hlin⟩
  intro α β hsum hprod hdiff
  exact rigid_sprungLogMatrix_bounded_interpolation_iff hg.2 hsum hprod hdiff

end WeierstrassSigned

end WeierstrassSignedSection

end TruthMines.SprungChromaticConjectures
end
