module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEuler
public import TruthMines.Core.NumberTheory.Arith.Local.PadicResidue

/-!
# Rational elliptic L-function coefficients

The canonical Mathlib arithmetic function of a rational Weierstrass curve
is multiplicative. At each prime power of an elliptic curve its coefficient
is that of the inverse local polynomial over the p-adic integers. These
are the original unconditional proofs from the Sprung bridge.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler

open TruthMines.Core.NumberTheory.Arith.Local (natCard_residueField_padicInt)
open Filter Topology Polynomial NumberField
open WeierstrassCurve WeierstrassCurve.Affine
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero Multiplicative
open scoped Classical BigOperators

/-- The residue cardinality at a finite place of ℚ is its corresponding prime. -/
theorem card_adicCompletionIntegers_rat_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.1.Prime := ⟨p.2⟩
  rw [Nat.card_congr
    (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).toEquiv]
  exact natCard_residueField_padicInt p.1

private theorem card_adicCompletionIntegers_rat_eq_absNorm
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      v.asIdeal.absNorm := by
  rw [card_adicCompletionIntegers_rat_eq_prime]
  let p := Rat.HeightOneSpectrum.natGenerator v
  let J : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  let e := Ideal.quotientEquiv v.asIdeal J (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (Rat.HeightOneSpectrum.span_natGenerator v)
  change p = v.asIdeal.absNorm
  calc
    p = J.absNorm := by simp [J, Ideal.absNorm_span_singleton, Algebra.norm_self]
    _ = v.asIdeal.absNorm := by
      simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact Nat.card_congr e.toEquiv.symm

instance instNorthcottCardResidueAdicRat :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  simpa only [card_adicCompletionIntegers_rat_eq_absNorm] using
    (inferInstance : Northcott fun v : HeightOneSpectrum (𝓞 ℚ) ↦ v.asIdeal.absNorm)

/-- The inverse local Euler polynomial has constant coefficient one. -/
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

end TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
