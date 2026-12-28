-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicPlaces
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Tactic.Ring

/-! Comparison of global prime powers with the actual integral adic
completion, using the valuation normalization of a uniformizer. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsDiscreteValuationRing IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open WithZeroMulInt WithZero
open scoped Classical WithZero
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K:Type*} [Field K] [NumberField K]
abbrev LocalIntegers (v:FinPlace K):=v.adicCompletionIntegers K
abbrev LocalField (v:FinPlace K):=v.adicCompletion K

theorem adic_integer_global_value (v:FinPlace K)(a:𝓞 K):
    Valued.v (algebraMap (LocalIntegers v) (LocalField v)
      (algebraMap (𝓞 K) (LocalIntegers v) a))=v.intValuation a:=by
  exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K a)).trans
    (HeightOneSpectrum.valuation_of_algebraMap v a)

theorem adic_integer_uniformizer_value (v:FinPlace K){p:LocalIntegers v}(hp:Irreducible p):
    Valued.v (algebraMap (LocalIntegers v) (LocalField v) p)=exp (-1:ℤ):=by
  let V:Valuation (LocalField v) ℤᵐ⁰:=Valued.v
  let hv:=HeightOneSpectrum.adicCompletionIntegers.integers K v
  obtain ⟨a,ha⟩:=v.intValuation_exists_uniformizer
  let A:LocalIntegers v:=algebraMap (𝓞 K) (LocalIntegers v) a
  have hA:V (algebraMap (LocalIntegers v) (LocalField v) A)=exp (-1:ℤ):=
    (adic_integer_global_value v a).trans ha
  have hp_le:V (algebraMap (LocalIntegers v) (LocalField v) p)≤exp (-1:ℤ):=by
    apply (lt_mul_exp_iff_le (show exp (-1:ℤ)≠0 from exp_ne_zero)).1
    rw [←exp_add,neg_add_cancel,exp_zero]
    exact hv.valuation_irreducible_lt_one hp
  have d:A∣p:=hv.dvd_of_le (hA.symm ▸ hp_le)
  obtain ⟨b,hb⟩:=d
  have nA:¬IsUnit A:=by
    intro h
    have H:=hv.one_of_isUnit h
    change V (algebraMap (LocalIntegers v) (LocalField v) A)=1 at H
    rw [hA,←exp_zero] at H
    exact (by decide:(-1:ℤ)≠0) (exp_inj.mp H)
  have ub:IsUnit b:=(hp.isUnit_or_isUnit hb).resolve_left nA
  change V (algebraMap (LocalIntegers v) (LocalField v) p)=_
  rw [hb,map_mul,V.map_mul,hA,hv.one_of_isUnit ub,mul_one]

theorem adic_pow_dvd_global_iff (v:FinPlace K){p:LocalIntegers v}(hp:Irreducible p)
    (a:𝓞 K)(n:ℕ):
    p^n∣algebraMap (𝓞 K) (LocalIntegers v) a ↔ a∈v.asIdeal^n:=by
  let hv:=HeightOneSpectrum.adicCompletionIntegers.integers K v
  rw [hv.dvd_iff_le]
  rw [adic_integer_global_value,map_pow,map_pow,
    adic_integer_uniformizer_value v hp,←exp_nsmul,show n • (-1:ℤ)=-(n:ℤ) by simp]
  exact v.intValuation_le_pow_iff_mem a n

theorem adic_global_two_unit (v:FinPlace K)
    (h:(2:𝓞 K)∉v.asIdeal):IsUnit (2:LocalIntegers v):=by
  let hv:=HeightOneSpectrum.adicCompletionIntegers.integers K v
  apply hv.isUnit_iff_valuation_eq_one.2
  rw [←map_ofNat (algebraMap (𝓞 K) (LocalIntegers v)) 2,adic_integer_global_value]
  exact (v.intValuation_eq_one_iff_mem_primeCompl (2:𝓞 K)).2 h

theorem mem_prime_pow_of_mem_ideal (v:FinPlace K){I:Ideal (𝓞 K)}(hI:I≠⊥){a:𝓞 K}
    (ha:a∈I):a∈v.asIdeal^multiplicity v.asIdeal I:=by
  have hf:FiniteMultiplicity v.asIdeal I:=FiniteMultiplicity.of_prime_left v.prime hI
  have hd:v.asIdeal^multiplicity v.asIdeal I∣I:=(hf.pow_dvd_iff_le_multiplicity).2 le_rfl
  exact (Ideal.dvd_iff_le.mp hd) ha

/-- A global coset difference lifts to precisely the local modulus
used in the restricted Kloosterman sum. -/
theorem adic_congruence_difference (v:FinPlace K){p:LocalIntegers v}(hp:Irreducible p)
    {a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥)
    {x y:𝓞 K}(h:y-x∈beKloostermanModulus a d):
    ∃ t:LocalIntegers v,
      algebraMap (𝓞 K) (LocalIntegers v) (y-x)=
        4*p^(multiplicity v.asIdeal a+2*multiplicity v.asIdeal d)*t:=by
  unfold beKloostermanModulus at h
  rw [mul_assoc,Ideal.mem_span_singleton_mul] at h
  obtain ⟨z,hz,hzz⟩:=h
  have fA:FiniteMultiplicity v.asIdeal a:=FiniteMultiplicity.of_prime_left v.prime ha
  have fD:FiniteMultiplicity v.asIdeal d:=FiniteMultiplicity.of_prime_left v.prime hd
  have eA:v.asIdeal^multiplicity v.asIdeal a∣a:=(fA.pow_dvd_iff_le_multiplicity).2 le_rfl
  have eD:v.asIdeal^multiplicity v.asIdeal d∣d:=(fD.pow_dvd_iff_le_multiplicity).2 le_rfl
  have e:v.asIdeal^(multiplicity v.asIdeal a+2*multiplicity v.asIdeal d)∣a*d^2:=by
    rw [pow_add,mul_comm 2 _,pow_mul]
    exact mul_dvd_mul eA (pow_dvd_pow_of_dvd eD 2)
  obtain ⟨t,ht⟩:=(adic_pow_dvd_global_iff v hp z _).2 ((Ideal.dvd_iff_le.mp e) hz)
  refine ⟨t,?_⟩
  rw [←hzz,map_mul,map_ofNat,ht]
  ring

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
