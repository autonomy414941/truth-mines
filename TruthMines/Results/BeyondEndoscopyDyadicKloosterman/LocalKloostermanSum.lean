-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.GlobalKloostermanFactorization
import Mathlib.Tactic.Ring

/-! Exact periodicity and CRT factorization of the local sign sums in
their actual nonsplit dyadic modulus. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsDiscreteValuationRing IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open WithZeroMulInt WithZero
open scoped Classical WithZero
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K:Type}[Field K][NumberField K] (v:FinPlace K)

theorem local_four_ideal {p:LocalIntegers v}(hp:Irreducible p):
    Ideal.span {(4:LocalIntegers v)}=(maximalIdeal (LocalIntegers v))^fourExponent v:=by
  let hv:=HeightOneSpectrum.adicCompletionIntegers.integers K v
  have E:Valued.v (locMap v (4:LocalIntegers v))=Valued.v (locMap v (p^fourExponent v)):=by
    have H:=adic_integer_global_value v (4:𝓞 K)
    rw [map_ofNat,v.intValuation_eq_exp_neg_multiplicity (by norm_num : (4:𝓞 K)≠0)] at H
    unfold locMap
    rw [map_pow,map_pow,adic_integer_uniformizer_value v hp,←exp_nsmul]
    simpa [fourExponent,nsmul_eq_mul] using H
  rw [hp.maximalIdeal_eq,Ideal.span_singleton_pow]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_span_singleton]
    exact hv.dvd_of_le E.le
  · rw [Ideal.span_singleton_le_span_singleton]
    exact hv.dvd_of_le E.ge

private theorem local_term_periodic_forward {p μ μ' c:LocalIntegers v}
    (hp:Irreducible p)(r ν:ℕ){t:LocalIntegers v}
    (h:μ'-μ=4*p^(ν+2*r)*t)
    (hC:LocalOverorder v p (quadDisc μ c) r):
    LocalOverorder v p (quadDisc μ' c) r∧
      localHilbertTerm v p (quadDisc μ' c) r ν=localHilbertTerm v p (quadDisc μ c) r ν:=by
  obtain ⟨β,hβ,hB⟩:=hC
  let T:=t*(μ'+μ)
  let γ:=β+4*p^ν*T
  have hγ:quadDisc μ' c=p^(2*r)*γ:=by
    unfold γ T
    have E:quadDisc μ' c=quadDisc μ c+(μ'-μ)*(μ'+μ):=by unfold quadDisc;ring
    rw [E,hβ,h,pow_add]
    ring
  have hG:SquareModFour γ:=by
    unfold γ
    rw [mul_assoc 4 _ T]
    exact hB.add_four _
  have hC':LocalOverorder v p (quadDisc μ' c) r:=⟨γ,hγ,hG⟩
  refine ⟨hC',?_⟩
  unfold localHilbertTerm
  rw [ite_eq_left hC',ite_eq_left ⟨β,hβ,hB⟩,hγ,hβ]
  have hp0:locMap v p≠0:=by simpa [locMap] using hp.ne_zero
  simp only [map_pow,map_mul]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hp0),mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
  by_cases H:ν=0
  · simp [H]
  have hn:ν=1+(ν-1):=by omega
  have powEq:p^ν=p*p^(ν-1):=by
    calc
      _=p^(1+(ν-1)):=congrArg (fun n:ℕ=>p^n) hn
      _=_:=by rw [pow_add,pow_one]
  have e:γ=((1:(LocalIntegers v)ˣ):LocalIntegers v)^2*(β+4*p*(p^(ν-1)*T)):=by
    unfold γ
    rw [powEq]
    simp only [Units.val_one,one_pow,one_mul]
    ring
  have S:=restrictedHilbertSymbol_shift v hp hp hB 1 (p^(ν-1)*T)
  rw [←e] at S
  exact congrArg (fun z:ℤ=>z^ν) S

theorem local_term_congr {p μ μ' c:LocalIntegers v}(hp:Irreducible p)(r ν:ℕ)
    (h:μ'-μ∈(maximalIdeal (LocalIntegers v))^(fourExponent v+ν+2*r)):
    localHilbertTerm v p (quadDisc μ' c) r ν=localHilbertTerm v p (quadDisc μ c) r ν:=by
  have hdiv:(4:LocalIntegers v)∣p^fourExponent v:=by
    rw [←Ideal.mem_span_singleton,local_four_ideal v hp,hp.maximalIdeal_eq,
      Ideal.span_singleton_pow]
    exact Ideal.subset_span rfl
  obtain ⟨u,hu⟩:=hdiv
  rw [hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  obtain ⟨z,hz⟩:=h
  have eq:μ'-μ=4*p^(ν+2*r)*(u*z):=by
    rw [hz,show fourExponent v+ν+2*r=fourExponent v+(ν+2*r) by omega,pow_add,hu]
    ring
  by_cases C:LocalOverorder v p (quadDisc μ c) r
  · exact (local_term_periodic_forward v hp r ν eq C).2
  · have C':¬LocalOverorder v p (quadDisc μ' c) r:=by
      intro H
      apply C
      have E:μ-μ'=4*p^(ν+2*r)*(-(u*z)):=by linear_combination -eq
      exact (local_term_periodic_forward v hp r ν E H).1
    unfold localHilbertTerm
    rw [ite_eq_right C,ite_eq_right C']

abbrev LocalModQuot (r ν:ℕ):Type _:=PowQuot (LocalIntegers v) (fourExponent v+ν+2*r)

def localKloostermanSum (p c:LocalIntegers v)(r ν:ℕ):ℤ:=
  ∑' x:LocalModQuot v r ν,
    localHilbertTerm v p (quadDisc (powRep _ x) c) r ν

theorem localKloostermanSum_zero (p c:LocalIntegers v):
    localKloostermanSum v p c 0 0=(v.asIdeal.absNorm:ℤ)^fourExponent v:=by
  let :Finite (LocalModQuot v 0 0):=powQuot_finite _ _
  let :=Fintype.ofFinite (LocalModQuot v 0 0)
  unfold localKloostermanSum
  simp_rw [localHilbertTerm_zero v p _ (quadDisc_squareModFour v _ c),pow_zero]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ]
  norm_cast
  rw [←Nat.card_eq_fintype_card,card_quot_maxIdeal_pow,local_residueCard]
  simp

def completedKloostermanCRT {a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥):
    (𝓞 K⧸beKloostermanModulus a d)≃+*
      ∀ v:(idealExponents (beKloostermanModulus a d)).support,
        LocalModQuot v.1 (multiplicity v.1.asIdeal d) (multiplicity v.1.asIdeal a):=
  (completionResidueCRT (kloostermanModulus_ne_bot ha hd)).trans
    (RingEquiv.piCongrRight fun v=>Ideal.quotEquivOfEq (by rw [kloostermanModulus_exponents ha hd]))

theorem completedKloostermanCRT_mk {a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥)
    (μ:𝓞 K)(v:(idealExponents (beKloostermanModulus a d)).support):
    completedKloostermanCRT ha hd (Ideal.Quotient.mk _ μ) v=
      Ideal.Quotient.mk _ (algebraMap (𝓞 K) (LocalIntegers v.1) μ):=by
  unfold completedKloostermanCRT
  rw [RingEquiv.trans_apply]
  change Ideal.quotEquivOfEq (by rw [kloostermanModulus_exponents ha hd]) (completionResidueCRT (kloostermanModulus_ne_bot ha hd)
    (Ideal.Quotient.mk _ μ) v)=_
  rw [completionResidueCRT_mk]
  rfl

theorem beSum_eq_local_product (p:∀ v:FinPlace K,LocalIntegers v)(hp:IsUniformizerFamily p)
    (rep:∀ I:Ideal (𝓞 K),(𝓞 K⧸I)→𝓞 K)(hrep:IsCosetSection rep)
    (c:𝓞 K){a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥):
    beKloostermanSum p rep c a d=
      ∏ v∈(idealExponents (beKloostermanModulus a d)).support,
        localKloostermanSum v (p v) (algebraMap (𝓞 K) (LocalIntegers v) c)
          (multiplicity v.asIdeal d) (multiplicity v.asIdeal a):=by
  let M:=beKloostermanModulus a d
  let s:Finset (FinPlace K):=(idealExponents M).support
  let e:=completedKloostermanCRT ha hd
  let f(w:s)(x:LocalModQuot w.1 (multiplicity w.1.asIdeal d) (multiplicity w.1.asIdeal a)):ℤ:=
    localHilbertTerm w.1 (p w.1)
      (quadDisc (powRep _ x) (algebraMap (𝓞 K) (LocalIntegers w.1) c))
      (multiplicity w.1.asIdeal d) (multiplicity w.1.asIdeal a)
  have point(x:𝓞 K⧸M):
      beKloostermanSummand p c a d (rep M x)=∏ w:s,f w (e x w):=by
    rw [beSummand_eq_local_product p hp c ha hd,←Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro w _
    have eq:Ideal.Quotient.mk _ (powRep _ (e x w))=
        Ideal.Quotient.mk _ (algebraMap (𝓞 K) (LocalIntegers w.1) (rep M x)):=
      (powRep_spec _ _).trans (by rw [←completedKloostermanCRT_mk ha hd,hrep])
    have H:=Ideal.Quotient.eq.mp eq
    exact (local_term_congr w.1 (uniformizer_irreducible (hp w.1)) _ _ H).symm
  let :Finite (𝓞 K⧸M):=Ring.HasFiniteQuotients.finiteQuotient (kloostermanModulus_ne_bot ha hd)
  let :=Fintype.ofFinite (𝓞 K⧸M)
  let (w:s):=powQuot_finite (LocalIntegers w.1) (fourExponent w.1+
    multiplicity w.1.asIdeal a+2*multiplicity w.1.asIdeal d)
  let (w:s):=Fintype.ofFinite (LocalModQuot w.1 (multiplicity w.1.asIdeal d) (multiplicity w.1.asIdeal a))
  unfold beKloostermanSum
  calc
    _=∑' x:𝓞 K⧸M,∏ w:s,f w (e x w):=tsum_congr point
    _=∑' b:∀ w:s,LocalModQuot w.1 (multiplicity w.1.asIdeal d) (multiplicity w.1.asIdeal a),
        ∏ w:s,f w (b w):=e.toEquiv.tsum_eq (fun (b:∀ w:s,LocalModQuot w.1 (multiplicity w.1.asIdeal d) (multiplicity w.1.asIdeal a))=>∏ w:s,f w (b w))
    _=∏ w:s,∑' x,f w x:=by
      simp_rw [tsum_fintype]
      exact (Fintype.prod_sum f).symm
    _=_:=by
      change (∏ w:s,localKloostermanSum w.1 (p w.1) (algebraMap (𝓞 K) (LocalIntegers w.1) c)
        (multiplicity w.1.asIdeal d) (multiplicity w.1.asIdeal a))=_
      exact Finset.prod_coe_sort s (fun v:FinPlace K=>localKloostermanSum v (p v)
        (algebraMap (𝓞 K) (LocalIntegers v) c) (multiplicity v.asIdeal d) (multiplicity v.asIdeal a))

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
