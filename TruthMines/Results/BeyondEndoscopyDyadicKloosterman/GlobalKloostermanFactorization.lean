-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.PointwiseQuadraticBridge
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.IdealZetaCompletionComparison
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicSummandInvariance
import Mathlib.Tactic.Ring

/-! Global modified-Hilbert-symbol summands factor at the actual
completion integer rings. The corrected dyadic condition is kept at
each place, including powers of two in its modulus. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsDiscreteValuationRing IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K:Type}[Field K][NumberField K]

def fourExponent (v:FinPlace K):ℕ:=multiplicity v.asIdeal (Ideal.span {(4:𝓞 K)})

theorem fourIdeal_ne_bot (K:Type)[Field K][NumberField K]:
    Ideal.span {(4:𝓞 K)}≠⊥:=by simp

theorem kloostermanModulus_ne_bot {a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥):
    beKloostermanModulus a d≠⊥:=by
  unfold beKloostermanModulus
  exact mul_ne_zero (mul_ne_zero (fourIdeal_ne_bot K) ha) (pow_ne_zero _ hd)

theorem squareIdeal_exponents {d:Ideal (𝓞 K)}(hd:d≠⊥)(v:FinPlace K):
    idealExponents (d^2) v=2*multiplicity v.asIdeal d:=by
  rw [pow_two,idealExponents_mul hd hd,Finsupp.add_apply,idealExponents_apply hd]
  omega

theorem kloostermanModulus_exponents {a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥)(v:FinPlace K):
    idealExponents (beKloostermanModulus a d) v=
      fourExponent v+multiplicity v.asIdeal a+2*multiplicity v.asIdeal d:=by
  unfold beKloostermanModulus
  rw [idealExponents_mul (mul_ne_zero (fourIdeal_ne_bot K) ha) (pow_ne_zero _ hd),
    idealExponents_mul (fourIdeal_ne_bot K) ha,Finsupp.add_apply,Finsupp.add_apply,
    idealExponents_apply (fourIdeal_ne_bot K),idealExponents_apply ha,squareIdeal_exponents hd]
  rfl

theorem global_overorder_iff (p:∀ v:FinPlace K,LocalIntegers v)
    (hp:IsUniformizerFamily p){d:Ideal (𝓞 K)}(hd:d≠⊥)(Δ:𝓞 K):
    SatisfiesOverorderCongruence p d Δ↔
      ∀ v:FinPlace K,LocalOverorder v (p v) (algebraMap (𝓞 K) (LocalIntegers v) Δ)
        (multiplicity v.asIdeal d):=by
  constructor
  · intro h v
    exact local_overorder_factor p hp hd h v
  · intro H
    constructor
    · let e:=completionResidueCRT (pow_ne_zero 2 hd)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply e.injective
      ext v
      change completionResidueCRT (pow_ne_zero 2 hd) (Ideal.Quotient.mk (d^2) Δ) v=
        completionResidueCRT (pow_ne_zero 2 hd) 0 v
      rw [completionResidueCRT_mk,map_zero,Pi.zero_apply,Ideal.Quotient.eq_zero_iff_mem,
        squareIdeal_exponents hd, (uniformizer_irreducible (hp v.1)).maximalIdeal_eq,
        Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      obtain ⟨β,hβ,_⟩:=H v.1
      exact ⟨β,hβ⟩
    · intro v _
      obtain ⟨β,hβ,s,w,hsw⟩:=H v
      exact ⟨s,w,by rw [hβ,hsw]⟩

private theorem localTerm_global_quadDisc (v:FinPlace K)(p:LocalIntegers v)
    (μ c:𝓞 K)(r ν:ℕ):
    localHilbertTerm v p (algebraMap (𝓞 K) (LocalIntegers v) (μ^2-4*c)) r ν=
    localHilbertTerm v p (quadDisc (algebraMap (𝓞 K) (LocalIntegers v) μ)
      (algebraMap (𝓞 K) (LocalIntegers v) c)) r ν:=by
  simp only [quadDisc,map_sub,map_mul,map_pow,map_ofNat]

theorem beSummand_eq_local_product (p:∀ v:FinPlace K,LocalIntegers v)
    (hp:IsUniformizerFamily p)(c:𝓞 K){a d:Ideal (𝓞 K)}(ha:a≠⊥)(hd:d≠⊥)(μ:𝓞 K):
    beKloostermanSummand p c a d μ=
      ∏ v ∈ (idealExponents (beKloostermanModulus a d)).support,
        localHilbertTerm v (p v)
          (quadDisc (algebraMap (𝓞 K) (LocalIntegers v) μ) (algebraMap (𝓞 K) (LocalIntegers v) c))
          (multiplicity v.asIdeal d) (multiplicity v.asIdeal a):=by
  let e:=idealExponents (beKloostermanModulus a d)
  let Δ:=μ^2-4*c
  let f:FinPlace K→ℤ:=fun v=>localHilbertTerm v (p v) (algebraMap (𝓞 K) (LocalIntegers v) Δ)
    (multiplicity v.asIdeal d) (multiplicity v.asIdeal a)
  have hzero(v:FinPlace K)(hv:v∉e.support):
      multiplicity v.asIdeal a=0∧multiplicity v.asIdeal d=0:=by
    have E:Finsupp.toFun e v=0:=Finsupp.notMem_support_iff.mp hv
    change idealExponents (beKloostermanModulus a d) v=0 at E
    rw [kloostermanModulus_exponents ha hd] at E
    omega
  have Hprod:∏ v ∈ e.support,f v=
      ∏ v ∈ e.support,localHilbertTerm v (p v)
        (quadDisc (algebraMap (𝓞 K) (LocalIntegers v) μ) (algebraMap (𝓞 K) (LocalIntegers v) c))
        (multiplicity v.asIdeal d) (multiplicity v.asIdeal a):=
    Finset.prod_congr rfl (fun v _=>localTerm_global_quadDisc v (p v) μ c _ _)
  rw [←Hprod]
  change beKloostermanSummand p c a d μ=∏ v∈e.support,f v
  by_cases h:SatisfiesOverorderCongruence p d Δ
  · have H:∀ v,LocalOverorder v (p v) (algebraMap (𝓞 K) (LocalIntegers v) Δ)
      (multiplicity v.asIdeal d):=(global_overorder_iff p hp hd Δ).1 h
    have h_eq(v:FinPlace K):
        f v=(restrictedHilbertSymbol v (p v)
          ((algebraMap K (LocalField v) (Δ:K))/
            (locMap v (p v))^(2*multiplicity v.asIdeal d)))^multiplicity v.asIdeal a:=by
      unfold f localHilbertTerm
      simp only [H v,ite_true]
      rfl
    change (if SatisfiesOverorderCongruence p d Δ then modifiedHilbertSymbol p a d Δ else 0)=_
    rw [ite_eq_left h]
    unfold modifiedHilbertSymbol
    rw [finprod_eq_prod_of_mulSupport_subset _ (s:=e.support)]
    · exact Finset.prod_congr rfl (fun v _=>(h_eq v).symm)
    · intro v hv
      by_contra hV
      have hz: multiplicity v.asIdeal a=0:=(hzero v hV).1
      exact hv (by simp [hz])
  · have H:∃ v∈e.support,¬LocalOverorder v (p v) (algebraMap (𝓞 K) (LocalIntegers v) Δ)
      (multiplicity v.asIdeal d):=by
      by_contra! nh
      apply h
      apply (global_overorder_iff p hp hd Δ).2
      intro v
      by_cases hv:v∈e.support
      · exact nh v hv
      · rw [(hzero v hv).2,localOverorder_zero_iff]
        change SquareModFour (algebraMap (𝓞 K) (LocalIntegers v) (μ^2-4*c))
        rw [map_sub,map_mul,map_pow,map_ofNat]
        exact quadDisc_squareModFour v _ _
    obtain ⟨v,hv,hv'⟩:=H
    have f0:f v=0:=by unfold f localHilbertTerm;exact ite_eq_right hv'
    change (if SatisfiesOverorderCongruence p d Δ then modifiedHilbertSymbol p a d Δ else 0)=_
    rw [ite_eq_right h,Finset.prod_eq_zero hv f0]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
