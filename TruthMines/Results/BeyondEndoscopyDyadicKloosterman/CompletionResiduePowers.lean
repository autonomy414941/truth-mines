-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicLocalValuation
public import TruthMines.Core.NumberTheory.Arith.Place.Approx
public import TruthMines.Core.NumberTheory.Arith.Place.IdealExponents

/-! The residue rings at every prime power are identified with those of
the actual complete DVR, by the established finite-place integral
approximation theorem. These are the rings used in the global CRT. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsDiscreteValuationRing IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K:Type*}[Field K][NumberField K]

theorem adic_integer_global_approx (v:FinPlace K){p:LocalIntegers v}
    (hp:Irreducible p)(x:LocalIntegers v)(n:ℕ):
    ∃ a:𝓞 K,p^n∣algebraMap (𝓞 K) (LocalIntegers v) a-x:=by
  let e:=adicCompletionAlgEquivPlaceCompletion v
  let eI:=completionAdicIntegersEquiv v
  let x₀:=eI.symm x
  let p₀:=eI.symm p
  have hx:‖(x₀:v.place.Completion)‖≤1:=mem_integers.mp x₀.property
  have hp₀:p₀≠0:=fun h=>hp.ne_zero (by
    apply eI.symm.injective
    simpa [p₀] using h)
  have hp₁:(p₀:v.place.Completion)≠0:=by simpa using hp₀
  have ep:e (p₀:v.place.Completion)=algebraMap (LocalIntegers v) (LocalField v) p:=by
    exact (completionAdicIntegersEquiv_compat v p₀).symm.trans
      (congrArg (algebraMap (LocalIntegers v) (LocalField v)) (eI.apply_symm_apply p))
  have ex:e (x₀:v.place.Completion)=algebraMap (LocalIntegers v) (LocalField v) x:=by
    exact (completionAdicIntegersEquiv_compat v x₀).symm.trans
      (congrArg (algebraMap (LocalIntegers v) (LocalField v)) (eI.apply_symm_apply x))
  obtain ⟨a,ha⟩:=v.approx_integer (x₀:v.place.Completion) hx
    (ε:=‖(p₀:v.place.Completion)‖^n) (pow_pos (norm_pos_iff.mpr hp₁) _)
  let y:v.place.Completion:=((algebraMap K v.place.Completion (a:K))-(x₀:v.place.Completion))/(p₀:v.place.Completion)^n
  have yn:‖y‖≤1:=by
    unfold y
    rw [norm_div,norm_pow]
    exact (div_le_one₀ (pow_pos (norm_pos_iff.mpr hp₁) _)).2 ha.le
  have hn:‖e y‖≤1:=by
    change ‖adicCompletionAlgEquivPlaceCompletion v y‖≤1
    rw [norm_adicCompletionAlgEquivPlaceCompletion]
    exact pow_le_one₀ (norm_nonneg _) yn
  have ev:Valued.v (e y)≤1:=Valued.toNormedField.norm_le_one_iff.mp hn
  have ev':Valued.v (algebraMap (LocalIntegers v) (LocalField v) (algebraMap (𝓞 K) (LocalIntegers v) a - x))≤
      Valued.v (algebraMap (LocalIntegers v) (LocalField v) (p^n)):=by
    have E:e y=(algebraMap (LocalIntegers v) (LocalField v) (algebraMap (𝓞 K) (LocalIntegers v) a)-
      algebraMap (LocalIntegers v) (LocalField v) x)/(algebraMap (LocalIntegers v) (LocalField v) p)^n:=by
      unfold y
      change e.toRingHom (((algebraMap K v.place.Completion (a:K))-(x₀:v.place.Completion))/(p₀:v.place.Completion)^n)=_
      rw [map_div₀,map_sub,map_pow]
      change (e (algebraMap K v.place.Completion (a:K))-e (x₀:v.place.Completion))/(e (p₀:v.place.Completion))^n=_
      rw [e.commutes,ex,ep]
      rfl
    rw [E,map_div₀,map_pow] at ev
    rw [map_sub,map_pow,map_pow]
    exact (div_le_one₀ (pow_pos (show 0<Valued.v (algebraMap (LocalIntegers v) (LocalField v) p) from
      (HeightOneSpectrum.adicCompletionIntegers.integers K v).valuation_irreducible_pos hp) _)).1 ev
  exact ⟨a,(HeightOneSpectrum.adicCompletionIntegers.integers K v).dvd_of_le ev'⟩

def localResidueHom (v:FinPlace K)(n:ℕ):
    𝓞 K→+* (LocalIntegers v⧸(maximalIdeal (LocalIntegers v))^n):=
  (Ideal.Quotient.mk _).comp (algebraMap (𝓞 K) (LocalIntegers v))

theorem localResidueHom_surj (v:FinPlace K)(n:ℕ):Function.Surjective (localResidueHom v n):=by
  obtain ⟨p,hp⟩:=exists_irreducible (LocalIntegers v)
  intro x
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  obtain ⟨b,hb⟩:=adic_integer_global_approx v hp a n
  refine ⟨b,?_⟩
  change Ideal.Quotient.mk _ (algebraMap (𝓞 K) (LocalIntegers v) b)=Ideal.Quotient.mk _ a
  rw [Ideal.Quotient.eq,hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact hb

theorem localResidueHom_ker (v:FinPlace K)(n:ℕ):RingHom.ker (localResidueHom v n)=v.asIdeal^n:=by
  obtain ⟨p,hp⟩:=exists_irreducible (LocalIntegers v)
  ext x
  rw [RingHom.mem_ker]
  change Ideal.Quotient.mk _ (algebraMap (𝓞 K) (LocalIntegers v) x)=0↔_
  rw [Ideal.Quotient.eq_zero_iff_mem,hp.maximalIdeal_eq,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,adic_pow_dvd_global_iff v hp]

def localResidueEquiv (v:FinPlace K)(n:ℕ):
    (𝓞 K⧸v.asIdeal^n)≃+*(LocalIntegers v⧸(maximalIdeal (LocalIntegers v))^n):=
  (Ideal.quotientEquivAlgOfEq (𝓞 K) (localResidueHom_ker v n).symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective (localResidueHom_surj v n))

theorem localResidueEquiv_apply (v:FinPlace K)(n:ℕ)(x:𝓞 K):
    localResidueEquiv v n (Ideal.Quotient.mk _ x)=
      Ideal.Quotient.mk _ (algebraMap (𝓞 K) (LocalIntegers v) x):=by
  unfold localResidueEquiv
  rw [RingEquiv.trans_apply]
  change (RingHom.quotientKerEquivOfSurjective (localResidueHom_surj v n))
    (Ideal.quotientEquivAlgOfEq (𝓞 K) (localResidueHom_ker v n).symm (Ideal.Quotient.mk _ x))=_
  rw [Ideal.quotientEquivAlgOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

instance localResidueField_finite (v:FinPlace K):Finite (ResidueField (LocalIntegers v)):=by
  change Finite (LocalIntegers v⧸maximalIdeal (LocalIntegers v))
  rw [←pow_one (maximalIdeal (LocalIntegers v))]
  exact Finite.of_equiv _ (localResidueEquiv v 1).toEquiv

theorem local_residueCard (v:FinPlace K):
    TruthMines.Core.NumberTheory.Arith.Local.residueCard (LocalIntegers v)=v.asIdeal.absNorm:=by
  change Nat.card (LocalIntegers v⧸maximalIdeal (LocalIntegers v))=Nat.card (𝓞 K⧸v.asIdeal)
  simpa only [pow_one] using Nat.card_congr (localResidueEquiv v 1).toEquiv.symm

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
