-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.LocalKloostermanSum
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.PrimeCoefficients
import Mathlib.Tactic.FieldSimp

/-! Group a local summation only after the equality of finite coefficients
has been proved. The rank-two average is the pre-existing genuine ideal
zeta average, with its native coefficients and residue rings. -/
@[expose] public noncomputable section

open IsDiscreteValuationRing IsLocalRing NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

theorem localKloostermanSum_common (p c : LocalIntegers v) (r ν k : ℕ)
    (h : ν+2*r=k) :
    localKloostermanSum v p c r ν =
      ∑' x : PowQuot (LocalIntegers v) (fourExponent v+k),
        localHilbertTerm v p (quadDisc (powRep _ x) c) r ν := by
  unfold localKloostermanSum LocalModQuot
  rw [show fourExponent v+ν+2*r=fourExponent v+k by omega]

theorem localKloosterman_grouped_integer (p c : LocalIntegers v) (hp : Irreducible p)
    (k : ℕ) :
    (∑ r ∈ Finset.range (k/2+1),(v.asIdeal.absNorm:ℤ)^r*
      localKloostermanSum v p c r (k-2*r)) =
      ∑' x : PowQuot (LocalIntegers v) (fourExponent v+k),
        quadraticReducedCoeff (powRep _ x) c k := by
  let Q := PowQuot (LocalIntegers v) (fourExponent v+k)
  let : Finite Q := powQuot_finite _ _
  let := Fintype.ofFinite Q
  have E (r : ℕ) (hr : r∈Finset.range (k/2+1)) :
      localKloostermanSum v p c r (k-2*r) =
        ∑' x : Q,localHilbertTerm v p (quadDisc (powRep _ x) c) r (k-2*r) :=
    localKloostermanSum_common v p c r (k-2*r) k (by have := Finset.mem_range.mp hr;omega)
  calc
    _ = ∑ r ∈ Finset.range (k/2+1),(v.asIdeal.absNorm:ℤ)^r*
      ∑' x : Q,localHilbertTerm v p (quadDisc (powRep _ x) c) r (k-2*r) := by
        exact Finset.sum_congr rfl fun r hr => congrArg (_*·) (E r hr)
    _ = ∑' x : Q,quadraticReducedCoeff (powRep _ x) c k := by
      simp only [tsum_fintype,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [localReducedIdealCoeff_two_eq_hilbert_sum v p hp]
      unfold localHilbertSum
      rw [local_residueCard]

private theorem tsum_one_tuple {A : Type*} (f : A→ℂ) :
    (∑' x : Fin 1→A, f (x 0)) = ∑' x : A, f x := by
  exact (Equiv.funUnique (Fin 1) A).tsum_eq f

theorem tsum_power_quot_pullback {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)] {k n : ℕ} (h : k≤n)
    (f : PowQuot R k→ℂ) :
    (∑' x : PowQuot R n,f (powFactor h x)) =
      (residueCard R:ℂ)^(n-k)*∑' y : PowQuot R k,f y := by
  let : Finite (PowQuot R n) := powQuot_finite _ _
  let : Finite (PowQuot R k) := powQuot_finite _ _
  let := Fintype.ofFinite (PowQuot R n)
  let := Fintype.ofFinite (PowQuot R k)
  have E := sum_pullback_quot_maxIdeal_pow (R:=R) 1 h (fun β => f (β 0))
  simp only [one_mul] at E
  have E' : (∑' α : Fin 1→PowQuot R n, f (powFactor h (α 0))) =
      (residueCard R:ℂ)^(n-k)*∑' β : Fin 1→PowQuot R k,f (β 0) := by
    simpa only [tsum_fintype,powFactor] using E
  rwa [tsum_one_tuple (fun x=>f (powFactor h x)),tsum_one_tuple f] at E'

theorem localQuadraticCoeff_pullback (c : LocalIntegers v) (k n : ℕ) (h : k≤n) :
    (∑' x : PowQuot (LocalIntegers v) n,(quadraticReducedCoeff (powRep n x) c k:ℂ)) =
      (v.asIdeal.absNorm:ℂ)^(n-k)*
        ∑' y : PowQuot (LocalIntegers v) k,(quadraticReducedCoeff (powRep k y) c k:ℂ) := by
  have E (x : PowQuot (LocalIntegers v) n) :
      quadraticReducedCoeff (powRep n x) c k =
        quadraticReducedCoeff (powRep k (powFactor h x)) c k := by
    apply localReducedIdealCoeff_congr_mod 2 k _ rfl
    intro i
    have H := congrArg (powFactor h) (powRep_spec n x)
    rw [powFactor_mk] at H
    rw [H,powRep_spec]
  simp_rw [E]
  rw [←local_residueCard]
  exact tsum_power_quot_pullback h (fun y => (quadraticReducedCoeff (powRep k y) c k:ℂ))

theorem localQuadraticCoeff_completion_average (c : 𝓞 K) (k : ℕ) :
    ((v.asIdeal.absNorm:ℂ)^k)⁻¹ *
      (∑' x : PowQuot (LocalIntegers v) k,
        (quadraticReducedCoeff (powRep k x) (algebraMap (𝓞 K) (LocalIntegers v) c) k:ℂ)) =
      averagedPrimeCoeff 2 c v k := by
  let e := primeCompletionResidueEquiv v k
  let D := algebraMap (𝓞 K) (PrimeDVR v)
  let C := algebraMap (𝓞 K) (LocalIntegers v)
  have E (x : PowQuot (PrimeDVR v) k) :
      localReducedIdealCoeff (PrimeDVR v) 2 (fun _=>primeRep v k x) (D c) k =
        quadraticReducedCoeff (powRep k (e x)) (C c) k := by
    let e0 := IsLocalization.AtPrime.equivQuotMaximalIdealPow v.asIdeal (PrimeDVR v) k
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (e0.symm x)
    have H : Ideal.Quotient.mk _ (D a)=x := by
      have h := congrArg e0 ha
      rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,e0.apply_symm_apply] at h
      exact h
    have H' : Ideal.Quotient.mk _ (C a)= e x := by
      rw [←H,primeCompletionResidueEquiv_mk]
    calc
      _ = localReducedIdealCoeff (PrimeDVR v) 2 (fun _=>D a) (D c) k := by
        apply localReducedIdealCoeff_congr_mod 2 k _ rfl
        intro i
        rw [primeRep_mk,H]
      _ = quadraticReducedCoeff (C a) (C c) k :=
        localReducedIdealCoeff_completion v 2 (fun _=>a) c k
      _ = _ := by
        apply localReducedIdealCoeff_congr_mod 2 k _ rfl
        intro i
        rw [H',powRep_spec]
  unfold averagedPrimeCoeff averagedLocalReducedIdealCoeff
  rw [primeDVR_residueCard,show (2-1:ℕ)*k=k by omega]
  congr 1
  symm
  calc
    _ = ∑' x : PowQuot (PrimeDVR v) k,
      (localReducedIdealCoeff (PrimeDVR v) 2 (fun _=>primeRep v k x) (D c) k:ℂ) := by
        have H := tsum_one_tuple (fun x : PowQuot (PrimeDVR v) k =>
          (localReducedIdealCoeff (PrimeDVR v) 2 (fun _ => primeRep v k x) (D c) k : ℂ))
        convert H using 1
        congr 1
    _ = ∑' x : PowQuot (PrimeDVR v) k,(quadraticReducedCoeff (powRep k (e x)) (C c) k:ℂ) :=
      tsum_congr fun x => congrArg (fun n:ℤ=>(n:ℂ)) (E x)
    _ = _ := e.toEquiv.tsum_eq (fun x : PowQuot (LocalIntegers v) k =>
      (quadraticReducedCoeff (powRep k x) (C c) k:ℂ))

/-- One grouped local coefficient of the BE sum, including the dyadic
normalization q to the power v(4), equals the existing rank-two average. -/
theorem localKloosterman_grouped (p : LocalIntegers v) (hp : Irreducible p)
    (c : 𝓞 K) (k : ℕ) :
    ((v.asIdeal.absNorm:ℂ)^(fourExponent v+k))⁻¹ *
      ∑ r ∈ Finset.range (k/2+1),(v.asIdeal.absNorm:ℂ)^r*
        (localKloostermanSum v p (algebraMap (𝓞 K) (LocalIntegers v) c) r (k-2*r):ℂ) =
      averagedPrimeCoeff 2 c v k := by
  have H := congrArg (fun x:ℤ=>(x:ℂ))
    (localKloosterman_grouped_integer v p (algebraMap (𝓞 K) (LocalIntegers v) c) hp k)
  let : Finite (PowQuot (LocalIntegers v) (fourExponent v+k)) := powQuot_finite _ _
  let := Fintype.ofFinite (PowQuot (LocalIntegers v) (fourExponent v+k))
  simp only [tsum_fintype,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at H
  have H' : (∑ r ∈ Finset.range (k/2+1),(v.asIdeal.absNorm:ℂ)^r*
      (localKloostermanSum v p (algebraMap (𝓞 K) (LocalIntegers v) c) r (k-2*r):ℂ)) =
      ∑' x : PowQuot (LocalIntegers v) (fourExponent v+k),
        (quadraticReducedCoeff (powRep _ x) (algebraMap (𝓞 K) (LocalIntegers v) c) k:ℂ) := by
    rw [tsum_fintype]
    exact H
  rw [H',localQuadraticCoeff_pullback v _ k _ (by omega),
    ←localQuadraticCoeff_completion_average v c k,
    show fourExponent v+k-k=fourExponent v by omega,pow_add]
  have hq : (v.asIdeal.absNorm:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  field_simp [pow_ne_zero _ hq]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
