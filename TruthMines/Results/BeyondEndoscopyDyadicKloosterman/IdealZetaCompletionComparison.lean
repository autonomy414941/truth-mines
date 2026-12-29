-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.CompletionResiduePowers
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.NakayamaPeriodicity

/-! Reuse the existing rank-two ideal zeta function at the localizations.
The kernel-counted ideals agree with those of the complete DVR because
both counts are already reduced to the same finite base-changed ring. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain IsDiscreteValuationRing IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K:Type}[Field K][NumberField K]

def primeCompletionResidueEquiv (v:FinPlace K)(k:ℕ):
    (PrimeDVR v⧸maximalIdeal (PrimeDVR v)^k)≃+*
      (LocalIntegers v⧸maximalIdeal (LocalIntegers v)^k):=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow v.asIdeal (PrimeDVR v) k).symm.toRingEquiv.trans
    (localResidueEquiv v k)

theorem primeCompletionResidueEquiv_mk (v:FinPlace K)(k:ℕ)(x:𝓞 K):
    primeCompletionResidueEquiv v k (Ideal.Quotient.mk _
      (algebraMap (𝓞 K) (PrimeDVR v) x))=
      Ideal.Quotient.mk _ (algebraMap (𝓞 K) (LocalIntegers v) x):=by
  unfold primeCompletionResidueEquiv
  rw [RingEquiv.trans_apply]
  have E:((IsLocalization.AtPrime.equivQuotMaximalIdealPow v.asIdeal (PrimeDVR v) k).symm.toRingEquiv)
      (Ideal.Quotient.mk _ (algebraMap (𝓞 K) (PrimeDVR v) x))=Ideal.Quotient.mk _ x:=by
    rw [←IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk v.asIdeal (PrimeDVR v) k x]
    exact (IsLocalization.AtPrime.equivQuotMaximalIdealPow v.asIdeal (PrimeDVR v) k).symm_apply_apply _
  rw [E,localResidueEquiv_apply]

theorem localIdealCount_completion (v:FinPlace K)(n:ℕ)
    (a:Fin (n-1)→𝓞 K)(c:𝓞 K)(k:ℕ):
    localIdealCount (PrimeDVR v) n (fun i=>algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) k=
    localIdealCount (LocalIntegers v) n (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (a i))
      (algebraMap (𝓞 K) (LocalIntegers v) c) k:=by
  rw [localIdealCount_eq_mod_pow_ideal_card _ _ _ (show k≤k from le_rfl),
    localIdealCount_eq_mod_pow_ideal_card _ _ _ (show k≤k from le_rfl),
    primeDVR_residueCard,local_residueCard]
  let e:=primeCompletionResidueEquiv v k
  let A:=fun i:Fin (n-1)=>Ideal.Quotient.mk (maximalIdeal (PrimeDVR v)^k)
    (algebraMap (𝓞 K) (PrimeDVR v) (a i))
  let C:=Ideal.Quotient.mk (maximalIdeal (PrimeDVR v)^k) (algebraMap (𝓞 K) (PrimeDVR v) c)
  let B:=fun i:Fin (n-1)=>Ideal.Quotient.mk (maximalIdeal (LocalIntegers v)^k)
    (algebraMap (𝓞 K) (LocalIntegers v) (a i))
  let D:=Ideal.Quotient.mk (maximalIdeal (LocalIntegers v)^k) (algebraMap (𝓞 K) (LocalIntegers v) c)
  have E:Polynomial.map e.toRingHom (steinbergCharPoly n A C)=steinbergCharPoly n B D:=by
    rw [steinbergCharPoly_map]
    have EA:(fun i=>e.toRingHom (A i))=B:=funext (fun i=>primeCompletionResidueEquiv_mk v k (a i))
    have EC:e.toRingHom C=D:=primeCompletionResidueEquiv_mk v k c
    rw [EA,EC]
  let equiv:MonogenicOrder _ n A C≃+*MonogenicOrder _ n B D:=
    AdjoinRoot.mapRingEquiv e _ _ (Associated.of_eq E)
  exact Nat.card_congr (idealCardSubtypeEquivOfRingEquiv equiv ((v.asIdeal.absNorm)^k))

theorem localReducedIdealCoeff_completion (v:FinPlace K)(n:ℕ)
    (a:Fin (n-1)→𝓞 K)(c:𝓞 K)(k:ℕ):
    localReducedIdealCoeff (PrimeDVR v) n (fun i=>algebraMap (𝓞 K) (PrimeDVR v) (a i))
      (algebraMap (𝓞 K) (PrimeDVR v) c) k=
    localReducedIdealCoeff (LocalIntegers v) n (fun i=>algebraMap (𝓞 K) (LocalIntegers v) (a i))
      (algebraMap (𝓞 K) (LocalIntegers v) c) k:=by
  cases k <;> simp only [localReducedIdealCoeff] <;> simp_rw [localIdealCount_completion]

def completionResidueCRT {m:Ideal (𝓞 K)}(hm:m≠⊥):
    (𝓞 K⧸m)≃+*∀ v:(idealExponents m).support,
      LocalIntegers v.1⧸(maximalIdeal (LocalIntegers v.1))^(idealExponents m v.1):=
  (residueCRT hm).trans (RingEquiv.piCongrRight fun v=>primeCompletionResidueEquiv v.1 (idealExponents m v.1))

theorem completionResidueCRT_mk {m:Ideal (𝓞 K)}(hm:m≠⊥)(x:𝓞 K)
    (v:(idealExponents m).support):
    completionResidueCRT hm (Ideal.Quotient.mk m x) v=
      Ideal.Quotient.mk _ (algebraMap (𝓞 K) (LocalIntegers v.1) x):=by
  change primeCompletionResidueEquiv _ _ (residueCRT hm (Ideal.Quotient.mk m x) v)=_
  rw [residueCRT_mk,primeCompletionResidueEquiv_mk]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
