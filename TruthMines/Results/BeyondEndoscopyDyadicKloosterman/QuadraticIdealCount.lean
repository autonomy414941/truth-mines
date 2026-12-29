-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.LocalIdealDecomposition
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Ring

/-! At rank two, the degree-one stratum of the existing monic-shift
ideal decomposition is literally the root fiber modulo a prime power.
No new ideal-counting model is introduced. -/
@[expose] public noncomputable section

open Polynomial IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith
open scoped Classical Polynomial
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {R:Type*}[CommRing R][IsDomain R][IsDiscreteValuationRing R]
  [Finite (ResidueField R)]

abbrev PowQuot (R:Type*) [CommRing R][IsLocalRing R](k:ℕ):=
  R⧸(maximalIdeal R)^k

def quadEval (μ c x:R):R:=x^2-μ*x+c

def quadPoly (μ c:R):R[X]:=X^2-C μ*X+C c

def RootFiber (μ c:R)(k:ℕ):Type _:=
  {x:PowQuot R k // quadEval (Ideal.Quotient.mk _ μ) (Ideal.Quotient.mk _ c) x=0}

def rootCount (μ c:R)(k:ℕ):ℕ:=Nat.card (RootFiber μ c k)

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] in
theorem quadPoly_eq_steinberg (μ c:R):
    steinbergCharPoly 2 (fun _=>μ) c=quadPoly μ c:=by
  simp [steinbergCharPoly,quadPoly,sub_eq_add_neg]

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] in
theorem quadPoly_monic (μ c:R):(quadPoly μ c).Monic:=by
  rw [←quadPoly_eq_steinberg]
  exact steinbergCharPoly_monic (by decide) _ _

omit [IsDiscreteValuationRing R] [Finite (ResidueField R)] in
theorem quadPoly_natDegree (μ c:R):(quadPoly μ c).natDegree=2:=by
  rw [←quadPoly_eq_steinberg]
  exact steinbergCharPoly_natDegree (by decide) (fun _=>μ) c
/-- The evaluation at a residue class gives a surjective polynomial
homomorphism. Its kernel has quotient exactly the power quotient. -/
def rootEval (k:ℕ)(x:PowQuot R k):R[X]→+*PowQuot R k:=
  eval₂RingHom (Ideal.Quotient.mk _) x

omit [Finite (ResidueField R)] in
theorem rootEval_surj (k:ℕ)(x:PowQuot R k):Function.Surjective (rootEval k x):=by
  intro a
  obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective a
  exact ⟨C b,by simp [rootEval]⟩

omit [Finite (ResidueField R)] in
theorem rootEval_quadPoly (μ c:R)(k:ℕ)(x:PowQuot R k):
    rootEval k x (quadPoly μ c)=quadEval (Ideal.Quotient.mk _ μ) (Ideal.Quotient.mk _ c) x:=by
  simp [rootEval,quadPoly,quadEval]

private theorem rootEval_card (k:ℕ)(x:PowQuot R k):
    Nat.card (R[X]⧸RingHom.ker (rootEval k x))=(residueCard R)^k:=by
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective (rootEval_surj k x)).toEquiv,
    card_quot_maxIdeal_pow]

private theorem rootEval_monicDeg (k:ℕ)(x:PowQuot R k):
    monicDeg (RingHom.ker (rootEval k x))≤1:=by
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  have hcard:=rootEval_card (R:=R) k (Ideal.Quotient.mk _ a)
  have hf:Finite (R[X]⧸RingHom.ker (rootEval k (Ideal.Quotient.mk _ a))):=
    Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_pos (residueCard_pos R) _).ne')
  have H:X-C a∈RingHom.ker (rootEval k (Ideal.Quotient.mk _ a)):=by
    simp [RingHom.mem_ker,rootEval]
  simpa using monicDeg_le_of_monic_mem hf H (monic_X_sub_C a)

omit [Finite (ResidueField R)] in
private theorem rootEval_injective (k:ℕ):
    Function.Injective (fun x:PowQuot R k=>RingHom.ker (rootEval k x)):=by
  intro x y h
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  have H:X-C a∈RingHom.ker (rootEval k (Ideal.Quotient.mk _ a)):=by simp [RingHom.mem_ker,rootEval]
  change RingHom.ker (rootEval k (Ideal.Quotient.mk _ a))=RingHom.ker (rootEval k y) at h
  rw [h,RingHom.mem_ker] at H
  have E:y-Ideal.Quotient.mk _ a=0:=by simpa [rootEval] using H
  exact (sub_eq_zero.mp E).symm

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] in
private theorem eval_comap_card (x:R)(I:Ideal R):
    Nat.card (R[X]⧸Ideal.comap (evalRingHom x) I)=Nat.card (R⧸I):=by
  let f: R[X]→+*R⧸I:=(Ideal.Quotient.mk I).comp (evalRingHom x)
  have H:RingHom.ker f=Ideal.comap (evalRingHom x) I:=by
    ext p
    simp [f,RingHom.mem_ker,Ideal.Quotient.eq_zero_iff_mem]
  have surj:Function.Surjective f:=by
    intro a
    obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective a
    exact ⟨C b,by simp [f]⟩
  rw [←H,Nat.card_congr (RingHom.quotientKerEquivOfSurjective surj).toEquiv]

private theorem monicDeg_le_one_eval (J:Ideal R[X]){k:ℕ}
    (hc:Nat.card (R[X]⧸J)=(residueCard R)^k)(hd:monicDeg J≤1):
    ∃ x:PowQuot R k,J=RingHom.ker (rootEval k x):=by
  obtain ⟨g,hg,gm,hgd⟩:=exists_monic_mem_of_monicDeg hc
  let G:=X^(1-monicDeg J)*g
  have Gm:G.Monic:=(monic_X_pow _).mul gm
  have Gd:G.natDegree=1:=by
    unfold G
    rw [(monic_X_pow _).natDegree_mul gm,natDegree_X_pow,hgd,Nat.sub_add_cancel hd]
  have Gj:G∈J:=J.mul_mem_left _ hg
  let t: R:=-(G.coeff 0)
  have E:G=X-C t:=by rw [Gm.eq_X_add_C Gd];simp [t,sub_eq_add_neg]
  let f:=evalRingHom t
  have surj:Function.Surjective f:=fun x=>⟨C x,by simp [f]⟩
  have ker:RingHom.ker f≤J:=by
    change RingHom.ker (evalRingHom t)≤J
    rw [ker_evalRingHom,←E]
    exact (Ideal.span_singleton_le_iff_mem J).mpr Gj
  let I:=Ideal.map f J
  have H:Ideal.comap f I=J:=by
    rw [Ideal.comap_map_of_surjective _ surj,←RingHom.ker_eq_comap_bot,sup_eq_left.mpr ker]
  have C:Nat.card (R⧸I)=(residueCard R)^k:=by
    rw [←eval_comap_card t I,H,hc]
  have I0:I≠⊥:=by
    have leI:=dvr_maxIdeal_pow_le_of_quotient_card (R:=R) (S:=R) le_rfl C
    have leI':(maximalIdeal R)^k≤I:=by simpa using leI
    exact ne_bot_of_le_ne_bot (pow_ne_zero _ (IsDiscreteValuationRing.not_a_field R)) leI'
  obtain ⟨n,hn,_⟩:=dvr_ideal_eq_maxIdeal_pow_unique I0
  have hk:n=k:=by
    rw [hn,card_quot_maxIdeal_pow] at C
    exact Nat.pow_right_injective (residueCard_one_lt R) C
  subst n
  refine ⟨Ideal.Quotient.mk _ t,?_⟩
  rw [←H,hn]
  ext q
  change eval t q∈(maximalIdeal R)^k ↔ eval₂ (Ideal.Quotient.mk ((maximalIdeal R)^k))
    (Ideal.Quotient.mk _ t) q=0
  rw [eval₂_at_apply,Ideal.Quotient.eq_zero_iff_mem]

/-- The degree-at-most-one stratum is exactly the residue-root fiber. -/
theorem quadratic_degree_one_card (μ c:R)(k:ℕ):
    Nat.card {J:Ideal R[X] // quadPoly μ c∈J∧
      Nat.card (R[X]⧸J)=(residueCard R)^k∧monicDeg J≤1}=rootCount μ c k:=by
  let F:RootFiber μ c k→{J:Ideal R[X] // quadPoly μ c∈J∧
      Nat.card (R[X]⧸J)=(residueCard R)^k∧monicDeg J≤1}:=fun x=>
    ⟨RingHom.ker (rootEval k x.1),by rw [RingHom.mem_ker,rootEval_quadPoly];exact x.2,
      rootEval_card k x.1,rootEval_monicDeg k x.1⟩
  have inj:Function.Injective F:=by
    intro x y h
    apply Subtype.ext
    exact rootEval_injective k (congrArg Subtype.val h)
  have surj:Function.Surjective F:=by
    intro J
    obtain ⟨x,hx⟩:=monicDeg_le_one_eval J.1 J.2.2.1 J.2.2.2
    have hxroot:quadEval (Ideal.Quotient.mk _ μ) (Ideal.Quotient.mk _ c) x=0:=by
      have H:=J.2.1
      rw [hx,RingHom.mem_ker,rootEval_quadPoly] at H
      exact H
    exact ⟨⟨x,hxroot⟩,Subtype.ext hx.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩)).symm

/-- The rank-two monogenic ideal count obeys the exact root recurrence.
This is the specialization of the established monic-shift decomposition. -/
theorem quadratic_ideal_count_recurrence (μ c:R)(k:ℕ):
    localIdealCount R 2 (fun _=>μ) c k=rootCount μ c k+
      if 2≤k then localIdealCount R 2 (fun _=>μ) c (k-2) else 0:=by
  have H:=polyIdealCard_monic_split (quadPoly_monic μ c) (by rw [quadPoly_natDegree];decide) k
  rw [quadPoly_natDegree] at H
  simp only [Nat.reduceSubDiff] at H
  rw [quadratic_degree_one_card] at H
  simp only [localIdealCount_eq_polyIdeal_card,quadPoly_eq_steinberg]
  exact H

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
