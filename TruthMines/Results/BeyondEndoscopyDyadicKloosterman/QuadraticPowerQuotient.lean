-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.QuadraticSimpleRoots
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Ring

/-! Exact cardinalities of the power-quotient reduction fibers, and
translation followed by multiplication by the uniformizer. -/
@[expose] public noncomputable section

open IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {R:Type*}[CommRing R][IsDomain R][IsDiscreteValuationRing R]
  [Finite (ResidueField R)]

theorem powQuot_finite (R:Type*)[CommRing R][IsDomain R][IsDiscreteValuationRing R]
    [Finite (ResidueField R)](k:ℕ):Finite (PowQuot R k):=
  Nat.finite_of_card_ne_zero ((card_quot_maxIdeal_pow R k).trans_ne (pow_pos (residueCard_pos R) _).ne')

def powFactor {m n:ℕ}(h:m≤n):PowQuot R n→+*PowQuot R m:=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

omit [Finite (ResidueField R)] in
theorem powFactor_mk {m n:ℕ}(h:m≤n)(x:R):
    powFactor h (Ideal.Quotient.mk _ x)=Ideal.Quotient.mk _ x:=rfl

omit [Finite (ResidueField R)] in
theorem powFactor_surj {m n:ℕ}(h:m≤n):
    Function.Surjective (powFactor (R:=R) h):=
  Ideal.Quotient.factor_surjective _

theorem powFactor_card_fiber {m n:ℕ}(h:m≤n)(x:PowQuot R m):
    Nat.card {y:PowQuot R n // powFactor h y=x}=(residueCard R)^(n-m):=by
  let :=powQuot_finite R m
  let :=powQuot_finite R n
  let f:=powFactor (R:=R) h
  let C:=Nat.card {y:PowQuot R n // f y=0}
  have H(z:PowQuot R m):Nat.card {y:PowQuot R n // f y=z}=C:=
    Nat.card_congr (AddMonoidHom.fiberEquivOfSurjective (f:=f.toAddMonoidHom) (powFactor_surj h) z 0)
  let := Fintype.ofFinite (PowQuot R m)
  have E:Nat.card (PowQuot R n)=Nat.card (PowQuot R m)*C:=by
    rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
    simp_rw [H]
    simp [Nat.card_eq_fintype_card]
  rw [card_quot_maxIdeal_pow,card_quot_maxIdeal_pow,←Nat.add_sub_of_le h,pow_add] at E
  have EC:C=(residueCard R)^(n-m):=
    (Nat.eq_of_mul_eq_mul_left (pow_pos (residueCard_pos R) m) E).symm
  exact (H x).trans EC

def liftedRootFiber (μ c:R){m n:ℕ}(h:m≤n):Type _ :=
  {x:PowQuot R n // quadEval (Ideal.Quotient.mk _ μ) (Ideal.Quotient.mk _ c) (powFactor h x)=0}

theorem liftedRootFiber_card (μ c:R){m n:ℕ}(h:m≤n):
    Nat.card (liftedRootFiber μ c h)=(residueCard R)^(n-m)*rootCount μ c m:=by
  let :=powQuot_finite R m
  let :=powQuot_finite R n
  let : Finite (RootFiber μ c m):=by unfold RootFiber; infer_instance
  let : Finite (liftedRootFiber μ c h):=by unfold liftedRootFiber;infer_instance
  let := Fintype.ofFinite (RootFiber μ c m)
  let f:liftedRootFiber μ c h→RootFiber μ c m:=fun x=>⟨powFactor h x.1,x.2⟩
  have E(x:RootFiber μ c m):
      {y:liftedRootFiber μ c h // f y=x}≃{y:PowQuot R n // powFactor h y=x.1}:={
        toFun:=fun y=>⟨y.1.1,congrArg Subtype.val y.2⟩
        invFun:=fun y=>⟨⟨y.1,by rw [y.2];exact x.2⟩,Subtype.ext y.2⟩
        left_inv:=fun y=>Subtype.ext (Subtype.ext rfl)
        right_inv:=fun y=>Subtype.ext rfl }
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp_rw [Nat.card_congr (E _),powFactor_card_fiber h]
  simp [rootCount,Nat.card_eq_fintype_card,mul_comm]

omit [Finite (ResidueField R)] in
theorem rootCount_zero (μ c:R):rootCount μ c 0=1:=by
  have :Subsingleton (PowQuot R 0):=by
    unfold PowQuot
    rw [pow_zero,Ideal.one_eq_top]
    exact Ideal.Quotient.subsingleton_iff.mpr rfl
  let x:RootFiber μ c 0:=⟨0,Subsingleton.elim _ _⟩
  let : Unique (RootFiber μ c 0):=⟨⟨x⟩,fun _=>Subtype.ext (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

def powRep (k:ℕ)(x:PowQuot R k):R:=
  Classical.choose (Ideal.Quotient.mk_surjective x)

omit [Finite (ResidueField R)] in
theorem powRep_spec (k:ℕ)(x:PowQuot R k):Ideal.Quotient.mk _ (powRep k x)=x:=
  Classical.choose_spec (Ideal.Quotient.mk_surjective x)

omit [Finite (ResidueField R)] in
theorem uniformizer_mul_mem_succ_iff {p x:R}(hp:Irreducible p)(k:ℕ):
    p*x∈(maximalIdeal R)^(k+1)↔x∈(maximalIdeal R)^k:=by
  rw [hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton,pow_succ']
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,mul_left_cancel₀ hp.ne_zero (by simpa [mul_assoc] using hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,by ring⟩

def affineLift (p a:R)(k:ℕ)(x:PowQuot R k):PowQuot R (k+1):=
  Ideal.Quotient.mk _ (a+p*powRep k x)

omit [Finite (ResidueField R)] in
theorem affineLift_mk {p:R}(hp:Irreducible p)(a x:R)(k:ℕ):
    affineLift p a k (Ideal.Quotient.mk _ x)=Ideal.Quotient.mk _ (a+p*x):=by
  unfold affineLift
  rw [Ideal.Quotient.eq,show (a+p*powRep k (Ideal.Quotient.mk _ x))-(a+p*x)=
    p*(powRep k (Ideal.Quotient.mk _ x)-x) by ring,uniformizer_mul_mem_succ_iff hp,
    ←Ideal.Quotient.eq,powRep_spec]

omit [Finite (ResidueField R)] in
theorem affineLift_injective {p:R}(hp:Irreducible p)(a:R)(k:ℕ):
    Function.Injective (affineLift p a k):=by
  intro x y h
  unfold affineLift at h
  rw [Ideal.Quotient.eq,show (a+p*powRep k x)-(a+p*powRep k y)=p*(powRep k x-powRep k y) by ring,
    uniformizer_mul_mem_succ_iff hp,←Ideal.Quotient.eq,powRep_spec,powRep_spec] at h
  exact h

omit [Finite (ResidueField R)] in
theorem affineLift_residue {p:R}(hp:Irreducible p)(a:R)(k:ℕ)(x:PowQuot R k):
    reduceToResidue (k+1) (by omega) (affineLift p a k x)=residue R a:=by
  unfold affineLift
  rw [reduceToResidue_apply_mk,map_add,map_mul]
  have H:residue R p=0:=(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hp.not_isUnit)
  rw [H,zero_mul,add_zero]

omit [Finite (ResidueField R)] in
theorem affineLift_surj_residue {p:R}(hp:Irreducible p)(a:R)(k:ℕ)
    (y:PowQuot R (k+1))(hy:reduceToResidue (k+1) (by omega) y=residue R a):
    ∃ x:PowQuot R k,affineLift p a k x=y:=by
  obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
  rw [reduceToResidue_apply_mk,←sub_eq_zero,←map_sub,residue_eq_zero_iff,
    hp.maximalIdeal_eq,Ideal.mem_span_singleton] at hy
  obtain ⟨t,ht⟩:=hy
  refine ⟨Ideal.Quotient.mk _ t,?_⟩
  rw [affineLift_mk hp,show a+p*t=b by rw [←ht];ring]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
