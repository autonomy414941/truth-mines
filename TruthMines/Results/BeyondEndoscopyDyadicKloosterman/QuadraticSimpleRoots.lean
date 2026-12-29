-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.QuadraticIdealCount
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicConicHensel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Counting the actual quadratic roots in prime-power residue rings
when the discriminant is a unit, including dyadic residue characteristic.
The Hensel lift is used only at a simple residue root. -/
@[expose] public noncomputable section

open Polynomial IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith
open scoped Classical Polynomial
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

def quadDisc {R:Type*}[CommRing R](μ c:R):R:=μ^2-4*c

theorem quadDisc_identity {R:Type*}[CommRing R](μ c x:R):
    (2*x-μ)^2=quadDisc μ c+4*quadEval μ c x:=by unfold quadDisc quadEval;ring

theorem quadEval_diff {R:Type*}[CommRing R](μ c x y:R):
    quadEval μ c x-quadEval μ c y=(x-y)*(x+y-μ):=by unfold quadEval;ring

theorem quadEval_factor {R:Type*}[CommRing R](μ c a x:R)(h:quadEval μ c a=0):
    quadEval μ c x=(x-a)*(x-(μ-a)):=by
  unfold quadEval at h ⊢
  linear_combination h

variable {R:Type*}[CommRing R][IsDomain R][IsDiscreteValuationRing R]
  [Finite (ResidueField R)]

def ResidueRoot (μ c:R):Type _ :=
  {x:ResidueField R // quadEval (residue R μ) (residue R c) x=0}

def reduceToResidue (k:ℕ)(hk:1≤k):PowQuot R k→+*ResidueField R:=
  Ideal.Quotient.factor (by simpa only [pow_one] using Ideal.pow_le_pow_right (I:=maximalIdeal R) hk)

omit [Finite (ResidueField R)] in
theorem reduceToResidue_apply_mk (k:ℕ)(hk:1≤k)(x:R):
    reduceToResidue k hk (Ideal.Quotient.mk _ x)=residue R x:=rfl

def rootReduce (μ c:R)(k:ℕ)(hk:1≤k):RootFiber μ c k→ResidueRoot μ c:=fun x=>
  ⟨reduceToResidue k hk x.1,by
    have H:=congrArg (reduceToResidue k hk) x.2
    simp only [quadEval,map_sub,map_add,map_pow,map_mul,map_zero,reduceToResidue_apply_mk] at H ⊢
    exact H⟩

omit [Finite (ResidueField R)] in
private theorem derivative_ne_zero (μ c:R)(hΔ:IsUnit (quadDisc μ c))(x:ResidueRoot μ c):
    2*x.1-residue R μ≠0:=by
  have e:=quadDisc_identity (residue R μ) (residue R c) x.1
  rw [x.2,mul_zero,add_zero] at e
  have e':quadDisc (residue R μ) (residue R c)=residue R (quadDisc μ c):=by simp only [quadDisc,map_sub,map_mul,map_pow,map_ofNat]
  rw [e'] at e
  exact fun h=> (hΔ.map (residue R)).ne_zero (by rw [←e,h];norm_num)

omit [Finite (ResidueField R)] in
private theorem root_simple_lift [HenselianLocalRing R] (μ c:R)
    (hΔ:IsUnit (quadDisc μ c))(x:ResidueRoot μ c):
    ∃ a:R,quadEval μ c a=0∧residue R a=x.1:=by
  have h₀:aeval x.1 (quadPoly μ c)=0:=by
    simpa [quadPoly,quadEval] using x.2
  have h₁:aeval x.1 (quadPoly μ c).derivative≠0:=by
    simpa [quadPoly,derivative_mul,show (1:ResidueField R)+1=2 by ring] using derivative_ne_zero μ c hΔ x
  obtain ⟨a,ha,hx⟩:=exists_simple_lift (quadPoly_monic μ c) x.1 h₀ h₁
  exact ⟨a,by simpa [quadPoly,quadEval] using ha,hx⟩

omit [Finite (ResidueField R)] in
private theorem rootReduce_injective (μ c:R)(hΔ:IsUnit (quadDisc μ c))
    (k:ℕ)(hk:1≤k):Function.Injective (rootReduce μ c k hk):=by
  intro x y he
  obtain ⟨a,ha⟩:=Ideal.Quotient.mk_surjective x.1
  obtain ⟨b,hb⟩:=Ideal.Quotient.mk_surjective y.1
  have ax:quadEval μ c a∈(maximalIdeal R)^k:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    have E:=x.2
    rw [←ha] at E
    simpa only [quadEval,map_sub,map_add,map_pow,map_mul] using E
  have byy:quadEval μ c b∈(maximalIdeal R)^k:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    have E:=y.2
    rw [←hb] at E
    simpa only [quadEval,map_sub,map_add,map_pow,map_mul] using E
  have ab:residue R a=residue R b:=by
    have H:=congrArg Subtype.val he
    change reduceToResidue k hk x.1=reduceToResidue k hk y.1 at H
    rw [←ha,←hb,reduceToResidue_apply_mk,reduceToResidue_apply_mk] at H
    exact H
  have Ha:residue R a=(rootReduce μ c k hk x).1:=by
    change _=reduceToResidue k hk x.1
    rw [←ha,reduceToResidue_apply_mk]
  have U:IsUnit (a+b-μ):=by
    apply (residue_ne_zero_iff_isUnit _).1
    rw [map_sub,map_add,←ab,←two_mul,Ha]
    exact derivative_ne_zero μ c hΔ (rootReduce μ c k hk x)
  have fa:(a-b)*(a+b-μ)∈(maximalIdeal R)^k:=by
    rw [←quadEval_diff μ c a b]
    exact Ideal.sub_mem _ ax byy
  obtain ⟨u,hu⟩:=U
  have E:a-b=((a-b)*(a+b-μ))*(↑u⁻¹:R):=by rw [←hu,mul_assoc,Units.mul_inv,mul_one]
  apply Subtype.ext
  rw [←ha,←hb,Ideal.Quotient.eq,E]
  exact Ideal.mul_mem_right _ _ fa

omit [Finite (ResidueField R)] in
theorem rootCount_unit_disc_eq_residueCount [HenselianLocalRing R]
    (μ c:R)(hΔ:IsUnit (quadDisc μ c))(k:ℕ)(hk:1≤k):
    rootCount μ c k=Nat.card (ResidueRoot μ c):=by
  have surj:Function.Surjective (rootReduce μ c k hk):=by
    intro x
    obtain ⟨a,ha,hx⟩:=root_simple_lift μ c hΔ x
    have R₀:quadEval (Ideal.Quotient.mk _ μ) (Ideal.Quotient.mk _ c) (Ideal.Quotient.mk ((maximalIdeal R)^k) a)=0:=by
      simpa only [quadEval,map_sub,map_add,map_mul,map_pow,map_zero] using
        congrArg (Ideal.Quotient.mk ((maximalIdeal R)^k)) ha
    refine ⟨⟨Ideal.Quotient.mk _ a,R₀⟩,Subtype.ext ?_⟩
    exact hx
  exact Nat.card_congr (Equiv.ofBijective _ ⟨rootReduce_injective μ c hΔ k hk,surj⟩)

variable [CharZero R]

omit [Finite (ResidueField R)] in
private theorem root_exists_of_square (μ c:R)(h:∃ s:R,s^2=quadDisc μ c):
    ∃ a:R,quadEval μ c a=0:=by
  obtain ⟨s,hs⟩:=h
  have h₁:(4:R)∣μ^2-s^2:=⟨c,by unfold quadDisc at hs;linear_combination -hs⟩
  obtain ⟨a,ha⟩:=dvd_sub_of_four_dvd_sq_sub_sq h₁
  refine ⟨a,?_⟩
  have e:2*a-μ= -s:=by linear_combination -ha
  have H:=quadDisc_identity μ c a
  rw [e,neg_sq,hs] at H
  have h₄:(4:R)≠0:=by norm_num
  exact (mul_eq_zero.mp (show 4*quadEval μ c a=0 by linear_combination -H)).resolve_left h₄

omit [Finite (ResidueField R)] [CharZero R] in
private theorem residueRoot_card_eq_two (μ c:R)(hΔ:IsUnit (quadDisc μ c))
    (a:R)(ha:quadEval μ c a=0):Nat.card (ResidueRoot μ c)=2:=by
  let A:=residue R a
  let B:=residue R μ-A
  have hA:quadEval (residue R μ) (residue R c) A=0:=by
    simpa only [quadEval,map_sub,map_add,map_pow,map_mul,map_zero] using congrArg (residue R) ha
  have hB:quadEval (residue R μ) (residue R c) B=0:=by
    rw [quadEval_factor _ _ A _ hA]
    simp [B]
  have ne: A≠B:=by
    intro E
    have d:=derivative_ne_zero μ c hΔ ⟨A,hA⟩
    apply d
    change 2*A-residue R μ=0
    dsimp [B] at E
    linear_combination E
  let F:Bool→ResidueRoot μ c:=fun b=>if b then ⟨A,hA⟩ else ⟨B,hB⟩
  have inj:Function.Injective F:=by
    intro x y h
    cases x <;> cases y <;> simp [F] at h ⊢
    · exact (ne (congrArg Subtype.val h).symm).elim
    · exact (ne (congrArg Subtype.val h)).elim
  have surj:Function.Surjective F:=by
    intro x
    have e:=x.2
    rw [quadEval_factor _ _ A _ hA] at e
    rcases mul_eq_zero.mp e with h|h
    · exact ⟨true,Subtype.ext (sub_eq_zero.mp h).symm⟩
    · exact ⟨false,Subtype.ext (sub_eq_zero.mp h).symm⟩
  simpa using (Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩)).symm

omit [Finite (ResidueField R)] in
/-- When the discriminant is a unit, every positive-exponent root count
is two or zero, according to the genuine square class. -/
theorem rootCount_unit_disc [HenselianLocalRing R]
    (μ c:R)(hΔ:IsUnit (quadDisc μ c))(k:ℕ)(hk:1≤k):
    rootCount μ c k=if ∃ s:R,s^2=quadDisc μ c then 2 else 0:=by
  rw [rootCount_unit_disc_eq_residueCount μ c hΔ k hk]
  split
  next h =>
    obtain ⟨a,ha⟩:=root_exists_of_square μ c h
    exact residueRoot_card_eq_two μ c hΔ a ha
  next h =>
    have :IsEmpty (ResidueRoot μ c):=⟨fun x=>by
      obtain ⟨a,ha,_⟩:=root_simple_lift μ c hΔ x
      apply h
      exact ⟨2*a-μ,by rw [quadDisc_identity,ha,mul_zero,add_zero]⟩⟩
    exact Nat.card_of_isEmpty

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
