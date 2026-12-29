-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.QuadraticPowerQuotient
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.DyadicSquareShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The repeated-root branch of the quadratic overorder recurrence,
using the actual shifted monic polynomial, without dividing residue
classes by two at dyadic primes. -/
@[expose] public noncomputable section

open IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {R:Type*}[CommRing R][IsDomain R][IsDiscreteValuationRing R]
  [Finite (ResidueField R)]

private theorem repeated_root_exists (μ c:R)(hΔ:¬IsUnit (quadDisc μ c)):
    ∃ a:ResidueField R,quadEval (residue R μ) (residue R c) a=0:=by
  let μ₀:=residue R μ
  let c₀:=residue R c
  have d0:quadDisc μ₀ c₀=0:=by
    have H:residue R (quadDisc μ c)=0:=(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hΔ)
    simpa only [quadDisc,map_sub,map_mul,map_pow,map_ofNat] using H
  by_cases h₂:(2:ResidueField R)=0
  · have h₄:(4:ResidueField R)=0:=by rw [show (4:ResidueField R)=2^2 by norm_num,h₂];norm_num
    have μz:μ₀=0:=by
      unfold quadDisc at d0
      rw [h₄,zero_mul,sub_zero] at d0
      exact eq_zero_of_pow_eq_zero d0
    have i:Function.Injective (fun x:ResidueField R=>x^2):=by
      intro x y e
      apply sub_eq_zero.mp
      apply eq_zero_of_pow_eq_zero (n:=2)
      calc
        _=x^2+y^2-2*x*y:=by ring
        _=0:=by
          change x^2=y^2 at e
          rw [h₂,zero_mul,zero_mul,sub_zero,e,←two_mul,h₂,zero_mul]
    obtain ⟨a,ha⟩:=(Finite.surjective_of_injective i) (-c₀)
    refine ⟨a,?_⟩
    change quadEval μ₀ c₀ a=0
    change a^2= -c₀ at ha
    simp [quadEval,μz,ha]
  · refine ⟨μ₀/2,?_⟩
    change quadEval μ₀ c₀ (μ₀/2)=0
    unfold quadEval quadDisc at *
    field_simp [h₂]
    linear_combination -d0

omit [Finite (ResidueField R)] in
private theorem repeated_root_unique (μ c:R)(hΔ:¬IsUnit (quadDisc μ c))
    {a b:ResidueField R}(ha:quadEval (residue R μ) (residue R c) a=0)
    (hb:quadEval (residue R μ) (residue R c) b=0):a=b:=by
  have d0:quadDisc (residue R μ) (residue R c)=0:=by
    have H:residue R (quadDisc μ c)=0:=(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hΔ)
    simpa only [quadDisc,map_sub,map_mul,map_pow,map_ofNat] using H
  have E:=quadDisc_identity (residue R μ) (residue R c) a
  rw [ha,d0,mul_zero,add_zero] at E
  have e:=eq_zero_of_pow_eq_zero E
  have e':residue R μ=a+a:=by linear_combination -e
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n:=2)
  rw [quadEval_factor _ _ a b ha,e'] at hb
  have h':(b-a)^2=0:=by linear_combination hb
  rw [←neg_sub,neg_sq]
  exact h'

theorem rootCount_nonunit_disc_one (μ c:R)(hΔ:¬IsUnit (quadDisc μ c)):
    rootCount μ c 1=1:=by
  obtain ⟨a,ha⟩:=repeated_root_exists μ c hΔ
  obtain ⟨A,hA⟩:=Ideal.Quotient.mk_surjective a
  change residue R A=a at hA
  have h:quadEval (Ideal.Quotient.mk ((maximalIdeal R)^1) μ)
      (Ideal.Quotient.mk _ c) (Ideal.Quotient.mk _ A)=0:=by
    have HA:quadEval μ c A∈maximalIdeal R:=by
      rw [←residue_eq_zero_iff]
      simp only [quadEval,map_sub,map_pow,map_mul,map_add,hA]
      exact ha
    rw [←Ideal.Quotient.eq_zero_iff_mem,←pow_one (maximalIdeal R)] at HA
    simpa only [quadEval,map_sub,map_add,map_mul,map_pow] using HA
  let x:RootFiber μ c 1:=⟨Ideal.Quotient.mk _ A,h⟩
  let :Unique (RootFiber μ c 1):=⟨⟨x⟩,fun y=>by
    have E:=repeated_root_unique μ c hΔ (rootReduce μ c 1 le_rfl y).2
      (rootReduce μ c 1 le_rfl x).2
    obtain ⟨b,hb⟩:=Ideal.Quotient.mk_surjective y.1
    change reduceToResidue 1 le_rfl y.1=reduceToResidue 1 le_rfl x.1 at E
    rw [←hb] at E
    change residue R b=residue R A at E
    change y=x
    apply Subtype.ext
    rw [←hb,show x.1=Ideal.Quotient.mk _ A from rfl,Ideal.Quotient.eq,pow_one,←residue_eq_zero_iff,map_sub,E,sub_self]⟩
  exact Nat.card_unique

/-- Normalized quadratic overorder step, expressed in integral coordinates. -/
def HasQuadraticStep (p μ c:R):Prop:=
  ∃ a μ' c':R,2*a-μ= -(p*μ') ∧ quadEval μ c a=p^2*c'

variable [CharZero R]

omit [Finite (ResidueField R)] in
theorem hasQuadraticStep_iff (p μ c:R):
    HasQuadraticStep p μ c↔∃ β:R,quadDisc μ c=p^2*β∧SquareModFour β:=by
  constructor
  · rintro ⟨a,μ',c',h₁,h₂⟩
    refine ⟨μ'^2+4*(-c'),?_,μ',-c',rfl⟩
    have E:=quadDisc_identity μ c a
    rw [h₁,h₂,neg_sq] at E
    linear_combination -E
  · rintro ⟨β,hβ,s,w,hsw⟩
    have hf:(4:R)∣μ^2-(p*s)^2:=⟨c+p^2*w,by unfold quadDisc at hβ;rw [hsw] at hβ;linear_combination hβ⟩
    obtain ⟨a,ha⟩:=dvd_sub_of_four_dvd_sq_sub_sq hf
    have ha':2*a-μ= -(p*s):=by linear_combination -ha
    refine ⟨a,s,-w,ha',?_⟩
    have E:=quadDisc_identity μ c a
    rw [ha',neg_sq,hβ,hsw] at E
    apply mul_left_cancel₀ (show (4:R)≠0 by norm_num)
    linear_combination -E

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [CharZero R] in
theorem quadratic_shift_identity (p μ c a μ' c':R)
    (h₁:2*a-μ= -(p*μ'))(h₂:quadEval μ c a=p^2*c')(z:R):
    quadEval μ c (a+p*z)=p^2*quadEval μ' c' z:=by
  unfold quadEval at h₂ ⊢
  linear_combination h₂+(p*z)*h₁

theorem rootCount_step (p μ c a μ' c':R)(hp:Irreducible p)
    (h₁:2*a-μ= -(p*μ'))(h₂:quadEval μ c a=p^2*c')(k:ℕ):
    rootCount μ c (k+2)=residueCard R*rootCount μ' c' k:=by
  let h:k≤k+1:=Nat.le_succ k
  have memI(z:R):quadEval μ c (a+p*z)∈(maximalIdeal R)^(k+2)↔
      quadEval μ' c' z∈(maximalIdeal R)^k:=by
    rw [quadratic_shift_identity p μ c a μ' c' h₁ h₂,pow_two,mul_assoc,
      uniformizer_mul_mem_succ_iff hp (k+1),uniformizer_mul_mem_succ_iff hp k]
  have hres:∀y:RootFiber μ c (k+2),
      reduceToResidue (k+2) (by omega) y.1=residue R a:=by
    intro y
    have hΔ:¬IsUnit (quadDisc μ c):=by
      obtain ⟨β,hβ,_⟩:=(hasQuadraticStep_iff p μ c).1 ⟨a,μ',c',h₁,h₂⟩
      rw [hβ]
      intro H
      rw [pow_two] at H
      exact hp.not_isUnit (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left H : IsUnit (p*p)))
    have ha:quadEval (residue R μ) (residue R c) (residue R a)=0:=by
      have e:residue R p=0:=(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hp.not_isUnit)
      simpa [quadEval,e] using congrArg (residue R) h₂
    exact repeated_root_unique μ c hΔ (rootReduce μ c (k+2) (by omega) y).2 ha
  have H(z:PowQuot R (k+1)):
      quadEval (Ideal.Quotient.mk _ μ) (Ideal.Quotient.mk _ c) (affineLift p a (k+1) z)=0↔
       quadEval (Ideal.Quotient.mk _ μ') (Ideal.Quotient.mk _ c') (powFactor h z)=0:=by
    obtain ⟨t,rfl⟩:=Ideal.Quotient.mk_surjective z
    rw [affineLift_mk hp,powFactor_mk]
    have L:quadEval (Ideal.Quotient.mk ((maximalIdeal R)^(k+2)) μ)
        (Ideal.Quotient.mk _ c) (Ideal.Quotient.mk _ (a+p*t))=
        Ideal.Quotient.mk _ (quadEval μ c (a+p*t)):=by simp [quadEval]
    have R₀:quadEval (Ideal.Quotient.mk ((maximalIdeal R)^k) μ')
        (Ideal.Quotient.mk _ c') (Ideal.Quotient.mk _ t)=
        Ideal.Quotient.mk _ (quadEval μ' c' t):=by simp [quadEval]
    rw [L,R₀,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
    exact memI t
  let F:liftedRootFiber μ' c' h→RootFiber μ c (k+2):=fun z=>⟨affineLift p a (k+1) z.1,(H _).2 z.2⟩
  have inj:Function.Injective F:=fun x y e=>Subtype.ext (affineLift_injective hp a (k+1) (congrArg Subtype.val e))
  have surj:Function.Surjective F:=by
    intro x
    obtain ⟨y,hy⟩:=affineLift_surj_residue hp a (k+1) x.1 (hres x)
    have yroot:(quadEval (Ideal.Quotient.mk _ μ') (Ideal.Quotient.mk _ c') (powFactor h y)=0):=
      (H y).1 (hy.symm ▸ x.2)
    exact ⟨⟨y,yroot⟩,Subtype.ext hy⟩
  rw [rootCount,Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩).symm,liftedRootFiber_card]
  simp

omit [Finite (ResidueField R)] [CharZero R] in
theorem rootCount_no_step (p μ c:R)(hp:Irreducible p)(hΔ:¬IsUnit (quadDisc μ c))
    (hstep:¬HasQuadraticStep p μ c)(k:ℕ):rootCount μ c (k+2)=0:=by
  have :IsEmpty (RootFiber μ c (k+2)):=⟨fun x=>by
    obtain ⟨a,ha⟩:=Ideal.Quotient.mk_surjective x.1
    have hF:quadEval μ c a∈(maximalIdeal R)^(k+2):=by
      rw [←Ideal.Quotient.eq_zero_iff_mem]
      have E:=x.2
      rw [←ha] at E
      simpa only [quadEval,map_sub,map_add,map_mul,map_pow] using E
    have cD:p^2∣quadEval μ c a:=by
      have e:(maximalIdeal R)^(k+2)≤(maximalIdeal R)^2:=Ideal.pow_le_pow_right (by omega)
      have H:=e hF
      rwa [hp.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at H
    have hD:p∣2*a-μ:=by
      have E:=quadDisc_identity μ c a
      have d0:residue R (quadDisc μ c)=0:=(residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hΔ)
      have f0:residue R (quadEval μ c a)=0:=
        (residue_eq_zero_iff _).2 ((Ideal.pow_le_self (by omega : (k+2)≠0)) hF)
      have D:=congrArg (residue R) E
      simp only [map_pow,d0,f0,map_mul,map_add,mul_zero,add_zero] at D
      have H:=eq_zero_of_pow_eq_zero D
      rwa [residue_eq_zero_iff,hp.maximalIdeal_eq,Ideal.mem_span_singleton] at H
    obtain ⟨c',hc'⟩:=cD
    obtain ⟨s,hs⟩:=hD
    exact hstep ⟨a,-s,c',by rw [hs,mul_neg,neg_neg],hc'⟩⟩
  exact Nat.card_of_isEmpty

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
