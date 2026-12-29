-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.QuadraticReducedCoefficients
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.CompletionResiduePowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact coefficient-level comparison with the rank-two reduced
monogenic ideal zeta function, including the singular discriminant.
The proof is the quadratic overorder/root recurrence, not an equality
of labels or an assumption of the required Hilbert-symbol bridge. -/
@[expose] public noncomputable section

open NumberField IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K:Type*}[Field K][NumberField K] (v:FinPlace K)
abbrev locMap:=algebraMap (LocalIntegers v) (LocalField v)

local instance : CharZero (LocalField v) where
  cast_injective := by
    intro m n h
    have e : algebraMap K (LocalField v) (m : K) =
        algebraMap K (LocalField v) (n : K) := by simpa only [map_natCast] using h
    exact Nat.cast_injective ((algebraMap K (LocalField v)).injective e)

theorem localIntegers_charZero : CharZero (LocalIntegers v) where
  cast_injective := by
    intro m n h
    have e : (m : LocalField v) = (n : LocalField v) := by
      simpa only [map_natCast] using congrArg (locMap v) h
    exact Nat.cast_injective e

local instance : CharZero (LocalIntegers v) := localIntegers_charZero v

def LocalOverorder (p Δ:LocalIntegers v)(r:ℕ):Prop:=
  ∃ β:LocalIntegers v,Δ=p^(2*r)*β∧SquareModFour β

def localHilbertTerm (p Δ:LocalIntegers v)(r ν:ℕ):ℤ:=
  if LocalOverorder v p Δ r then
    (restrictedHilbertSymbol v p (locMap v Δ/(locMap v p)^(2*r)))^ν
  else 0

def localHilbertSum (p Δ:LocalIntegers v)(m:ℕ):ℤ:=
  ∑ r ∈ Finset.range (m/2+1),(residueCard (LocalIntegers v):ℤ)^r*
    localHilbertTerm v p Δ r (m-2*r)

theorem localOverorder_zero_iff (p Δ:LocalIntegers v):
    LocalOverorder v p Δ 0↔SquareModFour Δ:=by simp [LocalOverorder]

theorem localHilbertTerm_zero (p Δ:LocalIntegers v)(h:SquareModFour Δ)(ν:ℕ):
    localHilbertTerm v p Δ 0 ν=(restrictedHilbertSymbol v p (locMap v Δ))^ν:=by
  unfold localHilbertTerm
  simp [(localOverorder_zero_iff v p Δ).2 h]

theorem quadDisc_squareModFour (μ c:LocalIntegers v):SquareModFour (quadDisc μ c):=
  ⟨μ,-c,by unfold quadDisc;ring⟩

private theorem squareModFour_mul_sq {R:Type*}[CommRing R]{β:R}(h:SquareModFour β)(x:R):
    SquareModFour (x^2*β):=by
  obtain ⟨s,w,hw⟩:=h
  exact ⟨x*s,x^2*w,by rw [hw];ring⟩

private theorem local_overorder_succ (p Δ Δ':LocalIntegers v)(hp:Irreducible p)
    (h:Δ=p^2*Δ')(r:ℕ):
    LocalOverorder v p Δ (r+1)↔LocalOverorder v p Δ' r:=by
  have E:p^(2*(r+1))=p^2*p^(2*r):=by rw [show 2*(r+1)=2+2*r by omega,pow_add]
  constructor
  · rintro ⟨β,hβ,e⟩
    rw [E,h,mul_assoc] at hβ
    exact ⟨β,mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hβ,e⟩
  · rintro ⟨β,hβ,e⟩
    exact ⟨β,by rw [E,h,hβ];ring,e⟩

private theorem local_term_succ (p Δ Δ':LocalIntegers v)(hp:Irreducible p)
    (h:Δ=p^2*Δ')(r ν:ℕ):
    localHilbertTerm v p Δ (r+1) ν=localHilbertTerm v p Δ' r ν:=by
  have E:locMap v Δ/(locMap v p)^(2*(r+1))=locMap v Δ'/(locMap v p)^(2*r):=by
    rw [h,map_mul,map_pow,show 2*(r+1)=2+2*r by omega,pow_add]
    have h0:locMap v p≠0:=by simpa [locMap] using hp.ne_zero
    field_simp
  unfold localHilbertTerm
  rw [local_overorder_succ v p Δ Δ' hp h r,E]

private theorem local_term_noStep (p μ c:LocalIntegers v)
    (h:¬HasQuadraticStep p μ c)(r ν:ℕ):
    localHilbertTerm v p (quadDisc μ c) (r+1) ν=0:=by
  unfold localHilbertTerm
  split
  next H =>
    obtain ⟨β,hβ,hB⟩:=H
    exfalso
    apply h
    apply (hasQuadraticStep_iff p μ c).2
    refine ⟨(p^r)^2*β,?_,squareModFour_mul_sq hB _⟩
    rw [hβ,show 2*(r+1)=2+r*2 by omega,pow_add,pow_mul]
    ring
  next => rfl

theorem localHilbertSum_zero (p μ c:LocalIntegers v):
    localHilbertSum v p (quadDisc μ c) 0=1:=by
  unfold localHilbertSum
  simp [localHilbertTerm_zero v p _ (quadDisc_squareModFour v μ c)]

theorem localHilbertSum_one (p μ c:LocalIntegers v):
    localHilbertSum v p (quadDisc μ c) 1=
      restrictedHilbertSymbol v p (locMap v (quadDisc μ c)):=by
  unfold localHilbertSum
  simp [localHilbertTerm_zero v p _ (quadDisc_squareModFour v μ c)]

theorem localHilbertSum_no_step (p μ c:LocalIntegers v)
    (h:¬HasQuadraticStep p μ c)(m:ℕ):
    localHilbertSum v p (quadDisc μ c) m=
      (restrictedHilbertSymbol v p (locMap v (quadDisc μ c)))^m:=by
  unfold localHilbertSum
  rw [Finset.sum_eq_single 0]
  · simp [localHilbertTerm_zero v p _ (quadDisc_squareModFour v μ c)]
  · intro r _ hr
    obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr
    rw [local_term_noStep v p μ c h r,mul_zero]
  · simp

theorem localHilbertSum_step (p μ c a μ' c':LocalIntegers v)(hp:Irreducible p)
    (h₁:2*a-μ= -(p*μ'))(h₂:quadEval μ c a=p^2*c')(m:ℕ):
    localHilbertSum v p (quadDisc μ c) (m+2)=
      (residueCard (LocalIntegers v):ℤ)*localHilbertSum v p (quadDisc μ' c') m:=by
  have hD:quadDisc μ c=p^2*quadDisc μ' c':=by
    have H:=quadDisc_identity μ c a
    rw [h₁,h₂,neg_sq] at H
    unfold quadDisc at H ⊢
    linear_combination -H
  have hn:¬IsUnit (quadDisc μ c):=by
    rw [hD,pow_two]
    intro H
    exact hp.not_isUnit (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left H : IsUnit (p*p)))
  unfold localHilbertSum
  rw [show (m+2)/2+1=(m/2+1)+1 by omega,Finset.sum_range_succ']
  have hz:localHilbertTerm v p (quadDisc μ c) 0 (m+2-2*0)=0:=by
    rw [localHilbertTerm_zero v p _ (quadDisc_squareModFour v μ c),
      restrictedHilbertSymbol_of_nonunit v p _ hn]
    simp
  rw [hz,mul_zero,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have e:(m+2)-2*(r+1)=m-2*r:=by omega
  rw [e,local_term_succ v p _ _ hp hD,pow_succ]
  ring

/-- Pointwise equality of the literal reduced coefficient and the exact
weighted restricted-conic expression at every residue characteristic. -/
theorem localReducedIdealCoeff_two_eq_hilbert_sum (p:LocalIntegers v)(hp:Irreducible p)
    (μ c:LocalIntegers v)(m:ℕ):
    quadraticReducedCoeff μ c m=localHilbertSum v p (quadDisc μ c) m:=by
  let :=adic_integer_henselian v
  induction m using Nat.strong_induction_on generalizing μ c with
  | h m ih =>
    by_cases S:HasQuadraticStep p μ c
    · obtain ⟨a,μ',c',h₁,h₂⟩:=S
      have hn:¬IsUnit (quadDisc μ c):=by
        obtain ⟨β,hβ,_⟩:=(hasQuadraticStep_iff p μ c).1 ⟨a,μ',c',h₁,h₂⟩
        rw [hβ,pow_two]
        intro H
        exact hp.not_isUnit (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left H : IsUnit (p*p)))
      rcases m with _|m
      · rw [quadraticReducedCoeff_zero,localHilbertSum_zero]
      rcases m with _|m
      · rw [quadraticReducedCoeff_one_nonunit μ c hn,localHilbertSum_one,
          restrictedHilbertSymbol_of_nonunit v p _ hn]
      · rw [quadraticReducedCoeff_step p μ c a μ' c' hp h₁ h₂,
          localHilbertSum_step v p μ c a μ' c' hp h₁ h₂,ih m (by omega) μ' c']
    · rw [localHilbertSum_no_step v p μ c S]
      by_cases hΔ:IsUnit (quadDisc μ c)
      · exact quadraticReducedCoeff_unit μ c hΔ _ (restrictedHilbertSymbol_unit_cases v hp hΔ)
          (restrictedHilbertSymbol_of_square_congruence_iff v hp hΔ (quadDisc_squareModFour v μ c)) m
      · rw [restrictedHilbertSymbol_of_nonunit v p _ hΔ]
        cases m with
        | zero => rw [quadraticReducedCoeff_zero,pow_zero]
        | succ m => rw [quadraticReducedCoeff_no_step p μ c hp hΔ S,zero_pow (by omega)]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
