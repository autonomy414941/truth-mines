-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.QuadraticRepeatedRoots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Passing from the established rank-two ideal counts to the reduced
coefficients; the exact quadratic overorder step advances two degrees. -/
@[expose] public noncomputable section

open IsLocalRing IsDiscreteValuationRing
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {R:Type*}[CommRing R][IsDomain R][IsDiscreteValuationRing R]
  [Finite (ResidueField R)]

abbrev quadraticReducedCoeff (μ c:R):ℕ→ℤ:=localReducedIdealCoeff R 2 (fun _=>μ) c

omit [Finite (ResidueField R)] in
theorem quadraticReducedCoeff_zero (μ c:R):quadraticReducedCoeff μ c 0=1:=by
  change (localIdealCount R 2 (fun _=>μ) c 0:ℤ)=1
  rw [localIdealCount_zero];rfl

theorem quadraticReducedCoeff_add (μ c:R)(k:ℕ):
    quadraticReducedCoeff μ c (k+1)+quadraticReducedCoeff μ c k=(rootCount μ c (k+1):ℤ):=by
  cases k with
  | zero =>
    have e:=quadratic_ideal_count_recurrence μ c 1
    simp at e
    change (localIdealCount R 2 (fun _=>μ) c 1:ℤ)-_+_=_
    rw [e,localIdealCount_zero,quadraticReducedCoeff_zero]
    ring
  | succ k =>
    have e:=quadratic_ideal_count_recurrence μ c (k+2)
    simp [show 2≤k+2 by omega] at e
    change ((localIdealCount R 2 (fun _=>μ) c (k+2):ℤ)-localIdealCount R 2 (fun _=>μ) c (k+1))+
      ((localIdealCount R 2 (fun _=>μ) c (k+1):ℤ)-localIdealCount R 2 (fun _=>μ) c k)=_
    rw [e,Nat.cast_add]
    ring

theorem quadraticReducedCoeff_one_nonunit (μ c:R)(hΔ:¬IsUnit (quadDisc μ c)):
    quadraticReducedCoeff μ c 1=0:=by
  have E:=quadraticReducedCoeff_add μ c 0
  rw [quadraticReducedCoeff_zero,rootCount_nonunit_disc_one μ c hΔ] at E
  norm_num at E
  linarith

variable [CharZero R]

theorem quadraticReducedCoeff_unit [HenselianLocalRing R](μ c:R)
    (hΔ:IsUnit (quadDisc μ c))(σ:ℤ)(hσ:σ=1∨σ= -1)
    (H:σ=1↔∃ s:R,s^2=quadDisc μ c)(k:ℕ):
    quadraticReducedCoeff μ c k=σ^k:=by
  induction k with
  | zero => rw [quadraticReducedCoeff_zero,pow_zero]
  | succ k ih =>
    have e:=quadraticReducedCoeff_add μ c k
    rw [ih,rootCount_unit_disc μ c hΔ (k+1) (by omega)] at e
    rcases hσ with h|h
    · have hs:=H.1 h
      simp [h,hs] at e ⊢
      linarith
    · have hs:¬∃ s:R,s^2=quadDisc μ c:=by
        intro q
        have F:=H.2 q
        rw [h] at F
        norm_num at F
      simp only [h,hs,ite_false,Nat.cast_zero] at e ⊢
      rw [pow_succ]
      linarith

omit [CharZero R] in
theorem quadraticReducedCoeff_no_step (p μ c:R)(hp:Irreducible p)(hΔ:¬IsUnit (quadDisc μ c))
    (hstep:¬HasQuadraticStep p μ c)(k:ℕ):
    quadraticReducedCoeff μ c (k+1)=0:=by
  induction k with
  | zero => exact quadraticReducedCoeff_one_nonunit μ c hΔ
  | succ k ih =>
    have e:=quadraticReducedCoeff_add μ c (k+1)
    rw [ih,rootCount_no_step p μ c hp hΔ hstep k,Nat.cast_zero,add_zero] at e
    exact e

theorem quadraticReducedCoeff_step (p μ c a μ' c':R)(hp:Irreducible p)
    (h₁:2*a-μ= -(p*μ'))(h₂:quadEval μ c a=p^2*c')(k:ℕ):
    quadraticReducedCoeff μ c (k+2)=(residueCard R:ℤ)*quadraticReducedCoeff μ' c' k:=by
  have hΔ:¬IsUnit (quadDisc μ c):=by
    obtain ⟨β,hβ,_⟩:=(hasQuadraticStep_iff p μ c).1 ⟨a,μ',c',h₁,h₂⟩
    rw [hβ,pow_two]
    intro H
    exact hp.not_isUnit (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left H : IsUnit (p*p)))
  induction k with
  | zero =>
    have e:=quadraticReducedCoeff_add μ c 1
    rw [quadraticReducedCoeff_one_nonunit μ c hΔ,rootCount_step p μ c a μ' c' hp h₁ h₂ 0,
      rootCount_zero] at e
    rw [quadraticReducedCoeff_zero]
    simpa using e
  | succ k ih =>
    have e:=quadraticReducedCoeff_add μ c (k+2)
    rw [ih,rootCount_step p μ c a μ' c' hp h₁ h₂ (k+1),Nat.cast_mul] at e
    have e':=quadraticReducedCoeff_add μ' c' k
    rw [←e'] at e
    linarith only [e]

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
