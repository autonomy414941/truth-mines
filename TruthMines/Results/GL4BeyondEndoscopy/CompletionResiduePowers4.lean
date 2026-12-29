-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import TruthMines.Core.NumberTheory.Arith.Place.IntegerUniformizer
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Actual completion does not change prime-power residue rings

This puts the local analytic Euler factor on the same finite rings
that occur in the integral monogenic-order ideal count. -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField
open scoped Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section FinitePlace

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "F" => v.place.Completion
local notation "O" => integers F
local notation "m" => IsLocalRing.maximalIdeal O

/-- Membership in each power of the actual maximal ideal of the
completed integer ring is the closed valuation ball of that radius. -/
theorem completionMaxIdealPow_mem_iff4 (n : ℕ) (x : O) :
    x ∈ m^n ↔ ‖(x : F)‖ ≤ v.step^(-(n : ℤ)) := by
  have hmax : m = Ideal.span {integerUniformizer v} := by
    ext y
    rw [Ideal.mem_span_singleton,←residue_eq_zero_iff_dvd_integerUniformizer]
    exact (Ideal.Quotient.eq_zero_iff_mem).symm
  rw [hmax,Ideal.span_singleton_pow,Ideal.mem_span_singleton,Local.dvd_iff_norm_le]
  change ‖(x : F)‖ ≤ ‖((integerUniformizer v : F)^n)‖ ↔ _
  rw [norm_integerUniformizer_pow]

/-- The canonical reduction map from the number ring onto every power
of the actual completed maximal ideal. -/
def completionIntegerRedPow4 (n : ℕ) : 𝓞 K →+* O ⧸ m^n :=
  (Ideal.Quotient.mk (m^n)).comp v.intHom

theorem completionIntegerRedPow4_surjective (n : ℕ) :
    Function.Surjective (completionIntegerRedPow4 v n) := by
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a,ha⟩ := v.approx_integer x.val x.property (zpow_pos v.step_pos (-(n : ℤ)))
  refine ⟨a,Ideal.Quotient.eq.mpr ?_⟩
  apply (completionMaxIdealPow_mem_iff4 v n _).mpr
  exact ha.le

theorem completionIntegerRedPow4_ker (n : ℕ) :
    RingHom.ker (completionIntegerRedPow4 v n) = v.asIdeal^n := by
  ext a
  change Ideal.Quotient.mk (m^n) (v.intHom a) = 0 ↔ a ∈ v.asIdeal^n
  rw [Ideal.Quotient.eq_zero_iff_mem,completionMaxIdealPow_mem_iff4]
  have he : ‖(v.intHom a : F)‖ = v.abv (a : K) := v.place.norm_algebraMap _
  rw [he]
  exact (v.mem_pow_iff a n).symm

/-- Canonical comparison for the entire prime-power residue tower. -/
def completionIntegerQuotPowEquiv4 (n : ℕ) :
    𝓞 K ⧸ v.asIdeal^n ≃+* O ⧸ m^n :=
  (Ideal.quotEquivOfEq (completionIntegerRedPow4_ker v n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (completionIntegerRedPow4_surjective v n))

theorem completionIntegerQuotPowEquiv4_mk (n : ℕ) (a : 𝓞 K) :
    completionIntegerQuotPowEquiv4 v n (Ideal.Quotient.mk (v.asIdeal^n) a) =
      Ideal.Quotient.mk (m^n) (v.intHom a) := by
  rw [completionIntegerQuotPowEquiv4,RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

end FinitePlace

end TruthMines.Results.GL4BeyondEndoscopy
