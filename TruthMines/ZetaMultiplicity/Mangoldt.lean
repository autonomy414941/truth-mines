module

public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith

/-!
# Grouping powers of prime ideals by their norm

A fixed rational prime power comes from at most one exponent for
each place above its prime. The cardinality bound suffices here.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory Arith NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {K : Type} [Field K] [NumberField K]

def primePower (i : FinPlace K × ℕ) : ℕ := i.1.asIdeal.absNorm ^ (i.2 + 1)

theorem power_gt (i : FinPlace K × ℕ) : 1 < primePower i :=
  one_lt_pow₀ (NumberField.HeightOneSpectrum.one_lt_absNorm i.1) (by omega)

theorem power_log (i : FinPlace K × ℕ) :
    Real.log (primePower i) = ((i.2 : ℝ) + 1) * Real.log i.1.asIdeal.absNorm := by
  rw [primePower, Nat.cast_pow, Real.log_pow]
  push_cast
  rfl

private theorem same_prime {i j : FinPlace K × ℕ} (h : primePower i = primePower j) :
    i.1.resPrime.val = j.1.resPrime.val := by
  rw [primePower, primePower, i.1.absNorm_eq, j.1.absNorm_eq, ← pow_mul, ← pow_mul] at h
  have hd : i.1.resPrime.val ∣ j.1.resPrime.val := by
    refine i.1.resPrime.property.dvd_of_dvd_pow (n := j.1.f * (j.2 + 1)) ?_
    rw [← h]
    exact dvd_pow_self _ (mul_ne_zero i.1.f_pos.ne' (Nat.succ_ne_zero _))
  exact ((Nat.dvd_prime j.1.resPrime.property).mp hd).resolve_left i.1.resPrime.property.ne_one

/-- The coefficient of `n⁻ˢ` in the negative logarithmic derivative. -/
def mangoldt (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑' i : (primePower (K := K) ⁻¹' {n}), Real.log i.val.1.asIdeal.absNorm

theorem mangoldt_nonneg (K : Type) [Field K] [NumberField K] (n : ℕ) :
    0 ≤ mangoldt K n :=
  tsum_nonneg fun i => Real.log_nonneg (by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm i.val.1).le)

theorem mangoldt_zero (K : Type) [Field K] [NumberField K] : mangoldt K 0 = 0 := by
  have : IsEmpty (primePower (K := K) ⁻¹' {0}) := by
    constructor
    intro i
    exact (one_pos.trans (power_gt i.val)).ne' i.property
  exact tsum_empty

theorem mangoldt_bound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    mangoldt K n ≤ Module.finrank ℚ K * Real.log n := by
  let I := primePower (K := K) ⁻¹' {n}
  have hl : 0 ≤ Real.log n := by
    rcases n.eq_zero_or_pos with rfl | h
    · simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  rcases isEmpty_or_nonempty I with hI | ⟨i⟩
  · have : mangoldt K n = 0 := tsum_empty
    rw [this]
    positivity
  obtain ⟨i⟩ := i
  let p := i.val.1.resPrime.val
  have : Fact p.Prime := ⟨i.val.1.resPrime.property⟩
  let J := pPlaces K p
  let g (j : I) : J := ⟨j.val.1, mem_pPlaces.mpr
    (same_prime ((show primePower j.val = n from j.property).trans
      (show primePower i.val = n from i.property).symm))⟩
  have hg : Function.Injective g := by
    intro j k he
    have hu : j.val.1 = k.val.1 := congrArg Subtype.val he
    have h : primePower j.val = primePower k.val := (show primePower j.val = n from j.property).trans
      (show primePower k.val = n from k.property).symm
    rw [primePower, primePower, hu] at h
    have hv := Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm k.val.1) h
    exact Subtype.ext (Prod.ext hu (Nat.succ.inj hv))
  let _ : Fintype I := Fintype.ofInjective g hg
  have hcard : Fintype.card I ≤ Module.finrank ℚ K := by
    refine (Fintype.card_le_of_injective g hg).trans ?_
    rw [Fintype.card_coe]
    exact card_pPlaces_le K p
  change (∑' j : I, Real.log j.val.1.asIdeal.absNorm) ≤ _
  rw [tsum_fintype]
  apply le_trans (b := ∑ _j : I, Real.log n)
  · apply Finset.sum_le_sum
    intro j _
    apply Real.log_le_log (by exact_mod_cast (one_pos.trans
      (NumberField.HeightOneSpectrum.one_lt_absNorm j.val.1)))
    rw [← (show primePower j.val = n from j.property)]
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hl

end TruthMines.ZetaMultiplicity
