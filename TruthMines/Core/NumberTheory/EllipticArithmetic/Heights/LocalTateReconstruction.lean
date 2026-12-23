module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTatePrecision
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateRationalRecovery
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateRationality
public import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# Müller–Stoll finite-place reconstruction

For a given finite place and any integral elliptic Weierstrass equation,
(N d+1) digits of a primitive Kummer representative determine the exact
rational local correction once (3·4^N>d^3). Here (d) is the discriminant
order and (N) is the number of doublings. The normalized local Néron
height then also needs the ordinary affine pole order.

This proves the finite-place reconstruction of Müller–Stoll, Algorithm 4.4
and Proposition 4.5 (arXiv:1509.08748), using a finite search through rational
numbers in the certified interval instead of continued fractions. It
makes no complexity claim.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical

set_option autoImplicit false

variable {A : Type*} [Field A] [NumberField A] (v : FinPlace A)
local notation "K" => v.place.Completion
local notation "O" => integers K

/-- The given digit modulus is exactly the corresponding power of the
maximal ideal in the completed field's integer ring. -/
theorem tatePrecisionIdeal_eq_maximalIdeal_pow (n : ℕ) :
    tatePrecisionIdeal v n = (IsLocalRing.maximalIdeal O)^n := by
  have hGen : Ideal.span ({tateUniformizer v} : Set O) = IsLocalRing.maximalIdeal O := by
    ext a
    rw [mem_span_iff_norm_le,mem_maximalIdeal_iff_norm]
    have hc : ‖(tateUniformizer v : K)‖ = v.step ^ (-1 : ℤ) := by
      simpa only [pow_one,Int.natCast_one] using norm_tateUniformizer_pow v 1
    change ‖(a : K)‖ ≤ ‖(tateUniformizer v : K)‖ ↔ ‖(a : K)‖ < 1
    rw [hc]
    constructor
    · intro h
      have hp : v.step ^ (-1 : ℤ) < 1 := by
        rw [zpow_neg_one]
        exact inv_lt_one_of_one_lt₀ v.one_lt_step
      exact h.trans_lt hp
    · intro h
      by_cases ha : (a : K) = 0
      · rw [ha,norm_zero]
        exact zpow_nonneg v.step_pos.le _
      obtain ⟨j,hj⟩ := v.norm_eq_step ha
      rw [hj,← zpow_zero v.step,zpow_lt_zpow_iff_right₀ v.one_lt_step] at h
      rw [hj,zpow_le_zpow_iff_right₀ v.one_lt_step]
      omega
  rw [← hGen,Ideal.span_singleton_pow]
  rfl

/-- All of the residue rings used by the precision loop are finite. -/
theorem finite_tateResidue (n : ℕ) : Finite (TateResidue v n) := by
  change Finite (O ⧸ tatePrecisionIdeal v n)
  rw [tatePrecisionIdeal_eq_maximalIdeal_pow]
  let M := IsLocalRing.maximalIdeal O
  let : Finite (O ⧸ M) := inferInstanceAs (Finite (res K))
  have hM : M.FG := IsNoetherian.noetherian M
  exact Ideal.finite_quotient_pow hM n

private theorem nat_succ_le_pow_four (n : ℕ) : n+1 ≤ 4^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

/-- There is a finite cutoff for every discriminant depth. -/
theorem exists_reconstructionSteps (d : ℕ) : ∃ N : ℕ, d^3 < 3*4^N := by
  have h := nat_succ_le_pow_four (d^3)
  exact ⟨d^3,by omega⟩

/-- The least number of doublings sufficient for the certified rational
reconstruction; equivalent to the strict integral cutoff in the paper. -/
noncomputable def tateReconstructionSteps (d : ℕ) : ℕ :=
  Nat.find (exists_reconstructionSteps d)

theorem tateReconstructionSteps_spec (d : ℕ) :
    d^3 < 3*4^(tateReconstructionSteps d) := by
  unfold tateReconstructionSteps
  exact Nat.find_spec (exists_reconstructionSteps d)

/-- The finite-place rational correction, from the actual integral curve
coefficients, discriminant depth, and primitive residue vector only. -/
noncomputable def finitePlaceTateCorrection_reconstruct (U : WeierstrassCurve O)
    (d N : ℕ) (X : Fin 2 → TateResidue v (N*d+1)) : ℚ :=
  if d ≤ 1 then 0
  else recoverRationalTateCorrection d N (finiteTateResiduePartial v U d N X)

/-- Müller–Stoll finite-place reconstruction on an arbitrary integral
Weierstrass equation. In particular the computation does not need a
minimalizing change, an assumption on residue characteristic, or the
exact original Kummer representative beyond its supplied digits. -/
theorem finitePlaceTateCorrection_reconstruct_correct (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] (P : W.toAffine.Point) (N : ℕ)
    (hCut : (tateDiscriminantDepth v W)^3 < 3*4^N) {X : Fin 2 → O}
    (hX : IsPrimitiveKummerRep v P X) :
    let d := tateDiscriminantDepth v W
    let Xmod := tateReduce v (N*d+1) ∘ X
    (finitePlaceTateCorrection_reconstruct v (W.integralModel O) d N Xmod : ℝ) =
      finiteTateCorrection v W P := by
  let d := tateDiscriminantDepth v W
  have hd : completionOrder v W.Δ = d := (tateDiscriminantDepth_eq_order v W).symm
  have hR := (finiteTateCorrection_bounds_and_rational v W P).2
  have hRec := recoverRationalTateCorrection_eq v W P hd hCut hR
  change (finitePlaceTateCorrection_reconstruct v (W.integralModel O) d N
    (tateReduce v (N*d+1) ∘ X) : ℝ) = _
  unfold finitePlaceTateCorrection_reconstruct
  by_cases h : d ≤ 1
  · rw [ite_eq_left h]
    simpa only [recoverRationalTateCorrection,ite_eq_left h] using hRec
  · rw [ite_eq_right h,finiteTateResiduePartial_eq v W hd N P hX]
    exact hRec

/-- The reconstructed value yields the existing Néron local height once
the ordinary pole order of the affine x-coordinate is supplied. -/
theorem localNeronHeight_eq_of_reconstructedFiniteTateCorrection (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] {x y : K} (h : W.toAffine.Nonsingular x y)
    {X : Fin 2 → O} (hX : IsPrimitiveKummerRep v (Affine.Point.some x y h) X) :
    let d := tateDiscriminantDepth v W
    let N := tateReconstructionSteps d
    let μ := finitePlaceTateCorrection_reconstruct v (W.integralModel O) d N
      (tateReduce v (N*d+1) ∘ X)
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h,by simp⟩ =
      (completionPoleOrder v x - (μ : ℝ)) * Real.log v.step / 2 +
        (d : ℝ) * Real.log v.step / 12 := by
  dsimp only
  rw [finitePlaceTateCorrection_reconstruct_correct v W (Affine.Point.some x y h) _
    (tateReconstructionSteps_spec _) hX]
  have ht := localNeronHeight_eq_of_finiteTateCorrection v W h
  dsimp only at ht
  rw [← tateDiscriminantDepth_eq_order v W,Int.cast_natCast] at ht
  exact ht

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
