module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTatePrecision
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateRationalRecovery
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateRationality

/-!
# Müller–Stoll finite-place reconstruction

For any integral elliptic Weierstrass equation over a finite completion
of a number field, `N*d+1` digits of the coefficients and a primitive
Kummer vector determine the exact rational local correction when
`d^3 < 3*4^N`. Here `d` is the discriminant order. The normalized local
Néron height then additionally needs the ordinary affine pole order.

This is the number-field-completion case of the correctness statement
of Müller–Stoll, Algorithm 4.4 and Proposition 4.5 (arXiv:1509.08748);
no running-time bound is proved. There are `N` doublings (the paper
uses `m+1`), with surplus digits dropped after each step. The optional
early return when the duplication loss is zero is omitted. Finite
rational search replaces continued fractions. The bounds use Lemma 4.3
with denominator bound `max 1 d` to include good reduction; the final
separation argument uses Lemma 4.2.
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

private theorem nat_succ_le_pow_four (n : ℕ) : n+1 ≤ 4^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

/-- There is a finite cutoff for every discriminant depth. -/
theorem exists_reconstructionSteps (d : ℕ) : ∃ N : ℕ, d^3 < 3*4^N := by
  have h := nat_succ_le_pow_four (d^3)
  exact ⟨d^3,by omega⟩

/-- The least number of doublings sufficient for the certified rational
reconstruction, defined by the least N satisfying the strict integral
cutoff. -/
noncomputable def tateReconstructionSteps (d : ℕ) : ℕ :=
  Nat.find (exists_reconstructionSteps d)

theorem tateReconstructionSteps_spec (d : ℕ) :
    d^3 < 3*4^(tateReconstructionSteps d) := by
  unfold tateReconstructionSteps
  exact Nat.find_spec (exists_reconstructionSteps d)

/-- The finite-place rational correction, from discriminant depth and
curve and Kummer data in the same finite residue ring. -/
noncomputable def finitePlaceTateCorrection_reconstruct (d N : ℕ)
    (U : WeierstrassCurve (TateResidue v (N*d+1))) (X : Fin 2 → TateResidue v (N*d+1)) : ℚ :=
  recoverRationalTateCorrection d N (finiteTateResiduePartial v d N U X)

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
    let Umod := (W.integralModel O).map (tateReduce v (N*d+1))
    (finitePlaceTateCorrection_reconstruct v d N Umod Xmod : ℝ) =
      finiteTateCorrection v W P := by
  let d := tateDiscriminantDepth v W
  have hd : completionOrder v W.Δ = d := (tateDiscriminantDepth_eq_order v W).symm
  have hR := (finiteTateCorrection_bounds_and_rational v W P).2
  have hRec := recoverRationalTateCorrection_eq v W P hd hCut hR
  change (finitePlaceTateCorrection_reconstruct v d N
    ((W.integralModel O).map (tateReduce v (N*d+1))) (tateReduce v (N*d+1) ∘ X) : ℝ) = _
  rw [finitePlaceTateCorrection_reconstruct,finiteTateResiduePartial_eq v W hd N P hX]
  exact hRec

/-- Every actual point has a primitive input at the stated precision,
which suffices to reconstruct its correction. -/
theorem exists_finitePlaceTateCorrection_reconstruct_correct (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] (P : W.toAffine.Point) :
    let d := tateDiscriminantDepth v W
    let N := tateReconstructionSteps d
    let Umod := (W.integralModel O).map (tateReduce v (N*d+1))
    ∃ X : Fin 2 → O, IsPrimitiveKummerRep v P X ∧
      (finitePlaceTateCorrection_reconstruct v d N Umod (tateReduce v (N*d+1) ∘ X) : ℝ) =
        finiteTateCorrection v W P := by
  obtain ⟨X,hX⟩ := exists_isPrimitiveKummerRep v P
  exact ⟨X,hX,finitePlaceTateCorrection_reconstruct_correct v W P _
    (tateReconstructionSteps_spec _) hX⟩

/-- The reconstructed value yields the existing Néron local height once
the ordinary pole order of the affine x-coordinate is supplied. -/
theorem localNeronHeight_eq_of_reconstructedFiniteTateCorrection (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] {x y : K} (h : W.toAffine.Nonsingular x y)
    {X : Fin 2 → O} (hX : IsPrimitiveKummerRep v (Affine.Point.some x y h) X) :
    let d := tateDiscriminantDepth v W
    let N := tateReconstructionSteps d
    let μ := finitePlaceTateCorrection_reconstruct v d N
      ((W.integralModel O).map (tateReduce v (N*d+1))) (tateReduce v (N*d+1) ∘ X)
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

/-- An existing number-field local-height summand can use the quotient
algorithm directly whenever its completed Weierstrass equation is
integral: base change the point and supply the primitive digits on that
equation, without inserting a minimalizing coordinate change. -/
theorem numberField_localNeronHeight_eq_of_reconstructedFiniteTateCorrection
    [DecidableEq A] (W : WeierstrassCurve A) [W.IsElliptic] [(W.baseChange K).IsIntegral O]
    {x y : A} (hP : W.toAffine.Nonsingular x y) :
    let B := W.baseChange K
    let x₀ := algebraMap A K x
    let y₀ := algebraMap A K y
    let d := tateDiscriminantDepth v B
    let N := tateReconstructionSteps d
    let Umod := (B.integralModel O).map (tateReduce v (N*d+1))
    ∃ hQ : B.toAffine.Nonsingular x₀ y₀, ∀ X : Fin 2 → O,
      IsPrimitiveKummerRep v (Affine.Point.some x₀ y₀ hQ) X →
      let q := finitePlaceTateCorrection_reconstruct v d N Umod (tateReduce v (N*d+1) ∘ X)
      localNeronHeight v.place.abv W ⟨Affine.Point.some x y hP,by simp⟩ =
        (completionPoleOrder v x₀ - (q : ℝ)) * Real.log v.step / 2 +
          (d : ℝ) * Real.log v.step / 12 := by
  dsimp only
  obtain ⟨hQ,hB⟩ := baseChangePointHom_some K W hP
  refine ⟨hQ,fun X hX ↦ ?_⟩
  have hC := localNeronHeight_baseChange_eq v.place.abv (NormedField.toAbsoluteValue K)
    (fun t ↦ v.place.norm_algebraMap t) W ⟨Affine.Point.some x y hP,by simp⟩
  have hQheight := localNeronHeight_eq_of_reconstructedFiniteTateCorrection
    v (W.baseChange K) hQ hX
  refine hC.symm.trans (Eq.trans ?_ hQheight)
  exact congrArg (localNeronHeight (NormedField.toAbsoluteValue K) (W.baseChange K))
    (Subtype.ext hB)

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
