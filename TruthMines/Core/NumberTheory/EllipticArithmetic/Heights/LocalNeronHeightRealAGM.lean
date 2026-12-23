/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightCompletion
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.PositiveSplit
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.ModelReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Certified Bost–Mestre real local heights on the native point group -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

open WeierstrassCurve
open Filter
open scoped Matrix Topology BigOperators NNReal
open TruthMines.Core.NumberTheory.Arith NumberField
open TateKummer

noncomputable section

/-- The seed of the real Bost–Mestre evaluation: either an exact exceptional value or the positive split chart and its affine normalization. -/
inductive RealAGMSeed where
  | constant (value : ℝ)
  | iterate (b a : ℝ≥0) (x offset coefficient : ℝ)

/-- The finite-stage Bost–Mestre enclosure, with an explicit lower allowance and an upper endpoint. -/
noncomputable def realAGMInterval : RealAGMSeed → ℕ → ℝ × ℝ
  | .constant z, _ => (z,z)
  | .iterate b a x δ k, n => (δ+k*(agmApprox b a x n - agmError b a n),
      δ+k*agmApprox b a x n)

/-- Bost–Mestre correctness for every real Weierstrass point: one genuine reduction gives certified intervals at every step and arbitrary accuracy. -/
theorem realAGM_correct (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    ∃ D : RealAGMSeed,
      (∀ N, (realAGMInterval D N).1 ≤ rawHeight W P ∧
        rawHeight W P ≤ (realAGMInterval D N).2) ∧
      (∀ ε > 0, ∃ N, (realAGMInterval D N).2-(realAGMInterval D N).1 ≤ ε) := by
  obtain ⟨b,a,Q,δ,k,hb,hba,hk,hk1,hbase⟩ := real_to_split W P
  obtain ⟨c,hc,hD,hcase⟩ := splitDouble_real_point b a hb hba Q
  let δ' := δ+k*Real.log ‖c‖/4
  let k' := k/4
  have hk' : 0 < k' := div_pos hk (by norm_num)
  have hk'1 : k' ≤ 1 := by dsimp [k']; linarith
  have hbase' : rawHeight W P = δ'+k'*rawHeight (stageModel b a 0) ((2:ℕ) • Q) := by
    rw [hbase,hD]
    unfold δ' k'
    ring
  obtain ho | ⟨x,hx,hX⟩ := hcase
  · refine ⟨.constant δ', fun N ↦ ?_, fun ε hε ↦ ⟨0,?_⟩⟩
    · rw [hbase',ho]
      simp [rawHeight,realAGMInterval]
    · simpa [realAGMInterval] using hε.le
  · refine ⟨.iterate b a x δ' k', fun N ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨hL,hU⟩ := agm_certified_positive_split b a hb hba x hx _ hX N
      have hl := add_le_add (le_rfl : δ'≤δ') (mul_le_mul_of_nonneg_left hL hk'.le)
      have hu := add_le_add (le_rfl : δ'≤δ') (mul_le_mul_of_nonneg_left hU hk'.le)
      rw [hbase']
      exact ⟨hl,hu⟩
    · obtain ⟨N,hN⟩ := agmError_small b a hb hba ε hε
      use N
      change (δ'+k'*agmApprox b a x N)-(δ'+k'*(agmApprox b a x N-agmError b a N)) ≤ ε
      calc
        _ = k'*agmError b a N := by ring
        _ ≤ k'*ε := mul_le_mul_of_nonneg_left hN hk'.le
        _ ≤ ε := mul_le_of_le_one_left hε.le hk'1

/-- The same interval in Silverman’s discriminant-normalized local-height convention. -/
noncomputable def normalizedRealAGM (D : RealAGMSeed)
    (discCorrection : ℝ) (N : ℕ) : ℝ × ℝ :=
  ((realAGMInterval D N).1/2-discCorrection,(realAGMInterval D N).2/2-discCorrection)

/-- The Bost–Mestre intervals certify the native discriminant-normalized local height at a real place of an arbitrary number field. -/
theorem realAGM_at_real_place {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (w : InfinitePlace K) (hw : w.IsReal)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0}) :
    ∃ D : RealAGMSeed,
      let d := Real.log ((Place.inf w).abv W.Δ)/12
      (∀ N, (normalizedRealAGM D d N).1 ≤ localNeronHeight ((Place.inf w).abv) W P ∧
        localNeronHeight ((Place.inf w).abv) W P ≤ (normalizedRealAGM D d N).2) ∧
      (∀ ε > 0, ∃ N, (normalizedRealAGM D d N).2-(normalizedRealAGM D d N).1 ≤ ε) := by
  let _ : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
  have hnorm (x : K) : NormedField.toAbsoluteValue ℝ (algebraMap K ℝ x) =
      (Place.inf w).abv x := InfinitePlace.norm_embedding_of_isReal hw x
  let Q := baseChangePointHom ℝ W P.1
  obtain ⟨D,hD,hE⟩ := realAGM_correct (W.baseChange ℝ) Q
  refine ⟨D,fun N ↦ ?_,fun ε hε ↦ ?_⟩
  · have hbase := localTateHeight_baseChange_eq (Place.inf w).abv
      (NormedField.toAbsoluteValue ℝ) hnorm W P.1
    have hRaw : rawHeight (W.baseChange ℝ) Q =
        2*localNumberFieldNeronTateHeight (Place.inf w).abv W P.1 :=
      congrArg (fun z : ℝ ↦ 2*z) hbase
    obtain ⟨hl,hu⟩ := hD N
    rw [hRaw] at hl hu
    unfold normalizedRealAGM localNeronHeight
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  · obtain ⟨N,h⟩ := hE ε hε
    use N
    unfold normalizedRealAGM
    linarith only [h,hε]

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

end
