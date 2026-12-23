/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightCompletion
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.PositiveSplit
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.ModelReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified real Bost–Mestre local heights

A seed is specified by actual Weierstrass coordinate changes, isogeny and
duplication representatives, without any reference to the unknown local
height. Every input admits such a seed; every admissible seed yields a
Bost–Mestre interval with an explicit convergence bound. We double
uniformly, using the actual homogeneous scale; doubling to the identity
gives an exact branch.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

open WeierstrassCurve NumberField
open TruthMines.Core.NumberTheory.Arith
open scoped Matrix NNReal
open TateKummer

noncomputable section

/-- The numerical input to the Bost–Mestre evaluator. Its link to the curve
and point is recorded by `IsBostMestreSeed`. -/
inductive RealAGMSeed where
  | constant (value : ℝ)
  | iterate (b a : ℝ≥0) (x offset coefficient : ℝ)

/-- The Bost–Mestre seed is tied to the actual input point by coordinate
equations. In particular, a constant seed is allowed only for exact
doubling to the identity, and all offsets are the specified scale logs. -/
inductive IsBostMestreSeed (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) :
    RealAGMSeed → Prop
  | exceptional (b a : ℝ≥0) (Q : (stageModel b a 0).toAffine.Point) (δ k : ℝ)
      (hb : 0 < b) (hba : b < a) (hR : RealReduction W P b a Q δ k)
      (c : ℝ) (hc : c ≠ 0)
      (hDup : duplicationLift (stageModel b a 0) Q.xRep = c • ((2:ℕ) • Q).xRep)
      (hIdentity : (2:ℕ) • Q = 0) :
      IsBostMestreSeed W P (.constant (δ+k*Real.log ‖c‖/4))
  | positive (b a : ℝ≥0) (Q : (stageModel b a 0).toAffine.Point) (δ k : ℝ)
      (hb : 0 < b) (hba : b < a) (hR : RealReduction W P b a Q δ k)
      (c : ℝ) (hc : c ≠ 0)
      (hDup : duplicationLift (stageModel b a 0) Q.xRep = c • ((2:ℕ) • Q).xRep)
      (x : ℝ) (hx : 0 ≤ x) (hX : ((2:ℕ) • Q).xRep = ![x,1]) :
      IsBostMestreSeed W P (.iterate b a x (δ+k*Real.log ‖c‖/4) (k/4))

/-- The finite-stage Bost–Mestre enclosure, with the lower truncation allowance. -/
def realAGMInterval : RealAGMSeed → ℕ → ℝ × ℝ
  | .constant z, _ => (z,z)
  | .iterate b a x δ k, n => (δ+k*(agmApprox b a x n - agmError b a n),
      δ+k*agmApprox b a x n)

/-- An explicit sufficient initial-ratio condition for (m) preparatory AGM steps. -/
def AGMInitialCutoff : RealAGMSeed → ℕ → Prop
  | .constant _, _ => True
  | .iterate b a _ _ _, m => stageRatio b a 0 ≤ (2:ℝ)^(2^m : ℕ)

/-- Every seed satisfies the explicit sufficient burn-in bound at some index. -/
theorem realAGM_initialCutoff_exists (D : RealAGMSeed) : ∃ m, AGMInitialCutoff D m := by
  cases D with
  | constant _ => exact ⟨0,trivial⟩
  | iterate b a _ _ _ => exact stageRatio_initial_bound_exists b a

/-- The interval width bound at (m+n), with a doubly exponential factor in
the number (n) of steps after the initial ratio has become at most two. -/
def agmWidthBound : RealAGMSeed → ℕ → ℕ → ℝ
  | .constant _, _, _ => 0
  | .iterate _ _ _ _ k, m, n => k*((32/3:ℝ)*2^(m+n)*(1/8:ℝ)^(2^n : ℕ))

private theorem realAGMInterval_width_iterate (b a : ℝ≥0) (x δ k : ℝ) (N : ℕ) :
    (realAGMInterval (.iterate b a x δ k) N).2 -
      (realAGMInterval (.iterate b a x δ k) N).1 = k*agmError b a N := by
  unfold realAGMInterval
  ring

/-- Every real Weierstrass point admits a seed satisfying the input equations. -/
theorem realAGM_seed_exists (W : WeierstrassCurve ℝ) [W.IsElliptic] (P : W.toAffine.Point) :
    ∃ D, IsBostMestreSeed W P D := by
  obtain ⟨b,a,Q,δ,k,hb,hba,hR⟩ := real_to_split W P
  obtain ⟨c,hc,hD,hcase⟩ := splitDouble_real_point b a hb hba Q
  obtain ho | ⟨x,hx,hX⟩ := hcase
  · exact ⟨_,.exceptional b a Q δ k hb hba hR c hc hD ho⟩
  · exact ⟨_,.positive b a Q δ k hb hba hR c hc hD x hx hX⟩

/-- Every input-tied seed yields correct finite Bost–Mestre intervals, the
explicit post-burn-in width bound, and arbitrary precision. -/
theorem realAGM_correct (W : WeierstrassCurve ℝ) [W.IsElliptic] (P : W.toAffine.Point)
    (D : RealAGMSeed) (hD : IsBostMestreSeed W P D) :
      (∀ N, (realAGMInterval D N).1 ≤ rawHeight W P ∧
        rawHeight W P ≤ (realAGMInterval D N).2) ∧
      (∀ m n, AGMInitialCutoff D m →
        (realAGMInterval D (m+n)).2-(realAGMInterval D (m+n)).1 ≤ agmWidthBound D m n) ∧
      (∀ ε > 0, ∃ N, (realAGMInterval D N).2-(realAGMInterval D N).1 ≤ ε) := by
  cases hD with
  | exceptional b a Q δ k hb hba hR c hc hRep hIdentity =>
    obtain ⟨_,_,hbase⟩ := real_reduction_sound hR
    let _ : (stageModel b a 0).IsElliptic := stageModel_isElliptic b a hb hba 0
    have hd := rawHeight_double _ Q hc hRep
    rw [hIdentity] at hd
    simp only [rawHeight,localNumberFieldNeronTateHeight_zero,mul_zero,zero_add] at hd
    have hValue : rawHeight W P = δ+k*Real.log ‖c‖/4 := by
      rw [hbase]
      change δ+k*(2*localNumberFieldNeronTateHeight _ _ Q) = _
      rw [hd]
      ring
    refine ⟨fun N ↦ ?_,fun m n _ ↦ ?_,fun ε hε ↦ ⟨0,?_⟩⟩
    · simp [hValue,realAGMInterval]
    · simp [realAGMInterval,agmWidthBound]
    · simpa [realAGMInterval] using hε.le
  | positive b a Q δ k hb hba hR c hc hRep x hx hX =>
    obtain ⟨hk,hk1,hbase⟩ := real_reduction_sound hR
    let _ : (stageModel b a 0).IsElliptic := stageModel_isElliptic b a hb hba 0
    let δ' := δ+k*Real.log ‖c‖/4
    let k' := k/4
    have hk' : 0 < k' := div_pos hk (by norm_num)
    have hk'1 : k' ≤ 1 := by dsimp [k']; linarith
    have hbase' : rawHeight W P = δ'+k'*rawHeight (stageModel b a 0) ((2:ℕ) • Q) := by
      rw [hbase,rawHeight_double _ Q hc hRep]
      unfold δ' k'
      ring
    change
      (∀ N, (realAGMInterval (.iterate b a x δ' k') N).1 ≤ rawHeight W P ∧
        rawHeight W P ≤ (realAGMInterval (.iterate b a x δ' k') N).2) ∧
      (∀ m n, AGMInitialCutoff (.iterate b a x δ' k') m →
        (realAGMInterval (.iterate b a x δ' k') (m+n)).2-
          (realAGMInterval (.iterate b a x δ' k') (m+n)).1 ≤
          agmWidthBound (.iterate b a x δ' k') m n) ∧
      (∀ ε > 0, ∃ N, (realAGMInterval (.iterate b a x δ' k') N).2 -
        (realAGMInterval (.iterate b a x δ' k') N).1 ≤ ε)
    refine ⟨fun N ↦ ?_,fun m n hm ↦ ?_,fun ε hε ↦ ?_⟩
    · obtain ⟨hL,hU⟩ := agm_certified_positive_split b a hb hba x hx _ hX N
      have hl := add_le_add (le_rfl : δ'≤δ') (mul_le_mul_of_nonneg_left hL hk'.le)
      have hu := add_le_add (le_rfl : δ'≤δ') (mul_le_mul_of_nonneg_left hU hk'.le)
      rw [hbase']
      exact ⟨hl,hu⟩
    · rw [realAGMInterval_width_iterate]
      exact mul_le_mul_of_nonneg_left
        (agmError_after_burnin b a hb hba m n
          (stageRatio_le_two_of_initial_bound b a hb hba m hm)) hk'.le
    · obtain ⟨N,hN⟩ := agmError_small b a hb hba ε hε
      use N
      rw [realAGMInterval_width_iterate]
      exact (mul_le_mul_of_nonneg_left hN hk'.le).trans (mul_le_of_le_one_left hε.le hk'1)

/-- The same interval in Silverman’s discriminant-normalized local-height convention. -/
def normalizedRealAGM (D : RealAGMSeed) (discCorrection : ℝ) (N : ℕ) : ℝ × ℝ :=
  ((realAGMInterval D N).1/2-discCorrection,(realAGMInterval D N).2/2-discCorrection)

/-- Admissibility at a real place is checked on the actual base-changed point
under the real embedding of that place. -/
def IsRealPlaceBostMestreSeed {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (w : InfinitePlace K) (hw : w.IsReal) (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (D : RealAGMSeed) : Prop :=
  letI : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
  IsBostMestreSeed (W.baseChange ℝ) (baseChangePointHom ℝ W P) D

/-- Every input-tied seed at a real place encloses the native normalized
local Néron height, with an explicit width bound and arbitrary precision. -/
theorem realAGM_correct_at_real_place {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (w : InfinitePlace K) (hw : w.IsReal)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0})
    (D : RealAGMSeed) (hSeed : IsRealPlaceBostMestreSeed w hw W P.1 D) :
    let d := Real.log ((Place.inf w).abv W.Δ)/12
    (∀ N, (normalizedRealAGM D d N).1 ≤ localNeronHeight ((Place.inf w).abv) W P ∧
      localNeronHeight ((Place.inf w).abv) W P ≤ (normalizedRealAGM D d N).2) ∧
    (∀ m n, AGMInitialCutoff D m →
      (normalizedRealAGM D d (m+n)).2-(normalizedRealAGM D d (m+n)).1 ≤
        agmWidthBound D m n / 2) ∧
    (∀ ε > 0, ∃ N, (normalizedRealAGM D d N).2-(normalizedRealAGM D d N).1 ≤ ε) := by
  let _ : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
  have hnorm (x : K) : NormedField.toAbsoluteValue ℝ (algebraMap K ℝ x) =
      (Place.inf w).abv x := InfinitePlace.norm_embedding_of_isReal hw x
  let Q := baseChangePointHom ℝ W P.1
  obtain ⟨hD,hRate,hE⟩ := realAGM_correct (W.baseChange ℝ) Q D hSeed
  refine ⟨fun N ↦ ?_,fun m n hm ↦ ?_,fun ε hε ↦ ?_⟩
  · have hbase := localTateHeight_baseChange_eq (Place.inf w).abv
      (NormedField.toAbsoluteValue ℝ) hnorm W P.1
    have hRaw : rawHeight (W.baseChange ℝ) Q =
        2*localNumberFieldNeronTateHeight (Place.inf w).abv W P.1 :=
      congrArg (fun z : ℝ ↦ 2*z) hbase
    obtain ⟨hl,hu⟩ := hD N
    rw [hRaw] at hl hu
    unfold normalizedRealAGM localNeronHeight
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  · have h := hRate m n hm
    unfold normalizedRealAGM
    linarith only [h]
  · obtain ⟨N,h⟩ := hE ε hε
    use N
    unfold normalizedRealAGM
    linarith only [h,hε]

/-- Every actual point at a real place has an input-tied AGM certificate. -/
theorem realAGM_at_real_place {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (w : InfinitePlace K) (hw : w.IsReal)
    (W : WeierstrassCurve K) [W.IsElliptic] (P : {P : W.toAffine.Point // P ≠ 0}) :
    ∃ D : RealAGMSeed, IsRealPlaceBostMestreSeed w hw W P.1 D ∧
      let d := Real.log ((Place.inf w).abv W.Δ)/12
      (∀ N, (normalizedRealAGM D d N).1 ≤ localNeronHeight ((Place.inf w).abv) W P ∧
        localNeronHeight ((Place.inf w).abv) W P ≤ (normalizedRealAGM D d N).2) ∧
      (∀ m n, AGMInitialCutoff D m →
        (normalizedRealAGM D d (m+n)).2-(normalizedRealAGM D d (m+n)).1 ≤
          agmWidthBound D m n / 2) ∧
      (∀ ε > 0, ∃ N, (normalizedRealAGM D d N).2-(normalizedRealAGM D d N).1 ≤ ε) := by
  let _ : Algebra K ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
  obtain ⟨D,hSeed⟩ := realAGM_seed_exists (W.baseChange ℝ) (baseChangePointHom ℝ W P.1)
  exact ⟨D,hSeed,realAGM_correct_at_real_place w hw W P D hSeed⟩

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

end
