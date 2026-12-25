module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.SignComparison

/-!
# Signed Gibbs correlation domination

Include one further character among the interactions and reverse only its
coupling. Expanding that single character factor exactly in the two
partition-function products recovers the correlation inequality. No
differentiability or limiting argument for finite couplings is needed.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre

open scoped BigOperators

variable {G P : Type*} [Group G] [Fintype G] [Fintype P] (χ : P → G →* ℝ)

/-- Unnormalized Gibbs numerator of an additional sign character. -/
noncomputable def numerator (ψ : G →* ℝ) (J : P → ℝ) : ℝ :=
  ∑ g : G, ψ g * Real.exp (∑ p : P, J p * χ p g)

private def extendCharacter (ψ : G →* ℝ) : Option P → G →* ℝ
  | none => ψ
  | some p => χ p

private def extendCoupling (J : P → ℝ) (a : ℝ) : Option P → ℝ
  | none => a
  | some p => J p

private def extraTwist : Option P → Bool := Option.isNone

omit [Fintype P] in
private theorem extendTwist (J : P → ℝ) (a : ℝ) :
    twist extraTwist (extendCoupling J a) = extendCoupling J (-a) := by
  funext p
  cases p <;> simp [twist,extraTwist,extendCoupling]

private theorem partition_extra (ψ : G →* ℝ) (hψ : ∀ g, ψ g = 1 ∨ ψ g = -1)
    (J : P → ℝ) (a : ℝ) :
    partition (extendCharacter χ ψ) (extendCoupling J a) =
      ((Real.exp a + Real.exp (-a))/2) * partition χ J +
      ((Real.exp a - Real.exp (-a))/2) * numerator χ ψ J := by
  unfold partition numerator
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_option, Real.exp_add]
  rcases hψ g with h|h <;> simp [extendCharacter,extendCoupling,h] <;> ring

/-- Ginibre comparison of any sign-character correlation: arbitrary real
couplings are dominated in absolute value by a model with pointwise
dominating nonnegative couplings. The cross-multiplied form avoids division. -/
theorem numerator_ginibre (hχ : ∀ p g, χ p g = 1 ∨ χ p g = -1)
    (ψ : G →* ℝ) (hψ : ∀ g, ψ g = 1 ∨ ψ g = -1)
    (J K : P → ℝ) (hJK : ∀ p, |J p| ≤ K p) :
    |numerator χ ψ J| * partition χ K ≤ partition χ J * numerator χ ψ K := by
  let X := extendCharacter χ ψ
  have hX (p : Option P) (g : G) : X p g = 1 ∨ X p g = -1 := by
    cases p with
    | none => exact hψ g
    | some p => exact hχ p g
  have hpC (p : Option P) : |extendCoupling J 1 p| ≤ extendCoupling K 1 p := by
    cases p with
    | none => norm_num [extendCoupling]
    | some p => exact hJK p
  have hnC (p : Option P) : |extendCoupling J (-1) p| ≤ extendCoupling K 1 p := by
    cases p with
    | none => norm_num [extendCoupling]
    | some p => exact hJK p
  have a := partition_ginibre X hX _ _ hpC extraTwist
  have b := partition_ginibre X hX _ _ hnC extraTwist
  dsimp only [X] at a b
  simp only [extendTwist,neg_neg, partition_extra χ ψ hψ] at a b
  let c := (Real.exp 1 + Real.exp (-1))/2
  let q := (Real.exp 1 - Real.exp (-1))/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 0 < q := div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by norm_num)
  have a' : (c*partition χ J+q*numerator χ ψ J) *
    (c*partition χ K-q*numerator χ ψ K) ≤
    (c*partition χ J-q*numerator χ ψ J) *
      (c*partition χ K+q*numerator χ ψ K) := by
    convert a using 1 <;> dsimp [c,q] <;> ring
  have b' : (c*partition χ J-q*numerator χ ψ J) *
    (c*partition χ K-q*numerator χ ψ K) ≤
    (c*partition χ J+q*numerator χ ψ J) *
      (c*partition χ K+q*numerator χ ψ K) := by
    convert b using 1
    all_goals
      dsimp [c,q]
      ring
  have hpos : numerator χ ψ J * partition χ K ≤ partition χ J * numerator χ ψ K := by
    apply (le_of_mul_le_mul_left _ (by positivity : 0 < 2*c*q))
    nlinarith only [a']
  have hneg : (-numerator χ ψ J) * partition χ K ≤ partition χ J * numerator χ ψ K := by
    apply (le_of_mul_le_mul_left _ (by positivity : 0 < 2*c*q))
    nlinarith only [b']
  rw [← abs_of_pos (partition_pos χ K), ← abs_mul, abs_le]
  constructor
  · linarith only [hneg]
  · exact hpos

end TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre
