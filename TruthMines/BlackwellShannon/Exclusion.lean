module

public import TruthMines.BlackwellShannon.Converse
public import TruthMines.BlackwellShannon.Independent
public import Mathlib.Analysis.Convex.Hull

/-!
# Shannon's inner region is not zero-error achievable

An explicit product-input point lies strictly above the weighted
converse. Its exclusion holds even if one asks only for a single
positive block length at each accuracy. Rates in this file are in
nats per use.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter Real
open scoped Classical

open Asymmetric
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- Closure of fixed-length zero-error rate pairs, with downward closure. -/
def ZeroErrorPair (r s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n a b : ℕ, 0 < n ∧ 0 < a ∧ 0 < b ∧
    n * (r-ε) ≤ log a ∧ n * (s-ε) ≤ log b ∧
    ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
      Talk n f g ∧ ∀ i j, f i j = j ∧ g i j = i

/-- A supporting half-plane for every adaptive zero-error code. -/
theorem ZeroErrorPair.weighted {r s : ℝ} (h : ZeroErrorPair r s) :
    3*r + 7*s ≤ 7.073 * log 2 := by
  by_contra! hlt
  let ε := (3*r + 7*s - 7.073 * log 2)/20
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨n,a,b,hn,ha,hb,h₁,h₂,f,g,ht,he⟩ := h ε hp
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  have hc := weighted_rate ht he
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  have hl : 7.073 * log 2 < 3*(r-ε) + 7*(s-ε) := by unfold ε; linarith
  linarith only [h₁,h₂,hc,mul_lt_mul_of_pos_left hl (Nat.cast_pos.mpr hn)]

theorem independent_point_excluded : ¬ ZeroErrorPair forward reverseRate := by
  intro h
  linarith only [h.weighted, Asymmetric.value, log_pos (show (1:ℝ) < 2 by norm_num)]

/-- At input-one probabilities 31/32 and 1/2, the pair of
independent-input conditional mutual informations is achievable
with vanishing error and excluded even from the closure with
zero error. -/
theorem shannon_point_separation :
    let r := (1/2) * binEntropy (31/32)
    let s := (31/32) * binEntropy (1/2)
    Corner.Rates r s 1 ∧ ¬ ZeroErrorPair r s := by
  dsimp only
  rw [← Asymmetric.independent.1,← Asymmetric.independent.2]
  exact ⟨Asymmetric.achievable,independent_point_excluded⟩

/-- Shannon's inner region for the binary multiplying channel,
with nonnegative rates in nats. The variables x,y are the
probabilities of sending one under independent inputs. -/
def shannonInner : Set (ℝ × ℝ) :=
  convexHull ℝ {p | ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
    p.1 ∈ Set.Icc 0 (y * binEntropy x) ∧ p.2 ∈ Set.Icc 0 (x * binEntropy y)}

theorem shannon_inner_fails_zero_error :
    ¬ shannonInner ⊆ {p | ZeroErrorPair p.1 p.2} := by
  intro h
  apply independent_point_excluded
  apply h (a := (forward,reverseRate))
  apply subset_convexHull ℝ _
  refine ⟨31/32,by norm_num,1/2,by norm_num,⟨?_,Asymmetric.independent.1.le⟩,
    ⟨?_,Asymmetric.independent.2.le⟩⟩
  · exact div_nonneg (binEntropy_nonneg (by norm_num) (by norm_num)) (by norm_num)
  · exact mul_nonneg (by norm_num) (log_pos (by norm_num : (1:ℝ) < 2)).le

end TruthMines.BMC
