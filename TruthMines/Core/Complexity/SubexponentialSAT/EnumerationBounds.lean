module

public import TruthMines.Core.Complexity.SubexponentialSAT.ExactCounting
public import TruthMines.Core.Complexity.SubexponentialSAT.RateBounds
public import TruthMines.Core.Complexity.SubexponentialSAT.Balancing

/-! Count the true nested enumerations in the separated formula. These
are counts of finite index spaces, not of paths in an unspecified
algorithm. Polynomial evaluation and the bounded-degree polynomial
arithmetic are a separate cost. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical Topology
open Finset Filter Real

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ} {var : I → V} {factor : I → E}

noncomputable local instance groupingFintypeEnumerationBounds (R : ℕ) : Fintype (GroupMeasurements α Q B R) := by
  unfold GroupMeasurements
  infer_instance

/-- Exact number of assignments in all individual groups, including
assignments filtered out by the required measurement and bit tests. -/
noncomputable def groupAssignmentCount (L : IncidenceLayout var factor Q B α) (t : Fin Q) : ℕ :=
  ∑ g : α, 2 ^ Fintype.card (GroupVariables (fun v => L.varSchedule v t) g)

/-- Number of innermost clause-product evaluations at one node and one
Taylor-coefficient order, allowing redundant rejected assignments. -/
noncomputable def separatedEnumerationCount (L : IncidenceLayout var factor Q B α)
    (R : ℕ) (t : Fin Q) (j : ℕ) : ℕ :=
  smallSupportPairs V j * Fintype.card (α → GroupMeasurements α Q B R) *
    groupAssignmentCount L t

omit [Fintype E] [Fintype I] in
theorem groupAssignmentCount_le (L : IncidenceLayout var factor Q B α) (t : Fin Q)
    (r : ℝ) (_hr : 0 < r)
    (hg : ∀ g, (Fintype.card (GroupVariables (fun v => L.varSchedule v t) g) : ℝ) ≤
      2 * Fintype.card V / r) :
    (groupAssignmentCount L t : ℝ) ≤
      Fintype.card α * Real.exp ((2 * Real.log 2 / r) * Fintype.card V) := by
  unfold groupAssignmentCount
  push_cast
  calc
    _ ≤ ∑ _ : α, Real.exp ((2 * Real.log 2 / r) * Fintype.card V) := by
      apply sum_le_sum
      intro g hg'
      calc
        _ = Real.exp ((Fintype.card (GroupVariables (fun v => L.varSchedule v t) g) : ℝ) * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          calc
            _ ≤ (2 * (Fintype.card V : ℝ) / r) * Real.log 2 :=
              mul_le_mul_of_nonneg_right (hg g) (Real.log_nonneg (by norm_num))
            _ = _ := by ring
    _ = _ := by simp

omit [Fintype V] [Fintype E] [Fintype I] in
theorem measurementEnumerationCount_le [Nonempty α] (R : ℕ) (hQ : 0 < Q) (hR : 2 ≤ R)
    (M : ℝ) (hB : (B : ℝ) * Fintype.card (ArrayLabel (Fin Q) α) ≤ 3 * M) :
    (Fintype.card (α → GroupMeasurements α Q B R) : ℝ) ≤
      Real.exp (6 * M * Fintype.card α * Real.exp (-2 * ((R : ℝ) / 2) ^ 2 / Q) *
        (Real.log 3 + 2 * Q * Real.log (Fintype.card α))) := by
  let D : ℝ := Fintype.card (ArrayLabel (Fin Q) α)
  let r : ℝ := Fintype.card α
  have hr : 0 < r := by dsimp [r]; exact_mod_cast Fintype.card_pos
  have h1r : 1 ≤ r := by dsimp [r]; exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card α)
  have hD : D = r ^ (2 * Q) := by
    dsimp [D, r, ArrayLabel]
    simp [Fintype.card_prod, pow_mul]
    rw [pow_two]
  have hD1 : 1 ≤ D := by rw [hD]; exact one_le_pow₀ h1r
  have ht : 0 < D := by linarith
  have hM : 0 ≤ M := by
    have h : 0 ≤ (B : ℝ) * D := by positivity
    exact (show 0 ≤ 3 * M from h.trans hB) |> (fun h => by linarith)
  let f := Real.exp (-2 * ((R : ℝ) / 2) ^ 2 / Q)
  have hexc := exceptionalModes_count (α := α) Q R hQ hR
  have he : ((exceptionalModes α Q R).card : ℝ) ≤ 2 * D * f := by
    dsimp [D, f, ArrayLabel]
    simpa [Fintype.card_fun] using hexc
  have hlog : Real.log (2 * D + 1) ≤ Real.log 3 + 2 * Q * Real.log r := by
    calc
      _ ≤ Real.log (3 * D) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by
        rw [Real.log_mul (by norm_num) ht.ne', hD, Real.log_pow]
        push_cast
        ring
  have hprod : (B : ℝ) * (exceptionalModes α Q R).card * r ≤ 6 * M * r * f := by
    calc
      _ ≤ (B : ℝ) * (2 * D * f) * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hr.le
      _ = 2 * ((B : ℝ) * D) * r * f := by ring
      _ ≤ 2 * (3 * M) * r * f := by
        gcongr
      _ = _ := by ring
  rw [card_all_groupMeasurements (Q := Q) (B := B) (α := α) R]
  push_cast
  change (2 * D + 1) ^ (B * (exceptionalModes α Q R).card * Fintype.card α) ≤ _
  have hE : (2 * D + 1) ^ (B * (exceptionalModes α Q R).card * Fintype.card α) =
      Real.exp ((B * (exceptionalModes α Q R).card * Fintype.card α : ℕ) * Real.log (2 * D + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 2 * D + 1)]
  rw [hE]
  apply Real.exp_le_exp.mpr
  push_cast
  change (B : ℝ) * (exceptionalModes α Q R).card * r * Real.log (2 * D + 1) ≤
    6 * M * r * f * (Real.log 3 + 2 * Q * Real.log r)
  have hLog0 : 0 ≤ Real.log (2 * D + 1) := Real.log_nonneg (by linarith)
  exact (mul_le_mul_of_nonneg_right hprod hLog0).trans
    (mul_le_mul_of_nonneg_left hlog (by positivity))

end TruthMines.Core.Complexity.SubexponentialSAT

