module

public import TruthMines.Results.MetricVoting.Statement.Model
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite numerical obligation for the three-ranking upper bound

The three rankings have different favorites, called leaders. Index both by
the same three labels. O is the order of the leaders on each ranking. A slot
records which leaders precede a given name, separately on each ranking.

The multipliers are x for singleton tests of leaders, h for the three
pair tests without an anchor, b for the second terms of the anchored pair
tests and u for the first terms of all tests anchored at nonleaders.
The latter are grouped by slot. A pair is indexed by the omitted leader.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

abbrev I := Fin 3
abbrev Vec := I → ℝ
abbrev Slot := I → I → Bool

def ref : ℝ := 0.556317685

def mark (p : Prop) : ℝ := if p then 1 else 0

def Allowed (O : I → I → ℕ) (s : Slot) : Prop :=
  (∀ v, s v v = true) ∧ (∀ v i j, O v i ≤ O v j → s v j = true → s v i = true) ∧
  (∀ j, ∃ v, s v j = false)

def place (O : I → I → ℕ) (j : I) : Slot := fun v i => decide (O v i < O v j)

def past (s : Slot) (v d : I) : Prop :=
  v ≠ d ∧ ∀ j, j ≠ d → s v j = true

def outPair (s : Slot) (d : I) : Prop := ∀ v, v ≠ d → past s v d

def front (s : Slot) (v : I) : Prop := ∀ i, i ≠ v → s v i = false

def income (a x h b : Vec) (s : Slot) : ℝ :=
  ∑ v, a v * ∑ i, (x i * mark (s v i = true) + b i * mark (past s v i) +
    h i * mark (v ≠ i ∧ outPair s i))

def target (L : ℝ) (a x h b : Vec) (t : ℝ) : ℝ :=
  L * (t + ∑ i, ((1-a i)*x i + a i*(b i+h i)))

def total (u : Slot → ℝ) : ℝ := ∑ s, u s

def weight (u : Slot → ℝ) (p : Slot → Prop) : ℝ := ∑ s, u s * mark (p s)

def leader (O : I → I → ℕ) (a x h b : Vec) (u : Slot → ℝ) (i : I) : ℝ :=
  income a x h b (place O i) + ∑ v, a v * weight u (fun s => s v i = false)

def surplus (a x h b : Vec) (u : Slot → ℝ) : ℝ :=
  (total u)^2 / 2 + ∑ s, u s * income a x h b s -
    total u * target ref a x h b (total u)

/-- A bound from the first U units in ranking w, using the pair v,w.
The second leader of v is w. The parameter c bounds the positive part
of the difference between the frequencies of v and d. -/
def PrefixCheck (a x h b : Vec) (u : Slot → ℝ) (v w d : I) (c : ℝ) : Prop :=
  let α := a v
  let β := a w
  let γ := a d
  let k := (7-17*β-3*c)/48
  let B := (∑ i, a i*x i) + α*x w
  let m := target ref a x h b (total u) - B - γ*total u
  let U := min (b d) (weight u (fun s => front s w))
  let cap := α * weight u (fun s => s v d = false)
  let E := ∑ s, u s * mark (front s w ∧ s v d = false) *
    max 0 (income a x h b s - B - α*b d*mark (past s v d))
  U * min (m + k*U) (cap - k*U) ≤
    surplus a x h b u + 3*E + α*b d*weight u (fun s => ¬past s v d)

/-- The only region left by the quadratic certificates. The centers also
occur in verify.cpp as `xc` and `ac`. See `Box` in Absorb.lean for the
resulting interval endpoints, with the three weights reversed. -/
def Near (O : I → I → ℕ) (a x h b : Vec) (u : Slot → ℝ) : Prop :=
  let n := total u + ∑ i, x i
  0 < n ∧ (∑ i, (b i+h i)) ≤ 0.00032*n ∧
  ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    O i j = 1 ∧ O j i = 1 ∧ O k i = 1 ∧
    |a i - 0.18241| ≤ 0.0015 ∧ |a j - 0.38808| ≤ 0.0015 ∧ |a k - 0.42951| ≤ 0.0015 ∧
    |x i / n - 0.12085| ≤ 0.002 ∧ |x j / n - 0.20147| ≤ 0.002 ∧ |x k / n - 0.21094| ≤ 0.002

/-- External certificate obligation. The whole frequency simplex and all
real, nonnegative test weights are quantified, including its limit cases
in the weights. The three leader inequalities are strict. -/
def Certificate : Prop :=
  ∀ (O : I → I → ℕ) (a x h b : Vec) (u : Slot → ℝ),
    Valid O → (∀ v, O v v = 0) →
    (∀ v, 0 < a v) → (∑ v, a v) = 1 → ref * (∑ v, a v / (1-a v)) < 1 →
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ h i) → (∀ i, 0 ≤ b i) → (∀ s, 0 ≤ u s) →
    (∀ s, ¬Allowed O s → u s = 0) →
    (∑ i, b i) ≤ total u → (∀ i, b i ≤ weight u (fun s => ¬outPair s i)) →
    (∀ i, target ref a x h b (total u) < leader O a x h b u i) →
    0 ≤ surplus a x h b u →
    (∀ v w d : I, v ≠ w → v ≠ d → w ≠ d → O v w = 1 →
      ∀ c : ℝ, (c = 0 ∨ c = 1/8) → a v ≤ a d+c → 17*a w+3*c ≤ 7 →
        PrefixCheck a x h b u v w d c) →
    Near O a x h b u

end TruthMines.MetricVoting.ThreeTypes

end
