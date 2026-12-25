module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Statements for Universal Positive Frequency Bounds for Approximate (`k`-)Union-Closed Set Systems

Declares `binEntropy`, `elemFreq`, `tupleUnion`, `IsUnionClosed`, `IsApproxUnionClosed`,
`IsApproxKUnionClosed`, `approxKUnionClosedConst`, `approxUnionClosedConst`, and the three
settled headline claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ApproxUnionClosed

open Real Set

/-- Natural-logarithm binary Shannon entropy `h(x) = -x ln x - (1 - x) ln(1 - x)`. -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Frequency `|{A ∈ ℱ | a ∈ A}| / |ℱ|` of an element `a : α` in a finite set family `ℱ`. -/
noncomputable def elemFreq {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (a : α) : ℝ :=
  ((ℱ.filter (fun A => a ∈ A)).card : ℝ) / (ℱ.card : ℝ)

/-- `k`-fold union `⋃_{i : Fin k} v i` of a tuple of finite sets. -/
def tupleUnion {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → Finset α) : Finset α :=
  Finset.univ.biUnion v

/-- A finite set family `ℱ` is union-closed if `A ∪ B ∈ ℱ` for all `A, B ∈ ℱ`. -/
def IsUnionClosed {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ∪ B ∈ ℱ

/-- Chase–Lovett `c`-approximate union-closedness: at least `c |ℱ|^2` ordered pairs `(A, B) ∈ ℱ × ℱ`
satisfy `A ∪ B ∈ ℱ`. -/
def IsApproxUnionClosed {α : Type*} [DecidableEq α] (c : ℝ) (ℱ : Finset (Finset α)) : Prop :=
  c * ((ℱ.card : ℝ) ^ 2) ≤ (((ℱ ×ˢ ℱ).filter (fun p => p.1 ∪ p.2 ∈ ℱ)).card : ℝ)

/-- Yuster `c`-approximate `k`-union-closedness: at least `c |ℱ|^k` ordered `k`-tuples in `ℱ^k`
have their union in `ℱ`. -/
def IsApproxKUnionClosed {α : Type*} [DecidableEq α] (k : ℕ) (c : ℝ) (ℱ : Finset (Finset α)) : Prop :=
  c * ((ℱ.card : ℝ) ^ k) ≤
    (((Fintype.piFinset (fun _ : Fin k => ℱ)).filter (fun v => tupleUnion v ∈ ℱ)).card : ℝ)

open Classical in
/-- The exact universal frequency constant `μ_k^*(c)` for `c`-approximate `k`-union-closed
families (`k ≥ 2`, `c ∈ (0, 1]`), defined as the unique root in `(0, 1/2)` of
`h((1 - μ)^k) / h(1 - μ) = k - (k - 1) c` (and `0` outside the domain). -/
noncomputable def approxKUnionClosedConst (k : ℕ) (c : ℝ) : ℝ :=
  if h : 2 ≤ k ∧ 0 < c ∧ c ≤ 1 ∧
      ∃ μ : ℝ, 0 < μ ∧ μ < 1 / 2 ∧
        binEntropy ((1 - μ) ^ k) / binEntropy (1 - μ) = (k : ℝ) - ((k : ℝ) - 1) * c then
    Classical.choose h.2.2.2
  else 0

/-- Specialization `μ_2^*(c)` for Chase–Lovett `c`-approximate union-closed set systems. -/
noncomputable abbrev approxUnionClosedConst (c : ℝ) : ℝ :=
  approxKUnionClosedConst 2 c

/-! ## Claims -/

/-- Universal positive frequency theorem for `c`-approximate `k`-union-closed set systems across
all `k ≥ 2` and all `c ∈ (0, 1]`, with explicit closed-form lower bound. -/
def Claim.approxKUnionClosedAllRegimesPositiveFrequency : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (c : ℝ), 0 < c → c ≤ 1 →
    0 < approxKUnionClosedConst k c ∧
    Real.exp (-((k : ℝ) * ((k : ℝ) + Real.log (k : ℝ) + 1) / (((k : ℝ) - 1) * c))) <
      approxKUnionClosedConst k c ∧
    ∀ (ε : ℝ), 0 < ε →
      ∃ N₀ : ℕ, ∀ {α : Type} [DecidableEq α] (ℱ : Finset (Finset α)),
        IsApproxKUnionClosed k c ℱ → N₀ ≤ ℱ.card →
          ∃ a ∈ ℱ.biUnion id, approxKUnionClosedConst k c - ε < elemFreq ℱ a

/-- Exact `c = 1` recovery, concrete rational lower bounds at `c ∈ {9/10, 4/5, 1/2, 1/4}`, and
disjoint-block `1 / (2 m)` upper bounds at `c = 1 / m` (`m ≥ 1`). -/
def Claim.approxUnionClosedHalfSandwichAndBenchmarks : Prop :=
  approxUnionClosedConst 1 = (3 - Real.sqrt 5) / 2 ∧
  (∀ (α : Type) [DecidableEq α] (ℱ : Finset (Finset α)),
    2 ≤ ℱ.card → IsUnionClosed ℱ →
      ∃ a ∈ ℱ.biUnion id, (3 - Real.sqrt 5) / 2 ≤ elemFreq ℱ a) ∧
  (8 : ℝ) / 25 < approxUnionClosedConst (9 / 10) ∧
  (13 : ℝ) / 50 < approxUnionClosedConst (4 / 5) ∧
  ((97 : ℝ) / 1000 < approxUnionClosedConst (1 / 2) ∧
    approxUnionClosedConst (1 / 2) ≤ 1 / 4) ∧
  (11 : ℝ) / 1250 < approxUnionClosedConst (1 / 4) ∧
  (∀ m : ℕ, 1 ≤ m → approxUnionClosedConst (1 / (m : ℝ)) ≤ 1 / (2 * (m : ℝ)))

/-- Sharp mean-constrained `k`-variable Boppana–Chase–Lovett–Yuster entropy inequality across the
entire supercritical regime `1 ≤ x₀^k + x₀`. -/
def Claim.meanConstrainedMultivariateEntropySharpInequality : Prop :=
  ∀ (β : Type) [DecidableEq β] (k : ℕ), 2 ≤ k →
    ∀ (x₀ : ℝ), 0 < x₀ → x₀ < 1 → 1 ≤ x₀ ^ k + x₀ →
      ∀ (s : Finset β) (w val : Fin k → β → ℝ),
        (∀ i : Fin k, ∀ a ∈ s, 0 ≤ w i a) →
        (∀ i : Fin k, ∑ a ∈ s, w i a = 1) →
        (∀ i : Fin k, ∀ a ∈ s, val i a ∈ Icc 0 1) →
        (∀ i : Fin k, x₀ ≤ ∑ a ∈ s, w i a * val i a) →
          (binEntropy (x₀ ^ k) / ((k : ℝ) * binEntropy x₀)) *
              ∑ i : Fin k, ∑ a ∈ s, w i a * binEntropy (val i a) ≤
            ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
              (∏ i : Fin k, w i (v i)) * binEntropy (∏ i : Fin k, val i (v i))

end TruthMines.Results.ApproxUnionClosed
