module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Topology.Order.Basic

/-!
# Statements for Oscillation of Analytic Rank along Finite-Field Extensions
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclicCover

open AlgebraicIndependent Filter Finset Module
open scoped Classical Topology

def weight (n : ℕ) {L : ℕ} (v : Fin L) : ℕ := 2 * n - v.val

def Edge (s n L : ℕ) := {e : Fin s → Fin L // L ≤ ∑ i, weight n (e i)}

instance (s n L : ℕ) : Fintype (Edge s n L) := by unfold Edge; infer_instance

abbrev Input (L : ℕ) := Fin L × Fin L
abbrev Output (s n L : ℕ) := Edge s n L × Fin L

def extend {F I S O : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    (T : O → (S → I) → F) : O → (S → I) → K :=
  fun o j => algebraMap F K (T o j)

def contract {F I S O : Type} [Field F] [Fintype S] [DecidableEq S] [Fintype I]
    (T : O → (S → I) → F) (x : S → I → F) (o : O) : F :=
  ∑ j : S → I, T o j * ∏ i, x i (j i)

/-- Codimension of the zero locus of the contraction is at least `r`.
The algebraic matroid measures the transcendence degree of the coordinates. -/
def GeomAtLeast {F I S O : Type} [Field F] [Fintype S] [DecidableEq S] [Fintype I]
    (T : O → (S → I) → F) (r : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] (x : S → I → E),
    (∀ o, contract (extend E T) x o = 0) →
      (matroid F E).eRk (Set.range (Function.uncurry x)) + r ≤
        (↑(Fintype.card S * Fintype.card I) : ℕ∞)

/-- Probability of the zero contraction, equivalently the additive-character
bias obtained by first averaging over the last slot. -/
def bias {F I S O : Type} [Field F] [Fintype F] [Fintype S] [DecidableEq S] [Fintype I]
    (T : O → (S → I) → F) : ℝ :=
  (Fintype.card {x : S → I → F // ∀ o, contract T x o = 0} : ℝ) /
    Fintype.card (S → I → F)

def analyticRank {F I S O : Type} [Field F] [Fintype F] [Fintype S] [DecidableEq S] [Fintype I]
    (T : O → (S → I) → F) : ℝ :=
  -Real.log (bias T) / Real.log (Fintype.card F)

def low (n L : ℕ) : ℝ := L * (2 * (n : ℝ) + 1)
def high (s L : ℕ) : ℝ := (L : ℝ) ^ 2 - s * L

structure Bounds {F : Type} [Field F] [Fintype F] {s n L : ℕ}
    (T : Output s n L → (Fin s → Input L) → F) : Prop where
  geom : ∀ r, GeomAtLeast T r → r ≤ L * (2 * n + 1)
  ground : high s L ≤ analyticRank T
  nonsplit : ∀ (E : Type) [Field E] [Fintype E] [Algebra F E],
    Nat.Coprime L (finrank F E) → high s L ≤ analyticRank (extend E T)
  split : ∀ (E : Type) [Field E] [Fintype E] [Algebra F E],
    L ∣ finrank F E → analyticRank (extend E T) ≤ low n L

def Claim.family : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] {s n L : ℕ}, L = s * n → 2 ≤ s → 0 < n →
    ∃ T : Output s n L → (Fin s → Input L) → F, Bounds T

/-- Every tensor order at least four over every finite field admits a
counterexample to the ordinary-limit assertion of Chen and Ye, Theorem 4.3. -/
def Claim.oscillation : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] {s n : ℕ}, 3 ≤ s → 5 ≤ n →
    ∃ T : Output s n (s * n) → (Fin s → Input (s * n)) → F, Bounds T ∧
      ∀ (E : ℕ → Type) [∀ m, Field (E m)] [∀ m, Fintype (E m)] [∀ m, Algebra F (E m)],
        (∀ m, finrank F (E m) = m + 1) → ∀ a : ℝ,
          ¬ Tendsto (fun m => analyticRank (extend (E m) T)) atTop (𝓝 a)

/-- For any fixed finite field and `s ≥ 2`, no constant smaller than `s/2`
can bound analytic rank by that constant times geometric rank in order `s + 1`. -/
def Claim.linear_lower : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] {s : ℕ} {c : ℝ}, 2 ≤ s → 0 ≤ c → 2 * c < s →
    ∃ (n : ℕ) (T : Output s n (s * n) → (Fin s → Input (s * n)) → F),
      ∀ r, GeomAtLeast T r → c * r < analyticRank T

/-- In particular, the reverse inequality in Chen–Zhao §7.3 cannot
hold with an absolute constant, even for one prescribed finite field. -/
def Claim.unbounded : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] {c : ℝ}, 0 ≤ c →
    ∃ (s n : ℕ) (T : Output s n (s * n) → (Fin s → Input (s * n)) → F),
      3 ≤ s ∧ ∀ r, GeomAtLeast T r → c * r < analyticRank T

end TruthMines.Results.CyclicCover
