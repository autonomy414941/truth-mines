module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset

/-!
# Boolean differences and the cost of repeated variables

Six finite statements for the functional coefficient comparison.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FunctionalScreening

open Finset MvPolynomial
open scoped Classical

/-- The mixed difference at zero in the coordinates of S. -/
def mixed {K σ : Type} [CommRing K] (S : Finset σ) (f : Finset σ → K) : K :=
  ∑ T ∈ S.powerset, (-1 : K) ^ (S.card - T.card) * f T

/-- Boolean evaluation recovers the sum of coefficients of *all* monomials
with precisely this support, with no factorials or characteristic assumptions. -/
def Claim.projection : Prop :=
  ∀ (K σ : Type) [CommRing K] (S : Finset σ) (P : MvPolynomial σ K),
    mixed S (fun T => eval (fun i => if i ∈ T then (1 : K) else 0) P) =
    ∑ a ∈ P.support, if a.support = S then P.coeff a else 0

/-- If only h positions can repeat in any one term, recover the whole sum
from the restrictions permitting repetitions in at most h named positions. -/
def Claim.slicing : Prop :=
  ∀ (K σ E : Type) [CommRing K] [Fintype E] (D : Finset σ) (h : ℕ)
    (U : E → Finset σ) (c : E → K), (∀ e, U e ⊆ D ∧ (U e).card ≤ h) →
    ∑ S ∈ D.powerset with S.card ≤ h,
      mixed S (fun T => ∑ e, if U e ⊆ T then c e else 0) = ∑ e, c e

/-- Positive exponents using at most h extra copies. Any split of these
powers among factors costs at most 2h incidences with repeated positions. -/
def Claim.incidences : Prop :=
  ∀ (σ I : Type) [Fintype I] (D : Finset σ) (h : ℕ)
    (a : σ → ℕ) (b : I → σ → ℕ), (∀ i ∈ D, 0 < a i) →
    (∑ i ∈ D, a i) ≤ D.card + h → (∀ i ∈ D, ∑ j, b j i = a i) →
    (D.filter (fun i => 1 < a i)).card ≤ h ∧
    (∑ j, (D.filter (fun i => 1 < a i ∧ 0 < b j i)).card) ≤ 2 * h

/-- Independent tests in distinct groups. A bad word violates at least k
groups and survives at most one q-th of the local choices in each such
group. Test results for different words can be arbitrarily dependent. -/
def Claim.localScreen : Prop :=
  ∀ (G L E : Type) [Fintype G] [Fintype L] [Nonempty L] [Fintype E]
    (q k : ℕ) (bad : E → Finset G) (pass : E → G → L → Prop),
    0 < q → (∀ e, k ≤ (bad e).card) →
    (∀ e, ∀ i ∈ bad e, (univ.filter (pass e i)).card * q ≤ Fintype.card L) →
    ∃ l : G → L, (univ.filter (fun e => ∀ i, pass e i (l i))).card * q ^ k ≤
      Fintype.card E

/-- Compare height-weighted entropy increments. The sequence x consists
of ideal minus actual increments in units of one full coordinate. Only
a one-sided bound is needed on proper prefixes. -/
def Claim.clipping : Prop :=
  ∀ (n : ℕ) (x z : ℕ → ℝ) (T δ ρ : ℝ), 0 ≤ T →
    (∀ i < n, |x i| ≤ 1) → AntitoneOn z (Set.Iio n) →
    (∀ k ≤ n, ∑ i ∈ range k, x i ≤ δ) → -ρ ≤ ∑ i ∈ range n, x i →
    ∑ i ∈ range n, x i * z i ≤
      T * (2 * δ + ρ) + ∑ i ∈ range n, max (|z i| - T) 0

/-- Replace the letters outside J by those of the anchor z. -/
def hybrid {σ G : Type} (J : Finset σ) (x z : σ → G) : σ → G :=
  fun i => if i ∈ J then x i else z i

/-- Difference in the active coordinates with a fixed anchor. -/
def component {σ G K : Type} [CommRing K] (A : (σ → G) → K)
    (S : Finset σ) (z x : σ → G) : K :=
  mixed S (fun J => A (hybrid J x z))

/-- Count nonzero values in a specified finite set. -/
def hits {W K : Type} [Zero K] (C : Finset W) (A : W → K) : ℕ :=
  (C.filter (fun x => A x ≠ 0)).card

/-- Find one anchored component that keeps many hits without admitting
too many extraneous nonzeros. No assumption on the word set C. -/
def Claim.anchor : Prop :=
  ∀ (σ G K : Type) [Fintype σ] [Fintype G] [Nonempty G] [CommRing K]
    (C : Finset (σ → G)) (A : (σ → G) → K),
    ∃ (z : σ → G) (S : Finset σ),
      hits C A ≤ 2 ^ Fintype.card σ * hits C (component A S z) ∧
      hits univ (component A S z) ≤ 3 ^ Fintype.card σ * hits univ A ∧
      ∀ x y, (∀ i ∈ S, x i = y i) → component A S z x = component A S z y

end TruthMines.Results.FunctionalScreening
