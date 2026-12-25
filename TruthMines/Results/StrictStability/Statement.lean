module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Halting
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Statement: Undecidability of Strict Stability of Rational Matrix Families
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter

/-- Ordinary product of matrices along a finite word, with the identity for the empty word. -/
def wordProd {A R : Type} [Monoid R] (m : A → R) (w : List A) : R :=
  (w.map m).prod

/-- Uniform exponential decay of all finite matrix products. -/
def StrictlyStable {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (w : List S) (i j : U), |(wordProd A w i j : ℝ)| ≤ C * ρ ^ w.length

/-- Uniform boundedness of all finite matrix products. -/
def ProductBounded {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (w : List S) (i j : U), |(wordProd A w i j : ℝ)| ≤ C

/-- Maximum induced infinity norm over all matrix products of length `n`. -/
def largestRow {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ) (n : ℕ) : ℝ :=
  sSup (Set.range fun x : (Fin n → S) × U =>
    ∑ j : U, |(wordProd A (List.ofFn x.1) x.2 j : ℝ)|)

/-- The Rota–Strang joint spectral radius. The limsup ignores `n = 0`. -/
def jointSpectralRadius {S U : Type} [Fintype U] [DecidableEq U] (A : S → Matrix U U ℚ) : ℝ :=
  limsup (fun n : ℕ => largestRow A n ^ ((n : ℝ)⁻¹)) atTop

/-- A list of matrices, each a list of rows of numerator-denominator pairs. -/
abbrev Table := List (List (List (ℤ × ℕ)))

/-- Reduced numerator-denominator representation of a rational number. -/
def fraction (q : ℚ) : ℤ × ℕ := (q.num, q.den)

/-- Explicit table encoding of a finite family of rational square matrices. -/
def table {k d : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℚ) : Table :=
  List.ofFn fun e => List.ofFn fun i => List.ofFn fun j => fraction (A e i j)

/-- Standard halting predicate on coded partial recursive functions at input `0`. -/
def halts (n : ℕ) : Prop :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom

/-- A primitive recursive map from machine indices to valid, nonempty lists of square
rational matrices whose products are uniformly bounded and where strict stability
corresponds to halting. -/
def Claim.halting_reduction : Prop :=
  ∃ (k : ℕ) (f : ℕ → Table), 0 < k ∧ Primrec f ∧
    ∀ n : ℕ, ∃ (d : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℚ),
      0 < d ∧ f n = table A ∧ ProductBounded A ∧ (StrictlyStable A ↔ halts n)

/-- Even on families with uniformly bounded products there is no semidecision procedure
for the critical equality `jointSpectralRadius A = 1`. -/
def Claim.boundary_not_re : Prop :=
  ¬ ∃ p : Table → Prop, REPred p ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
    ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, ProductBounded A →
      (p (table A) ↔ jointSpectralRadius A = 1)

/-- The strict joint spectral radius threshold `jointSpectralRadius A < 1` is undecidable,
even with the promise that the family has uniformly bounded products. -/
def Claim.joint_spectral_radius_undecidable : Prop :=
  ¬ ∃ test : Table → Bool, Computable test ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
    ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, ProductBounded A →
      (test (table A) = true ↔ jointSpectralRadius A < 1)

/-- No algorithm decides uniform exponential stability under arbitrary switching for
nonempty finite families of rational square matrices. -/
def Claim.strict_stability_undecidable : Prop :=
  ¬ ∃ test : Table → Bool, Computable test ∧ ∀ (k d : ℕ), 0 < k → 0 < d →
    ∀ A : Fin k → Matrix (Fin d) (Fin d) ℚ, test (table A) = true ↔ StrictlyStable A

end TruthMines.Results.StrictStability
