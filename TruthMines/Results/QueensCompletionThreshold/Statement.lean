module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Statements for the `n`-Queens Completion Threshold `qc(n)`

Declares the chessboard queens configuration predicates, completion threshold `queensCompletionThreshold`,
centered `L∞` moment `queensLinfMoment`, Pólya modular-knight product `polyaProductQueens`, and all
formally proved claims (`Claim.*`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.QueensCompletionThreshold

/-- Two squares `(r, c)` and `(r', c')` on a chessboard attack each other as queens iff they lie on
the same row, column, main diagonal, or anti-diagonal. -/
def QueensAttack (u v : ℕ × ℕ) : Prop :=
  u.1 = v.1 ∨
  u.2 = v.2 ∨
  (u.2 : ℤ) - (u.1 : ℤ) = (v.2 : ℤ) - (v.1 : ℤ) ∨
  u.1 + u.2 = v.1 + v.2

/-- A partial `n`-queens configuration: a finite subset `Q ⊆ {0, ..., n - 1}²` of pairwise
non-attacking squares. -/
def IsPartialQueensConfig (n : ℕ) (Q : Finset (ℕ × ℕ)) : Prop :=
  (∀ u ∈ Q, u.1 < n ∧ u.2 < n) ∧
  (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬ QueensAttack u v)

/-- A full `n`-queens configuration: a partial `n`-queens configuration with exactly `n` queens. -/
def IsFullQueensConfig (n : ℕ) (Q : Finset (ℕ × ℕ)) : Prop :=
  IsPartialQueensConfig n Q ∧ Q.card = n

/-- A partial `n`-queens configuration `Q'` is completable iff it is contained in some full
`n`-queens configuration `Q`. -/
def IsCompletableQueensConfig (n : ℕ) (Q' : Finset (ℕ × ℕ)) : Prop :=
  ∃ Q : Finset (ℕ × ℕ), Q' ⊆ Q ∧ IsFullQueensConfig n Q

/-- Every partial `n`-queens configuration of cardinality at most `k` is completable. -/
def AllPartialConfigsCompletableUpTo (n k : ℕ) : Prop :=
  ∀ Q' : Finset (ℕ × ℕ), IsPartialQueensConfig n Q' → Q'.card ≤ k →
    IsCompletableQueensConfig n Q'

/-- The **`n`-queens completion threshold** `qc(n)`: the supremum (maximum for `n ≥ 4`) of all
integers `k < n` such that every partial `n`-queens configuration of size `≤ k` can be completed
to a full `n`-queens configuration. -/
noncomputable def queensCompletionThreshold (n : ℕ) : ℕ :=
  sSup { k : ℕ | k < n ∧ AllPartialConfigsCompletableUpTo n k }

/-- Exact doubled centered `L∞` moment `M(Q) = ∑_{(r,c) ∈ Q} max(|2r - (m - 1)|, |2c - (m - 1)|)`
of a configuration `Q` on `{0, ..., m - 1}²`. -/
def queensLinfMoment (m : ℕ) (Q : Finset (ℕ × ℕ)) : ℤ :=
  ∑ p ∈ Q, max |2 * (p.1 : ℤ) - ((m : ℤ) - 1)| |2 * (p.2 : ℤ) - ((m : ℤ) - 1)|

/-- For a template square `p = (A, B)` and odd-prime-coprime block size `k`, the modular-knight
block slice `{(A * k + r, B * k + (2 * r) % k) : 0 ≤ r < k}`. -/
def polyaBlockSlice (k : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).image (fun r => (p.1 * k + r, p.2 * k + (2 * r) % k))

/-- Pólya's modular-knight lexicographic product `T ⊗ S_k` of a template `T` with the `k`-queen
modular-knight pattern `r ↦ (2 * r) % k`. -/
def polyaProductQueens (k : ℕ) (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T.biUnion (polyaBlockSlice k)

/-! ## Claims -/

/-- Explicit affine upper bound `qc(n) < (921 / 4349) n + 356` for all `n ≥ 4100`. -/
def Claim.queensCompletionThreshold_affine : Prop :=
  ∀ n : ℕ, 4100 ≤ n →
    4349 * queensCompletionThreshold n < 921 * n + 4349 * 356

/-- Explicit linear upper bound `qc(n) < 0.21178 n` for all `n ≥ 50000000`. -/
def Claim.queensCompletionThreshold_lt_of_lowMomentTemplate : Prop :=
  ∀ n : ℕ, 50000000 ≤ n →
    100000 * queensCompletionThreshold n < 21178 * n

/-- Asymptotic upper bound `qc(n) < 0.21178 n` eventually as `n → ∞`. -/
def Claim.eventually_queensCompletionThreshold_lt_of_lowMomentTemplate : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (queensCompletionThreshold n : ℝ) < (21178 / 100000 : ℝ) * (n : ℝ)

/-- Explicit upper bound `qc(n) < (53 / 250) n = 0.212 n` for all `n ≥ 2500000`. -/
def Claim.queensCompletionThreshold_lt_53_div_250_of_ge : Prop :=
  ∀ n : ℕ, 2500000 ≤ n →
    250 * queensCompletionThreshold n < 53 * n

/-- Asymptotic upper bound `qc(n) < (53 / 250) n = 0.212 n` eventually as `n → ∞`. -/
def Claim.eventually_queensCompletionThreshold_lt_53_div_250 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (queensCompletionThreshold n : ℝ) < (53 / 250 : ℝ) * (n : ℝ)

/-- Dual lower bound `377 m² ≤ 600 M_m(Q) + 400` on the centered `L∞` moment of every full
`m`-queens configuration. -/
def Claim.queensLinfMoment_dual_lower_bound : Prop :=
  ∀ {m : ℕ} {Q : Finset (ℕ × ℕ)}, IsFullQueensConfig m Q →
    377 * (m : ℤ) ^ 2 ≤ 600 * queensLinfMoment m Q + 400

/-- Barrier on the central moment test: any real slope `α` satisfying the central moment inequality
must satisfy `75 (n - 3m)² < 223 m²`. -/
def Claim.central_moment_test_barrier : Prop :=
  ∀ {n m s : ℕ} {Q : Finset (ℕ × ℕ)},
    IsFullQueensConfig m Q → 1 ≤ m → 3 ≤ n →
    (n = 2 * s + m ∨ n = 2 * s + m + 1) →
    ∀ α : ℝ,
      let D : ℝ := ((2 * s + m - 1 : ℕ) : ℝ); α ^ 2 * ((s : ℝ) ^ 2 + (queensLinfMoment m Q : ℝ)) + 2 * D ^ 2 < α * D * (D + (m : ℝ)) →
      75 * ((n : ℤ) - 3 * m) ^ 2 < 223 * (m : ℤ) ^ 2

/-- Universal `5 / 8` lower bound `5 m² ≤ 8 M_m(Q) + 5` for every full `m`-queens configuration. -/
def Claim.linf_moment_lower_bound_5_div_8 : Prop :=
  ∀ {m : ℕ} {Q : Finset (ℕ × ℕ)}, IsFullQueensConfig m Q →
    5 * (m : ℤ) ^ 2 ≤ 8 * queensLinfMoment m Q + 5

/-- Pólya modular-knight product theorem for full queens configurations. -/
def Claim.isFullQueensConfig_polyaProduct : Prop :=
  ∀ {L : ℕ} {T : Finset (ℕ × ℕ)}, IsFullQueensConfig L T → ∀ q : ℕ,
    IsFullQueensConfig (L * (6 * q + 1)) (polyaProductQueens (6 * q + 1) T)

/-- Upper bound `3 M_{n(6q+1)}(T ⊗ S_{6q+1}) ≤ (3 M_n(T) + 2)(6q+1)² - 2` on the moment of a
Pólya product. -/
def Claim.queensLinfMoment_polyaProduct_le : Prop :=
  ∀ {n : ℕ} {T : Finset (ℕ × ℕ)}, IsPartialQueensConfig n T → ∀ q : ℕ,
    3 * queensLinfMoment (n * (6 * q + 1)) (polyaProductQueens (6 * q + 1) T) ≤
      (3 * queensLinfMoment n T + 2) * ((6 * q + 1 : ℕ) : ℤ) ^ 2 - 2

/-- Sufficient central-moment inequality yielding `qc(n) < m`. -/
def Claim.queensCompletionThreshold_lt_of_central_moment : Prop :=
  ∀ {n m s : ℕ} {T : Finset (ℕ × ℕ)},
    IsFullQueensConfig m T → 1 ≤ m →
    (n = 2 * s + m ∨ n = 2 * s + m + 1) →
    33 * (m - 1) ≤ 10 * (2 * s + m - 1) →
    (let D := ((2 * s + m - 1 : ℕ) : ℤ); 2178 * ((s : ℤ) ^ 2 + queensLinfMoment m T) + 400 * D ^ 2 + 1088 <
        660 * D * (D + m)) →
    queensCompletionThreshold n < m

end TruthMines.Results.QueensCompletionThreshold
