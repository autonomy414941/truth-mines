module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel

/-! Lefschetz operators and degeneration from the second page.

The index is the vertical cohomological degree minus the central degree.
A row is given on representatives, with a subgroup of boundaries. The
operator raises the index by two. Maps commute with it only modulo
boundaries. A page change records the two subgroups for the homology of
the preceding differential. Page index zero represents the first page.

This is an additive criterion. It does not construct a spectral sequence
or assert Hard Lefschetz for cohomology of algebraic varieties. -/

@[expose] public section

namespace TruthMines.Results.FilteredLefschetz

universe u v

/-- Representatives for integer-indexed rows of a graded group. -/
structure Page (A : Type u) [AddCommGroup A] where
  row : ℤ → AddSubgroup A
  bd : ℤ → AddSubgroup A
  incl : ∀ j, bd j ≤ row j
  L : A →+ A
  raiseRow : ∀ {j x}, x ∈ row j → L x ∈ row (j + 2)
  raiseBd : ∀ {j x}, x ∈ bd j → L x ∈ bd (j + 2)

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- Power of the Lefschetz operator, kept as an additive homomorphism. -/
def Page.up (P : Page A) : ℕ → A →+ A
  | 0 => AddMonoidHom.id A
  | n+1 => P.L.comp (P.up n)

/-- Each power from row -n to row n is an isomorphism on the subquotients. -/
structure Page.Hard (P : Page A) : Prop where
  cancel : ∀ (n : ℕ) {x}, x ∈ P.row (-n : ℤ) → P.up n x ∈ P.bd n → x ∈ P.bd (-n : ℤ)
  onto : ∀ (n : ℕ) {x}, x ∈ P.row n → ∃ y ∈ P.row (-n : ℤ), x - P.up n y ∈ P.bd n

/-- Bounded below on classes, without any bound on representatives. -/
def Page.Bounded (P : Page A) : Prop :=
  ∃ b : ℤ, ∀ j, j < b → P.row j ≤ P.bd j

/-- An additive operator lowering the vertical index by r and respecting L. -/
structure Compatible (P : Page A) (Q : Page B) (r : ℕ) (f : A →+ B) : Prop where
  rows : ∀ {j x}, x ∈ P.row j → f x ∈ Q.row (j - r)
  bounds : ∀ {j x}, x ∈ P.bd j → f x ∈ Q.bd (j - r)
  commute : ∀ {j x}, x ∈ P.row j → f (P.L x) - Q.L (f x) ∈ Q.bd (j + 2 - r)

/-- One homology step in common representatives. -/
structure Next (P Q : Page A) (r : ℕ) (d : A →+ A) : Prop where
  op : Q.L = P.L
  diff : Compatible P P r d
  cycles : ∀ j x, x ∈ Q.row j ↔ x ∈ P.row j ∧ d x ∈ P.bd (j - r)
  boundaries : ∀ j x, x ∈ Q.bd j ↔ ∃ y ∈ P.row (j + r), x - d y ∈ P.bd j

/-- A sequence with a row-preserving first differential and subsequent drops. -/
structure Tower (A : Type u) [AddCommGroup A] where
  page : ℕ → Page A
  d : ℕ → A →+ A
  step : ∀ r, Next (page r) (page (r+1)) r (d r)

/-- Square-zero on the representatives modulo boundaries. -/
def Square (P : Page A) (r : ℕ) (d : A →+ A) : Prop :=
  ∀ j, ∀ x ∈ P.row j, d (d x) ∈ P.bd (j - r - r)

/-- The next page exists uniquely exactly for a differential squaring to zero. -/
def Claim.construct : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (P : Page A) (r : ℕ) (d : A →+ A),
    Compatible P P r d → (Square P r d ↔ ∃! Q, Next P Q r d)

/-- A power going no farther than the reflected row is injective on classes. -/
def Claim.short : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (P : Page A), P.Hard →
    ∀ (n k : ℕ), k ≤ n → ∀ x ∈ P.row (-n : ℤ),
      P.up k x ∈ P.bd (-(n : ℤ) + 2 * k) → x ∈ P.bd (-n : ℤ)

/-- Splitting a negative row into a primitive term and a Lefschetz multiple. -/
def Claim.primitive : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (P : Page A), P.Hard →
    ∀ (n : ℕ) (x : A), x ∈ P.row (-n : ℤ) →
      ∃ y ∈ P.row (-(n : ℤ) - 2), P.up (n+1) (x - P.L y) ∈ P.bd ((n : ℤ) + 2)

/-- A strictly row-lowering map commuting on classes must vanish on classes. -/
def Claim.vanish : Prop :=
  ∀ {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (P : Page A) (Q : Page B) (r : ℕ) (f : A →+ B),
    P.Bounded → P.Hard → Q.Hard → 0 < r → Compatible P Q r f →
    ∀ j, ∀ x ∈ P.row j, f x ∈ Q.bd (j - r)

/-- Hard Lefschetz passes through a row-preserving homology step. -/
def Claim.homology : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (P Q : Page A) (d : A →+ A),
    P.Hard → Next P Q 0 d → Q.Hard

/-- Starting with Hard Lefschetz on page one, it holds at every page. -/
def Claim.propagation : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (T : Tower A),
    (T.page 0).Bounded → (T.page 0).Hard → ∀ r, (T.page r).Hard

/-- All differentials from page two on vanish on the subquotients. -/
def Claim.degeneration : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (T : Tower A),
    (T.page 0).Bounded → (T.page 0).Hard →
    ∀ r, 0 < r → ∀ j, ∀ x ∈ (T.page r).row j, T.d r x ∈ (T.page r).bd (j - r)

/-- After the first homology step even the row and boundary representatives stabilize. -/
def Claim.stability : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (T : Tower A),
    (T.page 0).Bounded → (T.page 0).Hard → ∀ r, T.page (r+1) = T.page 1

end TruthMines.Results.FilteredLefschetz
