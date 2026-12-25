module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

/-!
# Statements for Dudeney's No-Three-In-Line Symmetry Obstructions and Extrema

Declares collinearity, no-three-in-line configurations, dihedral symmetries on
odd grids, omitted radii, and all 18 proved obstruction and extremum claims.
Unproved open questions are omitted from `Statement.lean` and documented in `README.md`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NoThreeInLine

/-- Three integer-coordinate points `(x₁, y₁), (x₂, y₂), (x₃, y₃)` are collinear if the
signed area determinant vanishes. -/
def AreCollinear {n : ℕ} (p q r : Fin n × Fin n) : Prop :=
  ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
    ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))

/-- A finite subset `S ⊆ Fin n × Fin n` has no three points in a line if no three pairwise
distinct points of `S` are collinear. -/
def IsNoThreeInLine {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ AreCollinear p q r

/-- Horizontal reflection `(x, y) ↦ (n - 1 - x, y)` across the horizontal mid-perpendicular. -/
def horizReflect {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  (⟨n - 1 - p.1.1, by omega⟩, p.2)

/-- Vertical reflection `(x, y) ↦ (x, n - 1 - y)` across the vertical mid-perpendicular. -/
def vertReflect {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  (p.1, ⟨n - 1 - p.2.1, by omega⟩)

/-- Main-diagonal reflection `(x, y) ↦ (y, x)`. -/
def diagSwap {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  (p.2, p.1)

/-- Invariance under horizontal reflection (`ort1` horizontal axis). -/
def IsHorizReflectInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, horizReflect p ∈ S

/-- Invariance under vertical reflection (`ort1` vertical axis). -/
def IsVertReflectInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, vertReflect p ∈ S

/-- Invariance under both orthogonal reflections (`ort2` or `full`). -/
def IsDoubleOrthoInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  IsHorizReflectInvariant S ∧ IsVertReflectInvariant S

/-- Invariance under main-diagonal reflection. -/
def IsDiagSwapInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, diagSwap p ∈ S

/-- Flammenkamp's strict `ort2` (`+`) symmetry class: invariant under both orthogonal reflections
and not invariant under main-diagonal reflection (hence not `full` `D₄`-invariant). -/
def IsStrictlyDoubleOrthoInvariant {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  IsDoubleOrthoInvariant S ∧ ¬ IsDiagSwapInvariant S

def IsFullySymmetric {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  IsDoubleOrthoInvariant S ∧ IsDiagSwapInvariant S

/-- The unique center `(m, m)` of an odd `(2 * m + 1) × (2 * m + 1)` grid. -/
def gridCenter (m : ℕ) : Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨m, by omega⟩, ⟨m, by omega⟩)

/-- Half-turn (`180°`) rotation `(x, y) ↦ (2m - x, 2m - y)` on `Fin (2 * m + 1) × Fin (2 * m + 1)`. -/
def halfTurn (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨2 * m - p.1.1, by omega⟩, ⟨2 * m - p.2.1, by omega⟩)

/-- Quarter-turn (`90°`) rotation `(x, y) ↦ (2m - y, x)` on `Fin (2 * m + 1) × Fin (2 * m + 1)`. -/
def quarterTurn (m : ℕ) (p : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨2 * m - p.2.1, by omega⟩, p.1)

def sector {m : ℕ} (S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))) :=
  S.filter fun p => m < p.1.val ∧ m ≤ p.2.val

/-- The positive distances occurring in the quadrant `x > m, y ≥ m`. -/
def occupiedRadii {m : ℕ} (S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))) : Finset ℕ :=
  (sector S).image fun p => p.1.val - m

/-- Positive distances absent from this quadrant. -/
def omittedRadii {m : ℕ} (S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))) : Finset ℕ :=
  ((Finset.range (m + 1)).erase 0) \ occupiedRadii S

/-- A strict `ort2` witness attains an upper bound valid even with extra symmetries. -/
def StrictReflectionMaximum (n k : ℕ) : Prop :=
  (∃ S : Finset (Fin n × Fin n),
    S.card = k ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin n × Fin n), IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ k)

def StrictDoubleOrthoOrder27DefectTwo : Prop :=
  (∃ S : Finset (Fin 27 × Fin 27),
    S.card = 52 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 27 × Fin 27),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 52)

def StrictDoubleOrthoOrder29DefectTwo : Prop :=
  (∃ S : Finset (Fin 29 × Fin 29),
    S.card = 56 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 29 × Fin 29),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 56)

def StrictDoubleOrthoOrder31DefectTwo : Prop :=
  (∃ S : Finset (Fin 31 × Fin 31),
    S.card = 60 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 31 × Fin 31),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 60)

def StrictDoubleOrthoOrder33DefectTwo : Prop :=
  (∃ S : Finset (Fin 33 × Fin 33),
    S.card = 64 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 33 × Fin 33),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 64)

def StrictDoubleOrthoOrder35DefectTwo : Prop :=
  (∃ S : Finset (Fin 35 × Fin 35),
    S.card = 68 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S) ∧
  (∀ S : Finset (Fin 35 × Fin 35),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 68)

def StrictDoubleOrthoOrder37DefectTwo : Prop :=
  ∃ S : Finset (Fin 37 × Fin 37),
    S.card = 72 ∧ IsNoThreeInLine S ∧ IsStrictlyDoubleOrthoInvariant S

def Claim.card_le_two_mul_of_isNoThreeInLine : Prop :=
  ∀ {n : ℕ} {S : Finset (Fin n × Fin n)}, IsNoThreeInLine S → S.card ≤ 2 * n

def Claim.center_not_mem_of_halfTurnInvariant : Prop :=
  ∀ {m : ℕ} {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))},
    IsNoThreeInLine S → (∀ p ∈ S, halfTurn m p ∈ S) →
    ∀ {p : Fin (2 * m + 1) × Fin (2 * m + 1)}, p ∈ S → p ≠ gridCenter m →
    gridCenter m ∉ S

def Claim.not_odd_card_gt_one_of_halfTurnInvariant : Prop :=
  ∀ {m : ℕ} {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))},
    IsNoThreeInLine S → (∀ p ∈ S, halfTurn m p ∈ S) → 1 < S.card → 2 ∣ S.card

def Claim.card_le_four_mul_of_quarterTurnInvariant : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))},
    IsNoThreeInLine S → (∀ p ∈ S, quarterTurn m p ∈ S) → S.card ≤ 4 * m

def Claim.card_le_four_mul_add_one_of_horizReflectInvariant : Prop :=
  ∀ {m : ℕ} {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))},
    IsNoThreeInLine S → IsHorizReflectInvariant S → S.card ≤ 4 * m + 1

def Claim.card_le_four_mul_of_doubleOrthoInvariant : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))},
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 4 * m

def Claim.fullSymmetry_defect : Prop :=
  ∀ {m : ℕ} {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))},
    IsNoThreeInLine S → IsFullySymmetric S → 1 < S.card →
    2 * (2 * m + 1) = S.card + 2 + 4 * (omittedRadii S).card

def Claim.fullSymmetry_at_most_one_omission : Prop :=
  ∀ {m : ℕ} {S : Finset (Fin (2 * m + 1) × Fin (2 * m + 1))},
    IsNoThreeInLine S → IsFullySymmetric S → 1 < S.card →
    (2 * (2 * m + 1) - 6 ≤ S.card ↔ (omittedRadii S).card ≤ 1)

def Claim.strictDoubleOrthoOrder27DefectTwo_proved : Prop := StrictDoubleOrthoOrder27DefectTwo
def Claim.strictDoubleOrthoOrder29DefectTwo_proved : Prop := StrictDoubleOrthoOrder29DefectTwo
def Claim.strictDoubleOrthoOrder31DefectTwo_proved : Prop := StrictDoubleOrthoOrder31DefectTwo
def Claim.strictDoubleOrthoOrder33DefectTwo_proved : Prop := StrictDoubleOrthoOrder33DefectTwo
def Claim.strictDoubleOrthoOrder35DefectTwo_proved : Prop := StrictDoubleOrthoOrder35DefectTwo
def Claim.strictDoubleOrthoOrder37DefectTwo_proved : Prop := StrictDoubleOrthoOrder37DefectTwo

def Claim.strictReflectionMaximum_37 : Prop := StrictReflectionMaximum 37 72
def Claim.strictReflectionMaximum_39 : Prop := StrictReflectionMaximum 39 76
def Claim.strictReflectionMaximum_41 : Prop := StrictReflectionMaximum 41 80

def Claim.fullySymmetricMaximum_47 : Prop :=
  (∃ S : Finset (Fin 47 × Fin 47), S.card = 92 ∧ IsNoThreeInLine S ∧ IsFullySymmetric S) ∧
  (∀ S : Finset (Fin 47 × Fin 47),
    IsNoThreeInLine S → IsDoubleOrthoInvariant S → S.card ≤ 92)

end TruthMines.Results.NoThreeInLine
