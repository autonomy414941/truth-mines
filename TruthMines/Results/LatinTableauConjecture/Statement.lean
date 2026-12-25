module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions and Claims for Latin Tableaux of Shapes with at Most Two Part Sizes

Defines `LatinTableau`, `HasLatinTableau`, `IsPartialLatin`, `alpha`, `cds`, `sortedParts`,
`cdsDominates`, `LatinTableauConjectureFor`, `twoPartDiagram`, `alphaTwoPartFormula`, and
`TwoPartConditions`, and declares the five headline claims (Theorem A, Theorem B, universal
necessity, closed-form chromatic capacity, and equivalence of `(C0)–(C5)` with CDS dominance).
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.LatinTableauConjecture

/-- A *Latin tableau* of shape `yd : YoungDiagram` fills the boxes of `yd` with colours in `ℕ`
so that no colour repeats in any row or in any column of `yd`. -/
structure LatinTableau (yd : YoungDiagram) where
  color : ℕ × ℕ → ℕ
  row_inj : ∀ {i j₁ j₂ : ℕ}, (i, j₁) ∈ yd → (i, j₂) ∈ yd →
    color (i, j₁) = color (i, j₂) → j₁ = j₂
  col_inj : ∀ {i₁ i₂ j : ℕ}, (i₁, j) ∈ yd → (i₂, j) ∈ yd →
    color (i₁, j) = color (i₂, j) → i₁ = i₂

/-- The finite set of active colours used on `yd.cells`. -/
def LatinTableau.colors {yd : YoungDiagram} (T : LatinTableau yd) : Finset ℕ :=
  yd.cells.image T.color

/-- The box set of `yd` occupied by colour `c`. -/
def LatinTableau.colorClass {yd : YoungDiagram} (T : LatinTableau yd) (c : ℕ) :
    Finset (ℕ × ℕ) :=
  yd.cells.filter (fun x => T.color x = c)

/-- The *type* of a Latin tableau `T` of shape `yd`, as a genuine Mathlib `Nat.Partition yd.card`
formed by the sizes of its nonempty colour classes. -/
def LatinTableau.type {yd : YoungDiagram} (T : LatinTableau yd) : Nat.Partition yd.card where
  parts := T.colors.val.map (fun c => (T.colorClass c).card)
  parts_pos := by
    intro m hm
    rcases Multiset.mem_map.mp hm with ⟨c, hc, rfl⟩
    have hc' : c ∈ T.colors := hc
    rcases Finset.mem_image.mp hc' with ⟨x, hx, rfl⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  parts_sum := by
    change (∑ c ∈ T.colors, (T.colorClass c).card) = yd.cells.card
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem T.color hx)

/-- Existence of a Latin tableau of shape `yd` and type `μ`. -/
def HasLatinTableau (yd : YoungDiagram) (μ : Nat.Partition yd.card) : Prop :=
  ∃ T : LatinTableau yd, T.type = μ

/-- A subset `S` of boxes of `yd` can be filled with `r` colours under the Latin rule. -/
def IsPartialLatin (yd : YoungDiagram) (r : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  S ⊆ yd.cells ∧
  ∃ f : {z // z ∈ S} → Fin r,
    (∀ u v : {z // z ∈ S}, u.1.1 = v.1.1 → f u = f v → u = v) ∧
    (∀ u v : {z // z ∈ S}, u.1.2 = v.1.2 → f u = f v → u = v)

/-- `α_r(yd)`: the largest number of boxes of `yd` that `r` colours can fill under the Latin rule. -/
noncomputable def alpha (yd : YoungDiagram) (r : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℕ × ℕ), IsPartialLatin yd r S ∧ S.card = k}

/-- `δ_{r+1}(yd) = α_{r+1}(yd) − α_r(yd)`: the chromatic difference sequence (CDS), 0-indexed. -/
noncomputable def cds (yd : YoungDiagram) (r : ℕ) : ℕ :=
  alpha yd (r + 1) - alpha yd r

/-- Weakly decreasing list of parts of a partition `μ`. -/
def sortedParts {N : ℕ} (μ : Nat.Partition N) : List ℕ :=
  μ.parts.sort (· ≥ ·)

/-- `δ(yd) ≽ μ`: the chromatic difference sequence of `yd` dominates `μ`. -/
def cdsDominates (yd : YoungDiagram) (μ : Nat.Partition yd.card) : Prop :=
  ∀ k : ℕ, ((sortedParts μ).take k).sum ≤ ∑ i ∈ Finset.range k, cds yd i

/-- **The Latin Tableau Conjecture for shape `yd`**. -/
def LatinTableauConjectureFor (yd : YoungDiagram) : Prop :=
  ∀ μ : Nat.Partition yd.card, HasLatinTableau yd μ ↔ cdsDominates yd μ

/-- The two-part Young diagram `(a^p, b^q)` with `p` rows of length `a` followed by `q` rows of
length `b` (`b ≤ a`). -/
def twoPartDiagram (a b p q : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate p a ++ List.replicate q b)
    (((List.pairwise_append (R := (· ≥ ·))).mpr
      ⟨(List.pairwise_replicate (R := (· ≥ ·))).mpr (Or.inr le_rfl),
       (List.pairwise_replicate (R := (· ≥ ·))).mpr (Or.inr le_rfl),
       fun _ hx _ hy => by
         rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
         exact hab⟩).sortedGE)

/-- Closed-form chromatic capacity formula for `(a^p, b^q)` (Lemma 5). -/
def alphaTwoPartFormula (a b p q k : ℕ) : ℕ :=
  min (p * a + q * b)
    (min (p * (a - b) + k * b)
      (min (k * a)
        (min (k * p + q * b)
          (min (k * (p + b)) (k * (p + q))))))

/-- The six explicit inequalities `(C0)–(C5)` of **Theorem B** characterizing feasible types `μ`
for the two-part shape `(a^p, b^q)`. -/
def TwoPartConditions (a b p q : ℕ) {N : ℕ} (μ : Nat.Partition N) : Prop :=
  (sortedParts μ).headD 0 ≤ min a (min (p + q) (p + b)) ∧
  ((sortedParts μ).map (fun m => m - b)).sum ≤ p * (a - b) ∧
  ((sortedParts μ).map (fun m => m - p)).sum ≤ q * b ∧
  p * (a - b) ≤ ((sortedParts μ).map (fun m => min m (min p (a - b)))).sum ∧
  q * b ≤ ((sortedParts μ).map (fun m => min m (min q b))).sum ∧
  p * (a - b) + q * b ≤ ((sortedParts μ).map (fun m => min m (a - b + q))).sum

/-- Theorem A. The Latin Tableau Conjecture holds for every Young diagram whose rows
take at most two distinct lengths. -/
def LatinTableauConjectureTwoPartSizes : Prop :=
  ∀ yd : YoungDiagram, yd.rowLens.toFinset.card ≤ 2 → LatinTableauConjectureFor yd

/-- Theorem B. For `λ = (a^p, b^q)` the conditions (C0)–(C5) characterize the types of
Latin tableaux of shape `λ`. -/
def LatinTableauTwoPartTypes : Prop :=
  ∀ (a b p q : ℕ) (hab : b ≤ a) (μ : Nat.Partition (twoPartDiagram a b p q hab).card),
    HasLatinTableau (twoPartDiagram a b p q hab) μ ↔ TwoPartConditions a b p q μ

/-! ## Claims -/

def Claim.latinTableauConjectureTwoPartSizes : Prop :=
  LatinTableauConjectureTwoPartSizes

def Claim.latinTableauTwoPartTypes : Prop :=
  LatinTableauTwoPartTypes

def Claim.cdsDominates_of_hasLatinTableau : Prop :=
  ∀ (yd : YoungDiagram) (μ : Nat.Partition yd.card),
    HasLatinTableau yd μ → cdsDominates yd μ

def Claim.alpha_twoPart_eq : Prop :=
  ∀ (a b p q : ℕ) (hab : b ≤ a) (k : ℕ),
    alpha (twoPartDiagram a b p q hab) k = alphaTwoPartFormula a b p q k

def Claim.twoPartConditions_iff_cdsDominates : Prop :=
  ∀ (a b p q : ℕ) (hab : b ≤ a) (μ : Nat.Partition (twoPartDiagram a b p q hab).card),
    TwoPartConditions a b p q μ ↔ cdsDominates (twoPartDiagram a b p q hab) μ

end TruthMines.Results.LatinTableauConjecture
