module

public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.OrderDual
public import Mathlib.Order.Sigma
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Scattered Linear Orders: Hausdorff's Structure and Condensation Theory

Transparent specification of scattered linear orders, the transfinite Hausdorff hierarchy and
ordinal Hausdorff rank, transfinite iterated finite condensation, and Hausdorff's canonical
scattered condensation decomposition.

## Mathlib Comparison

This package reuses Mathlib's `LinearOrder`, `OrderEmbedding`, `OrderIso`, `OrderHom`, `OrderDual`,
`WellFoundedLT`, `WellFoundedGT`, `DenselyOrdered`, `Set.Icc`, `Set.OrdConnected`, `Set.Finite`,
`Ordinal`, `Ordinal.limitRecOn`, lexicographic sigma orders `Σₗ` (`Mathlib.Order.Sigma`), and
`Order.embedding_from_countable_to_dense` (`Mathlib.Order.CountableDenseLinearOrder`).
Mathlib v4.35.0 does not define scattered linear orders, the Hausdorff hierarchy/rank, finite
condensation, or scattered condensation, so `IsScattered`, `IsHausdorffClosed`,
`InHausdorffHierarchy`, `HasHausdorffRank`, `FiniteCondStep`, `FiniteCondRel`, and
`ScatteredEquiv` are defined locally and transparently here.

## Edge-Case Conventions

* **Empty and singleton linear orders (`Subsingleton L`):** Empty linear orders are vacuously
  `Subsingleton`, hence satisfy `IsScattered L`, `InHausdorffHierarchy L`, `HasHausdorffRank 0 L`,
  and `Subsingleton (Quot (FiniteCondRel 0))`.
* **Dense quotient convention:** Following Mathlib's `DenselyOrdered`
  (`∀ a b, a < b → ∃ c, a < c ∧ c < b`), empty and singleton linear orders are vacuously densely
  ordered. Thus the scattered condensation quotient `Q` is uniformly `DenselyOrdered`, and is
  nontrivial dense if and only if `¬ IsScattered L` (recorded by `Subsingleton Q ↔ IsScattered L`).

## Primary References

* Felix Hausdorff (1908), *Grundzüge einer Theorie der geordneten Mengen*,
  *Mathematische Annalen* 65 (4), 435–505 (`https://doi.org/10.1007/BF01451165`).
* Joseph G. Rosenstein (1982), *Linear Orderings*, Pure and Applied Mathematics Vol. 98,
  Academic Press, ISBN 978-0-12-597680-0: Proposition 2.17 (scattered sums), Theorem 4.9
  (scattered condensation decomposition), and Theorems 5.24 & 5.26 (Hausdorff's structure theorem
  and iterated finite condensation).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Order.ScatteredLinearOrders

/-- A linear order is *scattered* if it admits no order embedding from the rational numbers `ℚ`. -/
def IsScattered (α : Type*) [LinearOrder α] : Prop :=
  ¬ Nonempty (ℚ ↪o α)

/-- A class `P` of linear orders is *Hausdorff-closed* if it contains all subsingletons (empty and
singleton linear orders) and is closed under well-ordered (`WellFoundedLT`) and reverse
well-ordered (`WellFoundedGT`) lexicographic sums up to order isomorphism. -/
def IsHausdorffClosed.{u} (P : ∀ (α : Type u) [LinearOrder α], Prop) : Prop :=
  (∀ (α : Type u) [LinearOrder α] [Subsingleton α], P α) ∧
  (∀ (α : Type u) [LinearOrder α]
     (ι : Type u) [LinearOrder ι] [WellFoundedLT ι]
     (β : ι → Type u) [∀ i, LinearOrder (β i)],
     (∀ i, P (β i)) → Nonempty (α ≃o Σₗ i, β i) → P α) ∧
  (∀ (α : Type u) [LinearOrder α]
     (ι : Type u) [LinearOrder ι] [WellFoundedGT ι]
     (β : ι → Type u) [∀ i, LinearOrder (β i)],
     (∀ i, P (β i)) → Nonempty (α ≃o Σₗ i, β i) → P α)

/-- The transfinite Hausdorff hierarchy of linear orders (Hausdorff 1908; Rosenstein 1982,
Ch. 5): the smallest class of linear orders containing empty and singleton linear orders and closed
under well-ordered (`WellFoundedLT`) and reverse well-ordered (`WellFoundedGT`) lexicographic sums
up to order isomorphism. -/
def InHausdorffHierarchy.{u} (α : Type u) [LinearOrder α] : Prop :=
  ∀ P : ∀ (γ : Type u) [LinearOrder γ], Prop, IsHausdorffClosed P → P α

/-- The ordinal-ranked transfinite Hausdorff hierarchy: `HasHausdorffRank r α` holds when `α` is
either a subsingleton or order-isomorphic to a well-ordered or reverse well-ordered lexicographic
sum of linear orders each having strictly smaller Hausdorff rank `< r`. -/
noncomputable def HasHausdorffRank.{u} (r : Ordinal.{u}) :
    ∀ (α : Type u) [LinearOrder α], Prop :=
  WellFoundedLT.fix (motive := fun _ : Ordinal.{u} => ∀ (α : Type u) [LinearOrder α], Prop)
    (fun r ih α _inst =>
      Subsingleton α ∨
      (∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι)
         (β : ι → Type u) (_ : ∀ i, LinearOrder (β i)),
         (∀ i, ∃ r' : Ordinal.{u}, ∃ h : r' < r, ih r' h (β i)) ∧
         Nonempty (α ≃o Σₗ i, β i)) ∨
      (∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedGT ι)
         (β : ι → Type u) (_ : ∀ i, LinearOrder (β i)),
         (∀ i, ∃ r' : Ordinal.{u}, ∃ h : r' < r, ih r' h (β i)) ∧
         Nonempty (α ≃o Σₗ i, β i)))
    r

/-- One step of finite condensation applied to a binary relation `R` on a linear order `L`:
two elements `x, y : L` are related iff the closed interval `[min x y, max x y]` meets only
finitely many `Quot.mk R`-classes. -/
def FiniteCondStep {L : Type*} [LinearOrder L] (R : L → L → Prop) (x y : L) : Prop :=
  (Quot.mk R '' Set.Icc (min x y) (max x y)).Finite

/-- The `α`-th transfinite finite condensation relation on a linear order `L`:
stage `0` is equality, stage `α + 1` applies one step of finite condensation `FiniteCondStep`,
and limit stages take the union of all strictly earlier stages. -/
noncomputable def FiniteCondRel.{u} {L : Type u} [LinearOrder L] (α : Ordinal.{u}) :
    L → L → Prop :=
  Ordinal.limitRecOn α
    (fun x y => x = y)
    (fun _ R => FiniteCondStep R)
    (fun o _ ih x y => ∃ β, ∃ h : β < o, ih β h x y)

/-- The scattered condensation relation on a linear order `L`: `x` and `y` are equivalent iff
the closed interval `[min x y, max x y]` is scattered. -/
def ScatteredEquiv {L : Type*} [LinearOrder L] (x y : L) : Prop :=
  IsScattered (Set.Icc (min x y) (max x y))

/-- **Scattered Lexicographic Sum Theorem** (Hausdorff 1908; Rosenstein 1982,
Proposition 2.17): a lexicographic sum of scattered linear orders indexed by a scattered linear
order (in particular, any well-ordered or reverse well-ordered sum) is scattered. -/
def Claim.scattered_sigmaLex.{u, v} : Prop :=
  ∀ (ι : Type u) (α : ι → Type v) [LinearOrder ι] [∀ i, LinearOrder (α i)],
    IsScattered ι → (∀ i, IsScattered (α i)) → IsScattered (Σₗ i, α i)

/-- **Hausdorff's Structure and Rank Theorem** (Hausdorff 1908; Rosenstein 1982,
Theorem 5.26, generalizing the countable Theorem 5.24): a linear order is scattered if and only if
it belongs to the transfinite Hausdorff hierarchy generated from subsingletons under well-ordered
and reverse well-ordered lexicographic sums, and equivalently if and only if it possesses an
ordinal Hausdorff rank. -/
def Claim.hausdorff_structure_and_rank.{u} : Prop :=
  ∀ (L : Type u) [LinearOrder L],
    (IsScattered L ↔ InHausdorffHierarchy L) ∧
    (IsScattered L ↔ ∃ r : Ordinal.{u}, HasHausdorffRank r L)

/-- **Iterated Finite Condensation Characterization** (Hausdorff 1908; Rosenstein 1982,
Chapter 5, Theorem 5.26): a linear order is scattered if and only if some transfinite iterate of
finite condensation collapses it to a subsingleton (empty or singleton). -/
def Claim.scattered_iff_finite_condensation_collapses.{u} : Prop :=
  ∀ (L : Type u) [LinearOrder L],
    IsScattered L ↔ ∃ α : Ordinal.{u}, Subsingleton (Quot (FiniteCondRel (L := L) α))

/-- **Hausdorff's Condensation Decomposition Theorem** (Hausdorff 1908; Rosenstein 1982,
Theorem 4.9): every linear order `L` decomposes canonically via its scattered condensation into
maximal scattered convex intervals over a densely ordered quotient `Q` (which is a subsingleton
iff `L` is scattered), with `L` order-isomorphic to the lexicographic sum of those fibers over `Q`.
-/
def Claim.hausdorff_condensation_decomposition.{u} : Prop :=
  ∀ (L : Type u) [LinearOrder L],
    ∃ (Q : Type u) (_ : LinearOrder Q),
      DenselyOrdered Q ∧
      (Subsingleton Q ↔ IsScattered L) ∧
      ∃ π : L →o Q,
        Function.Surjective π ∧
        (∀ x y : L, π x = π y ↔ ScatteredEquiv x y) ∧
        (∀ q : Q,
          IsScattered {x : L // π x = q} ∧
          Set.OrdConnected {x : L | π x = q} ∧
          ∀ S : Set L, Set.OrdConnected S → IsScattered S →
            (∃ x ∈ S, π x = q) → S ⊆ {x : L | π x = q}) ∧
        Nonempty (L ≃o Σₗ q : Q, {x : L // π x = q})

/-- **Canonicity of Hausdorff's Scattered Condensation** (Hausdorff 1908; Rosenstein 1982,
Theorem 4.9): any two surjective order homomorphisms from a linear order `L` onto densely ordered
quotients with scattered fibers differ by a unique commuting order isomorphism. -/
def Claim.hausdorff_condensation_unique.{u, v, w} : Prop :=
  ∀ (L : Type u) (Q₁ : Type v) (Q₂ : Type w)
    [LinearOrder L] [LinearOrder Q₁] [LinearOrder Q₂]
    (π₁ : L →o Q₁) (π₂ : L →o Q₂),
    Function.Surjective π₁ → Function.Surjective π₂ →
    DenselyOrdered Q₁ → DenselyOrdered Q₂ →
    (∀ q : Q₁, IsScattered {x : L // π₁ x = q}) →
    (∀ q : Q₂, IsScattered {x : L // π₂ x = q}) →
    ∃! e : Q₁ ≃o Q₂, ∀ x : L, e (π₁ x) = π₂ x

end TruthMines.Order.ScatteredLinearOrders
