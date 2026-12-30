module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Intrinsic blocks of weighted coefficient spaces

The coefficient calculation for partial Kuga–Satake correspondences involves
a space L of tuples and weights c. The Gram products cᵢ star(xᵢ) yᵢ lie in an
algebra of multipliers of L. Here the resulting triple closure alone recovers
the partition, without a given subalgebra, an order or a positivity axiom.

For a prescribed partition, constant Gram products and stability give one
dimension per active block. Transitivity on nonzero support and equal fiber
sizes give the zero-or-reciprocal-index formula. The geometric identification
of these spaces and the trace pairing is separate.
-/

@[expose] public section

namespace TruthMines.Results.WeightedBlockRigidity

variable {K ι β : Type*} [Field K] [StarRing K]

/-- The diagonal coefficients of the weighted sesquilinear pairing. -/
def gram (c x y : ι → K) : ι → K := fun i => c i * star (x i) * y i

/-- Coordinates are identified when they agree on every Gram product. -/
def row (c : ι → K) (L : Submodule K (ι → K)) (i : ι) : L → L → K :=
  fun x y => gram c x.val y.val i

/-- Constant on the fibers of a labeling. -/
def Blockwise (p : ι → β) (u : ι → K) : Prop :=
  ∀ i j, p i = p j → u i = u j

/-- No identically zero coordinate. -/
def Active (L : Submodule K (ι → K)) : Prop :=
  ∀ i, ∃ x : L, x.val i ≠ 0

/-- Coordinate multiplication by a given tuple preserves the subspace. -/
def Preserves (L : Submodule K (ι → K)) (u : ι → K) : Prop :=
  ∀ x : L, (fun i => u i * x.val i) ∈ L

/-- The given label classes cannot be separated by Gram products. -/
def Compatible (c : ι → K) (L : Submodule K (ι → K)) (p : ι → β) : Prop :=
  ∀ i j, p i = p j → row c L i = row c L j

/-- Every function of the labels acts on the space. -/
def Stable (L : Submodule K (ι → K)) (p : ι → β) : Prop :=
  ∀ u : ι → K, Blockwise p u → Preserves L u

/-- Some diagonal actions on L distinguish all pairs of different labels. -/
def Separates (L : Submodule K (ι → K)) (p : ι → β) : Prop :=
  ∀ i j, p i ≠ p j →
    ∃ f : ι → K, Blockwise p f ∧ Preserves L f ∧ f i ≠ f j

/-- Intrinsic closure under weighted triple products. -/
def Triple (c : ι → K) (L : Submodule K (ι → K)) : Prop :=
  ∀ x y : L, Preserves L (gram c x.val y.val)

/-- One vector with independent scalar coefficients on the blocks. -/
def GeneratedBy (L : Submodule K (ι → K)) (p : ι → β) (w : ι → K) : Prop :=
  ∀ x : ι → K, x ∈ L ↔ ∃ u : ι → K, Blockwise p u ∧ ∀ i, x i = u i * w i

/-- Classification by Gram rows, including the converse. -/
def Claim.classification : Prop :=
  ∀ {K ι : Type*} [Field K] [StarRing K] [Fintype ι]
    (c : ι → K) (L : Submodule K (ι → K)), (∀ i, c i ≠ 0) → Active L →
    (Triple c L ↔ ∃ w : L, (∀ i, w.val i ≠ 0) ∧ GeneratedBy L (row c L) w.val)

/-- Triple closure recovers the *entire* algebra of diagonal multipliers. -/
def Claim.multipliers : Prop :=
  ∀ {K ι : Type*} [Field K] [StarRing K] [Fintype ι]
    (c : ι → K) (L : Submodule K (ι → K)), (∀ i, c i ≠ 0) → Active L →
    Triple c L → ∀ u, Preserves L u ↔ Blockwise (row c L) u

/-- For an a priori labeling every section gives coordinates on L. -/
def Claim.coordinates : Prop :=
  ∀ {K ι β : Type*} [Field K] [StarRing K] [Fintype β]
    (c : ι → K) (L : Submodule K (ι → K)) (p : ι → β) (r : β → ι),
    (∀ i, c i ≠ 0) → Active L → Compatible c L p → Stable L p →
    Function.RightInverse r p → Function.Bijective (fun (x : L) b => x.val (r b))

/-- If every nonzero coordinate propagates to all coordinates, uniform block
sizes give the zero-or-reciprocal-index alternative. -/
def Claim.index : Prop :=
  ∀ {K ι β : Type*} [Field K] [StarRing K] [Fintype ι] [Fintype β] [DecidableEq β]
    (c : ι → K) (L : Submodule K (ι → K)) (p : ι → β) (k : ℕ),
    (∀ i, c i ≠ 0) → Function.Surjective p →
    (∀ b, Fintype.card {i // p i = b} = k) →
    (∀ i j, (∃ x : L, x.val i ≠ 0) → ∃ y : L, y.val j ≠ 0) →
    Compatible c L p → Stable L p →
    L = ⊥ ∨ (Module.finrank K L = Fintype.card β ∧
      Module.finrank K L * k = Fintype.card ι ∧ (L = ⊤ ↔ k = 1))

/-- Index algebraic embeddings before mapping the chosen closure to the complex numbers. -/
abbrev Emb (E : Type*) [Field E] := E →+* AlgebraicClosure ℚ

/-- Restriction from E to F. -/
noncomputable def restrictEmb (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (i : Emb E) : Emb F :=
  i.comp (algebraMap F E)

/-- The dimension calculation over actual number fields. Stability is assumed
only for the subfield elements. Only coordinate support has to descend. -/
def Claim.numberField : Prop :=
  ∀ {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F] [Algebra F E]
    (η : AlgebraicClosure ℚ →+* ℂ) (c : Emb E → ℂ)
    (L : Submodule ℂ (Emb E → ℂ)), (∀ i, c i ≠ 0) →
    (∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (i : Emb E),
      (∃ x : L, x.val i ≠ 0) → ∃ y : L, y.val (g.toRingEquiv.toRingHom.comp i) ≠ 0) →
    (∀ a : F, Preserves L (fun i => η (i (algebraMap F E a)))) →
    Compatible c L (restrictEmb F) →
    L = ⊥ ∨ (Module.finrank ℂ L = Module.finrank ℚ F ∧
      Module.finrank ℂ L * Module.finrank F E = Module.finrank ℚ E ∧
      (L = ⊤ ↔ Module.finrank F E = 1))

end TruthMines.Results.WeightedBlockRigidity
