module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.Cover

/-!
# Dimension functions for algebraic cycles

This is the usual dimension-function convention (Stacks, Tag 02I8):
strict specializations decrease dimension, and immediate specializations
decrease it by one. The underlying order is the existing specialization order
of the scheme, not a separate poset of labels.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Set

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

/-- A dimension function on the underlying scheme. No catenarity or
equidimensionality of a scheme is inferred from its Noetherian property. -/
structure CycleDimensionFunction (X : Scheme.{u}) where
  dim : X → ℤ
  strictMono : StrictMono dim
  step {x y : X} : x ⋖ y → dim y = dim x + 1

variable {X Y : Scheme.{u}}

@[ext] theorem CycleDimensionFunction.ext {a b : CycleDimensionFunction X}
    (h : ∀ x, a.dim x = b.dim x) : a = b := by
  cases a
  cases b
  congr
  exact funext h


/-- The embedding of specialization orders underlying a preimmersion. -/
def specializationEmbedding (f : X ⟶ Y) [IsPreimmersion f] : X ↪o Y where
  toFun := f
  inj' := f.isEmbedding.injective
  map_rel_iff' := f.isEmbedding.isInducing.specializes_iff

/-- Restriction of a dimension function along an order-convex immersion. -/
def CycleDimensionFunction.pull (δ : CycleDimensionFunction Y)
    (f : X ⟶ Y) [IsPreimmersion f] (hc : (Set.range (specializationEmbedding f)).OrdConnected) :
    CycleDimensionFunction X where
  dim x := δ.dim (f x)
  strictMono := δ.strictMono.comp (specializationEmbedding f).strictMono
  step h := δ.step (h.image (specializationEmbedding f) hc)

/-- The induced dimension function on an open. -/
def CycleDimensionFunction.onOpen (δ : CycleDimensionFunction Y)
    (j : X ⟶ Y) [IsOpenImmersion j] : CycleDimensionFunction X :=
  δ.pull j (IsUpperSet.ordConnected (s := Set.range (specializationEmbedding j))
    (fun _ _ h hx => (Scheme.le_iff_specializes.1 h).mem_open j.isOpenEmbedding.isOpen_range hx))

/-- The induced dimension function on a closed subscheme. -/
def CycleDimensionFunction.onClosed (δ : CycleDimensionFunction Y)
    (i : X ⟶ Y) [IsClosedImmersion i] : CycleDimensionFunction X :=
  δ.pull i (IsLowerSet.ordConnected (s := Set.range (specializationEmbedding i))
    (fun _ _ h hx => (Scheme.le_iff_specializes.1 h).mem_closed i.isClosedEmbedding.isClosed_range hx))

/-- A point of codimension one is an immediate specialization of the
generic point of its integral scheme. -/
theorem codimensionOne_covBy_generic [IsIntegral X] {x : X} (hx : Order.coheight x = 1) :
    x ⋖ genericPoint X := by
  have ht (y : X) : y ≤ genericPoint X := (genericPoint_spec X).specializes (Set.mem_univ y)
  have hm : ¬ IsMax x := fun h => by simp [h.coheight_eq_zero] at hx
  refine ⟨lt_of_le_not_ge (ht x) (fun h => hm (fun z _ => (ht z).trans h)), ?_⟩
  intro z hz hz'
  have h0 : Order.coheight z = 0 := by
    have hh := (Order.coheight_eq_coe_add_one_iff (x := x) (n := 0)).mp
      (by simpa only [Nat.cast_zero, zero_add] using hx)
    exact le_antisymm (hh.2.2 z hz) bot_le
  exact (Order.coheight_eq_zero.mp h0).not_lt hz'

/-- The actual nonzero coefficients of a principal cycle lie in degree one
less than its ambient integral subscheme. -/
theorem dimension_order_support [IsIntegral X] [IsLocallyNoetherian X]
    (δ : CycleDimensionFunction X) (f : X.functionField) {x : X} (hx : X.ord f x ≠ 0) :
    δ.dim (genericPoint X) = δ.dim x + 1 :=
  δ.step (codimensionOne_covBy_generic
    (by_contra fun h => hx (X.ord_eq_zero_of_coheight_neq_one h f)))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
