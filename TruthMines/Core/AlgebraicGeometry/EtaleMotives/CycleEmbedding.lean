module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.Data.Finsupp.Basic

/-!
# Cycles along embeddings

On a compact scheme a locally finite cycle has finite support. Restriction
and extension by zero along an injection can thus be calculated pointwise.
Extension by zero along an open is a section on cycles; it generally does not
descend as a section on Chow groups. Along a closed immersion the extension
is the usual cycle pushforward.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Set
open scoped Topology

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

/-- Finite formal sums and the existing cycle type agree on a compact scheme. -/
def cycleFiniteEquiv (X : Scheme.{u}) [CompactSpace X] : AlgebraicCycle X ℤ ≃+ (X →₀ ℤ) where
  toFun c := Finsupp.ofSupportFinite c c.finite_support
  invFun d := {
    toFun := d
    supportWithinDomain' := Set.subset_univ _
    supportLocallyFiniteWithinDomain' := fun _ _ =>
      ⟨Set.univ, Filter.univ_mem, by simp⟩ }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl

variable {X Y Z : Scheme.{u}} [CompactSpace X] [CompactSpace Y]

/-- Extension by zero of an integral cycle on the underlying set of an embedding. -/
def cycleExtend (e : X ↪ Y) : AlgebraicCycle X ℤ →+ AlgebraicCycle Y ℤ :=
  (cycleFiniteEquiv Y).symm.toAddMonoidHom.comp
    ((Finsupp.mapDomain.addMonoidHom (e : X → Y)).comp (cycleFiniteEquiv X).toAddMonoidHom)

/-- Restriction of cycle coefficients to the points of an embedding. -/
def cycleRestrict (e : X ↪ Y) : AlgebraicCycle Y ℤ →+ AlgebraicCycle X ℤ :=
  (cycleFiniteEquiv X).symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom e.injective).comp (cycleFiniteEquiv Y).toAddMonoidHom)

@[simp] theorem cycleRestrict_apply (e : X ↪ Y) (c : AlgebraicCycle Y ℤ) (x : X) :
    cycleRestrict e c x = c (e x) := rfl

@[simp] theorem cycleExtend_apply_image (e : X ↪ Y) (c : AlgebraicCycle X ℤ) (x : X) :
    cycleExtend e c (e x) = c x := by
  change Finsupp.mapDomain _ _ _ = _
  rw [← Finsupp.embDomain_eq_mapDomain e, Finsupp.embDomain_apply_self]
  rfl

theorem cycleExtend_apply_outside (e : X ↪ Y) (c : AlgebraicCycle X ℤ)
    {y : Y} (hy : y ∉ Set.range e) : cycleExtend e c y = 0 := by
  change Finsupp.mapDomain _ _ _ = _
  rw [← Finsupp.embDomain_eq_mapDomain e, Finsupp.embDomain_of_notMem_range e _ _ hy]

@[simp] theorem cycleRestrict_extend (e : X ↪ Y) (c : AlgebraicCycle X ℤ) :
    cycleRestrict e (cycleExtend e c) = c := by
  ext x
  exact cycleExtend_apply_image e c x

/-- A cycle supported on the image is the extension of its restriction. -/
theorem cycleExtend_restrict_of_support (e : X ↪ Y) (c : AlgebraicCycle Y ℤ)
    (h : c.support ⊆ Set.range e) : cycleExtend e (cycleRestrict e c) = c := by
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    simp
  · rw [cycleExtend_apply_outside _ _ hy]
    exact not_not.mp (fun hn => hy (h (show y ∈ c.support from fun hh => hn hh.symm)))

/-- Extension composed along a pair of embeddings. -/
theorem cycleExtend_comp [CompactSpace Z] (e : X ↪ Y) (g : Y ↪ Z) (c : AlgebraicCycle X ℤ) :
    cycleExtend g (cycleExtend e c) = cycleExtend (e.trans g) c := by
  ext z
  by_cases hz : z ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hz
    rw [cycleExtend_apply_image]
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hy
      exact (cycleExtend_apply_image e c x).trans (cycleExtend_apply_image (e.trans g) c x).symm
    · rw [cycleExtend_apply_outside _ _ hy, cycleExtend_apply_outside]
      rintro ⟨x, hx⟩
      exact hy ⟨x, g.injective hx⟩
  · rw [cycleExtend_apply_outside _ _ hz, cycleExtend_apply_outside]
    rintro ⟨x, rfl⟩
    exact hz ⟨e x, rfl⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
