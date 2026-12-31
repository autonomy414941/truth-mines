module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Change of local coordinates for divisor multiplicities

The local order is a length, not a discrete-valuation assumption. Transport it
through an isomorphism of local rings and the compatible map of fraction fields;
this is what is needed to restrict principal cycles to an open subscheme.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u v w w'

section Rings

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- An isomorphism of rings preserves the length of a principal quotient. -/
theorem order_ringEquiv (e : R ≃+* S) (x : R) : Ring.ord S (e x) = Ring.ord R x := by
  unfold Ring.ord
  rw [Module.length_quotient, Module.length_quotient]
  simpa [Ideal.map_span] using
    Order.coheight_orderIso e.idealComapOrderIso.symm (Ideal.span {x})

end Rings

section FractionFields

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  [IsDomain R] [IsDomain S] [IsNoetherianRing R] [IsNoetherianRing S]
  [Ring.KrullDimLE 1 R] [Ring.KrullDimLE 1 S]
  {K : Type w} {E : Type w'} [Field K] [Field E]
  [Algebra R K] [IsFractionRing R K] [Algebra S E] [IsFractionRing S E]

/-- Compatibility of the intrinsic length-valued orders on fractions. -/
theorem order_fraction_map (e : R ≃+* S) (φ : K →+* E)
    (hφ : ∀ x, φ (algebraMap R K x) = algebraMap S E (e x)) (z : K) :
    Ring.ordFrac S (φ z) = Ring.ordFrac R z := by
  have hbase (a : R) : Ring.ordFrac S (φ (algebraMap R K a)) =
      Ring.ordFrac R (algebraMap R K a) := by
    by_cases ha : a = 0
    · simp [ha]
    have he : e a ≠ 0 := by simpa using ha
    rw [hφ, Ring.ordFrac_eq_ord S he, Ring.ordFrac_eq_ord R ha,
      Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_iff_ne_zero.mpr he),
      Ring.ordMonoidWithZeroHom_eq_ord (mem_nonZeroDivisors_iff_ne_zero.mpr ha),
      order_ringEquiv]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R z
  rw [map_div₀, map_div₀, map_div₀, hbase, hbase]

end FractionFields

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
