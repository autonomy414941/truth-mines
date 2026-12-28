module

public import TruthMines.Results.FanSubfieldObstruction.GlynnMonomialActions

/-!
# Transport between reduced lines in the quotient height chart

An orbit edge is witnessed over the base field by a monomial symmetry, an
invertible two-by-two row operation and two coordinate functions. The
associated fractional linear substitution preserves nonrational parameters
in every extension.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix

/-- A change of basis between two height lines modulo the five coordinate
functions after applying a symmetry to the source. -/
structure GlynnLineTransport (source target : GlynnChartLine) where
  symmetry : GlynnMonomial
  a : F9
  b : F9
  c : F9
  d : F9
  nonsingular : a*d-b*c ≠ 0
  originShift : Fin 5 → F9
  directionShift : Fin 5 → F9
  origin_eq : ∀ i, target.origin i =
    a * symmetry.act (.id F9) source.origin i + b * symmetry.act (.id F9) source.direction i +
      ∑ j, originShift j * glynn10 i j
  direction_eq : ∀ i, target.direction i =
    c * symmetry.act (.id F9) source.origin i + d * symmetry.act (.id F9) source.direction i +
      ∑ j, directionShift j * glynn10 i j

variable {K : Type*} [Field K] (φ : F9 →+* K)

private theorem independent_parameter (t : K) (ht : ∀ s, t ≠ φ s) {x y : F9}
    (he : φ x + t * φ y = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · exact ⟨φ.injective (by simpa [hy] using he : φ x = φ 0), hy⟩
  · exfalso
    apply ht (-x/y)
    rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr hy)]
    linear_combination he

/-- Deficiency at any nonrational parameter of the target transports back
to deficiency at an explicit nonrational parameter of the source. -/
theorem GlynnLineTransport.pullback {source target : GlynnChartLine}
    (e : GlynnLineTransport source target) (t : K) (ht : ∀ s, t ≠ φ s)
    (hd : DeficientGlynnHeight φ (target.eval φ t)) :
    ∃ u : K, (∀ s, u ≠ φ s) ∧ DeficientGlynnHeight φ (source.eval φ u) := by
  let A := φ e.a + t * φ e.c
  let B := φ e.b + t * φ e.d
  have hA : A ≠ 0 := by
    intro he
    obtain ⟨ha,hc⟩ := independent_parameter φ t ht he
    exact e.nonsingular (by simp [ha,hc])
  let u := B/A
  have hmul : A * u = B := by dsimp [u]; field_simp
  have hu (s : F9) (hs : u = φ s) : False := by
    rw [hs] at hmul
    have he : φ (e.b - e.a*s) + t * φ (e.d - e.c*s) = 0 := by
      simp only [map_sub, map_mul]
      dsimp [A,B] at hmul
      linear_combination -hmul
    obtain ⟨hb,hd'⟩ := independent_parameter φ t ht he
    apply e.nonsingular
    rw [sub_eq_zero.mp hb, sub_eq_zero.mp hd']
    ring
  let l (j : Fin 5) := φ (e.originShift j) + t * φ (e.directionShift j)
  have height : target.eval φ t = fun i =>
      A * e.symmetry.act φ (source.eval φ u) i + ∑ j, l j * φ (glynn10 i j) := by
    funext i
    simp only [GlynnChartLine.eval, e.origin_eq, e.direction_eq, GlynnMonomial.act,
      RingHom.id_apply, map_add, map_mul, map_sum]
    simp only [l, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    dsimp [A,B] at hmul
    dsimp [A]
    linear_combination -(φ (e.symmetry.scale i) * φ (source.direction (e.symmetry.perm i))) * hmul
  rw [height] at hd
  exact ⟨u,hu,(e.symmetry.deficient_iff φ _).mp
    ((deficientGlynnHeight_normalize φ _ A hA l).mp hd)⟩

end TruthMines.FanSubfieldObstruction
