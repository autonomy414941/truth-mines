module

public import TruthMines.Core.NumberTheory.PadicHodge.RationalTateRepresentation
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The integral lattice in the rational Tate space

In a continuous integral coordinate the tensor inclusion is the usual
embedding of the adic integers as the closed unit ball. Compact subsets
of the rational Tate space therefore admit a uniform denominator
which is a power of the prime. These statements apply in every
continuous integral coordinate.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic TensorProduct nonZeroDivisors
open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "T" => integralTateAdicRep K L ℓ
local notation "V" => rationalTateSpace K L ℓ
local notation "j" => rationalTateInclusion K L ℓ

variable (e : (integralTateAdicRep K L ℓ : Type) ≃L[ℤ_[ℓ]] ℤ_[ℓ])

include e

/-- The actual tensor map is a topological embedding of the integral
Tate module. -/
theorem rationalTateInclusion_isEmbedding : Topology.IsEmbedding j := by
  let c := rationalTateCoordinate K L ℓ e.toLinearEquiv
  have hcomp : c ∘ j = (fun a : ℤ_[ℓ] => (a : ℚ_[ℓ])) ∘ e :=
    funext (rationalTateCoordinate_inclusion K L ℓ e.toLinearEquiv)
  have h : Topology.IsEmbedding (c ∘ j) := by
    rw [hcomp]
    exact Topology.IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding
  exact ⟨(c.toHomeomorph.isInducing.of_comp_iff).1 h.isInducing,
    fun x y hxy => h.injective (congrArg c hxy)⟩

/-- The image of the integral lattice is exactly the unit ball in any
continuous integral coordinate. -/
theorem mem_rationalTateInclusion_range_iff (v : V) :
    v ∈ Set.range j ↔ ‖rationalTateCoordinate K L ℓ e.toLinearEquiv v‖ ≤ 1 := by
  let c := rationalTateCoordinate K L ℓ e.toLinearEquiv
  change v ∈ Set.range j ↔ ‖c v‖ ≤ 1
  constructor
  · rintro ⟨x,rfl⟩
    change ‖rationalTateCoordinate K L ℓ e.toLinearEquiv (j x)‖ ≤ 1
    rw [rationalTateCoordinate_inclusion]
    exact (e x).prop
  · intro hv
    let a : ℤ_[ℓ] := ⟨c v,hv⟩
    refine ⟨e.symm a, c.injective ?_⟩
    change rationalTateCoordinate K L ℓ e.toLinearEquiv (j (e.symm a)) = c v
    rw [rationalTateCoordinate_inclusion]
    change ((e (e.symm a) : ℤ_[ℓ]) : ℚ_[ℓ]) = c v
    rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Uniform denominators on the image of a continuous map from a
compact space into the genuine rational Tate space. -/
theorem rationalTate_uniform_denominator {D : Type} [TopologicalSpace D] [CompactSpace D]
    (f : D → V) (hf : Continuous f) :
    ∃ s : (ℤ_[ℓ])⁰, ∀ g, ∃ x : T, j x = (algebraMap ℤ_[ℓ] ℚ_[ℓ] (s : ℤ_[ℓ])) • f g := by
  let c := rationalTateCoordinate K L ℓ e.toLinearEquiv
  have hc : Continuous (fun g => c (f g)) := c.continuous.comp hf
  obtain ⟨C,hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  let B := max C 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hB)
    (Padic.norm_p_lt_one (p := ℓ))
  have hne : ((ℓ : ℤ_[ℓ])^n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  let s : (ℤ_[ℓ])⁰ := ⟨(ℓ : ℤ_[ℓ])^n, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩
  refine ⟨s,fun g => ?_⟩
  apply (mem_rationalTateInclusion_range_iff K L ℓ e _).2
  rw [map_smul, norm_smul]
  change ‖algebraMap ℤ_[ℓ] ℚ_[ℓ] ((ℓ : ℤ_[ℓ])^n)‖ * ‖c (f g)‖ ≤ 1
  rw [map_pow, map_natCast, norm_pow]
  have hbound : ‖c (f g)‖ ≤ B := (hC _ ⟨g,rfl⟩).trans (le_max_left _ _)
  calc
    ‖(ℓ : ℚ_[ℓ])‖^n * ‖c (f g)‖ ≤ ‖(ℓ : ℚ_[ℓ])‖^n * B :=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg (norm_nonneg _) _)
    _ ≤ 1 := (lt_div_iff₀ hB).1 hn |>.le

/-- Every individual rational coefficient vector has an integral
multiple by a nonzero scalar. -/
theorem rationalTate_point_denominator (v : V) :
    ∃ s : (ℤ_[ℓ])⁰, ∃ x : T, j x = (algebraMap ℤ_[ℓ] ℚ_[ℓ] (s : ℤ_[ℓ])) • v := by
  obtain ⟨s,hs⟩ := rationalTate_uniform_denominator K L ℓ e (fun _ : Unit => v) continuous_const
  exact ⟨s,hs ()⟩

end TruthMines.Core.NumberTheory.PadicHodge
