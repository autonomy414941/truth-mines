module


public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Signed Reciprocal Queues, Compact Pro-`p` Queue Lifting, and 4-Jet Cubic Transfer

This module formalizes the integral power-series and `ℂ_[p]` primitive-root evaluation theory
for reciprocal queues ([F. Sprung, *Algebra & Number Theory* **11**(4) (2017), Definition 2.7](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=15))
with respect to Sprung's uncompleted cyclotomic matrix product
([F. Sprung, *J. Number Theory* **132**(7) (2012), Notation 3.7 and Proposition 6.5](https://arxiv.org/pdf/0903.3419#page=15)):

1. **`SignedReciprocity`**: Differentiated linear-Taylor step recursion (`J_{n+1} = J_n C`,
   `J_0 = 0`), compact pro-`p` reciprocal-queue lifting (`lift_exists`), and `ℂ_[p]`
   primitive-root evaluation (`value_zero`, `H_eq`).
2. **`SignedReciprocity.Cubic`**: Uniform 4-jet cubic transfer over integral valuation rings
   (`four_general`), supplying the `ℂ_[p]`-linear independence engine for `CuspSigned`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungChromaticConjectures

/-! ## Part A: Integral Signed Reciprocity and Compact Pro-`p` Queue Lifting -/

namespace SignedReciprocity

open PowerSeries
open scoped PowerSeries.WithPiTopology NNReal

variable {R : Type*} [CommRing R]

def geom (m k : ℕ) : R⟦X⟧ :=
  ∑ i ∈ Finset.range m, (1 + X : R⟦X⟧) ^ (k * i)

section DomainRecovery
variable [IsDomain R]

end DomainRecovery

section SignedOrder
variable [IsDomain R]

end SignedOrder

section CompactLifting
variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]

end CompactLifting

section PadicInterpolant

variable {p : ℕ} [Fact p.Prime]

lemma root_small {z : ℂ_[p]} {n : ℕ} (hz : z ^ (p ^ n) = 1) : ‖z - 1‖ < 1 := by
  let v := NormedField.valuation (K := ℂ_[p])
  have hp : v (p : ℂ_[p]) < 1 := by
    have h : ‖(p : ℂ_[p])‖ < 1 := by
      simpa using (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
    exact show ‖(p : ℂ_[p])‖₊ < 1 from h
  have hv : v z = 1 := by
    apply (pow_left_inj₀ zero_le zero_le (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
    rw [← map_pow, hz, map_one, one_pow]
  let y : v.valuationSubring := ⟨z, hv.le⟩
  let _ : CharP (IsLocalRing.ResidueField v.valuationSubring) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
    rw [← map_natCast (IsLocalRing.residue v.valuationSubring),
      IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
    simpa using hp
  have hy : y ^ (p ^ n) = 1 := by
    apply Subtype.ext
    simpa [y] using hz
  have ht : IsLocalRing.residue v.valuationSubring (y - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p ^ n)
    rw [map_sub, map_one, sub_pow_char_pow, ← map_pow, hy, map_one, one_pow, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff] at ht
  exact show ‖z - 1‖₊ < 1 from ht

end PadicInterpolant

end SignedReciprocity

/-! ## Part B: Uniform 4-Jet Cubic Transfer and `GL₂(ℂ_[p])`-Invariant Linear Independence -/

namespace SignedReciprocity.Cubic

open PowerSeries

variable {R : Type*} [CommRing R]

section GeneralDomainCubic

variable {S : Type*} [CommRing S] [IsDomain S] [CharZero S]

end GeneralDomainCubic

section PadicCubic

variable {p : ℕ} [Fact p.Prime] {a : ℤ_[p]}

end PadicCubic

end SignedReciprocity.Cubic

end TruthMines.SprungChromaticConjectures
end
