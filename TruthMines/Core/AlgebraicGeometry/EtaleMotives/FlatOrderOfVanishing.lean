/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Local flat pullback of the order of a rational function -/

@[expose] public noncomputable section
open IsLocalRing Module

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]

/-- The multiplicity of a principal divisor under flat local base change,
with its actual closed fiber multiplicity. This formula works for singular
local rings and includes infinite lengths. -/
theorem ord_flat_algebraMap (s : A) :
    Ring.ord B (algebraMap A B s) = Ring.ord A s *
      length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
  rw [Ring.ord, Ring.ord, ← IsLocalRing.length_baseChange]
  let I := Ideal.span {s}
  have h : I.map (algebraMap A B) = Ideal.span {algebraMap A B s} := by simp [I,Ideal.map_span]
  rw [← h]
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv.length_eq


variable [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B]
variable [Ring.KrullDimLE 1 A] [Ring.KrullDimLE 1 B]

omit [IsNoetherianRing A] [IsDomain B] [Ring.KrullDimLE 1 A] [IsLocalRing B] [IsLocalHom (algebraMap A B)] in
/-- In a flat local map of integral local curves with nonfield source,
the scheme-theoretic closed fibre always has finite length. -/
theorem closedFiber_length_lt_top (hm : maximalIdeal A ≠ ⊥) :
    length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) < ⊤ := by
  obtain ⟨a,ha,hn⟩ := (maximalIdeal A).ne_bot_iff.mp hm
  have hreg : algebraMap A B a ∈ nonZeroDivisors B := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro b hb
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    simpa [Algebra.smul_def] using hb
  have hI : Ideal.span {algebraMap A B a} ≤ (maximalIdeal A).map (algebraMap A B) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ ha))
  exact (Module.length_le_of_surjective (Ideal.Quotient.factorₐ B hI).toLinearMap
    (Ideal.Quotient.factor_surjective hI)).trans_lt
      (Ring.ord_lt_top hreg)

private theorem ordMonoid_eq_exp {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (a : R) (ha : a ≠ 0)
    {n : ℕ} (hn : (n : ℕ∞) = Ring.ord R a) :
    Ring.ordMonoidWithZeroHom R a = WithZero.exp (n : ℤ) := by
  simp [Ring.ordMonoidWithZeroHom, mem_nonZeroDivisors_iff_ne_zero.mpr ha, ← hn, WithZero.exp_eq_coe_ofAdd]

theorem ordHom_flat_algebraMap (s : A) (hs : s ≠ 0) (e : ℕ)
    (he : (e : ℕ∞) = length B (B ⧸ (maximalIdeal A).map (algebraMap A B))) :
    Ring.ordMonoidWithZeroHom B (algebraMap A B s) = (Ring.ordMonoidWithZeroHom A s) ^ e := by
  have : FaithfullyFlat A B := FaithfullyFlat.of_flat_of_isLocalHom
  have hi : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr hs))
  have hn' : ((n * e : ℕ) : ℕ∞) = Ring.ord B (algebraMap A B s) := by
    rw [Nat.cast_mul, hn, he, ord_flat_algebraMap]
  rw [ordMonoid_eq_exp _ ((map_ne_zero_iff _ hi).mpr hs) hn',ordMonoid_eq_exp _ hs hn]
  rw [← WithZero.exp_nsmul]
  congr 1
  simp [mul_comm]

variable (L M : Type*) [Field L] [Field M] [Algebra A L] [Algebra B M]
variable [IsFractionRing A L] [IsFractionRing B M] [Algebra A M] [IsScalarTower A B M]
variable [Algebra L M] [IsScalarTower A L M]

/-- The order of a rational function under flat local pullback, at any
one-dimensional singular local domains, is multiplied by the scheme-theoretic
length of the closed fibre. -/
theorem ordFrac_flat (f : L) (hf : f ≠ 0) (e : ℕ)
    (he : (e : ℕ∞) = length B (B ⧸ (maximalIdeal A).map (algebraMap A B))) :
    Ring.ordFrac B (algebraMap L M f) = (Ring.ordFrac A f) ^ e := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := A) f
  have ha : a ≠ 0 := fun h => hf (by simp [h])
  have hbk : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have : FaithfullyFlat A B := FaithfullyFlat.of_flat_of_isLocalHom
  have hi : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  simp only [map_div₀,← IsScalarTower.algebraMap_apply A L M, IsScalarTower.algebraMap_apply A B M,
    Ring.ordFrac_eq_ord A ha,Ring.ordFrac_eq_ord A hbk,
    Ring.ordFrac_eq_ord B ((map_ne_zero_iff _ hi).mpr ha),
    Ring.ordFrac_eq_ord B ((map_ne_zero_iff _ hi).mpr hbk),
    ordHom_flat_algebraMap A B a ha e he,ordHom_flat_algebraMap A B b hbk e he,div_pow]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
