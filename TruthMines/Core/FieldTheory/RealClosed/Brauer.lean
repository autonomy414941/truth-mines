/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RealClosed.FiniteAlgebraicClosure
public import TruthMines.Core.Algebra.BrauerGroup.CyclicNorm
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Brauer groups of real closed fields

The quadratic algebraic closure has every element a square, and
the norm of a unit from the closure is a square in the base. The
norm of a base-field unit is its square, so the cyclic norm quotient
has the two classes represented by 1 and -1. The relative Brauer
group is the full Brauer group because the closure is algebraically
closed. The nonsplit class is the cyclic algebra with parameter -1.
-/

@[expose] public noncomputable section

open TruthMines.Core.Algebra.BrauerGroup
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.FieldTheory.RealClosed

set_option backward.isDefEq.respectTransparency false

universe u
variable (K L : Type u) [Field K] [IsRealClosed K] [Field L] [Algebra K L]
    [FiniteDimensional K L]

/-- The actual unit norm from a quadratic extension of a real closed
field has as its image exactly the squares of base-field units. -/
theorem mem_normUnit_range_iff_isSquare (hdeg : Module.finrank K L = 2) (a : Kˣ) :
    a ∈ (normUnitHom K L).range ↔ IsSquare a := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := isSquare_of_quadraticExtension K L hdeg (x : L)
    have hy0 : y ≠ 0 := by intro h; simp [h] at hy
    let z := Units.mk0 y hy0
    have hz : x = z*z := Units.ext hy
    exact ⟨normUnitHom K L z,by rw [hz,map_mul]⟩
  · rintro ⟨u,rfl⟩
    refine ⟨Units.map (algebraMap K L : K →* L) u,Units.ext ?_⟩
    change Algebra.norm K (algebraMap K L (u : K)) = (u : K)*(u : K)
    rw [Algebra.norm_algebraMap,hdeg,pow_two]

/-- The real closed square dichotomy on the actual group of units. -/
theorem unit_isSquare_or_neg (a : Kˣ) : IsSquare a ∨ IsSquare (-a) := by
  rcases IsRealClosed.isSquare_or_isSquare_neg (a : K) with ⟨u,hu⟩ | ⟨u,hu⟩
  · have h : u ≠ 0 := by intro h; simp [h] at hu
    exact .inl ⟨Units.mk0 u h,Units.ext hu⟩
  · have h : u ≠ 0 := by
      intro h
      simp [h] at hu
    exact .inr ⟨Units.mk0 u h,Units.ext hu⟩

variable [IsSepClosure K L]

/-- For the quadratic algebraic closure, the native relative Brauer
group is the full native Brauer group. -/
def realClosedRelativeBrauerEquiv :
    relativeBrauerGroup K L ≃* _root_.BrauerGroup.{u,u} K := by
  letI : IsAlgClosed L := (inferInstance : IsAlgClosure K L).isAlgClosed
  let hs : Subsingleton (_root_.BrauerGroup.{u,u} L) := brauerGroup_subsingleton_of_isAlgClosed
  apply MulEquiv.ofBijective (relativeBrauerGroup K L).subtype
  refine ⟨Subtype.val_injective,fun x => ?_⟩
  exact ⟨⟨x,hs.elim _ _⟩,rfl⟩

/-- There are exactly two Brauer classes over a real closed field;
the norm quotient's nontrivial element is the cyclic class of -1. -/
theorem relativeBrauer_two_classes (hdeg : Module.finrank K L = 2)
    (σ : L ≃ₐ[K] L) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    cyclicRelativeClass σ hσ (-1 : Kˣ) ≠ 1 ∧
      ∀ x : relativeBrauerGroup K L, x = 1 ∨ x = cyclicRelativeClass σ hσ (-1 : Kˣ) := by
  let f := cyclicClassHom σ hσ
  have hker := cyclicClassHom_ker σ hσ
  have hnorm (u : Kˣ) : IsSquare u → f u = 1 := by
    intro hu
    have h := (mem_normUnit_range_iff_isSquare K L hdeg u).2 hu
    rw [← hker] at h
    exact h
  have hne : f (-1) ≠ 1 := by
    intro hh
    have h : (-1 : Kˣ) ∈ f.ker := hh
    rw [hker] at h
    obtain ⟨a,ha⟩ := (mem_normUnit_range_iff_isSquare K L hdeg _).1 h
    exact IsSemireal.not_isSumSq_neg_one K
      (IsSquare.isSumSq ⟨a.val,congrArg Units.val ha⟩)
  refine ⟨hne,fun x => ?_⟩
  obtain ⟨a,rfl⟩ := cyclicClassHom_surjective σ hσ x
  rcases unit_isSquare_or_neg K a with ha | ha
  · exact .inl (hnorm a ha)
  · right
    have hh := hnorm (-a) ha
    calc
      f a = f ((-1)*(-a)) := by simp
      _ = f (-1)*f (-a) := map_mul _ _ _
      _ = f (-1) := by rw [hh,mul_one]

omit [FiniteDimensional K L] [Algebra K L] [IsSepClosure K L] in
/-- The Brauer group of any real closed field has cardinality two. -/
theorem brauerGroup_realClosed_card : Nat.card (_root_.BrauerGroup.{u,u} K) = 2 := by
  let L := SeparableClosure K
  have hdeg := sepClosure_finrank_eq_two K L
  letI : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [hdeg]; decide)
  have hcard := (IsGalois.card_aut_eq_finrank K L).trans hdeg
  letI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
  obtain ⟨σ,hσ⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (L ≃ₐ[K] L))
  have hgen (g : L ≃ₐ[K] L) : g ∈ Subgroup.zpowers σ := hσ.symm ▸ Subgroup.mem_top g
  obtain ⟨hne,hall⟩ := relativeBrauer_two_classes K L hdeg σ hgen
  have hrel : Nat.card (relativeBrauerGroup K L) = 2 := by
    apply Nat.card_eq_two_iff.2
    refine ⟨1,cyclicRelativeClass σ hgen (-1),hne.symm,?_⟩
    ext x
    simpa using hall x
  exact (Nat.card_congr (realClosedRelativeBrauerEquiv K L).symm.toEquiv).trans hrel

omit [FiniteDimensional K L] [Algebra K L] [IsSepClosure K L] in
/-- The native Brauer group of a real closed field is cyclic of order two. -/
def realClosedBrauerEquivTwo : _root_.BrauerGroup.{u,u} K ≃* Multiplicative (ZMod 2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact mulEquivOfPrimeCardEq (brauerGroup_realClosed_card K) (by simp [Nat.card_eq_fintype_card])

/-- The actual real numbers satisfy the Mathlib real closed predicate,
by the quadratic algebraic closure of complex numbers. -/
theorem real_isRealClosed : IsRealClosed ℝ := by
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
  letI : IsSepClosure ℝ ℂ := inferInstance
  exact (isRealClosed_iff_sepClosure_finrank_eq_two ℝ ℂ).2 Complex.finrank_real_complex

/-- Frobenius' Brauer group computation for the actual real numbers. -/
def realBrauerEquivTwo : _root_.BrauerGroup.{0,0} ℝ ≃* Multiplicative (ZMod 2) := by
  letI : IsRealClosed ℝ := real_isRealClosed
  exact realClosedBrauerEquivTwo ℝ

end TruthMines.Core.FieldTheory.RealClosed
