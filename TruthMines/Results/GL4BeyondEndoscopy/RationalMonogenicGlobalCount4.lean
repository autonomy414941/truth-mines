-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CompletedMonogenicCount4
public import TruthMines.Results.GL4BeyondEndoscopy.Statement
public import TruthMines.Results.HigherRankBeyondEndoscopy.GlobalDecomposition
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Identification of rational global ideal counts

The frozen integer monogenic-order count is identified with the actual
number-ring index-ideal count using the canonical equivalence of the
ring of integers of the rationals with the integers. -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Results.HigherRankBeyondEndoscopy
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "A" => 𝓞 ℚ

/-- The canonical rational index ideal with the prescribed integer
norm, including the zero ideal at index zero. -/
def rationalIndexIdeal4 (m : ℕ) : Ideal A := Ideal.span {(m : A)}

theorem rationalIndexIdeal4_absNorm (m : ℕ) :
    (rationalIndexIdeal4 m).absNorm = m := by
  rw [rationalIndexIdeal4,Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  simp

theorem rationalIndexIdeal4_ne_bot {m : ℕ} (hm : 0 < m) :
    rationalIndexIdeal4 m ≠ ⊥ := by
  intro h
  have he := rationalIndexIdeal4_absNorm m
  rw [h,Ideal.absNorm_bot] at he
  exact hm.ne' he.symm

/-- Absolute norm determines an ideal of the rational number ring. -/
theorem rationalIdeal4_eq_span_absNorm (I : Ideal A) :
    rationalIndexIdeal4 I.absNorm = I := by
  let e := Rat.ringOfIntegersEquiv
  let J := I.map e.toRingHom
  have hJ : J.absNorm = I.absNorm := by
    change Nat.card (ℤ ⧸ J) = Nat.card (A ⧸ I)
    exact (Nat.card_congr (Ideal.quotientEquiv I J e rfl).toEquiv).symm
  have hmap : (rationalIndexIdeal4 I.absNorm).map e.toRingHom = J := by
    rw [rationalIndexIdeal4,Ideal.map_span,Set.image_singleton,map_natCast,←hJ]
    exact Int.ideal_span_absNorm_eq_self J
  have hh := congrArg (Ideal.map e.symm.toRingHom) hmap
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id A := by
    apply RingHom.ext
    intro x
    exact e.symm_apply_apply x
  change ((rationalIndexIdeal4 I.absNorm).map e.toRingHom).map e.symm.toRingHom =
    (I.map e.toRingHom).map e.symm.toRingHom at hh
  simp_rw [Ideal.map_map,hcomp,Ideal.map_id] at hh
  exact hh

theorem rationalIdeal4_absNorm_injective : Function.Injective (Ideal.absNorm : Ideal A → ℕ) := by
  intro I J h
  rw [←rationalIdeal4_eq_span_absNorm I,←rationalIdeal4_eq_span_absNorm J,h]

/-- For a rational number-ring order, the actual index-ideal predicate
is exactly the prescribed finite quotient cardinality. -/
theorem rationalHasIndexIdeal4_iff {n : ℕ} {a : Fin (n-1) → A} {c : A}
    (I : Ideal (MonogenicOrder A n a c)) {m : ℕ} (hm : 0 < m) :
    HasIndexIdeal I (rationalIndexIdeal4 m) ↔ Nat.card (_ ⧸ I) = m := by
  constructor
  · intro h
    rw [hasIndexIdeal_card I h,rationalIndexIdeal4_absNorm]
  · intro h
    obtain ⟨J,hJ⟩ := hasIndexIdeal_exists I (h.symm ▸ hm)
    have hcard := hasIndexIdeal_card I hJ
    have hEq : J = rationalIndexIdeal4 m := by
      apply rationalIdeal4_absNorm_injective
      rw [←hcard,h,rationalIndexIdeal4_absNorm]
    exact hEq ▸ hJ

/-- The original integer polynomial quotient and the rational
number-ring quotient are isomorphic, with the exact coefficients. -/
def rationalMonogenicOrderEquiv4 (a : Fin 3 → ℤ) (c : ℤ) :
    MonogenicOrder ℤ 4 a c ≃+*
      MonogenicOrder A 4 (fun i => (a i : A)) (c : A) := by
  refine AdjoinRoot.mapRingEquiv Rat.ringOfIntegersEquiv.symm _ _ ?_
  rw [steinbergCharPoly_map]
  apply Associated.of_eq
  congr 1
  · funext i
    exact map_intCast _ _
  · exact map_intCast _ _

/-- Exact identification of the frozen quotient-cardinality count and
the actual number-ring index-ideal count. -/
theorem quarticIdealCountZ_eq_globalIdealCount4 (a : Fin 3 → ℤ) (c : ℤ)
    {m : ℕ} (hm : 0 < m) :
    quarticIdealCountZ a c m =
      globalIdealCount ℚ 4 (fun i => (a i : A)) (c : A) (rationalIndexIdeal4 m) :=
  Nat.card_congr ((idealCardSubtypeEquivOfRingEquiv (rationalMonogenicOrderEquiv4 a c) m).trans
    (Equiv.subtypeEquivRight fun I => (rationalHasIndexIdeal4_iff I hm).symm))

/-- Global integer ideal counts factor at every finite rational prime
into the actual completed monogenic-order ideal counts. -/
theorem quarticIdealCountZ_eq_prod_completed4 (a : Fin 3 → ℤ) (c : ℤ)
    {m : ℕ} (hm : 0 < m) :
    quarticIdealCountZ a c m =
      ∏ v ∈ (idealExponents (rationalIndexIdeal4 m)).support,
        localIdealCount (integers v.place.Completion) 4
          (fun i => v.intHom (a i : A)) (v.intHom (c : A))
          (idealExponents (rationalIndexIdeal4 m) v) := by
  rw [quarticIdealCountZ_eq_globalIdealCount4 a c hm,
    globalIdealCount_eq_prod _ _ _ (rationalIndexIdeal4_ne_bot hm)]
  apply Finset.prod_congr rfl
  intro v _
  exact localization_idealCount_eq_completion4 v _ _ _ _

end TruthMines.Results.GL4BeyondEndoscopy
