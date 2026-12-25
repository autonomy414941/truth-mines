/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.CyclicNorm
public import TruthMines.Core.Algebra.BrauerGroup.SplittingAnnihilation
public import TruthMines.Core.Algebra.BrauerGroup.SylowSplitting
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Atoms.Finite

/-!
# The prime-primary Brauer and prime-degree norm criteria

For a field K, vanishing of the p-primary part of the Brauer group of
every finite separable extension is equivalent to surjectivity of the
unit norm in every degree-p Galois extension of every finite separable
extension of K. The proof uses the actual relative cyclic norm
isomorphism, a finite Galois splitting field, its Sylow fixed field,
and a chain of degree-p extensions inside the remaining p-extension.
-/

@[expose] public noncomputable section

open IntermediateField CategoryTheory
open TruthMines.Core.Algebra.CentralSimple
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct

namespace TruthMines.Core.Algebra.BrauerGroup

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) (K : Type) [Field K]

/-- The p-primary part of the actual Brauer group is trivial. -/
def BrauerPPrimaryTrivial : Prop :=
  ∀ x : _root_.BrauerGroup.{0,0} K,
    (∃ r : ℕ, x ^ (p^r) = 1) → x = 1

/-- Every finite separable extension has trivial p-primary Brauer group. -/
def FiniteExtensionBrauerPPrimaryTrivial : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E], BrauerPPrimaryTrivial p E

/-- All degree-p Galois extensions over finite separable extensions of K
have surjective actual unit norm. Degree p Galois groups are cyclic. -/
def PrimeDegreeNormSurjective : Prop :=
  ∀ (E L : Type) [Field E] [Field L] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Algebra E L] [FiniteDimensional E L] [IsGalois E L],
    Module.finrank E L = p → Function.Surjective (normUnitHom E L)

/-- Triviality of prime-primary torsion is equivalent to the prime
power map having trivial kernel. -/
theorem brauerPPrimaryTrivial_iff_primeTorsion :
    BrauerPPrimaryTrivial p K ↔
      ∀ x : _root_.BrauerGroup.{0,0} K, x^p = 1 → x = 1 := by
  constructor
  · intro h x hx
    exact h x ⟨1,by simpa using hx⟩
  · intro h x ⟨r,hr⟩
    induction r with
    | zero => simpa using hr
    | succ r ih =>
      apply ih
      apply h
      rw [← pow_mul,← pow_succ]
      exact hr

/-- The finite-extension Brauer criterion descends along every finite
separable extension. -/
theorem finiteExtensionBrauerPPrimaryTrivial_of_finiteExtension
    (h : FiniteExtensionBrauerPPrimaryTrivial p K)
    (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra.IsSeparable K E] :
    FiniteExtensionBrauerPPrimaryTrivial p E := by
  intro F _ _ _ _
  letI algKF : Algebra K F := ((algebraMap E F).comp (algebraMap K E)).toAlgebra
  letI : Module K F := algKF.toModule
  letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
  letI finKF : FiniteDimensional K F := FiniteDimensional.trans K E F
  letI sepKF : Algebra.IsSeparable K F := Algebra.IsSeparable.trans K E F
  exact @h F _ algKF finKF sepKF

variable [Fact p.Prime]

/-- A degree-p Galois extension has trivial relative Brauer group exactly
when its genuine norm is surjective. -/
theorem primeDegreeRelativeBrauer_subsingleton_iff_norm
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (hdeg : Module.finrank K L = p) :
    Subsingleton (relativeBrauerGroup K L) ↔ Function.Surjective (normUnitHom K L) := by
  have hcard : Nat.card (L ≃ₐ[K] L) = p := (IsGalois.card_aut_eq_finrank K L).trans hdeg
  have hcyc : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
  obtain ⟨σ,hσ⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hgen (g : L ≃ₐ[K] L) : g ∈ Subgroup.zpowers σ := hσ.symm ▸ Subgroup.mem_top g
  let f := cyclicClassHom σ hgen
  have hk := cyclicClassHom_ker σ hgen
  constructor
  · intro h a
    have ha : a ∈ f.ker := h.elim _ _
    rw [hk] at ha
    exact ha
  · intro h
    have hz (x : relativeBrauerGroup K L) : x = 1 := by
      obtain ⟨a,rfl⟩ := cyclicClassHom_surjective σ hgen x
      obtain ⟨b,hb⟩ := h a
      have ha : a ∈ (normUnitHom K L).range := ⟨b,hb⟩
      rw [← hk] at ha
      exact ha
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Kernel triviality of restriction to any finite Galois extension of
p-power degree follows from prime-degree norm surjectivity. The induction
is over the genuine extension degree, taking a normal maximal subgroup
of the finite p-group at each step. -/
theorem brauer_split_pPower_of_primeDegreeNorm
    (hN : PrimeDegreeNormSurjective p K) (r : ℕ) :
    ∀ (E L : Type) [Field E] [Field L] [Algebra K E]
      [FiniteDimensional K E] [Algebra.IsSeparable K E]
      [Algebra E L] [FiniteDimensional E L] [IsGalois E L],
      Module.finrank E L = p^r →
      ∀ x : _root_.BrauerGroup.{0,0} E,
        brauerBaseChange (K := E) (L := L) x = 1 → x = 1 := by
  classical
  induction r with
  | zero =>
    intro E L _ _ _ _ _ _ _ _ hdeg x hx
    have hy := brauerGroup_pow_of_separable_split x hx
    simpa [hdeg] using hy
  | succ r ih =>
    intro E L _ _ _ _ _ _ _ _ hdeg x hx
    let G := (L ≃ₐ[E] L)
    have hcard : Nat.card G = p^(r+1) := (IsGalois.card_aut_eq_finrank E L).trans hdeg
    have hP : IsPGroup p G := IsPGroup.of_card hcard
    letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (hcard.symm ▸ Nat.one_lt_pow (Nat.succ_ne_zero r) (Fact.out : p.Prime).one_lt)
    letI : Group.IsNilpotent G := hP.isNilpotent
    obtain ⟨H,hH,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
    letI : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H
      (Group.normalizerCondition_of_isNilpotent (G := G)) hH
    let F := IntermediateField.fixedField H
    have hF : Module.finrank E F = p := by
      rw [finrank_eq_fixingSubgroup_index,fixingSubgroup_fixedField]
      exact (hP.isCoatom_iff_index_eq_prime).1 hH
    have hFL : Module.finrank F L = p^r := by
      have ht := Module.finrank_mul_finrank E F L
      rw [hF,hdeg,pow_succ'] at ht
      exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos ht
    letI algKF : Algebra K F := ((algebraMap E F).comp (algebraMap K E)).toAlgebra
    letI : Module K (F : Type) := algKF.toModule
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
    letI finKF : FiniteDimensional K F := FiniteDimensional.trans K E F
    letI sepKF : Algebra.IsSeparable K F := Algebra.IsSeparable.trans K E F
    letI : IsGalois E F := IsGalois.of_fixedField_normal_subgroup H
    letI : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
    let y := brauerBaseChange (K := E) (L := F) x
    have hy : brauerBaseChange (K := F) (L := L) y = 1 := by
      change ((brauerBaseChange (K := F) (L := L)).comp
        (brauerBaseChange (K := E) (L := F))) x = 1
      rw [brauerBaseChange_comp]
      exact hx
    have hy1 := @ih F L _ _ algKF finKF sepKF _ _ _ hFL y hy
    have hnorm := hN E F hF
    have hrel := (primeDegreeRelativeBrauer_subsingleton_iff_norm p E F hF).2 hnorm
    let z : relativeBrauerGroup E F := ⟨x,hy1⟩
    exact congrArg Subtype.val (hrel.elim z 1)

/-- Gille–Szamuely, Theorem 6.1.8, the Brauer/norm equivalence in the
finite-separable-extension testing form. No characteristic hypothesis is
needed for this equivalence. -/
theorem finiteExtensionBrauerPPrimaryTrivial_iff_primeDegreeNorm :
    FiniteExtensionBrauerPPrimaryTrivial p K ↔ PrimeDegreeNormSurjective p K := by
  constructor
  · intro h E L _ _ _ _ _ _ _ _ hdeg
    apply (primeDegreeRelativeBrauer_subsingleton_iff_norm p E L hdeg).1
    have hE := h E
    have hz (x : relativeBrauerGroup E L) : x = 1 := by
      have hx : x.val ^ p = 1 := by
        have hh := relativeBrauer_pow_finrank x
        rw [hdeg] at hh
        exact congrArg Subtype.val hh
      exact Subtype.ext (hE x.val ⟨1,by simpa using hx⟩)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro h E _ _ _ _
    intro x hx
    obtain ⟨A,hA⟩ := Quotient.exists_rep x
    obtain ⟨L,hL,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField E A
    letI : FiniteDimensional E L := hL
    letI : IsGalois E L := hG
    have hsplit : brauerBaseChange (K := E) (L := L) x = 1 := by
      rw [← hA]
      exact (brauerBaseChange_eq_one_iff_split A).2 ⟨n,hn,⟨e⟩⟩
    let P : Sylow p (L ≃ₐ[E] L) := Classical.choice inferInstance
    let F := IntermediateField.fixedField (P : Subgroup (L ≃ₐ[E] L))
    have hd : Module.finrank E F = P.toSubgroup.index := by
      rw [finrank_eq_fixingSubgroup_index,fixingSubgroup_fixedField]
    obtain ⟨r,hr⟩ := P.isPGroup'.exists_card_eq
    have hFL : Module.finrank F L = p^r := (finrank_fixedField_eq_card _).trans hr
    letI algKF : Algebra K F := ((algebraMap E F).comp (algebraMap K E)).toAlgebra
    letI : Module K (F : Type) := algKF.toModule
    letI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
    letI finKF : FiniteDimensional K F := FiniteDimensional.trans K E F
    letI sepKF : Algebra.IsSeparable K F := Algebra.IsSeparable.trans K E F
    letI : IsGalois F L := IsGalois.tower_top_of_isGalois E F L
    let y := brauerBaseChange (K := E) (L := F) x
    have hy : brauerBaseChange (K := F) (L := L) y = 1 := by
      change ((brauerBaseChange (K := F) (L := L)).comp
        (brauerBaseChange (K := E) (L := F))) x = 1
      rw [brauerBaseChange_comp]
      exact hsplit
    have hy1 := @brauer_split_pPower_of_primeDegreeNorm p K _ _ h r F L _ _
      algKF finKF sepKF _ _ _ hFL y hy
    have hkill := brauerGroup_pow_of_separable_split x hy1
    obtain ⟨s,hs⟩ := hx
    have hnd : ¬ p ∣ Module.finrank E F := hd.symm ▸ P.not_dvd_index
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      ((Fact.out : p.Prime).coprime_pow_of_not_dvd hnd)
      (orderOf_dvd_of_pow_eq_one hkill) (orderOf_dvd_of_pow_eq_one hs))

end TruthMines.Core.Algebra.BrauerGroup
