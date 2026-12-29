-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.Statement
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.NakayamaPeriodicity
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The integral quartic coefficient on every residue class

Finite-index ideals of the actual monogenic order are annihilated in their
quotient by its additive group cardinality. Thus reduction modulo any
multiple of that cardinality loses no ideal-counting information. Over the
integers the ideal, considered as a submodule of the genuine power basis,
has at most four generators. Their residue classes give a polynomial bound
uniform over all coefficient tuples, including the singular locus.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
open Module Polynomial
open scoped Classical BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem span_natCast_le_of_quotient_card {S : Type*} [CommRing S]
    (I : Ideal S) {m M : ℕ} (hI : Nat.card (S ⧸ I) = m) (hM : m ∣ M) :
    Ideal.span {(M : S)} ≤ I := by
  rw [Ideal.span_singleton_le_iff_mem]
  have hm : (m : S) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_natCast, ← nsmul_one, ← hI]
    exact card_nsmul_eq_zero'
  obtain ⟨r,rfl⟩ := hM
  push_cast
  exact I.mul_mem_right _ hm

private abbrev intModIdeal (M : ℕ) : Ideal ℤ := Ideal.span {(M : ℤ)}

private theorem intModIdeal_map (S : Type*) [CommRing S] (M : ℕ) :
    Ideal.map (algebraMap ℤ S) (intModIdeal M) = Ideal.span {(M : S)} := by
  rw [intModIdeal, Ideal.map_span, Set.image_singleton, map_natCast]

/-- Exact finite quotient model for every index dividing the modulus. -/
theorem quarticIdealCountZ_eq_mod (a : Fin 3 → ℤ) (c : ℤ) {m M : ℕ}
    (hM : m ∣ M) :
    quarticIdealCountZ a c m =
      Nat.card {I : Ideal (MonogenicOrder (ℤ ⧸ Ideal.span {(M : ℤ)}) 4
        (fun i => Ideal.Quotient.mk _ (a i)) (Ideal.Quotient.mk _ c)) //
        Nat.card (_ ⧸ I) = m} := by
  let S := MonogenicOrder ℤ 4 a c
  let J := intModIdeal M
  let J₀ : Ideal S := Ideal.map (algebraMap ℤ S) J
  have hle (I : Ideal S) (hI : Nat.card (S ⧸ I) = m) : J₀ ≤ I := by
    change Ideal.map (algebraMap ℤ S) (intModIdeal M) ≤ I
    calc
      Ideal.map (algebraMap ℤ S) (intModIdeal M) = Ideal.span {(M : S)} := intModIdeal_map S M
      _ ≤ I := span_natCast_le_of_quotient_card I hI hM
  let e : {I : Ideal S // Nat.card (S ⧸ I) = m} ≃
      {I : Ideal S // J₀ ≤ I ∧ Nat.card (S ⧸ I) = m} :=
    { toFun := fun I => ⟨I.1,hle I.1 I.2,I.2⟩
      invFun := fun I => ⟨I.1,I.2.2⟩
      left_inv := fun I => Subtype.ext rfl
      right_inv := fun I => Subtype.ext rfl }
  exact Nat.card_congr (e.trans ((idealAboveCardEquivQuotIdeal J₀ m).trans
    (idealCardSubtypeEquivOfRingEquiv (monogenicQuotBaseChangeEquiv J 4 a c) m)))

/-- Periodicity in every coefficient at modulus `M` for an index dividing `M`. -/
theorem quarticIdealCountZ_congr (a b : Fin 3 → ℤ) (c : ℤ) {m M : ℕ}
    (hd : m ∣ M) (h : ∀ i, (M : ℤ) ∣ a i - b i) :
    quarticIdealCountZ a c m = quarticIdealCountZ b c m := by
  rw [quarticIdealCountZ_eq_mod a c hd, quarticIdealCountZ_eq_mod b c hd]
  have he : (fun i => Ideal.Quotient.mk (Ideal.span {(M : ℤ)}) (a i)) =
      fun i => Ideal.Quotient.mk (Ideal.span {(M : ℤ)}) (b i) := by
    funext i
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h i))
  rw [he]

/-- The reduced coefficient used in the joint Poisson sum is periodic at the
actual summation index, not just at prime powers. -/
theorem quarticReducedCoeffZ_congr (a b : Fin 3 → ℤ) (c : ℤ) (M : ℕ)
    (h : ∀ i, (M : ℤ) ∣ a i - b i) :
    quarticReducedCoeffZ a c M = quarticReducedCoeffZ b c M := by
  unfold quarticReducedCoeffZ
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [quarticIdealCountZ_congr a b c (Nat.dvd_of_mem_divisors hd) h]

/-! ### Polynomial upper bound without irreducibility assumptions -/

private theorem card_monogenic_mod_le (a : Fin 3 → ℤ) (c : ℤ) {M : ℕ}
    (hM : 0 < M) :
    Nat.card (MonogenicOrder ℤ 4 a c ⧸ Ideal.span {(M : MonogenicOrder ℤ 4 a c)}) ≤ M ^ 4 := by
  let S := MonogenicOrder ℤ 4 a c
  let J := intModIdeal M
  let R := ℤ ⧸ J
  let P := steinbergCharPoly 4 (fun i => Ideal.Quotient.mk J (a i)) (Ideal.Quotient.mk J c)
  have hJ : Ideal.span {(M : S)} = Ideal.map (algebraMap ℤ S) J := (intModIdeal_map S M).symm
  have hR : Nat.card R = M := by
    let : NeZero M := ⟨hM.ne'⟩
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod M).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card]
  let : Finite R := Nat.finite_of_card_ne_zero (fun h => hM.ne' (hR.symm.trans h))
  have hmonic : P.Monic := steinbergCharPoly_monic (by decide) _ _
  have hdeg : P.natDegree ≤ 4 := by
    by_cases h : Nontrivial R
    · let := h
      exact le_of_eq (steinbergCharPoly_natDegree (by decide) _ _)
    · let := not_nontrivial_iff_subsingleton.mp h
      rw [Subsingleton.elim P 0, natDegree_zero]
      omega
  let e := monogenicQuotBaseChangeEquiv J 4 a c
  have he : Nat.card (S ⧸ Ideal.span {(M : S)}) = Nat.card (AdjoinRoot P) :=
    (Nat.card_congr (Ideal.quotEquivOfEq hJ).toEquiv |>.trans (Nat.card_congr e.toEquiv))
  rw [he, Nat.card_congr (AdjoinRoot.powerBasisAux' hmonic).equivFun.toEquiv,
    Nat.card_fun, Nat.card_fin,hR]
  exact Nat.pow_le_pow_right hM hdeg

private def quaBasis (a : Fin 3 → ℤ) (c : ℤ) :
    Basis (Fin (steinbergCharPoly 4 a c).natDegree) ℤ (MonogenicOrder ℤ 4 a c) :=
  AdjoinRoot.powerBasisAux' (g := steinbergCharPoly 4 a c)
    (steinbergCharPoly_monic (n := 4) (by decide) a c)

private def idealZBasis (a : Fin 3 → ℤ) (c : ℤ) (I : Ideal (MonogenicOrder ℤ 4 a c)) :=
  Submodule.basisOfPid (quaBasis a c) (I.restrictScalars ℤ)

private theorem dim_basisOfPid_le {V ι : Type*} [AddCommGroup V] [Module ℤ V]
    [Fintype ι] (b : Basis ι ℤ V) (N : Submodule ℤ V) :
    (Submodule.basisOfPid b N).1 ≤ Fintype.card ι := by
  have h := b.card_le_card_of_submodule N (Submodule.basisOfPid b N).2
  simpa only [Fintype.card_fin] using h

private theorem idealZBasis_dim_le (a : Fin 3 → ℤ) (c : ℤ)
    (I : Ideal (MonogenicOrder ℤ 4 a c)) : (idealZBasis a c I).1 ≤ 4 := by
  have h := dim_basisOfPid_le (quaBasis a c) (I.restrictScalars ℤ)
  change (idealZBasis a c I).1 ≤ Fintype.card (Fin (steinbergCharPoly 4 a c).natDegree) at h
  rw [Fintype.card_fin,steinbergCharPoly_natDegree (n := 4) (by decide) a c] at h
  exact h

private def idealGenerators4 (a : Fin 3 → ℤ) (c : ℤ)
    (I : Ideal (MonogenicOrder ℤ 4 a c)) (i : Fin 4) : MonogenicOrder ℤ 4 a c :=
  if h : i.val < (idealZBasis a c I).1 then (idealZBasis a c I).2 ⟨i.val,h⟩ else 0

private theorem idealGenerators4_mem (a : Fin 3 → ℤ) (c : ℤ)
    (I : Ideal (MonogenicOrder ℤ 4 a c)) (i : Fin 4) : idealGenerators4 a c I i ∈ I := by
  unfold idealGenerators4
  split
  · exact Subtype.property _
  · exact I.zero_mem

private theorem idealGenerators4_le (a : Fin 3 → ℤ) (c : ℤ)
    (I J : Ideal (MonogenicOrder ℤ 4 a c))
    (h : ∀ i, idealGenerators4 a c I i ∈ J) : I ≤ J := by
  intro x hx
  let b := (idealZBasis a c I).2
  let y : I.restrictScalars ℤ := ⟨x,hx⟩
  have hsum := congrArg (I.restrictScalars ℤ).subtype (b.sum_repr y)
  rw [map_sum] at hsum
  simp only [map_smul, Submodule.subtype_apply] at hsum
  change (∑ i : Fin (idealZBasis a c I).1, b.repr y i • (b i : MonogenicOrder ℤ 4 a c)) = x at hsum
  rw [← hsum]
  apply J.sum_mem
  intro i _
  have hbi : (b i : MonogenicOrder ℤ 4 a c) ∈ J := by
    have hh := h (Fin.castLE (idealZBasis_dim_le a c I) i)
    simpa [idealGenerators4, b, i.isLt] using hh
  exact (J.restrictScalars ℤ).smul_mem _ hbi

/-- Uniform polynomial bound for the actual ideal-counting coefficient at
all integer quartics. The deliberately coarse exponent 16 is sufficient
for arbitrary rapid Gaussian/Mellin decay. -/
theorem quarticIdealCountZ_le_pow (a : Fin 3 → ℤ) (c : ℤ) {m : ℕ} (hm : 0 < m) :
    quarticIdealCountZ a c m ≤ m ^ 16 := by
  let S := MonogenicOrder ℤ 4 a c
  let Q := Ideal.span {(m : S)}
  let X := {I : Ideal S // Nat.card (S ⧸ I) = m}
  let f (I : X) (i : Fin 4) := Ideal.Quotient.mk Q (idealGenerators4 a c I.1 i)
  have hf : Function.Injective f := by
    intro I J hIJ
    have hI : Q ≤ I.1 := span_natCast_le_of_quotient_card I.1 I.2 dvd_rfl
    have hJ : Q ≤ J.1 := span_natCast_le_of_quotient_card J.1 J.2 dvd_rfl
    have hsub (i : Fin 4) : idealGenerators4 a c I.1 i - idealGenerators4 a c J.1 i ∈ Q := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact congrFun hIJ i
    apply Subtype.ext
    apply le_antisymm
    · apply idealGenerators4_le a c I.1 J.1
      intro i
      simpa only [sub_add_cancel] using J.1.add_mem (hJ (hsub i)) (idealGenerators4_mem a c J.1 i)
    · apply idealGenerators4_le a c J.1 I.1
      intro i
      have hi := hI (Q.neg_mem (hsub i))
      rw [neg_sub] at hi
      simpa only [sub_add_cancel] using I.1.add_mem hi (idealGenerators4_mem a c I.1 i)
  have hQfin : Finite (S ⧸ Q) := by
    let R := ℤ ⧸ intModIdeal m
    let : NeZero m := ⟨hm.ne'⟩
    let : Finite R := Finite.of_injective (Int.quotientSpanNatEquivZMod m)
      (Int.quotientSpanNatEquivZMod m).injective
    let P := steinbergCharPoly 4 (fun i => Ideal.Quotient.mk (intModIdeal m) (a i))
      (Ideal.Quotient.mk (intModIdeal m) c)
    let e := (Ideal.quotEquivOfEq (intModIdeal_map S m).symm).trans
      (monogenicQuotBaseChangeEquiv (intModIdeal m) 4 a c)
    exact Finite.of_injective _ (((AdjoinRoot.powerBasisAux' (steinbergCharPoly_monic
      (by decide) _ _ : P.Monic)).equivFun.toEquiv).injective.comp e.injective)
  let : Finite (S ⧸ Q) := hQfin
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun, Nat.card_fin] at hcard
  exact hcard.trans (by
    have hh := Nat.pow_le_pow_left (card_monogenic_mod_le a c hm) 4
    rwa [← pow_mul] at hh)

/-- The reduced coefficient occurring in the actual smoothed AFE has a
uniform polynomial majorant on every integer quartic, including the
reducible and singular completions of the elliptic locus. -/
theorem quarticReducedCoeffZ_norm_le_pow (a : Fin 3 → ℤ) (c : ℤ) {m : ℕ} (hm : 0 < m) :
    ‖(quarticReducedCoeffZ a c m : ℂ)‖ ≤ (m : ℝ)^17 := by
  simp only [quarticReducedCoeffZ, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  calc
    _ ≤ ∑ d ∈ m.divisors, ‖(ArithmeticFunction.moebius (m/d) : ℂ) * (quarticIdealCountZ a c d : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _d ∈ m.divisors, (m : ℝ)^16 := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul,Complex.norm_intCast,Complex.norm_natCast,← Int.cast_abs]
      have hμ : ((|ArithmeticFunction.moebius (m/d)| : ℤ) : ℝ) ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m/d))
      have hN : (quarticIdealCountZ a c d : ℝ) ≤ (m : ℝ)^16 := by
        exact_mod_cast (quarticIdealCountZ_le_pow a c (Nat.pos_of_mem_divisors hd)).trans
          (Nat.pow_le_pow_left (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) 16)
      exact mul_le_of_le_one_left (by positivity) hμ |>.trans hN
    _ = (m.divisors.card : ℝ) * (m : ℝ)^16 := by simp
    _ ≤ (m : ℝ) * (m : ℝ)^16 := by
      have hc : (m.divisors.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.card_divisors_le_self m
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (m : ℝ)^17 := by ring

end TruthMines.Results.GL4BeyondEndoscopy
