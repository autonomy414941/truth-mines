module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Reduction of conjugates in a prime cyclotomic field

We work in the ring of all algebraic integers. An element fixed by the
stabilizer of a primitive `p`-th root of unity has the same reduction as all
its conjugates in every residue field of characteristic `p`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseLehmer

open Polynomial
open scoped IntermediateField

abbrev K := AlgebraicClosure ℚ
abbrev O : Type := integralClosure ℤ K
abbrev G := Gal(K/ℚ)
abbrev act := galRestrict ℤ ℚ K O

@[simp] theorem act_val (σ : G) (x : O) : (act σ x : K) = σ (x : K) :=
  algebraMap_galRestrict_apply ℤ σ x

theorem integer_of_fixed (x : O) (h : ∀ σ : G, act σ x = x) :
    ∃ n : ℤ, (n : O) = x := by
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (x : K)).mpr
    (fun σ ↦ by rw [← act_val, h])
  have hi : IsIntegral ℤ q := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K)
      (algebraMap ℚ K).injective).mp
    change IsIntegral ℤ (algebraMap ℚ K q)
    rw [hq]
    exact x.property
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨n, Subtype.ext ?_⟩
  rw [← hn] at hq
  simpa using hq

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_reduction (p : ℕ) [hp : Fact p.Prime] :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p), Nonempty (O →+* F) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  let I := Ideal.span {(p : ℤ)}
  have : I.IsMaximal :=
    ((Ideal.span_singleton_prime hpz.ne_zero).mpr hpz).isMaximal (by simpa using hpz.ne_zero)
  obtain ⟨J, hJ, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O) I
    (by intro n hn
        have hn0 : n = 0 := (FaithfulSMul.algebraMap_injective ℤ O) <|
          (RingHom.mem_ker.mp hn).trans (map_zero _).symm
        exact hn0.symm ▸ I.zero_mem)
  let : Field (O ⧸ J) := Ideal.Quotient.field J
  refine ⟨O ⧸ J, inferInstance, (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_,
    ⟨Ideal.Quotient.mk J⟩⟩
  rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
  have hm : (p : ℤ) ∈ J.under ℤ := h.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  simpa [Ideal.under_def] using hm

private theorem fixed_in_cyclotomic {z : K} (hz : IsPrimitiveRoot z p) (x : O)
    (h : ∀ σ : G, σ z = z → act σ x = x) :
    ∃ f : ℤ[X], aeval z f = (x : K) := by
  let E := ℚ⟮z⟯
  let ζ : E := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have ht : IsGalois E K := IsGalois.tower_top_of_isGalois ℚ E K
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) (x : K)).mpr
    (fun σ ↦ by
      have hσ := h (σ.restrictScalars ℚ) (σ.commutes ζ)
      exact (act_val (σ.restrictScalars ℚ) x).symm.trans (congrArg Subtype.val hσ))
  have hi : IsIntegral ℤ y := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ E K)
      (algebraMap E K).injective).mp
    change IsIntegral ℤ (algebraMap E K y)
    rw [hy]
    exact x.property
  have hc : IsCyclotomicExtension {p} ℚ E := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hζ : IsPrimitiveRoot ζ p := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  have hic := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime hζ
  obtain ⟨b, hb⟩ := hic.isIntegral_iff.mp hi
  have hmem : y ∈ Algebra.adjoin ℤ ({ζ} : Set E) := hb ▸ b.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨f, hf⟩ := hmem
  change aeval ζ f = y at hf
  refine ⟨f, ?_⟩
  change aeval ((IsScalarTower.toAlgHom ℤ E K) ζ) f = _
  rw [aeval_algHom_apply, hf]
  exact hy

theorem reduction_fixed {F : Type*} [Field F] [CharP F p] (r : O →+* F)
    {z : K} (hz : IsPrimitiveRoot z p) (x : O)
    (h : ∀ σ : G, σ z = z → act σ x = x) (σ : G) :
    r (act σ x) = r x := by
  obtain ⟨f, hf⟩ := fixed_in_cyclotomic hz x h
  let ζ : O := ⟨z, hz.isIntegral hp.out.pos⟩
  have he : aeval ζ f = x := by
    apply Subtype.ext
    change (IsScalarTower.toAlgHom ℤ O K) (aeval ζ f) = _
    rw [← aeval_algHom_apply]
    exact hf
  have he1 : ζ ^ p = 1 := Subtype.ext (by change z ^ p = 1; exact hz.pow_eq_one)
  have he2 : ∀ w : O, w ^ p = 1 → r w = 1 := by
    intro w hw
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [sub_pow_char, ← map_pow, hw, map_one, one_pow, sub_self]
  let r' : O →ₐ[ℤ] F := r.toIntAlgHom
  rw [← he, ← aeval_algHom_apply]
  change r' (aeval (act σ ζ) f) = r' (aeval ζ f)
  rw [← aeval_algHom_apply, ← aeval_algHom_apply]
  congr 2
  exact (he2 (act σ ζ) (by rw [← map_pow, he1, map_one])).trans (he2 _ he1).symm

end TruthMines.Results.SparseLehmer
