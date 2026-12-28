module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Actual split and inert primes in a quadratic number-field extension

At a prime away from twice the radicand, splitting is detected by
whether the radicand is a square in the residue field. The proof uses
the true prime-ideal action, quotient fields and Galois degree identity.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Arith

open NumberField Ideal
open scoped Classical Pointwise

private theorem degree_two_product_cases {n e f : ℕ}
    (hn : 0 < n) (he : 0 < e) (hf : 0 < f) (h : n*(e*f)=2) :
    (n=2 ∧ e=1 ∧ f=1) ∨ (n=1 ∧ e=2 ∧ f=1) ∨ (n=1 ∧ e=1 ∧ f=2) := by
  have hn2 := Nat.le_of_dvd (by decide : 0 < 2) (show n ∣ 2 from ⟨e*f,h.symm⟩)
  have he2 := Nat.le_of_dvd (by decide : 0 < 2) (show e ∣ 2 from ⟨n*f,by rw [←h]; ring⟩)
  have hf2 := Nat.le_of_dvd (by decide : 0 < 2) (show f ∣ 2 from ⟨n*e,by rw [←h]; ring⟩)
  interval_cases n <;> interval_cases e <;> interval_cases f <;> simp_all

section
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

attribute [local instance] Ideal.Quotient.field

/-- The actual two splitting alternatives outside the two/radicand
primes, with no assumption on the residue degree or ramification. -/
theorem quadratic_prime_split_or_inert
    (d : Module.finrank K L = 2)
    (g : L ≃ₐ[K] L)
    (s : 𝓞 L) (e : 𝓞 K) (hs : s^2 = algebraMap (𝓞 K) (𝓞 L) e)
    (hgs : g • s = -s)
    (p : Ideal (𝓞 K)) [p.IsMaximal] (hp0 : p ≠ ⊥)
    (hp2 : (2 : 𝓞 K) ∉ p) (hpe : e ∉ p)
    (q : p.primesOver (𝓞 L)) :
    (IsSquare (Ideal.Quotient.mk p e) ∧
        (p.primesOver (𝓞 L)).ncard=2 ∧ q.1.ramificationIdx (𝓞 K)=1 ∧ q.1.inertiaDeg (𝓞 K)=1) ∨
    (¬ IsSquare (Ideal.Quotient.mk p e) ∧
        (p.primesOver (𝓞 L)).ncard=1 ∧ q.1.ramificationIdx (𝓞 K)=1 ∧ q.1.inertiaDeg (𝓞 K)=2) := by
  letI : Algebra.IsQuadraticExtension K L := ⟨d⟩
  letI : IsGalois K L := inferInstance
  letI : q.1.IsPrime := q.2.1
  letI : q.1.LiesOver p := q.2.2
  letI : IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K L
  have hq0 : q.1 ≠ ⊥ := by
    intro h
    apply hp0
    rw [q.1.over_def p,h,Ideal.under_bot]
  letI : q.1.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hq0
  let R := (𝓞 K) ⧸ p
  let S := (𝓞 L) ⧸ q.1
  let m : R →+* S := algebraMap R S
  let a : S := Ideal.Quotient.mk q.1 s
  let b : R := Ideal.Quotient.mk p e
  have he' : b ≠ 0 := fun h => hpe (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have ha : a^2 = m b := by
    change (Ideal.Quotient.mk q.1 s)^2 =
      algebraMap ((𝓞 K) ⧸ p) ((𝓞 L) ⧸ q.1) (Ideal.Quotient.mk p e)
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver, ← map_pow, hs]
  have ha0 : a ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at ha
    exact he' (m.injective (by simpa using ha.symm))
  have h2 : (2 : S) ≠ 0 := by
    have h2R : (2 : R) ≠ 0 := by
      intro h
      apply hp2
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_ofNat]
      exact h
    intro h
    apply h2R
    apply m.injective
    rw [map_ofNat,map_zero]
    exact h
  have hdegree := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    p (𝓞 L) (L ≃ₐ[K] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p q.1 (L ≃ₐ[K] L),
    Ideal.inertiaDegIn_eq_inertiaDeg p q.1 (L ≃ₐ[K] L),
    IsGalois.card_aut_eq_finrank K L, d] at hdegree
  have hfin : (p.primesOver (𝓞 L)).Finite := Algebra.QuasiFinite.finite_primesOver p
  have hN : 0 < (p.primesOver (𝓞 L)).ncard :=
    (Set.ncard_pos hfin).mpr ⟨q.1,q.2⟩
  have hE : 0 < q.1.ramificationIdx (𝓞 K) := q.1.ramificationIdx_pos _
  have hF : 0 < q.1.inertiaDeg (𝓞 K) := q.1.inertiaDeg_pos _
  have hcases := degree_two_product_cases hN hE hF hdegree
  by_cases hsq : IsSquare b
  · left
    refine ⟨hsq,?_⟩
    obtain ⟨r,hr⟩ := hsq
    obtain ⟨r₀,hr₀⟩ := Ideal.Quotient.mk_surjective r
    let rL := algebraMap (𝓞 K) (𝓞 L) r₀
    have hrL : Ideal.Quotient.mk q.1 rL = m r := by
      change Ideal.Quotient.mk q.1 (algebraMap (𝓞 K) (𝓞 L) r₀) = m r
      rw [← hr₀]
      exact (Ideal.Quotient.algebraMap_mk_of_liesOver q.1 p r₀).symm
    have hfix : g • rL = rL := by
      apply RingOfIntegers.coe_injective
      change g (algebraMap K L (r₀ : K)) = algebraMap K L (r₀ : K)
      exact g.commutes _
    have hprod : (a - m r)*(a + m r) = 0 := by
      rw [hr,map_mul] at ha
      linear_combination ha
    have hneq : (g • q.1 : Ideal (𝓞 L)) ≠ q.1 := by
      intro heq
      rcases mul_eq_zero.mp hprod with h₁ | h₁
      · have hm : s-rL ∈ q.1 := Ideal.Quotient.eq_zero_iff_mem.mp (by
          rw [map_sub,hrL]
          exact h₁)
        have hm' := Ideal.smul_mem_pointwise_smul g (s-rL) q.1 hm
        rw [heq,smul_sub,hgs,hfix] at hm'
        have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hm'
        rw [map_sub,map_neg,hrL] at hh
        change -a-m r=0 at hh
        exact ha0 ((mul_eq_zero.mp (show (2:S)*a=0 by linear_combination h₁-hh)).resolve_left h2)
      · have hm : s+rL ∈ q.1 := Ideal.Quotient.eq_zero_iff_mem.mp (by
          rw [map_add,hrL]
          exact h₁)
        have hm' := Ideal.smul_mem_pointwise_smul g (s+rL) q.1 hm
        rw [heq,smul_add,hgs,hfix] at hm'
        have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hm'
        rw [map_add,map_neg,hrL] at hh
        change -a+m r=0 at hh
        exact ha0 ((mul_eq_zero.mp (show (2:S)*a=0 by linear_combination h₁-hh)).resolve_left h2)
    let q' : p.primesOver (𝓞 L) := Ideal.primesOver.mk p (g • q.1)
    have hTwo : 1 < (p.primesOver (𝓞 L)).ncard := by
      apply Set.one_lt_ncard_iff_nontrivial_and_finite.mpr
      exact ⟨⟨q'.1,q'.2,q.1,q.2,hneq⟩,hfin⟩
    rcases hcases with h | h | h
    · exact h
    · omega
    · omega
  · right
    refine ⟨hsq,?_⟩
    have hfne : q.1.inertiaDeg (𝓞 K) ≠ 1 := by
      intro hf
      rw [Ideal.inertiaDeg_eq_of_isMaximal p q.1] at hf
      have hsurj : Function.Surjective m :=
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf).2
      obtain ⟨r,hr⟩ := hsurj a
      apply hsq
      refine ⟨r,m.injective ?_⟩
      rw [map_mul,hr,← pow_two,ha]
    rcases hcases with h | h | h
    · exact (hfne h.2.2).elim
    · exact (hfne h.2.2).elim
    · exact h

end
end TruthMines.Core.NumberTheory.Arith
