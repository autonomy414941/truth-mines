module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# An invertible fixed vector in a finite commutative algebra

A finite spanning family of solutions of the semilinear equation
contains, after recombination in the same fixed space, a unit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

private theorem quotient_pow_eq_one_of_ne_zero {C : Type*} [CommRing C] [Finite C]
    (I : Ideal C) [I.IsMaximal] (t : ℕ) (a : C) (ha : Ideal.Quotient.mk I a ≠ 0) :
    Ideal.Quotient.mk I (a ^ (t * (Nat.card C).factorial)) = 1 := by
  let : Field (C ⧸ I) := Ideal.Quotient.field I
  let : Finite (C ⧸ I) := Finite.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let : Fintype (C ⧸ I) := Fintype.ofFinite _
  have hq : Fintype.card (C ⧸ I) ≤ Nat.card C :=
    by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hd : Fintype.card (C ⧸ I) - 1 ∣ (Nat.card C).factorial :=
    Nat.dvd_factorial (Nat.sub_pos_of_lt Fintype.one_lt_card) ((Nat.sub_le _ _).trans hq)
  obtain ⟨r, hr⟩ := hd
  rw [map_pow, Nat.mul_comm t, hr, Nat.mul_assoc, pow_mul,
    FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk I a) ha, one_pow]

/-- Under a finite-order scaling twist, a spanning fixed space of a
finite commutative algebra contains a unit. The proof does not divide
by the order of the twist or assume the algebra is reduced. -/
theorem exists_unit_of_span_semilinear_solutions {L C : Type*} [Field L] [CommRing C]
    [Finite C] [Algebra L C] (σ : C →+* C) (u : C) (t : ℕ) (ht : 0 < t)
    (hu : u ^ t = 1)
    (hspan : Submodule.span L {a : C | σ a = u * a} = ⊤) :
    ∃ a : Cˣ, σ a = u * a := by
  classical
  let : Fintype C := Fintype.ofFinite _
  let N := t * (Nat.card C).factorial
  have hN : 0 < N := Nat.mul_pos ht (Nat.factorial_pos _)
  have huN : u ^ N = 1 := by
    dsimp only [N]
    rw [pow_mul, hu, one_pow]
  have hCombine (a b : C) (ha : σ a = u * a) (hb : σ b = u * b) :
      σ (a + (1 - a ^ N) * b) = u * (a + (1 - a ^ N) * b) := by
    rw [map_add, map_mul, map_sub, map_one, map_pow, ha, hb, mul_pow, huN, one_mul]
    ring
  have hCover (s : Finset C) (hs : ∀ x ∈ s, σ x = u * x) :
      ∃ c : C, σ c = u * c ∧ ∀ (I : Ideal C), I.IsMaximal →
        c ∈ I → ∀ x ∈ s, x ∈ I := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨b, hb, hp⟩ := ih (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
      refine ⟨a + (1 - a ^ N) * b, hCombine a b (hs a (Finset.mem_insert_self _ _)) hb, ?_⟩
      intro I hI hmem
      let : I.IsMaximal := hI
      let q := Ideal.Quotient.mk I
      have hq0 : q (a + (1 - a ^ N) * b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_add, map_mul, map_sub, map_one] at hq0
      have hqa : q a = 0 := by
        by_contra hn
        rw [quotient_pow_eq_one_of_ne_zero I t a hn, sub_self, zero_mul, add_zero] at hq0
        exact hn hq0
      have hr : q (a ^ N) = 0 := by rw [map_pow, hqa, zero_pow hN.ne']
      have hqb : q b = 0 := by rwa [hqa, hr, sub_zero, one_mul, zero_add] at hq0
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Ideal.Quotient.eq_zero_iff_mem.mp hqa
      · exact hp I hI (Ideal.Quotient.eq_zero_iff_mem.mp hqb) x hx
  let s := Finset.univ.filter (fun a : C ↦ σ a = u * a)
  obtain ⟨c, hc, hI⟩ := hCover s (fun x hx ↦ (Finset.mem_filter.mp hx).2)
  have hunit : IsUnit c := by
    by_contra h
    obtain ⟨J, hJ, hcJ⟩ := exists_max_ideal_of_mem_nonunits h
    have hj : Submodule.span L {a : C | σ a = u * a} ≤ J.restrictScalars L :=
      Submodule.span_le.mpr (fun x hx ↦ hI J hJ hcJ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
    rw [hspan] at hj
    exact hJ.ne_top (J.eq_top_of_isUnit_mem (hj Submodule.mem_top) isUnit_one)
  exact ⟨hunit.unit, by simpa only [hunit.unit_spec] using hc⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani
