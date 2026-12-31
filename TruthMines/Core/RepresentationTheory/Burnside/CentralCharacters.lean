/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.Burnside.ClassFunctions
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Conjugacy Class Sums, Central Characters, and Character Degree Divisibility

This module develops the arithmetic theory of central characters in the group algebra `ℂ[G]`
of a finite group `G`, following Isaacs (*Character Theory of Finite Groups*, Ch. 3, Thms. 3.7
and 3.11) and Serre (*Linear Representations of Finite Groups*, §6.5):

* `classSum` and `classSum_mem_center`: conjugacy class sums in the center of `ℂ[G]`.
* `classMulCoeff` and `classSum_mul`: nonnegative integer structure constants for products of
  conjugacy class sums.
* `centralCharacter`, `asAlgebraHom_classSum_eq_smul`, and `centralCharacter_mul`: the central
  character scalar `ω_V(C) = |C| * χ_V(g) / deg(V)` via Schur's lemma.
* `isIntegral_centralCharacter`: algebraic integrality of every central character value
  (Isaacs, Thm. 3.7).
* `exists_int_eq_of_isIntegral_rat` and `dvd_of_isIntegral_div`: rational algebraic integers are
  integers.
* `finrank_dvd_card_group`: the Frobenius–Schur / Burnside character degree divisibility theorem
  `Module.finrank ℂ V ∣ Nat.card G` for every simple `V : FDRep ℂ G` (Isaacs, Thm. 3.11).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Module
open scoped MonoidAlgebra

namespace TruthMines.Core.RepresentationTheory.Burnside

section ClassSums

variable {G : Type*} [Group G] [Finite G]

open scoped Classical in
/-- The conjugacy class sum `∑_{x ∈ C} x` in the complex group algebra `ℂ[G]`. -/
def classSum (c : ConjClasses G) : MonoidAlgebra ℂ G :=
  letI : Fintype G := Fintype.ofFinite G
  ∑ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c), MonoidAlgebra.single x (1 : ℂ)

open scoped Classical in
/-- Coefficient of `g` in `classSum c`. -/
theorem coeff_classSum (c : ConjClasses G) (g : G) :
    (classSum c).coeff g = if ConjClasses.mk g = c then 1 else 0 := by
  simp only [classSum, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  by_cases h : ConjClasses.mk g = c
  · simp [Finsupp.single_apply, h]
  · simp [Finsupp.single_apply, h]

/-- Every conjugacy class sum lies in the center of `ℂ[G]`. -/
theorem classSum_mem_center (c : ConjClasses G) :
    classSum c ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of h =>
    rw [MonoidAlgebra.of_apply]
    ext g
    simp only [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply, one_mul, mul_one, coeff_classSum]
    have hconj : ConjClasses.mk (h⁻¹ * g) = ConjClasses.mk (g * h⁻¹) := by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      refine ⟨h, ?_⟩
      group
    rw [hconj]
  | add y₁ y₂ ih₁ ih₂ =>
    rw [add_mul, mul_add, ih₁, ih₂]
  | smul r y ih =>
    rw [smul_mul_assoc, mul_smul_comm, ih]

/-- The class sum of the identity conjugacy class `{1}` is `1 : ℂ[G]`. -/
theorem classSum_one : classSum (ConjClasses.mk (1 : G)) = 1 := by
  classical
  ext g
  rw [coeff_classSum]
  have h1 : (1 : MonoidAlgebra ℂ G) = MonoidAlgebra.single (1 : G) (1 : ℂ) := rfl
  rw [h1, MonoidAlgebra.coeff_single]
  have hiff : ConjClasses.mk g = ConjClasses.mk (1 : G) ↔ 1 = g := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    constructor
    · rintro ⟨c, hc⟩
      have : g = 1 := by
        calc g = c⁻¹ * (c * g * c⁻¹) * c := by group
          _ = c⁻¹ * 1 * c := by rw [hc]
          _ = 1 := by group
      exact this.symm
    · rintro rfl
      exact ⟨1, by simp⟩
  by_cases hg : 1 = g
  · simp [hg, hiff.mpr hg]
  · simp [hg, mt hiff.mp hg]

/-- The nonnegative integer structure constant `a_{c, d, e}` counting pairs `(x, y) ∈ c × d`
with `x * y = z₀` for a fixed representative `z₀ ∈ e`. -/
def classMulCoeff (c d e : ConjClasses G) : ℕ := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  exact (Finset.univ.filter (fun p : G × G =>
    ConjClasses.mk p.1 = c ∧ ConjClasses.mk p.2 = d ∧ p.1 * p.2 = Quotient.out e)).card

open scoped Classical in
private lemma classMulCoeff_eq_card_of_mk_eq (c d e : ConjClasses G) {z : G}
    (hz : ConjClasses.mk z = e) :
    letI : Fintype G := Fintype.ofFinite G
    (Finset.univ.filter (fun p : G × G =>
      ConjClasses.mk p.1 = c ∧ ConjClasses.mk p.2 = d ∧ p.1 * p.2 = z)).card =
      classMulCoeff c d e := by
  let _ : Fintype G := Fintype.ofFinite G
  have hconj : IsConj (Quotient.out e) z :=
    ConjClasses.mk_eq_mk_iff_isConj.mp ((Quotient.out_eq e).trans hz.symm)
  rw [isConj_iff] at hconj
  obtain ⟨u, hu⟩ := hconj
  change (Finset.univ.filter (fun p : G × G =>
      ConjClasses.mk p.1 = c ∧ ConjClasses.mk p.2 = d ∧ p.1 * p.2 = z)).card =
    (Finset.univ.filter (fun p : G × G =>
      ConjClasses.mk p.1 = c ∧ ConjClasses.mk p.2 = d ∧ p.1 * p.2 = Quotient.out e)).card
  refine Finset.card_bij (fun p _ => (u⁻¹ * p.1 * u, u⁻¹ * p.2 * u)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ConjClasses.mk (u⁻¹ * p.1 * u) = ConjClasses.mk p.1 := by
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        exact ⟨u, by group⟩
      rw [h1, hp.1]
    · have h2 : ConjClasses.mk (u⁻¹ * p.2 * u) = ConjClasses.mk p.2 := by
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        exact ⟨u, by group⟩
      rw [h2, hp.2.1]
    · calc (u⁻¹ * p.1 * u) * (u⁻¹ * p.2 * u) = u⁻¹ * (p.1 * p.2) * u := by group
        _ = u⁻¹ * z * u := by rw [hp.2.2]
        _ = u⁻¹ * (u * Quotient.out e * u⁻¹) * u := by rw [← hu]
        _ = Quotient.out e := by group
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    ext
    · calc p₁.1 = u * (u⁻¹ * p₁.1 * u) * u⁻¹ := by group
        _ = u * (u⁻¹ * p₂.1 * u) * u⁻¹ := by rw [h.1]
        _ = p₂.1 := by group
    · calc p₁.2 = u * (u⁻¹ * p₁.2 * u) * u⁻¹ := by group
        _ = u * (u⁻¹ * p₂.2 * u) * u⁻¹ := by rw [h.2]
        _ = p₂.2 := by group
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(u * q.1 * u⁻¹, u * q.2 * u⁻¹), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ConjClasses.mk (u * q.1 * u⁻¹) = ConjClasses.mk q.1 := by
          rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
          exact ⟨u⁻¹, by group⟩
        rw [h1, hq.1]
      · have h2 : ConjClasses.mk (u * q.2 * u⁻¹) = ConjClasses.mk q.2 := by
          rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
          exact ⟨u⁻¹, by group⟩
        rw [h2, hq.2.1]
      · calc (u * q.1 * u⁻¹) * (u * q.2 * u⁻¹) = u * (q.1 * q.2) * u⁻¹ := by group
          _ = u * Quotient.out e * u⁻¹ := by rw [hq.2.2]
          _ = z := hu
    · ext <;> group

/-- Multiplication formula for conjugacy class sums with nonnegative integer structure constants:
`classSum c * classSum d = ∑ e, (classMulCoeff c d e : ℂ) • classSum e`. -/
theorem classSum_mul (c d : ConjClasses G) :
    letI : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
    classSum c * classSum d =
      ∑ e : ConjClasses G, (classMulCoeff c d e : ℂ) • classSum e := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  ext z
  have hrhs : (∑ e : ConjClasses G, (classMulCoeff c d e : ℂ) • classSum e).coeff z =
      (classMulCoeff c d (ConjClasses.mk z) : ℂ) := by
    simp [MonoidAlgebra.coeff_sum, coeff_classSum]
  rw [hrhs]
  have hlhs : (classSum c * classSum d).coeff z =
      ((Finset.univ.filter (fun p : G × G =>
        ConjClasses.mk p.1 = c ∧ ConjClasses.mk p.2 = d ∧ p.1 * p.2 = z)).card : ℂ) := by
    have hcard_eq : ((Finset.univ.filter (fun p : G × G =>
        ConjClasses.mk p.1 = c ∧ ConjClasses.mk p.2 = d ∧ p.1 * p.2 = z)).card : ℂ) =
        ∑ x : G, ∑ y : G,
          if ConjClasses.mk x = c ∧ ConjClasses.mk y = d ∧ x * y = z then (1 : ℂ) else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp
    rw [hcard_eq]
    simp only [classSum, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
      one_mul, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ConjClasses.mk x = c
    · simp only [hx, ite_true, true_and]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : ConjClasses.mk y = d <;> by_cases hxy : x * y = z <;> simp [hy, hxy]
    · simp [hx]
  rw [hlhs, classMulCoeff_eq_card_of_mk_eq c d (ConjClasses.mk z) rfl]

end ClassSums

section CentralCharacters

variable {G : Type*} [Group G] [Finite G]

/-- The central character value of a representation `V : FDRep ℂ G` on a conjugacy class `c`:
`ω_V(c) = |c| * χ_V(g) / deg(V)` for any `g ∈ c`. -/
def centralCharacter (V : FDRep ℂ G) (c : ConjClasses G) : ℂ :=
  ((Nat.card c.carrier : ℂ) * V.character (Quotient.out c)) / (Module.finrank ℂ V : ℂ)

omit [Finite G] in
/-- Explicit formula for `centralCharacter V (ConjClasses.mk g)` in terms of `g`. -/
theorem centralCharacter_mk (V : FDRep ℂ G) (g : G) :
    centralCharacter V (ConjClasses.mk g) =
      ((Nat.card (ConjClasses.mk g).carrier : ℂ) * V.character g) / (Module.finrank ℂ V : ℂ) := by
  unfold centralCharacter
  congr 2
  set r := Quotient.out (ConjClasses.mk g)
  have hconj : IsConj r g := ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq (ConjClasses.mk g))
  rw [isConj_iff] at hconj
  obtain ⟨u, hu⟩ := hconj
  rw [← hu]
  exact (V.char_conj r u).symm

omit [Finite G] in
/-- On the trivial conjugacy class `{1}`, `centralCharacter V (ConjClasses.mk 1) = 1`. -/
theorem centralCharacter_one (V : FDRep ℂ G) [Simple V] :
    centralCharacter V (ConjClasses.mk (1 : G)) = 1 := by
  rw [centralCharacter_mk, FDRep.char_one]
  have hcard1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
    have heq : (ConjClasses.mk (1 : G)).carrier = ({1} : Set G) := by
      ext x
      simp [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    rw [heq]
    simp
  have hdim_ne : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_pos_of_simple V).ne'
  rw [hcard1]
  simp [hdim_ne]

/-- Action of a conjugacy class sum on a simple representation `V : FDRep ℂ G`:
by Schur's lemma, `classSum c` acts as scalar multiplication by `centralCharacter V c`. -/
theorem asAlgebraHom_classSum_eq_smul (V : FDRep ℂ G) [Simple V] (c : ConjClasses G) :
    Representation.asAlgebraHom V.ρ (classSum c) = centralCharacter V c • LinearMap.id := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hcomm : ∀ g : G,
      (Representation.asAlgebraHom V.ρ (classSum c)).comp (V.ρ g) =
        (V.ρ g).comp (Representation.asAlgebraHom V.ρ (classSum c)) := by
    intro g
    have hc := Subalgebra.mem_center_iff.mp (classSum_mem_center c) (MonoidAlgebra.single g (1 : ℂ))
    have hmap := congrArg (Representation.asAlgebraHom V.ρ) hc
    simp only [map_mul, Representation.asAlgebraHom_single, one_smul] at hmap
    exact hmap.symm
  obtain ⟨ω, hω⟩ := exists_eq_smul_id_of_comm V _ hcomm
  have htrace := congrArg (LinearMap.trace ℂ V) hω
  have hrhs : LinearMap.trace ℂ V (ω • (LinearMap.id : V →ₗ[ℂ] V)) =
      ω * (Module.finrank ℂ V : ℂ) := by
    rw [map_smul, LinearMap.trace_id, smul_eq_mul]
  have hlhs : LinearMap.trace ℂ V (Representation.asAlgebraHom V.ρ (classSum c)) =
      (Nat.card c.carrier : ℂ) * V.character (Quotient.out c) := by
    simp only [classSum, map_sum, Representation.asAlgebraHom_single, one_smul]
    have hrep : ConjClasses.mk (Quotient.out c) = c := Quotient.out_eq c
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
        LinearMap.trace ℂ V (V.ρ x) = V.character (Quotient.out c) := by
      intro x hx
      have hmk : ConjClasses.mk x = ConjClasses.mk (Quotient.out c) := by
        rw [hrep]
        exact (Finset.mem_filter.mp hx).2
      have hconj : IsConj x (Quotient.out c) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
      rw [isConj_iff] at hconj
      obtain ⟨u, hu⟩ := hconj
      change V.character x = V.character (Quotient.out c)
      rw [← hu]
      exact (V.char_conj x u).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : G => ConjClasses.mk x = c)).card =
        Nat.card c.carrier := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, by
            have hmk : ConjClasses.mk x = c := (Finset.mem_filter.mp hx).2
            rw [← hmk]
            exact ConjClasses.mem_carrier_mk⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ConjClasses.mem_carrier_iff_mk_eq.mp hx⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard]
  rw [hlhs, hrhs] at htrace
  have hdim_ne : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_pos_of_simple V).ne'
  have hω_eq : ω = centralCharacter V c := by
    unfold centralCharacter
    rw [htrace]
    field_simp [hdim_ne]
  rw [← hω_eq]
  exact hω

/-- Structure-constant multiplication identity for central characters:
`ω_V(c) * ω_V(d) = ∑ e, a_{c, d, e} * ω_V(e)`. -/
theorem centralCharacter_mul (V : FDRep ℂ G) [Simple V] (c d : ConjClasses G) :
    letI : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
    centralCharacter V c * centralCharacter V d =
      ∑ e : ConjClasses G, (classMulCoeff c d e : ℂ) * centralCharacter V e := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have h := congrArg (Representation.asAlgebraHom V.ρ) (classSum_mul c d)
  simp only [map_mul, map_sum, map_smul, asAlgebraHom_classSum_eq_smul] at h
  have : Nontrivial V := nontrivial_of_simple V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv_eq := LinearMap.congr_fun h v
  simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    smul_smul, ← Finset.sum_smul] at hv_eq
  exact smul_left_injective ℂ hv hv_eq

/-- **Integrality of Central Characters** (Isaacs, Thm. 3.7):
for every simple `V : FDRep ℂ G` and every conjugacy class `c`, `centralCharacter V c` is an
algebraic integer (`IsIntegral ℤ (centralCharacter V c)`). -/
theorem isIntegral_centralCharacter (V : FDRep ℂ G) [Simple V] (c : ConjClasses G) :
    IsIntegral ℤ (centralCharacter V c) := by
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let M : Submodule ℤ ℂ := Submodule.span ℤ (Set.range (centralCharacter V))
  have hone : (1 : ℂ) ∈ M := by
    rw [← centralCharacter_one V]
    exact Submodule.subset_span ⟨ConjClasses.mk 1, rfl⟩
  have hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, rfl⟩
        rw [centralCharacter_mul V a b]
        refine M.sum_mem fun e _ => ?_
        have hterm : (classMulCoeff a b e : ℂ) * centralCharacter V e =
            (classMulCoeff a b e : ℤ) • centralCharacter V e := by
          simp [zsmul_eq_mul]
        rw [hterm]
        exact M.smul_mem _ (Submodule.subset_span ⟨e, rfl⟩)
      · simp [M.zero_mem]
      · intro y₁ y₂ _ _ ih₁ ih₂
        rw [mul_add]
        exact M.add_mem ih₁ ih₂
      · intro r y₁ _ ih
        rw [zsmul_eq_mul, ← mul_assoc, mul_comm (centralCharacter V a) (r : ℂ), mul_assoc,
          ← zsmul_eq_mul]
        exact M.smul_mem r ih
    · intro y _
      simp [M.zero_mem]
    · intro x₁ x₂ _ _ ih₁ ih₂ y hy
      rw [add_mul]
      exact M.add_mem (ih₁ y hy) (ih₂ y hy)
    · intro r x₁ _ ih y hy
      rw [zsmul_eq_mul, mul_assoc, ← zsmul_eq_mul]
      exact M.smul_mem r (ih y hy)
  let A : Subalgebra ℤ ℂ :=
    { carrier := M
      mul_mem' := fun hx hy => hmul _ hx _ hy
      one_mem' := hone
      add_mem' := fun hx hy => M.add_mem hx hy
      zero_mem' := M.zero_mem
      algebraMap_mem' := fun r => by
        have hr : algebraMap ℤ ℂ r = r • (1 : ℂ) := by simp
        rw [hr]
        exact M.smul_mem r hone }
  have hfg : M.FG := Submodule.fg_span (Set.finite_range (centralCharacter V))
  have hfinA : Module.Finite ℤ A := by
    have hfinM : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hfg
    let e : M ≃ₗ[ℤ] A :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv e
  have hintA : IsIntegral ℤ (⟨centralCharacter V c, Submodule.subset_span ⟨c, rfl⟩⟩ : A) :=
    Algebra.IsIntegral.isIntegral (R := ℤ) _
  exact hintA.map A.val

end CentralCharacters

section RationalIntegralityAndDivisibility

/-- Any rational number that is integral over `ℤ` in `ℂ` is an integer. -/
theorem exists_int_eq_of_isIntegral_rat {q : ℚ} (hq : IsIntegral ℤ (q : ℂ)) :
    ∃ m : ℤ, (m : ℚ) = q := by
  have hq' : IsIntegral ℤ (algebraMap ℚ ℂ q) := by simpa using hq
  have hq_rat : IsIntegral ℤ q := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)).mp hq'
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_rat
  exact ⟨m, by simpa using hm⟩

/-- If `a / b` (viewed in `ℂ`) is an algebraic integer and `b ≠ 0`, then `b ∣ a`. -/
theorem dvd_of_isIntegral_div {a b : ℕ} (hb : b ≠ 0)
    (h : IsIntegral ℤ ((a : ℂ) / (b : ℂ))) : b ∣ a := by
  have hq : IsIntegral ℤ (((a : ℚ) / (b : ℚ) : ℚ) : ℂ) := by
    simpa using h
  obtain ⟨m, hm⟩ := exists_int_eq_of_isIntegral_rat hq
  have hb_rat : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hmul_rat : (m : ℚ) * (b : ℚ) = (a : ℚ) := by
    rw [hm, div_mul_cancel₀ _ hb_rat]
  have hmul_int : m * (b : ℤ) = (a : ℤ) := by
    exact_mod_cast hmul_rat
  have hm_nonneg : 0 ≤ m := by
    by_contra hneg
    push Not at hneg
    have hprod_neg : m * (b : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by omega)
    omega
  refine ⟨m.toNat, ?_⟩
  have hcast : ((b * m.toNat : ℕ) : ℤ) = (a : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hm_nonneg, mul_comm]
    exact hmul_int
  exact (Int.ofNat.inj hcast).symm

/-- **Frobenius–Schur / Burnside Character Degree Divisibility Theorem** (Isaacs, Thm. 3.11):
the degree `Module.finrank ℂ V` of every irreducible complex representation `V` of a finite group
`G` divides the order `Nat.card G`. -/
theorem finrank_dvd_card_group {G : Type*} [Group G] [Finite G] (V : FDRep ℂ G) [Simple V] :
    Module.finrank ℂ V ∣ Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have horth := FDRep.char_orthonormal V V
  simp only [Nonempty.intro (Iso.refl V), ite_true] at horth
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'
  have hsumG : ∑ g : G, V.character g * V.character g⁻¹ = (Nat.card G : ℂ) := by
    have h := congrArg ((Nat.card G : ℂ) * ·) horth
    simpa [← mul_assoc, mul_inv_cancel₀ hG_ne] using h
  have hgroup :
      ∑ g : G, V.character g * V.character g⁻¹ =
        ∑ c : ConjClasses G,
          (Nat.card c.carrier : ℂ) * V.character (Quotient.out c) *
            V.character (Quotient.out c)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hrep : ConjClasses.mk (Quotient.out c) = c := Quotient.out_eq c
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = c),
        V.character x * V.character x⁻¹ =
          V.character (Quotient.out c) * V.character (Quotient.out c)⁻¹ := by
      intro x hx
      have hmk : ConjClasses.mk x = ConjClasses.mk (Quotient.out c) := by
        rw [hrep]
        exact (Finset.mem_filter.mp hx).2
      have hconj : IsConj x (Quotient.out c) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
      rw [isConj_iff] at hconj
      obtain ⟨u, hu⟩ := hconj
      have h1 : V.character x = V.character (Quotient.out c) := by
        rw [← hu]; exact (V.char_conj x u).symm
      have h2 : V.character x⁻¹ = V.character (Quotient.out c)⁻¹ := by
        have hu' : u * x⁻¹ * u⁻¹ = (Quotient.out c)⁻¹ := by rw [← hu]; group
        rw [← hu']; exact (V.char_conj x⁻¹ u).symm
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : G => ConjClasses.mk x = c)).card =
        Nat.card c.carrier := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, by
            have hmk : ConjClasses.mk x = c := (Finset.mem_filter.mp hx).2
            rw [← hmk]
            exact ConjClasses.mem_carrier_mk⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ConjClasses.mem_carrier_iff_mk_eq.mp hx⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard]
    ring
  have hdiv : (Nat.card G : ℂ) / (Module.finrank ℂ V : ℂ) =
      ∑ c : ConjClasses G, centralCharacter V c * V.character (Quotient.out c)⁻¹ := by
    rw [← hsumG, hgroup, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold centralCharacter
    ring
  have hint : IsIntegral ℤ ((Nat.card G : ℂ) / (Module.finrank ℂ V : ℂ)) := by
    rw [hdiv]
    exact IsIntegral.sum (fun c : ConjClasses G =>
        centralCharacter V c * V.character (Quotient.out c)⁻¹) fun c _ =>
      (isIntegral_centralCharacter V c).mul (FDRep.isIntegral_character V (Quotient.out c)⁻¹)
  exact dvd_of_isIntegral_div (finrank_pos_of_simple V).ne' hint

end RationalIntegralityAndDivisibility

end TruthMines.Core.RepresentationTheory.Burnside
