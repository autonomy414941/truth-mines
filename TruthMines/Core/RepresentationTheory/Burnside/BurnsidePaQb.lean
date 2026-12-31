/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.Burnside.CentralCharacters
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Burnside's Prime-Power Conjugacy Class Lemma and Burnside's $p^a q^b$ Solvability Theorem

Building on the complete character theory and central-character integrality of `ClassFunctions`
and `CentralCharacters`, this module proves:

* `isIntegral_div_finrank_of_coprime`: if `gcd(|cl(g)|, deg V) = 1`, then `χ_V(g) / deg V` is
  an algebraic integer.
* `character_eq_zero_or_eq_smul_id_of_coprime` and
  `character_eq_zero_or_norm_eq_finrank_of_coprime` (**Burnside's Coprime Conjugacy Class Lemma**,
  Isaacs, *Character Theory of Finite Groups*, Thm. 3.8): if `gcd(|cl(g)|, deg V) = 1` for a
  simple representation `V`, then either `χ_V(g) = 0` or `V.ρ g` acts as a scalar multiple of the
  identity (equivalently `‖χ_V(g)‖ = deg V`).
* `comm_of_isSimpleGroup_of_card_conjClass_eq_prime_pow` and
  `exists_normal_ne_bot_ne_top_of_card_conjClass_eq_prime_pow` (**Burnside's Non-Simplicity
  Criterion**, Isaacs, Thm. 3.9): a finite simple group containing a nontrivial element whose
  conjugacy class has prime-power cardinality must be abelian.
* `isSolvable_of_card_eq_prime_pow_mul_prime_pow` (**Burnside's $p^a q^b$ Theorem**, Burnside
  1904; Isaacs, Thm. 3.10): every finite group of order `p ^ a * q ^ b` (with `p, q` prime) is
  solvable.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Module Polynomial
open scoped MonoidAlgebra

namespace TruthMines.Core.RepresentationTheory.Burnside

section CoprimeConjugacyClassLemma

variable {G : Type*} [Group G] [Finite G]

/-- If `Nat.Coprime |cl(g)| (finrank ℂ V)` for a simple `V : FDRep ℂ G`, then
`V.character g / finrank ℂ V` is an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_div_finrank_of_coprime (V : FDRep ℂ G) [Simple V] (g : G)
    (hcop : Nat.Coprime (Nat.card (ConjClasses.mk g).carrier) (Module.finrank ℂ V)) :
    IsIntegral ℤ (V.character g / (Module.finrank ℂ V : ℂ)) := by
  set m := Nat.card (ConjClasses.mk g).carrier
  set d := Module.finrank ℂ V
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos_of_simple V).ne'
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m d + (d : ℤ) * Nat.gcdB m d := by
    have h := Nat.gcd_eq_gcd_ab m d
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hbezC : (1 : ℂ) = (m : ℂ) * (Nat.gcdA m d : ℂ) + (d : ℂ) * (Nat.gcdB m d : ℂ) := by
    exact_mod_cast hbez
  have hlin : V.character g / (d : ℂ) =
      (Nat.gcdA m d : ℂ) * centralCharacter V (ConjClasses.mk g) +
        (Nat.gcdB m d : ℂ) * V.character g := by
    rw [centralCharacter_mk]
    calc V.character g / (d : ℂ)
        = (1 : ℂ) * (V.character g / (d : ℂ)) := (one_mul _).symm
      _ = ((m : ℂ) * (Nat.gcdA m d : ℂ) + (d : ℂ) * (Nat.gcdB m d : ℂ)) *
            (V.character g / (d : ℂ)) := by rw [hbezC]
      _ = (Nat.gcdA m d : ℂ) * ((m : ℂ) * V.character g / (d : ℂ)) +
            (Nat.gcdB m d : ℂ) * V.character g := by
          field_simp [hd_ne]
  rw [hlin]
  exact ((isIntegral_intCast (n := Nat.gcdA m d)).mul
      (isIntegral_centralCharacter V (ConjClasses.mk g))).add
    ((isIntegral_intCast (n := Nat.gcdB m d)).mul (FDRep.isIntegral_character V g))

private lemma norm_eq_one_of_isIntegral_avg_roots_of_unity
    {n : ℕ} (hn : 0 < n) {μ : Multiset ℂ} (hμ_pos : 0 < μ.card)
    (hroot : ∀ ζ ∈ μ, ζ ^ n = 1)
    (hint : IsIntegral ℤ (μ.sum / (μ.card : ℂ)))
    (hne : μ.sum / (μ.card : ℂ) ≠ 0) :
    ‖μ.sum / (μ.card : ℂ)‖ = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  set α : ℂ := μ.sum / (μ.card : ℂ)
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) / (n : ℂ)))
  have hζ₀ : IsPrimitiveRoot ζ₀ n :=
    Complex.isPrimitiveRoot_exp_of_coprime 1 n hn.ne' (Nat.coprime_one_left n)
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ₀} : Set ℂ)
  have hζ₀_int : IsIntegral ℚ ζ₀ :=
    IsIntegral.of_pow hn (by rw [hζ₀.pow_eq_one]; exact isIntegral_one)
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hζ₀_int
  have hmem_root : ∀ ζ ∈ μ, ζ ∈ L := by
    intro ζ hζ
    obtain ⟨k, _, rfl⟩ := hζ₀.eq_pow_of_pow_eq_one (hroot ζ hζ)
    exact L.pow_mem (IntermediateField.subset_adjoin ℚ ({ζ₀} : Set ℂ) (Set.mem_singleton ζ₀)) k
  let μL : Multiset L := μ.attach.map fun z => ⟨z.1, hmem_root z.1 z.2⟩
  have hμL_map : μL.map (L.val : L → ℂ) = μ := by
    simp only [μL, Multiset.map_map]
    change (μ.attach.map Subtype.val) = μ
    exact Multiset.attach_map_val μ
  have hμL_card : μL.card = μ.card := by simp [μL]
  let x : L := μL.sum / (μ.card : L)
  have hx_val : (x : ℂ) = α := by
    change L.val (μL.sum / (μ.card : L)) = μ.sum / (μ.card : ℂ)
    rw [map_div₀, map_multiset_sum, map_natCast, hμL_map]
  have hx_ne : x ≠ 0 := fun h0 => hne (by rw [← hx_val, h0]; rfl)
  have hx_int : IsIntegral ℤ x := by
    have hval : IsIntegral ℤ (algebraMap L ℂ x) := by
      change IsIntegral ℤ (x : ℂ)
      rw [hx_val]
      exact hint
    exact (isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := ℂ)).mp hval
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hx_int
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne : Algebra.norm ℚ x ≠ 0 := by
    intro h0
    exact hx_ne ((Algebra.norm_eq_zero_iff (S := L) (R := ℚ)).mp h0)
  have hm_ne : m ≠ 0 := by
    intro h0
    apply hnorm_ne
    rw [← hm, h0, map_zero]
  have hm_ge : (1 : ℝ) ≤ ‖(m : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast this
  have hprod_eq : (m : ℂ) = ∏ σ : L →ₐ[ℚ] ℂ, σ x := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
    have hm_rat : (m : ℚ) = Algebra.norm ℚ x := by simpa using hm
    rw [← hm_rat] at h1
    simpa using h1
  have hσ_le : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ 1 := by
    intro σ
    have hσx : σ x = (μL.map σ).sum / (μ.card : ℂ) := by
      simp only [x, map_div₀, map_multiset_sum, map_natCast]
    rw [hσx, norm_div, Complex.norm_natCast]
    have hsum_le : ‖(μL.map σ).sum‖ ≤ (μ.card : ℝ) := by
      have h1 := _root_.norm_multiset_sum_le (μL.map σ)
      have hmap_one : (μL.map σ).map norm = Multiset.replicate μ.card (1 : ℝ) := by
        rw [Multiset.map_map]
        have hall : ∀ y ∈ μL, ‖σ y‖ = 1 := by
          intro y hy
          have hyval : (y : ℂ) ∈ μ := by
            rw [← hμL_map]
            exact Multiset.mem_map_of_mem _ hy
          have hypow : y ^ n = 1 := by
            apply Subtype.ext
            change (y : ℂ) ^ n = 1
            exact hroot _ hyval
          have hσpow : (σ y) ^ n = 1 := by
            rw [← map_pow, hypow, map_one]
          exact Complex.norm_eq_one_of_pow_eq_one hσpow hn.ne'
        have hconst : Multiset.map (norm ∘ σ) μL = Multiset.map (fun _ => (1 : ℝ)) μL :=
          Multiset.map_congr rfl fun y hy => hall y hy
        rw [hconst, Multiset.map_const', hμL_card]
      rw [hmap_one, Multiset.sum_replicate, nsmul_eq_mul, mul_one] at h1
      exact h1
    have hcard_pos : (0 : ℝ) < (μ.card : ℝ) := Nat.cast_pos.mpr hμ_pos
    exact (div_le_one hcard_pos).mpr hsum_le
  have hprod_norm : (1 : ℝ) ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ := by
    rw [← norm_prod, ← hprod_eq]
    exact hm_ge
  classical
  let σ₀ : L →ₐ[ℚ] ℂ := L.val
  have hprod_split : ∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ =
      ‖σ₀ x‖ * ∏ σ ∈ Finset.univ.erase σ₀, ‖σ x‖ :=
    (Finset.mul_prod_erase Finset.univ (fun σ : L →ₐ[ℚ] ℂ => ‖σ x‖) (Finset.mem_univ σ₀)).symm
  have herase_le : ∏ σ ∈ Finset.univ.erase σ₀, ‖σ x‖ ≤ 1 := by
    have hgen : ∀ s : Finset (L →ₐ[ℚ] ℂ), ∏ σ ∈ s, ‖σ x‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha]
        calc ‖a x‖ * ∏ σ ∈ t, ‖σ x‖ ≤ 1 * 1 :=
              mul_le_mul (hσ_le a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    exact hgen _
  have hge : 1 ≤ ‖σ₀ x‖ := by
    calc (1 : ℝ) ≤ ∏ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ := hprod_norm
      _ = ‖σ₀ x‖ * ∏ σ ∈ Finset.univ.erase σ₀, ‖σ x‖ := hprod_split
      _ ≤ ‖σ₀ x‖ * 1 := mul_le_mul_of_nonneg_left herase_le (norm_nonneg _)
      _ = ‖σ₀ x‖ := mul_one _
  have hle : ‖σ₀ x‖ ≤ 1 := hσ_le σ₀
  have hσ₀_val : σ₀ x = α := hx_val
  rw [← hσ₀_val]
  exact le_antisymm hle hge

private lemma multiset_eq_of_le_of_sum_eq {s : Multiset ℝ} {c : ℝ}
    (hle : ∀ r ∈ s, r ≤ c) (hsum : s.sum = (s.card : ℝ) * c) :
    ∀ r ∈ s, r = c := by
  induction s using Multiset.induction_on with
  | empty => intro _ h; exact (Multiset.notMem_zero _ h).elim
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hsum
    have ha_le : a ≤ c := hle a (Multiset.mem_cons_self a t)
    have ht_le : ∀ r ∈ t, r ≤ c := fun r hr => hle r (Multiset.mem_cons_of_mem hr)
    have ht_sum_le : t.sum ≤ (t.card : ℝ) * c := by
      have : ∀ u : Multiset ℝ, (∀ r ∈ u, r ≤ c) → u.sum ≤ (u.card : ℝ) * c := by
        intro u
        induction u using Multiset.induction_on with
        | empty => intro _; simp
        | cons x v ihv =>
          intro hxv
          simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          have hx := hxv x (Multiset.mem_cons_self x v)
          have hv := ihv (fun r hr => hxv r (Multiset.mem_cons_of_mem hr))
          linarith
      exact this t ht_le
    have ha_eq : a = c := by linarith
    have ht_sum_eq : t.sum = (t.card : ℝ) * c := by linarith
    intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | hrt
    · exact ha_eq
    · exact ih ht_le ht_sum_eq r hrt

private lemma all_eq_of_norm_avg_eq_one {μ : Multiset ℂ} (hμ_pos : 0 < μ.card)
    (hnorm : ∀ ζ ∈ μ, ‖ζ‖ = 1) (havg : ‖μ.sum / (μ.card : ℂ)‖ = 1) :
    ∀ ζ ∈ μ, ζ = μ.sum / (μ.card : ℂ) := by
  set α : ℂ := μ.sum / (μ.card : ℂ)
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at havg
    norm_num at havg
  have hcard_ne : (μ.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hμ_pos.ne'
  have hle : ∀ r ∈ μ.map (fun ζ => (α⁻¹ * ζ).re), r ≤ 1 := by
    intro r hr
    obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hr
    calc (α⁻¹ * ζ).re ≤ ‖α⁻¹ * ζ‖ := Complex.re_le_norm _
      _ = ‖α‖⁻¹ * ‖ζ‖ := by rw [norm_mul, norm_inv]
      _ = 1 := by rw [havg, hnorm ζ hζ]; norm_num
  have hsum : (μ.map (fun ζ => (α⁻¹ * ζ).re)).sum =
      ((μ.map (fun ζ => (α⁻¹ * ζ).re)).card : ℝ) * 1 := by
    rw [Multiset.card_map, mul_one]
    have hre_sum : ∀ s : Multiset ℂ,
        (s.map (fun ζ => (α⁻¹ * ζ).re)).sum = (s.map (fun ζ => α⁻¹ * ζ)).sum.re := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
          Complex.add_re, ih]
    have hmul_sum : ∀ s : Multiset ℂ, (s.map (fun ζ => α⁻¹ * ζ)).sum = α⁻¹ * s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih => simp [ih, mul_add]
    rw [hre_sum μ, hmul_sum μ]
    have hsum_ne : μ.sum ≠ 0 := fun h0 => hα_ne (by simp [α, h0])
    have hprod : α⁻¹ * μ.sum = (μ.card : ℂ) := by
      simp only [α]
      field_simp [hcard_ne, hsum_ne]
    rw [hprod]
    simp
  have hall_re : ∀ ζ ∈ μ, (α⁻¹ * ζ).re = 1 := fun ζ hζ =>
    multiset_eq_of_le_of_sum_eq hle hsum _ (Multiset.mem_map_of_mem _ hζ)
  intro ζ hζ
  set u := α⁻¹ * ζ
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_mul, norm_inv, havg, hnorm ζ hζ]
    norm_num
  have hu_re : u.re = 1 := hall_re ζ hζ
  have hu_nsq : u.re * u.re + u.im * u.im = 1 := by
    have h1 : Complex.normSq u = ‖u‖ ^ 2 := (Complex.sq_norm u).symm
    rw [Complex.normSq_apply, hu_norm] at h1
    linarith
  have hu_im : u.im = 0 := by nlinarith
  have hu_eq : u = 1 := Complex.ext hu_re hu_im
  calc ζ = α * u := by simp only [u]; rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
    _ = α * 1 := by rw [hu_eq]
    _ = α := mul_one α

private lemma eq_smul_id_of_pow_eq_one_of_charpoly_eq_pow {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {f : V →ₗ[ℂ] V} {n d : ℕ} (hn : 0 < n) {α : ℂ}
    (hfn : f ^ n = 1) (hαn : α ^ n = 1) (hcp : f.charpoly = (X - C α) ^ d) :
    f = α • LinearMap.id := by
  have hdvd : X - C α ∣ (X : ℂ[X]) ^ n - 1 := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp [hαn]
  obtain ⟨Q, hQ⟩ := hdvd
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hαn
    exact zero_ne_one hαn
  have hQ_eval : Q.eval α ≠ 0 := by
    have hderiv := congrArg Polynomial.derivative hQ
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C,
      one_mul] at hderiv
    have hev := congrArg (Polynomial.eval α) hderiv
    simp only [Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
      sub_self, zero_mul, add_zero] at hev
    rw [← hev]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hα_ne)
  have hnot_dvd : ¬ (X - C α ∣ Q) := by
    intro hdiv
    exact hQ_eval (Polynomial.dvd_iff_isRoot.mp hdiv)
  have hcop : IsCoprime (X - C α) Q :=
    (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr hnot_dvd
  obtain ⟨A, B, hAB⟩ := hcop.pow_left (m := d)
  have hpoly : A * (X - C α) ^ d * (X - C α) + B * ((X : ℂ[X]) ^ n - 1) = X - C α := by
    calc A * (X - C α) ^ d * (X - C α) + B * ((X : ℂ[X]) ^ n - 1)
        = (A * (X - C α) ^ d + B * Q) * (X - C α) := by rw [hQ]; ring
      _ = 1 * (X - C α) := by rw [hAB]
      _ = X - C α := one_mul _
  have haeval := congrArg (Polynomial.aeval f) hpoly
  have hcp0 : Polynomial.aeval f ((X - C α) ^ d) = 0 := by
    rw [← hcp]
    exact LinearMap.aeval_self_charpoly f
  have hpow0 : Polynomial.aeval f ((X : ℂ[X]) ^ n - 1) = 0 := by
    simp [hfn]
  simp only [map_add, map_mul, hcp0, hpow0, mul_zero, zero_mul, add_zero, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C] at haeval
  have hsub0 : f - α • LinearMap.id = 0 := by
    change f - α • (1 : Module.End ℂ V) = 0
    simpa [Algebra.algebraMap_eq_smul_one] using haeval.symm
  exact sub_eq_zero.mp hsub0

/-- **Burnside's Coprime Conjugacy Class Lemma** (Isaacs, Thm. 3.8):
if `V : FDRep ℂ G` is simple and `Nat.Coprime |cl(g)| (finrank ℂ V)`, then either
`V.character g = 0` or `V.ρ g` is a scalar multiple of the identity. -/
theorem character_eq_zero_or_eq_smul_id_of_coprime (V : FDRep ℂ G) [Simple V] (g : G)
    (hcop : Nat.Coprime (Nat.card (ConjClasses.mk g).carrier) (Module.finrank ℂ V)) :
    V.character g = 0 ∨ ∃ c : ℂ, V.ρ g = c • LinearMap.id := by
  by_cases hχ0 : V.character g = 0
  · exact Or.inl hχ0
  right
  set d := Module.finrank ℂ V
  have hd_pos : 0 < d := finrank_pos_of_simple V
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  set n := orderOf g
  have hn_pos : 0 < n := orderOf_pos g
  have hfn : (V.ρ g) ^ n = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  set μ : Multiset ℂ := (V.ρ g).charpoly.roots
  have hsplits : (V.ρ g).charpoly.Splits := IsAlgClosed.splits _
  have hdeg : (V.ρ g).charpoly.natDegree = d := LinearMap.charpoly_natDegree _
  have hμ_card : μ.card = d := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplits] at hdeg
    exact hdeg
  have htr : V.character g = μ.sum := by
    change LinearMap.trace ℂ V (V.ρ g) = _
    exact Module.End.trace_eq_sum_roots_charpoly_of_splits hsplits
  have hroot : ∀ ζ ∈ μ, ζ ^ n = 1 := by
    intro ζ hζ
    have heig : Module.End.HasEigenvalue (V.ρ g) ζ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly ..).mpr (Polynomial.isRoot_of_mem_roots hζ)
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hpow := hv.pow_apply n
    rw [hfn] at hpow
    exact smul_left_injective ℂ hv.2 (by simpa using hpow.symm)
  have hint : IsIntegral ℤ (μ.sum / (μ.card : ℂ)) := by
    rw [← htr, hμ_card]
    exact isIntegral_div_finrank_of_coprime V g hcop
  have hne : μ.sum / (μ.card : ℂ) ≠ 0 := by
    rw [← htr, hμ_card]
    exact div_ne_zero hχ0 hd_ne
  have hμ_pos : 0 < μ.card := hμ_card.symm ▸ hd_pos
  have havg1 : ‖μ.sum / (μ.card : ℂ)‖ = 1 :=
    norm_eq_one_of_isIntegral_avg_roots_of_unity hn_pos hμ_pos hroot hint hne
  have hnorm1 : ∀ ζ ∈ μ, ‖ζ‖ = 1 := fun ζ hζ => Complex.norm_eq_one_of_pow_eq_one (hroot ζ hζ) hn_pos.ne'
  set α : ℂ := μ.sum / (μ.card : ℂ)
  have hall_eq : ∀ ζ ∈ μ, ζ = α := all_eq_of_norm_avg_eq_one hμ_pos hnorm1 havg1
  have hα_mem : α ∈ μ := by
    obtain ⟨ζ, hζ⟩ := Multiset.card_pos_iff_exists_mem.mp hμ_pos
    exact hall_eq ζ hζ ▸ hζ
  have hαn : α ^ n = 1 := hroot α hα_mem
  have hμ_eq : μ = Multiset.replicate d α := by
    rw [← hμ_card]
    exact Multiset.eq_replicate.mpr ⟨rfl, hall_eq⟩
  have hcp : (V.ρ g).charpoly = (X - C α) ^ d := by
    have hfac := Polynomial.Splits.eq_prod_roots_of_monic hsplits (LinearMap.charpoly_monic (V.ρ g))
    rw [hfac]
    change (μ.map fun a => X - C a).prod = (X - C α) ^ d
    rw [hμ_eq, Multiset.map_replicate, Multiset.prod_replicate]
  exact ⟨α, eq_smul_id_of_pow_eq_one_of_charpoly_eq_pow hn_pos hfn hαn hcp⟩

/-- Norm form of Burnside's coprime conjugacy class lemma (Isaacs, Thm. 3.8):
if `Nat.Coprime |cl(g)| (finrank ℂ V)` for a simple `V : FDRep ℂ G`, then either
`V.character g = 0` or `‖V.character g‖ = finrank ℂ V`. -/
theorem character_eq_zero_or_norm_eq_finrank_of_coprime (V : FDRep ℂ G) [Simple V] (g : G)
    (hcop : Nat.Coprime (Nat.card (ConjClasses.mk g).carrier) (Module.finrank ℂ V)) :
    V.character g = 0 ∨ ‖V.character g‖ = (Module.finrank ℂ V : ℝ) := by
  rcases character_eq_zero_or_eq_smul_id_of_coprime V g hcop with h0 | ⟨c, hc⟩
  · exact Or.inl h0
  · right
    have htr : V.character g = c * (Module.finrank ℂ V : ℂ) := by
      change LinearMap.trace ℂ V (V.ρ g) = _
      rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul]
    have hcn : c ^ orderOf g = 1 := by
      have : Nontrivial V := nontrivial_of_simple V
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have h1 : ((V.ρ g) ^ orderOf g) v = v := by
        rw [← map_pow, pow_orderOf_eq_one, map_one]; rfl
      have h2 : ((V.ρ g) ^ orderOf g) v = (c ^ orderOf g) • v := by
        rw [hc]
        clear h1 htr hc hcop
        induction orderOf g with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, ih, LinearMap.smul_apply, LinearMap.id_apply,
            smul_smul, pow_succ']
      exact smul_left_injective ℂ hv (by simpa [h2] using h1)
    have hcnorm : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hcn (orderOf_pos g).ne'
    rw [htr, norm_mul, hcnorm, one_mul, Complex.norm_natCast]

end CoprimeConjugacyClassLemma

section NonSimplicityAndBurnsidePaQb

/-- The subgroup of elements of `G` acting as scalars on a representation `V : FDRep ℂ G`. -/
private def scalarSubgroup {G : Type*} [Group G] (V : FDRep ℂ G) : Subgroup G where
  carrier := { x : G | ∃ c : ℂ, V.ρ x = c • LinearMap.id }
  one_mem' := ⟨1, by rw [map_one, one_smul]; rfl⟩
  mul_mem' := by
    rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
    refine ⟨ca * cb, ?_⟩
    ext v
    simp [map_mul, ha, hb, smul_smul, mul_comm]
  inv_mem' := by
    rintro a ⟨ca, ha⟩
    by_cases hca : ca = 0
    · refine ⟨0, ?_⟩
      ext v
      have h1 : V.ρ a (V.ρ a⁻¹ v) = v := by
        have hmul : V.ρ a * V.ρ a⁻¹ = LinearMap.id := by
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
        exact LinearMap.congr_fun hmul v
      rw [ha, hca, zero_smul, LinearMap.zero_apply] at h1
      have hv0 : v = 0 := h1.symm
      simp [hv0]
    · refine ⟨ca⁻¹, ?_⟩
      ext v
      have h1 : V.ρ a (V.ρ a⁻¹ v) = v := by
        have hmul : V.ρ a * V.ρ a⁻¹ = LinearMap.id := by
          rw [← map_mul, mul_inv_cancel, map_one]; rfl
        exact LinearMap.congr_fun hmul v
      rw [ha, LinearMap.smul_apply, LinearMap.id_apply] at h1
      calc V.ρ a⁻¹ v = ca⁻¹ • (ca • V.ρ a⁻¹ v) := by rw [smul_smul, inv_mul_cancel₀ hca, one_smul]
        _ = ca⁻¹ • v := by rw [h1]

private instance scalarSubgroup_normal {G : Type*} [Group G] (V : FDRep ℂ G) :
    (scalarSubgroup V).Normal where
  conj_mem := by
    rintro x ⟨c, hx⟩ h
    refine ⟨c, ?_⟩
    ext v
    have hmul : V.ρ (h * x * h⁻¹) v = V.ρ h (V.ρ x (V.ρ h⁻¹ v)) := by
      simp [map_mul]
    rw [hmul, hx, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    have hhh : V.ρ h (V.ρ h⁻¹ v) = v := by
      have hm : V.ρ h * V.ρ h⁻¹ = LinearMap.id := by
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      exact LinearMap.congr_fun hm v
    rw [hhh, LinearMap.smul_apply, LinearMap.id_apply]

/-- **Burnside's Non-Simplicity Criterion** (Isaacs, Thm. 3.9):
if a finite simple group `G` contains a nontrivial element `g ≠ 1` whose conjugacy class has
prime-power cardinality `p ^ k` (`p.Prime`), then `G` is abelian. -/
theorem comm_of_isSimpleGroup_of_card_conjClass_eq_prime_pow
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] {g : G} (hg : g ≠ 1)
    {p k : ℕ} (hp : p.Prime) (hcard : Nat.card (ConjClasses.mk g).carrier = p ^ k) :
    ∀ a b : G, a * b = b * a := by
  by_contra hnonab
  let S := completeIrrSystem G
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := S.existsUnique_iso_trivialRep
  have htriv_char : ∀ x : G, (S.rep i₀).character x = 1 := fun x => by
    obtain ⟨φ⟩ := hi₀
    rw [congrFun (FDRep.char_iso φ) x, character_trivialRep]
  have htriv_dim : Module.finrank ℂ (S.rep i₀) = 1 := by
    obtain ⟨φ⟩ := hi₀
    have h1 := congrFun (FDRep.char_iso φ) 1
    rw [FDRep.char_one, character_trivialRep] at h1
    exact_mod_cast h1
  have hscalar_imp_triv : ∀ (V : FDRep ℂ G) [Simple V],
      (∃ c : ℂ, V.ρ g = c • LinearMap.id) → Nonempty (V ≅ trivialRep G) := by
    intro V _ hsc
    have hne_bot : scalarSubgroup V ≠ ⊥ := by
      intro hbot
      have : g ∈ (⊥ : Subgroup G) := hbot ▸ hsc
      exact hg (Subgroup.mem_bot.mp this)
    have htop : scalarSubgroup V = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal (scalarSubgroup V)).resolve_left hne_bot
    have hall_sc : ∀ x : G, ∃ c : ℂ, V.ρ x = c • LinearMap.id := fun x => by
      have hx : x ∈ scalarSubgroup V := htop ▸ Subgroup.mem_top x
      exact hx
    have : Nontrivial V := nontrivial_of_simple V
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let cFun : G → ℂ := fun x => Classical.choose (hall_sc x)
    have hcFun : ∀ x : G, V.ρ x = cFun x • LinearMap.id := fun x =>
      Classical.choose_spec (hall_sc x)
    let χ : G →* ℂˣ :=
      { toFun := fun x =>
          { val := cFun x
            inv := cFun x⁻¹
            val_inv := by
              have h1 : (V.ρ x * V.ρ x⁻¹) v₀ = v₀ := by
                rw [← map_mul, mul_inv_cancel, map_one]; rfl
              rw [hcFun x, hcFun x⁻¹] at h1
              simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
                smul_smul] at h1
              exact smul_left_injective ℂ hv₀ (by simpa using h1)
            inv_val := by
              have h1 : (V.ρ x⁻¹ * V.ρ x) v₀ = v₀ := by
                rw [← map_mul, inv_mul_cancel, map_one]; rfl
              rw [hcFun x⁻¹, hcFun x] at h1
              simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
                smul_smul] at h1
              exact smul_left_injective ℂ hv₀ (by simpa using h1) }
        map_one' := by
          apply Units.ext
          have h1 : V.ρ 1 v₀ = v₀ := by simp
          rw [hcFun 1, LinearMap.smul_apply, LinearMap.id_apply] at h1
          exact smul_left_injective ℂ hv₀ (by simpa using h1)
        map_mul' := fun a b => by
          apply Units.ext
          have h1 : V.ρ (a * b) v₀ = (V.ρ a * V.ρ b) v₀ := by rw [map_mul]
          rw [hcFun (a * b), hcFun a, hcFun b] at h1
          simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
            smul_smul] at h1
          exact smul_left_injective ℂ hv₀ h1 }
    have hker_ne_bot : χ.ker ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective χ := (MonoidHom.ker_eq_bot_iff χ).mp hbot
      apply hnonab
      intro a b
      exact hinj (by rw [map_mul, map_mul, mul_comm])
    have hker_top : χ.ker = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal χ.ker).resolve_left hker_ne_bot
    refine nonempty_iso_trivialRep_of_eq_id V fun x => ?_
    have hx : χ x = 1 := by
      have : x ∈ χ.ker := hker_top ▸ Subgroup.mem_top x
      exact MonoidHom.mem_ker.mp this
    have hc1 : cFun x = 1 := congrArg Units.val hx
    rw [hcFun x, hc1, one_smul]
  have hdvd_or_zero : ∀ i : Fin S.numIrr, i ≠ i₀ →
      (S.rep i).character g = 0 ∨ p ∣ Module.finrank ℂ (S.rep i) := by
    intro i hi
    by_cases hp_dvd : p ∣ Module.finrank ℂ (S.rep i)
    · exact Or.inr hp_dvd
    · left
      have hcop_p : Nat.Coprime p (Module.finrank ℂ (S.rep i)) :=
        hp.coprime_iff_not_dvd.mpr hp_dvd
      have hcop : Nat.Coprime (Nat.card (ConjClasses.mk g).carrier) (Module.finrank ℂ (S.rep i)) := by
        rw [hcard]
        exact hcop_p.pow_left k
      rcases character_eq_zero_or_eq_smul_id_of_coprime (S.rep i) g hcop with h0 | hsc
      · exact h0
      · exfalso
        exact hi (hi₀_uniq i (hscalar_imp_triv (S.rep i) hsc))
  have hcol := sum_deg_mul_character_eq_zero S hg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), htriv_dim, htriv_char g, Nat.cast_one,
    mul_one] at hcol
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let term : Fin S.numIrr → ℂ := fun i =>
    if _ : p ∣ Module.finrank ℂ (S.rep i) then
      ((Module.finrank ℂ (S.rep i) / p : ℕ) : ℂ) * (S.rep i).character g
    else 0
  have hsum_eq : ∑ i ∈ Finset.univ.erase i₀,
      (Module.finrank ℂ (S.rep i) : ℂ) * (S.rep i).character g =
      (p : ℂ) * ∑ i ∈ Finset.univ.erase i₀, term i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hpd : p ∣ Module.finrank ℂ (S.rep i)
    · simp only [term, hpd, dite_true, ← mul_assoc]
      congr 1
      exact_mod_cast (Nat.mul_div_cancel' hpd).symm
    · have h0 : (S.rep i).character g = 0 := (hdvd_or_zero i hi_ne).resolve_right hpd
      simp [term, h0]
  rw [hsum_eq] at hcol
  have hdiv_eq : ((1 : ℕ) : ℂ) / (p : ℂ) = -(∑ i ∈ Finset.univ.erase i₀, term i) := by
    have h1 : (p : ℂ) * (-(∑ i ∈ Finset.univ.erase i₀, term i)) = 1 := by
      linear_combination -hcol
    rw [Nat.cast_one]
    exact eq_of_sub_eq_zero (by
      apply mul_left_cancel₀ hp_ne
      rw [mul_zero, mul_sub, mul_div_cancel₀ _ hp_ne, h1, sub_self])
  have hint_sum : IsIntegral ℤ (∑ i ∈ Finset.univ.erase i₀, term i) := by
    refine IsIntegral.sum term fun i _ => ?_
    by_cases hpd : p ∣ Module.finrank ℂ (S.rep i)
    · simp only [term, hpd, dite_true]
      exact (isIntegral_natCast (R := ℤ) (Module.finrank ℂ (S.rep i) / p)).mul
        (FDRep.isIntegral_character (S.rep i) g)
    · simp only [term, hpd, dite_false]
      exact isIntegral_zero
  have hint_inv : IsIntegral ℤ (((1 : ℕ) : ℂ) / (p : ℂ)) := by
    rw [hdiv_eq]
    exact hint_sum.neg
  have hp_dvd_1 : p ∣ 1 := dvd_of_isIntegral_div hp.ne_zero hint_inv
  exact hp.not_dvd_one hp_dvd_1

/-- Contrapositive form of Burnside's non-simplicity criterion (Isaacs, Thm. 3.9):
a finite nonabelian group containing a nontrivial element with prime-power conjugacy class size
has a proper nontrivial normal subgroup. -/
theorem exists_normal_ne_bot_ne_top_of_card_conjClass_eq_prime_pow
    {G : Type*} [Group G] [Finite G] (hnonab : ¬ ∀ a b : G, a * b = b * a)
    {g : G} (hg : g ≠ 1) {p k : ℕ} (hp : p.Prime)
    (hcard : Nat.card (ConjClasses.mk g).carrier = p ^ k) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
  by_contra hno
  push Not at hno
  have : Nontrivial G := ⟨⟨g, 1, hg⟩⟩
  have : IsSimpleGroup G :=
    { eq_bot_or_eq_top_of_normal := fun H hH => by
        by_cases hb : H = ⊥
        · exact Or.inl hb
        · exact Or.inr (hno H hH hb) }
  exact hnonab (comm_of_isSimpleGroup_of_card_conjClass_eq_prime_pow hg hp hcard)

private lemma dvd_prime_pow_mul_prime_pow {d p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p ^ a * q ^ b) : ∃ a' b', d = p ^ a' * q ^ b' := by
  by_cases hpq : p = q
  · subst hpq
    rw [← pow_add] at hd
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact ⟨k, 0, by simp⟩
  · have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
      ((Nat.coprime_primes hp hq).mpr hpq).pow a b
    have hmul : Nat.gcd d (p ^ a) * Nat.gcd d (q ^ b) = d := by
      have h1 := hcop.gcd_mul d
      rw [Nat.gcd_eq_left hd] at h1
      exact h1.symm
    obtain ⟨a', _, ha'⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p ^ a))
    obtain ⟨b', _, hb'⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right d (q ^ b))
    exact ⟨a', b', by rw [← hmul, ha', hb']⟩

private theorem isSolvable_of_card_eq_aux :
    ∀ (n : ℕ) {G : Type*} [Group G] [Finite G] {p q : ℕ},
      p.Prime → q.Prime → ∀ {a b : ℕ}, Nat.card G = n → n = p ^ a * q ^ b → Group.IsSolvable G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ p q hp hq a b hcard hn
    by_cases hsub : Subsingleton G
    · exact Group.isSolvable_of_comm fun a b => Subsingleton.elim _ _
    have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    by_cases hexN : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
    · obtain ⟨N, hN_norm, hN_bot, hN_top⟩ := hexN
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      have hQ_pos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
      have hlag : Nat.card (G ⧸ N) * Nat.card N = Nat.card G :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup N |>.symm
      have hN_ne_one : Nat.card N ≠ 1 := by
        intro h1
        apply hN_bot
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        have hsubN : Subsingleton N := Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) (1 : N))
      have hQ_ne_one : Nat.card (G ⧸ N) ≠ 1 := by
        intro h1
        apply hN_top
        rw [eq_top_iff]
        intro x _
        have hsubQ : Subsingleton (G ⧸ N) := Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        have hq1 : (x : G ⧸ N) = (1 : G ⧸ N) := Subsingleton.elim _ _
        exact (QuotientGroup.eq_one_iff x).mp hq1
      have hN_lt : Nat.card N < n := by
        rw [← hcard, ← hlag]
        exact lt_mul_of_one_lt_left hN_pos (by omega)
      have hQ_lt : Nat.card (G ⧸ N) < n := by
        rw [← hcard, ← hlag]
        exact lt_mul_of_one_lt_right hQ_pos (by omega)
      have hN_dvd : Nat.card N ∣ p ^ a * q ^ b := ⟨Nat.card (G ⧸ N), by rw [← hn, ← hcard, ← hlag, mul_comm]⟩
      have hQ_dvd : Nat.card (G ⧸ N) ∣ p ^ a * q ^ b := ⟨Nat.card N, by rw [← hn, ← hcard, ← hlag]⟩
      obtain ⟨a₁, b₁, hN_eq⟩ := dvd_prime_pow_mul_prime_pow hp hq hN_dvd
      obtain ⟨a₂, b₂, hQ_eq⟩ := dvd_prime_pow_mul_prime_pow hp hq hQ_dvd
      have hsolvN : Group.IsSolvable N := ih (Nat.card N) hN_lt hp hq rfl hN_eq
      have hsolvQ : Group.IsSolvable (G ⧸ N) := ih (Nat.card (G ⧸ N)) hQ_lt hp hq rfl hQ_eq
      exact Group.isSolvable_of_subgroup_quotient N
    · push Not at hexN
      have : IsSimpleGroup G :=
        { eq_bot_or_eq_top_of_normal := fun H hH => by
            by_cases hb : H = ⊥
            · exact Or.inl hb
            · exact Or.inr (hexN H hH hb) }
      have hG_eq : Nat.card G = p ^ a * q ^ b := hcard.trans hn
      by_cases hpq : p = q
      · subst hpq
        have : Fact p.Prime := ⟨hp⟩
        have hpg : IsPGroup p G := IsPGroup.of_card (by rw [hG_eq, ← pow_add])
        have hcent_nt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
        have hcent_ne_bot : Subgroup.center G ≠ ⊥ :=
          (Subgroup.nontrivial_iff_ne_bot _).mp hcent_nt
        have hcent_top : Subgroup.center G = ⊤ :=
          (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left hcent_ne_bot
        exact Group.isSolvable_of_comm fun x y => by
          have hx : x ∈ Subgroup.center G := hcent_top ▸ Subgroup.mem_top x
          exact (Subgroup.mem_center_iff.mp hx y).symm
      · by_cases ha0 : a = 0
        · subst ha0
          have : Fact q.Prime := ⟨hq⟩
          have hqg : IsPGroup q G := IsPGroup.of_card (by simpa using hG_eq)
          have hcent_nt : Nontrivial (Subgroup.center G) := hqg.center_nontrivial
          have hcent_ne_bot : Subgroup.center G ≠ ⊥ :=
            (Subgroup.nontrivial_iff_ne_bot _).mp hcent_nt
          have hcent_top : Subgroup.center G = ⊤ :=
            (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left hcent_ne_bot
          exact Group.isSolvable_of_comm fun x y => by
            have hx : x ∈ Subgroup.center G := hcent_top ▸ Subgroup.mem_top x
            exact (Subgroup.mem_center_iff.mp hx y).symm
        · by_cases hb0 : b = 0
          · subst hb0
            have : Fact p.Prime := ⟨hp⟩
            have hpg : IsPGroup p G := IsPGroup.of_card (by simpa using hG_eq)
            have hcent_nt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
            have hcent_ne_bot : Subgroup.center G ≠ ⊥ :=
              (Subgroup.nontrivial_iff_ne_bot _).mp hcent_nt
            have hcent_top : Subgroup.center G = ⊤ :=
              (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left hcent_ne_bot
            exact Group.isSolvable_of_comm fun x y => by
              have hx : x ∈ Subgroup.center G := hcent_top ▸ Subgroup.mem_top x
              exact (Subgroup.mem_center_iff.mp hx y).symm
          · have : Fact q.Prime := ⟨hq⟩
            obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
            have hQ_card : Nat.card (Q : Subgroup G) = q ^ b := by
              rw [Q.card_eq_multiplicity, hG_eq]
              have hfac : (p ^ a * q ^ b).factorization q = b := by
                rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
                  Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
                  Finsupp.single_eq_of_ne (Ne.symm hpq), Finsupp.single_eq_same, zero_add]
              rw [hfac]
            have hQ_nt : Nontrivial (Q : Subgroup G) := by
              have hgt : 1 < Nat.card (Q : Subgroup G) := by
                rw [hQ_card]
                exact one_lt_pow₀ hq.one_lt hb0
              exact Finite.one_lt_card_iff_nontrivial.mp hgt
            have hcentQ_nt : Nontrivial (Subgroup.center (Q : Subgroup G)) :=
              Q.isPGroup'.center_nontrivial
            obtain ⟨⟨⟨g, hgQ⟩, hg_cent⟩, hg_ne1⟩ := exists_ne (1 : Subgroup.center (Q : Subgroup G))
            have hg_ne : g ≠ 1 := fun h1 => hg_ne1 (Subtype.ext (Subtype.ext h1))
            have hQ_le_cent : (Q : Subgroup G) ≤ Subgroup.centralizer ({g} : Set G) := by
              intro x hxQ
              rw [Subgroup.mem_centralizer_iff]
              intro m hm
              rw [Set.mem_singleton_iff.mp hm]
              have hcomm := Subgroup.mem_center_iff.mp hg_cent ⟨x, hxQ⟩
              exact (congrArg Subtype.val hcomm).symm
            have hdvd_idx : Nat.card (ConjClasses.mk g).carrier ∣ p ^ a := by
              have hQ_mul : Nat.card (Q : Subgroup G) * (Q : Subgroup G).index = Nat.card G :=
                Subgroup.card_mul_index (Q : Subgroup G)
              have hQ_idx : (Q : Subgroup G).index = p ^ a := by
                rw [hQ_card, hG_eq] at hQ_mul
                exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos b) (by linarith)
              have hC_mul : Nat.card (Subgroup.centralizer ({g} : Set G)) *
                  (Subgroup.centralizer ({g} : Set G)).index = Nat.card G :=
                Subgroup.card_mul_index _
              have horb := card_conjClass_mul_card_centralizer g
              have hcl_eq_idx : Nat.card (ConjClasses.mk g).carrier =
                  (Subgroup.centralizer ({g} : Set G)).index := by
                have hposC : 0 < Nat.card (Subgroup.centralizer ({g} : Set G)) := Nat.card_pos
                exact Nat.eq_of_mul_eq_mul_right hposC (by linarith)
              rw [hcl_eq_idx, ← hQ_idx]
              exact Subgroup.index_dvd_of_le hQ_le_cent
            obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd_idx
            exact Group.isSolvable_of_comm
              (comm_of_isSimpleGroup_of_card_conjClass_eq_prime_pow hg_ne hp hk)

/-- **Burnside's $p^a q^b$ Solvability Theorem** (Burnside 1904; Isaacs, Thm. 3.10):
every finite group of order `p ^ a * q ^ b` (with `p` and `q` prime) is solvable. -/
theorem isSolvable_of_card_eq_prime_pow_mul_prime_pow
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {a b : ℕ}
    (hcard : Nat.card G = p ^ a * q ^ b) : Group.IsSolvable G :=
  isSolvable_of_card_eq_aux (Nat.card G) hp hq rfl hcard

end NonSimplicityAndBurnsidePaQb

end TruthMines.Core.RepresentationTheory.Burnside
