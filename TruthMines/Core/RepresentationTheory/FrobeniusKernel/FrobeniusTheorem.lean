/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.FrobeniusKernel.FrobeniusGroup
public import TruthMines.Core.RepresentationTheory.FrobeniusKernel.InducedCharacter

import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frobenius's Theorem on Frobenius Groups

This module proves **Frobenius's Theorem** (1901) on the existence, normality, complementarity,
and uniqueness of the Frobenius kernel, together with the Frobenius Isometry Lemma, the
Character Extension Theorem, the Character Kernel Lemma, and the permutation-group formulation,
following:

* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42, Springer (1977), §8.5, Thm. 17.
* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976/2006), Lemma 2.21,
  Cor. 2.22, Lemma 7.1, Thm. 7.2.
* D. J. S. Robinson, *A Course in the Theory of Groups* (2nd ed.), GTM 80, Springer (1996), §8.5.5.

## Main Results

* `character_eq_character_one_iff` and `characterKernel`: for any `V : FDRep ℂ G` of a finite
  group `G`, `V.character g = V.character 1 ↔ V.ρ g = 1`, so `{g | V.character g = V.character 1}`
  is the normal subgroup `V.ρ.ker` (Isaacs, Lemma 2.21 & Cor. 2.22).
* `indClassFun_isometry`: **Frobenius Isometry Lemma** — for a Frobenius complement `H ≤ G`,
  induction is an isometry on class functions of `H` vanishing at `1` (Serre §8.5 Lemma 4;
  Isaacs Lemma 7.1).
* `exists_simple_character_extend`: **Frobenius Character Extension Theorem** — every irreducible
  character `ψ` of a Frobenius complement `H` extends to an irreducible character `ψ*` of `G`
  constant on `frobeniusKernelSet H` (Serre §8.5; Isaacs Thm. 7.2).
* `frobeniusKernel`, `frobeniusKernel_normal`, `card_frobeniusKernel`,
  `frobeniusKernel_inf_eq_bot`, `frobeniusKernel_sup_eq_top`, `frobeniusKernel_coprime`,
  `card_complement_dvd_card_kernel_sub_one`, `frobeniusKernel_unique`, and `frobenius_theorem`:
  **Frobenius's Theorem** — `frobeniusKernelSet H` is the unique normal complement `K ⊴ G` of `H`,
  with `|K| = [G : H]`, `gcd(|K|, |H|) = 1`, and `|H| ∣ |K| - 1` (Serre §8.5 Thm. 17; Isaacs
  Thm. 7.2; Robinson §8.5.5).
* `frobenius_theorem_perm`: permutation-group form of Frobenius's theorem — for any finite
  Frobenius permutation group acting transitively on `X`, `{1}` together with all fixed-point-free
  elements forms a unique regular normal subgroup `K ⊴ G` with `|K| = |X|`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Module Polynomial
open TruthMines.Core.RepresentationTheory.Burnside

namespace TruthMines.Core.RepresentationTheory.FrobeniusKernel

section CharacterKernel

private lemma multiset_eq_one_of_le_one_of_sum_eq_card {s : Multiset ℝ}
    (hle : ∀ r ∈ s, r ≤ 1) (hsum : s.sum = (s.card : ℝ)) :
    ∀ r ∈ s, r = 1 := by
  induction s using Multiset.induction_on with
  | empty => intro _ h; exact (Multiset.notMem_zero _ h).elim
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hsum
    have ha_le : a ≤ 1 := hle a (Multiset.mem_cons_self a t)
    have ht_le : ∀ r ∈ t, r ≤ 1 := fun r hr => hle r (Multiset.mem_cons_of_mem hr)
    have ht_sum_le : t.sum ≤ (t.card : ℝ) := by
      have hgen : ∀ u : Multiset ℝ, (∀ r ∈ u, r ≤ 1) → u.sum ≤ (u.card : ℝ) := by
        intro u
        induction u using Multiset.induction_on with
        | empty => intro _; simp
        | cons x v ihv =>
          intro hxv
          simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          have hx := hxv x (Multiset.mem_cons_self x v)
          have hv := ihv (fun r hr => hxv r (Multiset.mem_cons_of_mem hr))
          linarith
      exact hgen t ht_le
    have ha_eq : a = 1 := by linarith
    have ht_sum_eq : t.sum = (t.card : ℝ) := by linarith
    intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | hrt
    · exact ha_eq
    · exact ih ht_le ht_sum_eq r hrt

private lemma eq_one_of_pow_eq_one_of_charpoly_eq_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V} {n d : ℕ} (hn : 0 < n)
    (hfn : f ^ n = 1) (hcp : f.charpoly = (X - C (1 : ℂ)) ^ d) :
    f = 1 := by
  let Q : ℂ[X] := ∑ k ∈ Finset.range n, (X : ℂ[X]) ^ k
  have hQ : (X : ℂ[X]) ^ n - 1 = Q * (X - C (1 : ℂ)) := by
    have h := geom_sum_mul (X : ℂ[X]) n
    simpa [Q, map_one] using h.symm
  have hQ_eval : Q.eval 1 = (n : ℂ) := by
    simp [Q]
  have hnot_dvd : ¬ (X - C (1 : ℂ)) ∣ Q := by
    intro hdvd
    have h0 : Q.eval 1 = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
    rw [hQ_eval] at h0
    exact Nat.cast_ne_zero.mpr hn.ne' h0
  have hcop : IsCoprime (X - C (1 : ℂ)) Q :=
    (Polynomial.irreducible_X_sub_C (1 : ℂ)).coprime_iff_not_dvd.mpr hnot_dvd
  obtain ⟨A, B, hAB⟩ := hcop.pow_left (m := d)
  have hpoly : A * (X - C (1 : ℂ)) ^ d * (X - C (1 : ℂ)) + B * ((X : ℂ[X]) ^ n - 1) =
      X - C (1 : ℂ) := by
    calc A * (X - C (1 : ℂ)) ^ d * (X - C (1 : ℂ)) + B * ((X : ℂ[X]) ^ n - 1)
        = (A * (X - C (1 : ℂ)) ^ d + B * Q) * (X - C (1 : ℂ)) := by rw [hQ]; ring
      _ = 1 * (X - C (1 : ℂ)) := by rw [hAB]
      _ = X - C (1 : ℂ) := one_mul _
  have haeval := congrArg (Polynomial.aeval f) hpoly
  have hcp0 : Polynomial.aeval f ((X - C (1 : ℂ)) ^ d) = 0 := by
    rw [← hcp]
    exact LinearMap.aeval_self_charpoly f
  have hpow0 : Polynomial.aeval f ((X : ℂ[X]) ^ n - 1) = 0 := by
    simp [hfn]
  rw [map_add, map_mul, map_mul, map_mul, hcp0, hpow0, mul_zero, zero_mul, mul_zero, add_zero,
    map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one] at haeval
  exact sub_eq_zero.mp haeval.symm

variable {G : Type*} [Group G]

/-- **Character Kernel Lemma** (Isaacs, Lemma 2.21): for any finite-dimensional complex
representation `V` of a finite group `G`, `V.character g = V.character 1` if and only if
`g` acts trivially (`V.ρ g = 1`). -/
theorem character_eq_character_one_iff [Finite G] (V : FDRep ℂ G) (g : G) :
    V.character g = V.character 1 ↔ V.ρ g = 1 := by
  constructor
  · intro hχ
    by_cases hd0 : Module.finrank ℂ V = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp hd0
      exact Subsingleton.elim _ _
    · set d := Module.finrank ℂ V
      set n := orderOf g
      have hn : 0 < n := orderOf_pos g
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
      have hnorm : ∀ ζ ∈ μ, ‖ζ‖ = 1 := fun ζ hζ =>
        Complex.norm_eq_one_of_pow_eq_one (hroot ζ hζ) hn.ne'
      have hre_le : ∀ r ∈ μ.map Complex.re, r ≤ 1 := by
        intro r hr
        obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hr
        calc ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
          _ = 1 := hnorm ζ hζ
      have hre_sum : (μ.map Complex.re).sum = ((μ.map Complex.re).card : ℝ) := by
        rw [Multiset.card_map, hμ_card]
        have hmap_re : ∀ s : Multiset ℂ, (s.map Complex.re).sum = s.sum.re := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Complex.add_re, ih]
        rw [hmap_re μ, ← htr, hχ, FDRep.char_one]
        simp [d]
      have hall_re : ∀ ζ ∈ μ, ζ.re = 1 := fun ζ hζ =>
        multiset_eq_one_of_le_one_of_sum_eq_card hre_le hre_sum ζ.re
          (Multiset.mem_map_of_mem Complex.re hζ)
      have hall_eq : ∀ ζ ∈ μ, ζ = 1 := by
        intro ζ hζ
        have hre1 : ζ.re = 1 := hall_re ζ hζ
        have hnsq : Complex.normSq ζ = 1 := by
          rw [← Complex.sq_norm, hnorm ζ hζ, one_pow]
        rw [Complex.normSq_apply, hre1] at hnsq
        have him0 : ζ.im = 0 := by nlinarith
        exact Complex.ext hre1 him0
      have hμ_eq : μ = Multiset.replicate d (1 : ℂ) := by
        rw [← hμ_card]
        exact Multiset.eq_replicate.mpr ⟨rfl, hall_eq⟩
      have hcp : (V.ρ g).charpoly = (X - C (1 : ℂ)) ^ d := by
        have hfac := Polynomial.Splits.eq_prod_roots_of_monic hsplits
          (LinearMap.charpoly_monic (V.ρ g))
        rw [hfac]
        change (μ.map fun a => X - C a).prod = (X - C (1 : ℂ)) ^ d
        rw [hμ_eq, Multiset.map_replicate, Multiset.prod_replicate]
      exact eq_one_of_pow_eq_one_of_charpoly_eq_pow hn hfn hcp
  · intro h1
    simp [FDRep.character, h1]

theorem character_eq_finrank_iff [Finite G] (V : FDRep ℂ G) (g : G) :
    V.character g = (Module.finrank ℂ V : ℂ) ↔ V.ρ g = 1 := by
  simpa [FDRep.char_one] using character_eq_character_one_iff V g

/-- The **character kernel** of `V : FDRep ℂ G`, defined as the kernel `V.ρ.ker` of the
representation homomorphism (Isaacs, Def. 2.20 & Cor. 2.22). -/
abbrev characterKernel (V : FDRep ℂ G) : Subgroup G :=
  V.ρ.ker

@[simp]
theorem mem_characterKernel_iff [Finite G] (V : FDRep ℂ G) (g : G) :
    g ∈ characterKernel V ↔ V.character g = V.character 1 :=
  (character_eq_character_one_iff V g).symm

instance characterKernel_normal (V : FDRep ℂ G) : (characterKernel V).Normal :=
  V.ρ.normal_ker

end CharacterKernel

section IsometryAndExtension

variable {G : Type*} [Group G] [Fintype G]

/-- On nontrivial elements of a Frobenius complement `H`, the induced class function of any
class function `φ` on `H` agrees with `φ` (Serre §8.5; Isaacs Lemma 7.1). -/
theorem indClassFun_eq_of_mem_of_ne_one {H : Subgroup G} (hH : IsFrobeniusComplement H)
    {φ : H → ℂ} (hφ : φ ∈ classFunctions H) {h : H} (hne : (h : G) ≠ 1) :
    indClassFun H φ h.1 = φ h := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hH_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne'
  have hterm : ∀ x : G,
      (if hx : x⁻¹ * h.1 * x ∈ H then φ ⟨x⁻¹ * h.1 * x, hx⟩ else 0) =
        if x ∈ H then φ h else 0 := by
    intro x
    by_cases hxH : x ∈ H
    · have hconj : x⁻¹ * h.1 * x ∈ H := (hH.inv_conj_mem_iff h.2 hne).mpr hxH
      simp only [dite_eq_left hconj, hxH, ↓reduceIte]
      have hclass := hφ h ⟨x⁻¹, H.inv_mem hxH⟩
      have heq : (⟨x⁻¹, H.inv_mem hxH⟩ : H) * h * (⟨x⁻¹, H.inv_mem hxH⟩ : H)⁻¹ =
          ⟨x⁻¹ * h.1 * x, hconj⟩ := by
        ext
        simp [mul_assoc]
      rwa [heq] at hclass
    · have hnot : x⁻¹ * h.1 * x ∉ H := mt (hH.inv_conj_mem_iff h.2 hne).mp hxH
      simp only [dite_eq_right hnot, hxH, ↓reduceIte]
  simp only [indClassFun]
  simp_rw [hterm]
  have hsum : (∑ x : G, if x ∈ H then φ h else 0) = (Nat.card H : ℂ) * φ h := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun x : G => x ∈ H)).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    exact_mod_cast hcard
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hH_ne, one_mul]

/-- An induced function from a Frobenius complement `H` with `φ 1 = 0` vanishes identically on
`frobeniusKernelSet H`. -/
theorem indClassFun_eq_zero_of_mem_frobeniusKernelSet {H : Subgroup G}
    {φ : H → ℂ} (hφ1 : φ 1 = 0) {k : G} (hk : k ∈ frobeniusKernelSet H) :
    indClassFun H φ k = 0 := by
  classical
  rcases hk with rfl | hk
  · rw [indClassFun_one, hφ1, mul_zero]
  · simp only [indClassFun]
    have hzero : ∀ x : G, (if h : x⁻¹ * k * x ∈ H then φ ⟨x⁻¹ * k * x, h⟩ else 0) = 0 := fun x =>
      dite_eq_right (hk x)
    simp_rw [hzero]
    simp

/-- For a Frobenius complement `H` and class function `φ` on `H` with `φ 1 = 0`, restricting
`indClassFun H φ` back to `H` recovers `φ` identically. -/
theorem resClassFun_indClassFun_eq_self {H : Subgroup G} (hH : IsFrobeniusComplement H)
    {φ : H → ℂ} (hφ : φ ∈ classFunctions H) (hφ1 : φ 1 = 0) :
    resClassFun H (indClassFun H φ) = φ := by
  ext h
  by_cases h1 : (h : G) = 1
  · have hh1 : h = 1 := Subtype.ext h1
    subst hh1
    change indClassFun H φ 1 = φ 1
    rw [indClassFun_one, hφ1, mul_zero]
  · exact indClassFun_eq_of_mem_of_ne_one hH hφ h1

/-- **Frobenius Isometry Lemma** (Serre §8.5, Lemma 4; Isaacs, Lemma 7.1):
if `H ≤ G` is a Frobenius complement and `φ, ψ` are class functions on `H` vanishing at `1`, then
`⟪indClassFun H φ, indClassFun H ψ⟫_G = ⟪φ, ψ⟫_H`. -/
theorem indClassFun_isometry {H : Subgroup G} [Fintype H] (hH : IsFrobeniusComplement H)
    {φ ψ : H → ℂ} (hψ : ψ ∈ classFunctions H) (hψ1 : ψ 1 = 0) :
    charInner (indClassFun H φ) (indClassFun H ψ) = charInner φ ψ := by
  rw [frobenius_reciprocity_classFun H φ (indClassFun_mem_classFunctions H ψ),
    resClassFun_indClassFun_eq_self hH hψ hψ1]

/-- The Frobenius character extension class function associated with a representation
`W : FDRep ℂ H` of a Frobenius complement `H ≤ G`:
`ψ* = Ind_H^G(ψ - d · 1_H) + d · 1_G`, where `d = dim W` (Serre §8.5; Isaacs Thm. 7.2). -/
def frobeniusExtendClassFun (H : Subgroup G) (W : FDRep ℂ H) : G → ℂ :=
  indClassFun H (W.character - (Module.finrank ℂ W : ℂ) • (trivialRep H).character) +
    (Module.finrank ℂ W : ℂ) • (trivialRep G).character

theorem frobeniusExtendClassFun_apply_of_mem {H : Subgroup G} (hH : IsFrobeniusComplement H)
    (W : FDRep ℂ H) (h : H) :
    frobeniusExtendClassFun H W h.1 = W.character h := by
  let d : ℂ := (Module.finrank ℂ W : ℂ)
  let φ : H → ℂ := W.character - d • (trivialRep H).character
  have hφ_class : φ ∈ classFunctions H := by
    intro a b
    simp [φ, FDRep.char_conj, character_trivialRep]
  have hφ1 : φ 1 = 0 := by
    change W.character 1 - d * (trivialRep H).character 1 = 0
    rw [FDRep.char_one, character_trivialRep]
    simp [d]
  have hres := congrFun (resClassFun_indClassFun_eq_self hH hφ_class hφ1) h
  change indClassFun H φ h.1 = φ h at hres
  change indClassFun H φ h.1 + d * (trivialRep G).character h.1 = W.character h
  rw [hres, character_trivialRep]
  simp [φ, character_trivialRep]

theorem frobeniusExtendClassFun_apply_of_mem_frobeniusKernelSet {H : Subgroup G}
    (W : FDRep ℂ H) {k : G} (hk : k ∈ frobeniusKernelSet H) :
    frobeniusExtendClassFun H W k = (Module.finrank ℂ W : ℂ) := by
  let d : ℂ := (Module.finrank ℂ W : ℂ)
  let φ : H → ℂ := W.character - d • (trivialRep H).character
  have hφ1 : φ 1 = 0 := by
    change W.character 1 - d * (trivialRep H).character 1 = 0
    rw [FDRep.char_one, character_trivialRep]
    simp [d]
  change indClassFun H φ k + d * (trivialRep G).character k = d
  rw [indClassFun_eq_zero_of_mem_frobeniusKernelSet hφ1 hk, character_trivialRep, zero_add, mul_one]

theorem frobeniusExtendClassFun_isVirtualCharacter (H : Subgroup G) (W : FDRep ℂ H) :
    IsVirtualCharacter (frobeniusExtendClassFun H W) := by
  have hφ : IsVirtualCharacter
      (W.character - (Module.finrank ℂ W : ℂ) • (trivialRep H).character) :=
    (isVirtualCharacter_character W).sub
      ((isVirtualCharacter_character (trivialRep H)).nsmul (Module.finrank ℂ W))
  exact hφ.indClassFun.add
    ((isVirtualCharacter_character (trivialRep G)).nsmul (Module.finrank ℂ W))

/-- For every irreducible representation `W : FDRep ℂ H` of a Frobenius complement `H ≤ G`,
the extended virtual character `frobeniusExtendClassFun H W` has unit norm. -/
theorem charInner_frobeniusExtendClassFun_self {H : Subgroup G} (hH : IsFrobeniusComplement H)
    (W : FDRep ℂ H) [Simple W] :
    charInner (frobeniusExtendClassFun H W) (frobeniusExtendClassFun H W) = 1 := by
  classical
  have : Fintype H := Fintype.ofFinite H
  by_cases htriv : Nonempty (W ≅ trivialRep H)
  · obtain ⟨e⟩ := htriv
    have hchar : W.character = (trivialRep H).character := FDRep.char_iso e
    have hdim : Module.finrank ℂ W = 1 := by
      have h1 := congrFun hchar 1
      rw [FDRep.char_one, character_trivialRep] at h1
      exact_mod_cast h1
    have hext : frobeniusExtendClassFun H W = (trivialRep G).character := by
      unfold frobeniusExtendClassFun
      rw [hchar, hdim, Nat.cast_one, one_smul, sub_self, indClassFun_zero, zero_add, one_smul]
    rw [hext]
    exact charInner_self_of_simple (trivialRep G)
  · set d : ℂ := (Module.finrank ℂ W : ℂ)
    set φ : H → ℂ := W.character - d • (trivialRep H).character
    have hd_star : star d = d := by simp [d]
    have hφ_class : φ ∈ classFunctions H := by
      intro a b
      simp [φ, FDRep.char_conj, character_trivialRep]
    have hφ1 : φ 1 = 0 := by
      change W.character 1 - d * (trivialRep H).character 1 = 0
      rw [FDRep.char_one, character_trivialRep]
      simp [d]
    have hW_triv : charInner W.character (trivialRep H).character = 0 := by
      simp [charInner_irr_orthonormal W (trivialRep H), htriv]
    have htriv_W : charInner (trivialRep H).character W.character = 0 := by
      rw [← charInner_conj_symm, hW_triv, star_zero]
    have hW_self : charInner W.character W.character = 1 := charInner_self_of_simple W
    have htrivH_self : charInner (trivialRep H).character (trivialRep H).character = 1 :=
      charInner_self_of_simple (trivialRep H)
    have htrivG_self : charInner (trivialRep G).character (trivialRep G).character = 1 :=
      charInner_self_of_simple (trivialRep G)
    have hφ_self : charInner φ φ = 1 + d * d := by
      simp only [φ]
      rw [charInner_sub_left, charInner_sub_right, charInner_sub_right,
        charInner_smul_left, charInner_smul_right, charInner_smul_left, charInner_smul_right,
        hW_self, hW_triv, htriv_W, htrivH_self, hd_star]
      ring
    have hres_triv : resClassFun H (trivialRep G).character = (trivialRep H).character := by
      ext h
      simp [resClassFun, character_trivialRep]
    have hφ_triv : charInner φ (trivialRep H).character = -d := by
      simp only [φ]
      rw [charInner_sub_left, charInner_smul_left, hW_triv, htrivH_self]
      ring
    have hind_self : charInner (indClassFun H φ) (indClassFun H φ) = 1 + d * d := by
      rw [indClassFun_isometry hH hφ_class hφ1, hφ_self]
    have hind_triv : charInner (indClassFun H φ) (trivialRep G).character = -d := by
      rw [frobenius_reciprocity_classFun H φ (fun g h => (trivialRep G).char_conj g h),
        hres_triv, hφ_triv]
    have htriv_ind : charInner (trivialRep G).character (indClassFun H φ) = -d := by
      rw [← charInner_conj_symm, hind_triv, star_neg, hd_star]
    change charInner (indClassFun H φ + d • (trivialRep G).character)
      (indClassFun H φ + d • (trivialRep G).character) = 1
    rw [charInner_add_left, charInner_add_right, charInner_add_right,
      charInner_smul_left, charInner_smul_right, charInner_smul_left, charInner_smul_right,
      hind_self, hind_triv, htriv_ind, htrivG_self, hd_star]
    ring

/-- **Frobenius Character Extension Theorem** (Serre §8.5; Isaacs, Thm. 7.2):
for every irreducible representation `W : FDRep ℂ H` of a Frobenius complement `H ≤ G`,
there exists an irreducible representation `V : FDRep ℂ G` whose character equals
`frobeniusExtendClassFun H W`. -/
theorem exists_simple_character_extend {H : Subgroup G} (hH : IsFrobeniusComplement H)
    (W : FDRep ℂ H) [Simple W] :
    ∃ V : FDRep ℂ G, Simple V ∧ V.character = frobeniusExtendClassFun H W := by
  refine (frobeniusExtendClassFun_isVirtualCharacter H W).exists_simple_character_eq
    (charInner_frobeniusExtendClassFun_self hH W) ?_
  rw [frobeniusExtendClassFun_apply_of_mem_frobeniusKernelSet W (one_mem_frobeniusKernelSet H)]
  simpa using Nat.cast_pos (α := ℝ).mpr (finrank_pos_of_simple W)

/-- Explicit restriction and kernel-constancy form of the Frobenius Character Extension Theorem. -/
theorem exists_simple_character_extend_spec {H : Subgroup G} (hH : IsFrobeniusComplement H)
    (W : FDRep ℂ H) [Simple W] :
    ∃ V : FDRep ℂ G, Simple V ∧
      (∀ h : H, V.character h.1 = W.character h) ∧
      (∀ k ∈ frobeniusKernelSet H, V.character k = V.character 1) := by
  obtain ⟨V, hV, hchar⟩ := exists_simple_character_extend hH W
  refine ⟨V, hV, fun h => ?_, fun k hk => ?_⟩
  · rw [hchar, frobeniusExtendClassFun_apply_of_mem hH W h]
  · rw [hchar, frobeniusExtendClassFun_apply_of_mem_frobeniusKernelSet W hk,
      frobeniusExtendClassFun_apply_of_mem_frobeniusKernelSet W (one_mem_frobeniusKernelSet H)]

end IsometryAndExtension

section FrobeniusMainTheorem

variable {G : Type*} [Group G] [Finite G]

/-- Core existence proof: for any Frobenius complement `H ≤ G` of a finite group `G`,
`frobeniusKernelSet H` is the carrier of a normal subgroup of `G`
(Serre §8.5, Thm. 17; Isaacs, Thm. 7.2). -/
theorem exists_normal_subgroup_carrier_eq_frobeniusKernelSet {H : Subgroup G}
    (hH : IsFrobeniusComplement H) :
    ∃ K : Subgroup G, K.Normal ∧ (K : Set G) = frobeniusKernelSet H := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let S_H := completeIrrSystem H
  have hext : ∀ i : Fin S_H.numIrr,
      ∃ V : FDRep ℂ G, Simple V ∧
        (∀ h : H, V.character h.1 = (S_H.rep i).character h) ∧
        (∀ k ∈ frobeniusKernelSet H, V.character k = V.character 1) :=
    fun i => exists_simple_character_extend_spec hH (S_H.rep i)
  let V : Fin S_H.numIrr → FDRep ℂ G := fun i => Classical.choose (hext i)
  have hV_res : ∀ (i : Fin S_H.numIrr) (h : H), (V i).character h.1 = (S_H.rep i).character h :=
    fun i => (Classical.choose_spec (hext i)).2.1
  have hV_ker : ∀ (i : Fin S_H.numIrr) (k : G), k ∈ frobeniusKernelSet H →
      (V i).character k = (V i).character 1 :=
    fun i k hk => (Classical.choose_spec (hext i)).2.2 k hk
  let K : Subgroup G := ⨅ i : Fin S_H.numIrr, characterKernel (V i)
  have hK_normal : K.Normal := Subgroup.normal_iInf_normal fun i => characterKernel_normal (V i)
  refine ⟨K, hK_normal, ?_⟩
  ext g
  simp only [SetLike.mem_coe, K, Subgroup.mem_iInf, mem_characterKernel_iff]
  constructor
  · intro hg
    by_contra hg_not
    have hg_ne : g ≠ 1 := fun h1 => hg_not (h1 ▸ one_mem_frobeniusKernelSet H)
    have hex : ∃ x : G, x⁻¹ * g * x ∈ H := by
      by_contra hno
      push Not at hno
      exact hg_not (Or.inr hno)
    obtain ⟨x, hxH⟩ := hex
    let h : H := ⟨x⁻¹ * g * x, hxH⟩
    have hh_ne : h ≠ 1 := by
      intro h1
      apply hg_ne
      have hval : x⁻¹ * g * x = 1 := congrArg Subtype.val h1
      have := congrArg (fun y => x * y * x⁻¹) hval
      simpa [mul_assoc] using this
    have hh_in_K : h.1 ∈ K := by
      have hg_in_K : g ∈ K := by
        simp only [K, Subgroup.mem_iInf, mem_characterKernel_iff]
        exact hg
      have hconj := hK_normal.conj_mem g hg_in_K x⁻¹
      simpa [h, mul_assoc] using hconj
    have hh_char : ∀ i : Fin S_H.numIrr,
        (S_H.rep i).character h = (Module.finrank ℂ (S_H.rep i) : ℂ) := by
      intro i
      have hi : (V i).character h.1 = (V i).character 1 := by
        have hmem := (Subgroup.mem_iInf.mp hh_in_K) i
        exact (mem_characterKernel_iff (V i) h.1).mp hmem
      have h1 : (V i).character 1 = (S_H.rep i).character 1 := hV_res i 1
      rw [← hV_res i h, hi, h1, FDRep.char_one]
    have hsum0 : ∑ i : Fin S_H.numIrr,
        (Module.finrank ℂ (S_H.rep i) : ℂ) * (S_H.rep i).character h = 0 :=
      sum_deg_mul_character_eq_zero S_H hh_ne
    have hsum_sq : ∑ i : Fin S_H.numIrr,
        (Module.finrank ℂ (S_H.rep i) : ℂ) * (S_H.rep i).character h = (Nat.card H : ℂ) := by
      simp_rw [hh_char]
      have hsq := sum_sq_finrank_eq_card S_H
      have hsqC : ((∑ i : Fin S_H.numIrr, (Module.finrank ℂ (S_H.rep i)) ^ 2 : ℕ) : ℂ) =
          (Nat.card H : ℂ) := by exact_mod_cast hsq
      rw [← hsqC]
      push_cast
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_sq] at hsum0
    exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne' hsum0
  · intro hg i
    exact hV_ker i g hg

/-- The **Frobenius kernel** `frobeniusKernel hH : Subgroup G` of a finite group `G` with
Frobenius complement `H ≤ G`, whose underlying set is definitionally `frobeniusKernelSet H`
(Serre §8.5, Thm. 17; Isaacs, Thm. 7.2; Robinson §8.5.5). -/
def frobeniusKernel {H : Subgroup G} (hH : IsFrobeniusComplement H) : Subgroup G :=
  (Classical.choose (exists_normal_subgroup_carrier_eq_frobeniusKernelSet hH)).copy
    (frobeniusKernelSet H)
    (Classical.choose_spec (exists_normal_subgroup_carrier_eq_frobeniusKernelSet hH)).2.symm

@[simp]
theorem coe_frobeniusKernel {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    (frobeniusKernel hH : Set G) = frobeniusKernelSet H :=
  rfl

@[simp]
theorem mem_frobeniusKernel_iff {H : Subgroup G} (hH : IsFrobeniusComplement H) {g : G} :
    g ∈ frobeniusKernel hH ↔ g ∈ frobeniusKernelSet H :=
  Iff.rfl

/-- **Normality of the Frobenius Kernel** (Frobenius 1901; Serre §8.5, Thm. 17; Isaacs, Thm. 7.2). -/
instance frobeniusKernel_normal {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    (frobeniusKernel hH).Normal := by
  have hspec := Classical.choose_spec (exists_normal_subgroup_carrier_eq_frobeniusKernelSet hH)
  have heq : frobeniusKernel hH =
      Classical.choose (exists_normal_subgroup_carrier_eq_frobeniusKernelSet hH) :=
    Subgroup.copy_eq ..
  rw [heq]
  exact hspec.1

/-- The Frobenius kernel has exact order `[G : H]`. -/
theorem card_frobeniusKernel {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    Nat.card (frobeniusKernel hH) = H.index :=
  hH.card_frobeniusKernelSet

/-- The Frobenius kernel intersects the Frobenius complement trivially: `K ⊓ H = ⊥`. -/
theorem frobeniusKernel_inf_eq_bot {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    frobeniusKernel hH ⊓ H = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨hgK, hgH⟩
  exact eq_one_of_mem_frobeniusKernelSet_of_mem hgK hgH

/-- Every element of `G` factors uniquely as `k * h` with `k ∈ frobeniusKernel hH` and `h ∈ H`. -/
theorem frobeniusKernel_mul_bijective {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    Function.Bijective (fun p : frobeniusKernel hH × H => (p.1 : G) * (p.2 : G)) := by
  have hinj : Function.Injective (fun p : frobeniusKernel hH × H => (p.1 : G) * (p.2 : G)) := by
    rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ heq
    have hmem : (k₂ : G)⁻¹ * (k₁ : G) = (h₂ : G) * (h₁ : G)⁻¹ := by
      have := congrArg (fun x => (k₂ : G)⁻¹ * x * (h₁ : G)⁻¹) heq
      simpa [mul_assoc] using this
    have hK : (k₂ : G)⁻¹ * (k₁ : G) ∈ frobeniusKernel hH :=
      (frobeniusKernel hH).mul_mem ((frobeniusKernel hH).inv_mem k₂.2) k₁.2
    have hH' : (k₂ : G)⁻¹ * (k₁ : G) ∈ H := by
      rw [hmem]
      exact H.mul_mem h₂.2 (H.inv_mem h₁.2)
    have h1 : (k₂ : G)⁻¹ * (k₁ : G) = 1 := eq_one_of_mem_frobeniusKernelSet_of_mem hK hH'
    have hk : (k₁ : G) = (k₂ : G) := by
      have := congrArg ((k₂ : G) * ·) h1
      simpa [mul_assoc] using this
    have hh : (h₁ : G) = (h₂ : G) := by
      have : (h₂ : G) * (h₁ : G)⁻¹ = 1 := hmem.symm.trans h1
      have := congrArg (· * (h₁ : G)) this
      simpa [mul_assoc] using this.symm
    exact Prod.ext (Subtype.ext hk) (Subtype.ext hh)
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card (frobeniusKernel hH × H) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_prod, card_frobeniusKernel hH, Subgroup.index_mul_card H]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- The Frobenius kernel and complement generate `G`: `K ⊔ H = ⊤`. -/
theorem frobeniusKernel_sup_eq_top {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    frobeniusKernel hH ⊔ H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨⟨k, h⟩, hkh⟩ := (frobeniusKernel_mul_bijective hH).2 g
  rw [← hkh]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left k.2) (Subgroup.mem_sup_right h.2)

/-- The orders of the Frobenius kernel and complement are coprime: `gcd(|K|, |H|) = 1`. -/
theorem frobeniusKernel_coprime {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    Nat.Coprime (Nat.card (frobeniusKernel hH)) (Nat.card H) := by
  rw [card_frobeniusKernel hH]
  exact hH.coprime_index_card

/-- The order of the Frobenius complement divides `|K| - 1`. -/
theorem card_complement_dvd_card_kernel_sub_one {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    Nat.card H ∣ Nat.card (frobeniusKernel hH) - 1 := by
  rw [card_frobeniusKernel hH]
  exact hH.card_dvd_index_sub_one

/-- Every nontrivial element of `H` acts fixed-point-freely by conjugation on
`frobeniusKernel hH \ {1}`. -/
theorem frobeniusKernel_conj_fixed_point_free {H : Subgroup G} (hH : IsFrobeniusComplement H)
    {h k : G} (hh : h ∈ H) (hhne : h ≠ 1) (hk : k ∈ frobeniusKernel hH) (hkne : k ≠ 1) :
    h * k * h⁻¹ ≠ k :=
  hH.conj_ne_self_of_mem_frobeniusKernelSet hh hhne hk hkne

theorem frobeniusKernel_ne_bot {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    frobeniusKernel hH ≠ ⊥ := by
  intro hbot
  have h1 : Nat.card (frobeniusKernel hH) = 1 := by rw [hbot, Subgroup.card_bot]
  rw [card_frobeniusKernel hH] at h1
  exact hH.ne_top (Subgroup.index_eq_one.mp h1)

theorem frobeniusKernel_ne_top {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    frobeniusKernel hH ≠ ⊤ := by
  intro htop
  have hinf := frobeniusKernel_inf_eq_bot hH
  rw [htop, top_inf_eq] at hinf
  exact hH.ne_bot hinf

/-- **Uniqueness of the Frobenius Kernel**: `frobeniusKernel hH` is the unique normal complement
of `H` in `G`. -/
theorem frobeniusKernel_unique {H N : Subgroup G} (hH : IsFrobeniusComplement H)
    [hN : N.Normal] (hinf : N ⊓ H = ⊥) (hsup : N ⊔ H = ⊤) :
    N = frobeniusKernel hH := by
  have hle : N ≤ frobeniusKernel hH := by
    intro n hn
    by_cases hn1 : n = 1
    · rw [hn1]; exact (frobeniusKernel hH).one_mem
    · right
      intro g hgH
      have hgN : g⁻¹ * n * g ∈ N := by
        simpa [mul_assoc] using hN.conj_mem n hn g⁻¹
      have hbot : g⁻¹ * n * g ∈ (⊥ : Subgroup G) := hinf ▸ ⟨hgN, hgH⟩
      rw [Subgroup.mem_bot] at hbot
      apply hn1
      have := congrArg (fun y => g * y * g⁻¹) hbot
      simpa [mul_assoc] using this
  have hmul_bij : Function.Bijective (fun p : N × H => (p.1 : G) * (p.2 : G)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ heq
      have hmem : (n₂ : G)⁻¹ * (n₁ : G) = (h₂ : G) * (h₁ : G)⁻¹ := by
        have := congrArg (fun x => (n₂ : G)⁻¹ * x * (h₁ : G)⁻¹) heq
        simpa [mul_assoc] using this
      have hN' : (n₂ : G)⁻¹ * (n₁ : G) ∈ N := N.mul_mem (N.inv_mem n₂.2) n₁.2
      have hH' : (n₂ : G)⁻¹ * (n₁ : G) ∈ H := by
        rw [hmem]; exact H.mul_mem h₂.2 (H.inv_mem h₁.2)
      have h1 : (n₂ : G)⁻¹ * (n₁ : G) = 1 := by
        have : (n₂ : G)⁻¹ * (n₁ : G) ∈ (⊥ : Subgroup G) := hinf ▸ ⟨hN', hH'⟩
        exact Subgroup.mem_bot.mp this
      have hn : (n₁ : G) = (n₂ : G) := by
        have := congrArg ((n₂ : G) * ·) h1
        simpa [mul_assoc] using this
      have hh : (h₁ : G) = (h₂ : G) := by
        have : (h₂ : G) * (h₁ : G)⁻¹ = 1 := hmem.symm.trans h1
        have := congrArg (· * (h₁ : G)) this
        simpa [mul_assoc] using this.symm
      exact Prod.ext (Subtype.ext hn) (Subtype.ext hh)
    · intro g
      have hg : g ∈ (H ⊔ N : Subgroup G) := by rw [sup_comm, hsup]; trivial
      have hg_set : g ∈ ((H ⊔ N : Subgroup G) : Set G) := hg
      rw [Subgroup.mul_normal H N] at hg_set
      rcases hg_set with ⟨h, hh, n, hn, rfl⟩
      have hconj : h * n * h⁻¹ ∈ N := hN.conj_mem n hn h
      refine ⟨(⟨h * n * h⁻¹, hconj⟩, ⟨h, hh⟩), ?_⟩
      change h * n * h⁻¹ * h = h * n
      group
  have hcard_mul : Nat.card N * Nat.card H = Nat.card G := by
    rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective _ hmul_bij)]
  have hcard_eq : Nat.card N = Nat.card (frobeniusKernel hH) := by
    rw [card_frobeniusKernel hH]
    have hlag : H.index * Nat.card H = Nat.card G := Subgroup.index_mul_card H
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H)) (hcard_mul.trans hlag.symm)
  exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge

/-- Canonical group isomorphism `H ≃* G ⧸ frobeniusKernel hH`, expressing `G` as the internal
semidirect product `frobeniusKernel hH ⋊ H` (Serre §8.5; Robinson §8.5.5). -/
def frobeniusComplementMulEquivQuotient {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    H ≃* G ⧸ frobeniusKernel hH := by
  let φ : H →* G ⧸ frobeniusKernel hH := (QuotientGroup.mk' (frobeniusKernel hH)).comp H.subtype
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro h hh
      have hK : (h : G) ∈ frobeniusKernel hH := (QuotientGroup.eq_one_iff _).mp hh
      exact Subtype.ext (eq_one_of_mem_frobeniusKernelSet_of_mem hK h.2)
    · intro q
      induction q using Quotient.inductionOn' with
      | h g =>
        obtain ⟨⟨k, h⟩, hkh⟩ := (frobeniusKernel_mul_bijective hH).2 g
        refine ⟨h, ?_⟩
        change ((h : G) : G ⧸ frobeniusKernel hH) = (g : G ⧸ frobeniusKernel hH)
        rw [QuotientGroup.eq]
        have hmem : (h : G)⁻¹ * g ∈ frobeniusKernel hH := by
          have : (h : G)⁻¹ * g = (h : G)⁻¹ * (k : G) * (h : G) := by
            rw [← hkh]; group
          rw [this]
          have hnorm := frobeniusKernel_normal hH
          simpa [mul_assoc] using hnorm.conj_mem (k : G) k.2 (h : G)⁻¹
        exact hmem
  exact MulEquiv.ofBijective φ hbij

/-- If an irreducible representation `V` of `G` contains `frobeniusKernel hH` in its kernel,
then its restriction `resFDRep H V` to the Frobenius complement `H` remains irreducible. -/
theorem simple_resFDRep_of_frobeniusKernel_le_characterKernel {H : Subgroup G}
    (hH : IsFrobeniusComplement H) (V : FDRep ℂ G) [Simple V]
    (hker : frobeniusKernel hH ≤ characterKernel V) :
    Simple (resFDRep H V) := by
  rw [simple_iff_forall_invariant_submodule]
  refine ⟨nontrivial_of_simple V, fun U hU => ?_⟩
  let U' : Submodule ℂ V := U
  have hU_G : ∀ g : G, ∀ v ∈ U', V.ρ g v ∈ U' := by
    intro g v hv
    obtain ⟨⟨k, h⟩, hkh⟩ := (frobeniusKernel_mul_bijective hH).2 g
    have hk1 : V.ρ k.1 = 1 := hker k.2
    have hg : V.ρ g = V.ρ h.1 := by
      have : g = k.1 * h.1 := hkh.symm
      rw [this, map_mul, hk1, one_mul]
    rw [hg]
    exact hU h v hv
  exact ((simple_iff_forall_invariant_submodule V).mp inferInstance).2 U' hU_G

/-- Characterization of irreducible representations of `G` with `frobeniusKernel hH` in their
kernel: for `Simple V`, `frobeniusKernel hH ≤ characterKernel V` if and only if `V.character`
equals `frobeniusExtendClassFun H W` for some simple `W : FDRep ℂ H` (Serre §8.5; Isaacs Ch. 7). -/
theorem frobeniusKernel_le_characterKernel_iff [Fintype G] {H : Subgroup G}
    (hH : IsFrobeniusComplement H) (V : FDRep ℂ G) [Simple V] :
    frobeniusKernel hH ≤ characterKernel V ↔
      ∃ W : FDRep ℂ H, Simple W ∧ V.character = frobeniusExtendClassFun H W := by
  constructor
  · intro hker
    have hsimple : Simple (resFDRep H V) :=
      simple_resFDRep_of_frobeniusKernel_le_characterKernel hH V hker
    refine ⟨resFDRep H V, hsimple, ?_⟩
    ext g
    by_cases hgK : g ∈ frobeniusKernelSet H
    · have hg_ker : g ∈ characterKernel V := hker hgK
      rw [frobeniusExtendClassFun_apply_of_mem_frobeniusKernelSet _ hgK,
        (mem_characterKernel_iff V g).mp hg_ker, FDRep.char_one]
      rfl
    · have hex : ∃ x : G, x⁻¹ * g * x ∈ H := by
        by_contra hno
        push Not at hno
        exact hgK (Or.inr hno)
      obtain ⟨x, hxH⟩ := hex
      have hclass : frobeniusExtendClassFun H (resFDRep H V) ∈ classFunctions G :=
        (frobeniusExtendClassFun_isVirtualCharacter H (resFDRep H V)).mem_classFunctions
      have hconj_V : V.character (x⁻¹ * g * x) = V.character g := by
        simpa using V.char_conj g x⁻¹
      have hconj_ext : frobeniusExtendClassFun H (resFDRep H V) (x⁻¹ * g * x) =
          frobeniusExtendClassFun H (resFDRep H V) g := by
        simpa using hclass g x⁻¹
      rw [← hconj_V, ← hconj_ext]
      have hval := frobeniusExtendClassFun_apply_of_mem hH (resFDRep H V) ⟨x⁻¹ * g * x, hxH⟩
      exact hval.symm
  · rintro ⟨W, _, hchar⟩ k hk
    rw [mem_characterKernel_iff, hchar,
      frobeniusExtendClassFun_apply_of_mem_frobeniusKernelSet W hk,
      frobeniusExtendClassFun_apply_of_mem_frobeniusKernelSet W (one_mem_frobeniusKernelSet H)]

/-- **Frobenius's Theorem** (Frobenius 1901; Serre §8.5, Thm. 17; Isaacs, Thm. 7.2;
Robinson §8.5.5): every Frobenius complement `H ≤ G` of a finite group `G` admits a unique
normal complement `K ⊴ G`, whose underlying set is `frobeniusKernelSet H` and which satisfies
`|K| = [G : H]`, `gcd(|K|, |H|) = 1`, and `|H| ∣ |K| - 1`. -/
theorem frobenius_theorem {H : Subgroup G} (hH : IsFrobeniusComplement H) :
    ∃! K : Subgroup G, K.Normal ∧ K ⊓ H = ⊥ ∧ K ⊔ H = ⊤ :=
  ⟨frobeniusKernel hH,
    ⟨frobeniusKernel_normal hH, frobeniusKernel_inf_eq_bot hH, frobeniusKernel_sup_eq_top hH⟩,
    fun N ⟨hN, hinf, hsup⟩ => @frobeniusKernel_unique G _ _ H N hH hN hinf hsup⟩

/-- **Permutation-Group Frobenius Theorem** (Serre §8.5, Thm. 17; Isaacs, Thm. 7.2;
Robinson §8.5.5): if a finite group `G` acts on a finite type `X` as a Frobenius permutation
group (`IsFrobeniusAction G X`), then the identity together with all fixed-point-free elements
forms a unique normal subgroup `K ⊴ G`; moreover `K` acts regularly (sharply transitively) on `X`,
satisfies `|K| = |X|`, and is a complement to every point stabilizer `MulAction.stabilizer G x`. -/
theorem frobenius_theorem_perm {X : Type*} [MulAction G X] [Finite X]
    (hact : IsFrobeniusAction G X) :
    ∃! K : Subgroup G,
      K.Normal ∧
      (K : Set G) = {1} ∪ {g : G | ∀ x : X, g • x ≠ x} ∧
      MulAction.IsPretransitive K X ∧
      (∀ (k : K) (x : X), k • x = x → k = 1) ∧
      Nat.card K = Nat.card X ∧
      ∀ x : X, K ⊓ MulAction.stabilizer G x = ⊥ ∧ K ⊔ MulAction.stabilizer G x = ⊤ := by
  obtain ⟨x₀, _⟩ := hact.2.1
  have hH₀ : IsFrobeniusComplement (MulAction.stabilizer G x₀) :=
    hact.isFrobeniusComplement_stabilizer x₀
  let K := frobeniusKernel hH₀
  have hK_carrier : (K : Set G) = {1} ∪ {g : G | ∀ x : X, g • x ≠ x} := by
    rw [coe_frobeniusKernel, hact.frobeniusKernelSet_stabilizer x₀]
  have hK_free : ∀ (k : K) (x : X), k • x = x → k = 1 := by
    intro k x hkx
    have hk_mem : (k : G) ∈ ({1} ∪ {g : G | ∀ y : X, g • y ≠ y} : Set G) :=
      hK_carrier ▸ k.2
    rcases hk_mem with h1 | hfree
    · exact Subtype.ext h1
    · exact (hfree x hkx).elim
  have hK_comp : ∀ x : X,
      K ⊓ MulAction.stabilizer G x = ⊥ ∧ K ⊔ MulAction.stabilizer G x = ⊤ := by
    intro x
    have hHx : IsFrobeniusComplement (MulAction.stabilizer G x) :=
      hact.isFrobeniusComplement_stabilizer x
    have hK_eq : K = frobeniusKernel hHx := by
      ext g
      change g ∈ (K : Set G) ↔ g ∈ frobeniusKernelSet (MulAction.stabilizer G x)
      rw [hK_carrier, hact.frobeniusKernelSet_stabilizer x]
    rw [hK_eq]
    exact ⟨frobeniusKernel_inf_eq_bot hHx, frobeniusKernel_sup_eq_top hHx⟩
  have hK_trans : MulAction.IsPretransitive K X := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, rfl⟩ := hact.1.exists_smul_eq x y
    have hHx := hact.isFrobeniusComplement_stabilizer x
    have hK_eq : K = frobeniusKernel hHx := by
      ext z
      change z ∈ (K : Set G) ↔ z ∈ frobeniusKernelSet (MulAction.stabilizer G x)
      rw [hK_carrier, hact.frobeniusKernelSet_stabilizer x]
    obtain ⟨⟨k, s⟩, hks⟩ := (frobeniusKernel_mul_bijective hHx).2 g
    refine ⟨⟨k.1, hK_eq.symm ▸ k.2⟩, ?_⟩
    change k.1 • x = g • x
    rw [← hks, mul_smul]
    have hs : s.1 • x = x := s.2
    rw [hs]
  have hK_card : Nat.card K = Nat.card X := by
    rw [card_frobeniusKernel hH₀, hact.index_stabilizer_eq_card x₀]
  refine ⟨K, ⟨frobeniusKernel_normal hH₀, hK_carrier, hK_trans, hK_free, hK_card, hK_comp⟩, ?_⟩
  intro N ⟨_, hN_carrier, _, _, _, _⟩
  ext g
  change g ∈ (N : Set G) ↔ g ∈ (K : Set G)
  rw [hN_carrier, hK_carrier]

end FrobeniusMainTheorem

end TruthMines.Core.RepresentationTheory.FrobeniusKernel
